"""Seed production faults and require the corresponding test assertion to fire."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise RuntimeError(f"mutation site must occur once: {old}")
    return source.replace(old, new)


def check(command, *, cwd, failure=None, env=None):
    run = subprocess.run(command, cwd=cwd, text=True, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, timeout=120, env=env)
    if failure is None and run.returncode == 0:
        return
    if failure and run.returncode == 1 and failure in run.stdout:
        return
    raise RuntimeError(f"{command} exited {run.returncode}\n{run.stdout}")


def check_oak_mutations(oak, scratch, name, tests_path, test, changes):
    repo = ROOT.parents[1]
    package = scratch / name
    module = f"example.com/{name}"
    dep = package / "subject"
    dep.mkdir(parents=True)
    (package / "oak.mod").write_text(f"module {module}\n")
    source = (repo / "stdlib" / f"{name}.oak").read_text()
    source = replace_once(source, f"package {name}\n", "package subject\n")
    oak_file = dep / f"{name}.oak"
    oak_file.write_text(source)
    tests = (repo / tests_path).read_text()
    imports = f'{name} := import("{module}/subject")'
    if name == "net":
        # The local copy calls the same IP parser as the SDK package.
        imports += '\nsdk := import("net")'
        tests += "\nSDKAddress: type = sdk.IP\n"
    (package / "subject_test.oak").write_text(replace_once(tests, f'import("{name}")', imports))
    cli = [oak, "test", "--run", f"^{test}$", str(package)]
    check(cli, cwd=scratch)
    for old, new, assertion in changes:
        oak_file.write_text(replace_once(source, old, new))
        check(cli, cwd=scratch, failure=assertion)
        print(f"killed Oak mutant at {old}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("oak", help="Oak CLI executable")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="oak-rpc-mutations-") as work:
        scratch = Path(work)
        check_oak_mutations(args.oak, scratch, "protobuf", "examples/protobuf/protobuf_test.oak",
                            "TestWireBoundaries", [
            ("length.bits > u64(len(src) - length.next)",
             "length.bits > u64(len(src))", "102"),
            ("octet <= u8(1)", "octet <= u8(2)", "108"),
        ])
        check_oak_mutations(args.oak, scratch / "signed", "protobuf", "examples/protobuf/signed_test.oak",
                            "TestSignedScalars", [
            ("put_int64(dst, offset, number, i64(value))",
             "put_uint(dst, offset, number, u64(u32_bits_i32(value)))", "7180"),
            ("u64(varint.zigzag_encode_i32(value))", "u64(u32_bits_i32(value))", "7182"),
            ("varint.zigzag_decode_i32(u32_trunc_u64(bits))",
             "i32_trunc_i64(varint.zigzag_decode(bits))", "7184"),
        ])
        check_oak_mutations(args.oak, scratch / "fixed", "protobuf", "examples/protobuf/fixed_test.oak",
                            "TestFixedScalarWire", [
            ("endian.write_u32_le(dst, at, value)", "endian.write_u32_be(dst, at, value)", "7261"),
            ("dst[u32(0):len(dst) - width]", "dst[u32(0):len(dst)]", "7262"),
            ("last(src, number, u32(5), false)", "last(src, number, u32(1), false)", "7267"),
        ])
        check_oak_mutations(args.oak, scratch / "presence", "protobuf", "examples/protobuf/presence_test.oak",
                            "TestFieldPresence", [
            ("field.next != u32(0)", "field.size != u32(0)", "7291"),
            ("last(src, number, wire, text_field)", "last(src, number, wire, false)", "7295"),
        ])
        check_oak_mutations(args.oak, scratch / "repeated", "protobuf", "examples/protobuf/repeated_test.oak",
                            "TestRepeatedWindows", [
            ("field.number == number && field.wire == u32(2)", "field.number == number", "7411"),
            ("is_valid_utf8(subslice(src, field.start, field.size)) ? .Ok(item)",
             "true ? .Ok(item)", "7413"),
        ])
        check_oak_mutations(args.oak, scratch, "url", "examples/text/url_ip_literal_test.oak",
                            "TestUrlIPLiteral", [
            ("valid = !compressed", "valid = true", "274"),
            ("c <= u8(53)", "c <= u8(54)", "275"),
            ("a == u8(48) || !url_is_digit(octet[1])", "!url_is_digit(octet[1])", "276"),
        ])

        check_oak_mutations(args.oak, scratch, "net", "examples/networking/prefix_test.oak",
                            "TestCidrPrefix", [
            ("base.version != ip.version ? false", "base.version != ip.version ? true", "354"),
            ("bits >= offset + u32(32) ? word", "bits >= offset + u32(32) ? u32(0)", "355"),
            ("n > u32(1) && digits[0] == u8(48)", "n > u32(3) && digits[0] == u8(48)", "359"),
        ])
        check_oak_mutations(args.oak, scratch / "wire", "net", "examples/networking/ip_bytes_test.oak",
                            "TestIPBytes", [
            ("c_word: u32 = try ip_word(src, u32(8))", "c_word: u32 = try ip_word(src, u32(4))", "375"),
            ("n > len(dst) ? { .Err(.ResourceExhausted) }", "false ? { .Err(.ResourceExhausted) }", "371"),
        ])

        check_oak_mutations(args.oak, scratch / "endpoint", "net", "examples/networking/addr_port_test.oak",
                            "TestAddrPort", [
            ("is_ipv6(ip) != bracket", "false", "385"),
            ("at != len(src) || value > u32(65535)", "at != len(src)", "384"),
            ("dst[at] = u8(37)", "dst[at] = u8(38)", "380"),
        ])

        native = ROOT / "native"
        native_mutations = [
            ("cmd/oak-rpc-gen/main.go", "TestGeneratedEnumFieldsMatchGo", [
                ("protobuf.put_int32(dst, offset, %s, value.number)",
                 "protobuf.put_sint32(dst, offset, %s, value.number)", ""),
            ]),
            ("address.go", "TestNetLookup", [
                ("dst[i] = encodeIP(a.Unmap())", "dst[i] = encodeIP(a)", ""),
                ("if family != 0 && ip[0] != family", "if family != 0 && ip[0] == family", ""),
            ]),
            ("address.go", "TestNetLookupLocalFamilies", [
                ("a = a.Unmap()", 'a = a.WithZone("")', "/mapped_as_ipv4"),
            ]),
            ("udp.go", "TestUDPPeerDelivery", [
                ("len(zone) > len(name)", "len(zone) >= len(name)", "/exact"),
                ("len(data) > len(dst)", "false", "/short_data"),
            ]),
            ("udp.go", "TestUDPExpiredReadKeepsDatagram", [
                ("s.SetReadDeadline(until)", "s.SetReadDeadline(until.Add(time.Second))", ""),
            ]),
            ("udp.go", "FuzzUDPConnectedDelivery", [
                ("if n > len(dst)", "if n >= len(dst)", "/seed#2"),
            ]),
            ("udp_batch.go", "TestUDPBatchWire", [
                ("uint64(len(sizes)) > uint64(len(data))", "uint64(len(sizes)) >= uint64(len(data))", "/udp4"),
            ]),
            ("udp_batch.go", "TestUDPBatchPartialSend", [
                ("return done, nil", "return 0, nil", ""),
            ]),
            ("mailto.go", "TestMailto", [
                ("if i == at {", "if i != at {", ""),
                ('if seen[key] {', 'if false {', ""),
            ]),
            ("transport.go", "TestUnaryCardinality", [
                ("len(msg) > len(into)", "len(msg) >= len(into)", "/exact_fit"),
                ('return 0, status.Error(codes.InvalidArgument, "multiple unary requests")',
                 'return copy(into, msg), nil', "/second_message"),
            ]),
            ("regex.go", "TestRegexCloseDuringLookup", [
                ("patterns.remove(int64(id))", "_ = id", ""),
                ("uint32(loc[1])", "uint32(loc[0])", ""),
            ]),
            ("http_reply.go", "TestHTTPReplyContent", [
                ("if r.method == http.MethodHead || len(body) == 0",
                 "if len(body) == 0", "/head"),
            ]),
            ("http_reply.go", "TestHTTPHeaderValues", [
                ("value := values[index]", "value := values[0]", ""),
            ]),
        ]
        if sys.platform.startswith("linux"):
            native_mutations.append(("udp_wait_linux.go", "TestUDPConnectedReadHandoff", [
                ("if w.err == unix.EAGAIN || w.err == unix.EINTR {",
                 "if w.err == unix.EINTR {", "/deliver"),
                ("if !time.Now().Before(w.until) {\n\t\t\treturn 0, os.ErrDeadlineExceeded\n\t\t}",
                 "if !time.Now().Before(w.until) {\n\t\t\tif err := s.SetReadDeadline(time.Now().Add(time.Second)); err != nil {\n\t\t\t\treturn 0, os.ErrDeadlineExceeded\n\t\t\t}\n\t\t}", "/expire"),
            ]))
        go_env = {**os.environ, "OAK": str(Path(args.oak).resolve())}
        for filename, test, changes in native_mutations:
            original = native / filename
            source = original.read_text()
            mutant = scratch / original.name
            overlay = scratch / "overlay.json"
            overlay.write_text(json.dumps({"Replace": {str(original): str(mutant)}}))
            go = ["go", "test", "-count=1", "-run", "^" + test + "$"]
            check(go, cwd=original.parent, env=go_env)
            for old, new, case in changes:
                mutant.write_text(replace_once(source, old, new))
                check(go + ["-overlay", str(overlay)], cwd=original.parent, env=go_env,
                      failure="--- FAIL: " + test + case)
                print(f"killed Go mutant at {old}")


if __name__ == "__main__":
    main()
