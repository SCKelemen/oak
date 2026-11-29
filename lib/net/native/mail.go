package main

import (
	"net/mail"
	"net/netip"
	"strings"
	"unicode/utf8"
)

// Oak's Address is two half-open byte ranges, each with two u32 fields.
type mailRow [4]uint32

// Go's mail parser takes an unfolded header value. Remove CRLF only where
// RFC 5322 permits folding, retaining the whitespace that follows it.
func unfoldAddressHeader(s string) (string, bool) {
	if !utf8.ValidString(s) {
		return "", false
	}
	for i := 0; i < len(s); i++ {
		switch c := s[i]; {
		case c == '\r':
			if len(s)-i < 3 || s[i+1] != '\n' || (s[i+2] != ' ' && s[i+2] != '\t') {
				return "", false
			}
			i++
		case c < ' ' && c != '\t' || c == 0x7f:
			return "", false
		}
	}
	return strings.ReplaceAll(s, "\r\n", ""), true
}

// Check the family of IP domain literals. Go expects the canonical IPv6:
// prefix. Only rewrite a domain token, preserving quoted local parts, MIME
// display names and nested comments containing similar text.
func mailIPDomains(s string) (string, bool) {
	if !strings.Contains(s, "[") {
		return s, true
	}
	var out strings.Builder
	start, comments := 0, 0
	quoted := false
	for i := 0; i < len(s); i++ {
		c := s[i]
		if (quoted || comments > 0) && c == '\\' {
			i++
			continue
		}
		if comments > 0 {
			switch c {
			case '(':
				comments++
			case ')':
				comments--
			}
			continue
		}
		if c == '"' {
			quoted = !quoted
			continue
		}
		if quoted {
			continue
		}
		if c == '(' {
			comments++
			continue
		}
		if c != '@' {
			continue
		}
		j := i + 1
		for j < len(s) && (s[j] == ' ' || s[j] == '\t') {
			j++
		}
		if j == len(s) || s[j] != '[' {
			continue
		}
		end := strings.IndexByte(s[j+1:], ']')
		if end < 0 {
			return "", false
		}
		end += j + 1
		literal := s[j+1 : end]
		is6 := len(literal) >= 5 && strings.EqualFold(literal[:5], "IPv6:")
		if is6 {
			if literal[:5] != "IPv6:" {
				out.WriteString(s[start : j+1])
				out.WriteString("IPv6:")
				start = j + 6
			}
			literal = literal[5:]
		}
		if strings.Contains(literal, "%") {
			return "", false
		}
		ip, err := netip.ParseAddr(literal)
		if err != nil || ip.Is6() != is6 {
			return "", false
		}
		i = end
	}
	if out.Len() == 0 {
		return s, true
	}
	out.WriteString(s[start:])
	return out.String(), true
}

func parseMailAddresses(s string, single bool) ([]*mail.Address, error) {
	// Keep the full header parser on Go-owned memory. Bare lists bypass it.
	text, ok := unfoldAddressHeader(strings.Clone(s))
	if !ok {
		return nil, invalid
	}
	text, ok = mailIPDomains(text)
	if !ok {
		return nil, invalid
	}
	var addrs []*mail.Address
	if single {
		a, err := mail.ParseAddress(text)
		if err != nil {
			return nil, err
		}
		addrs = []*mail.Address{a}
	} else {
		var err error
		addrs, err = mail.ParseAddressList(text)
		if err != nil {
			return nil, err
		}
	}
	for _, a := range addrs {
		if !utf8.ValidString(a.Name) || !mailtoFieldText(a.Name, false) {
			return nil, invalid
		}
	}
	return addrs, nil
}

// A list of unquoted dot-atoms can be copied directly into caller storage.
// Count every valid item before touching either destination. Other header
// forms go through the full parser, including when a later item is complex.
func writeBareMailboxes(s string, single bool, rows []mailRow, dst []byte) (int, error, bool) {
	count, size := 0, 0
	for raw := range strings.SplitSeq(s, ",") {
		item := strings.Trim(raw, " \t")
		local, domain, ok := strings.Cut(item, "@")
		if !ok || local == "" || domain == "" || mailAtom(local) != len(local) || mailAtom(domain) != len(domain) {
			return 0, nil, false
		}
		count++
		size += len(item)
	}
	if !utf8.ValidString(s) || single && count != 1 {
		return 0, invalid, true
	}
	if count > len(rows) || size > len(dst) || uint64(size) > 1<<32-1 {
		return 0, tooLarge, true
	}
	at, i := 0, 0
	for raw := range strings.SplitSeq(s, ",") {
		start := uint32(at)
		at += copy(dst[at:], strings.Trim(raw, " \t"))
		rows[i] = mailRow{start, start, start, uint32(at)}
		i++
	}
	return count, nil, true
}

func writeMailAddresses(s string, single bool, rows []mailRow, dst []byte) (int, error) {
	if n, err, handled := writeBareMailboxes(s, single, rows, dst); handled {
		return n, err
	}
	addrs, err := parseMailAddresses(s, single)
	if err != nil {
		return 0, invalid
	}
	if len(addrs) > len(rows) {
		return 0, tooLarge
	}
	total := uint64(0)
	for _, a := range addrs {
		total += uint64(len(a.Name)) + uint64(len(a.Address))
	}
	if total > uint64(len(dst)) || total > 1<<32-1 {
		return 0, tooLarge
	}
	at := 0
	for i, a := range addrs {
		start := at
		at += copy(dst[at:], a.Name)
		nameEnd := at
		at += copy(dst[at:], a.Address)
		rows[i] = mailRow{uint32(start), uint32(nameEnd), uint32(nameEnd), uint32(at)}
	}
	return len(addrs), nil
}
