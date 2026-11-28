// Zig 0.14.1
const std = @import("std");

pub fn main() !void {
    var args = std.process.args();
    _ = args.next();
    const uri = try std.Uri.parse(args.next().?);
    const post = std.mem.eql(u8, args.next().?, "POST");
    const size = try std.fmt.parseInt(usize, args.next().?, 10);
    const count = try std.fmt.parseInt(usize, args.next().?, 10);
    const mem = std.heap.page_allocator;
    const dst = try mem.alloc(u8, size + 1);
    defer mem.free(dst);
    const payload = try mem.alloc(u8, size);
    defer mem.free(payload);
    @memset(payload, 0);
    var client = std.http.Client{ .allocator = mem };
    defer client.deinit();
    var headers: [8192]u8 = undefined;
    for (0..count) |_| {
        var req = try client.open(if (post) .POST else .GET, uri, .{ .server_header_buffer = &headers });
        defer req.deinit();
        if (post) req.transfer_encoding = .{ .content_length = size };
        try req.send();
        if (post) try req.writeAll(payload);
        try req.finish();
        try req.wait();
        if (req.response.status != .ok or try req.readAll(dst) != size or dst[0] != 42 or dst[size - 1] != 42) return error.BadResponse;
    }
}
