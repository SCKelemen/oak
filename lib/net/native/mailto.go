package main

import (
	"net/url"
	"strings"
	"unicode/utf8"
)

func asciiAlnum(c byte) bool {
	return 'a' <= c && c <= 'z' || 'A' <= c && c <= 'Z' || '0' <= c && c <= '9'
}

// RFC 6068 sections 2 and 5 require escaping '&', ';' and '=' in data.
// PathUnescape preserves '+' and decodes each escape once.
func mailtoComponent(raw string) (string, bool) {
	for i := 0; i < len(raw); i++ {
		if !asciiAlnum(raw[i]) && !strings.ContainsRune("-._~%!$'()*+,:@", rune(raw[i])) {
			return "", false
		}
	}
	s, err := url.PathUnescape(raw)
	return s, err == nil && utf8.ValidString(s)
}

// Return the number of bytes in a nonempty dot-atom, or zero for a
// leading, doubled, or trailing dot. The decoded input is already UTF-8.
func mailAtom(s string) int {
	i := 0
	for i < len(s) {
		c := s[i]
		if c == '.' {
			if i == 0 || s[i-1] == '.' {
				return 0
			}
		} else if c < 128 && !asciiAlnum(c) && !strings.ContainsRune("!#$%&'*+-/=?^_`{|}~", rune(c)) {
			break
		}
		i++
	}
	if i > 0 && s[i-1] == '.' {
		return 0
	}
	return i
}

// Scan one decoded addr-spec, keeping quotes and domain literals intact.
// Return the positions of its structural @ and the byte just past its end.
func mailtoAddrSpec(s string) (int, int, bool) {
	if len(s) == 0 {
		return 0, 0, false
	}
	at := 0
	if s[0] == '"' {
		i := 1
		for i < len(s) {
			if s[i] == '"' {
				at = i + 1
				break
			}
			if s[i] == '\\' {
				i++
			}
			if i == len(s) || s[i] < ' ' || s[i] == 0x7f {
				return 0, 0, false
			}
			i++
		}
	} else {
		at = mailAtom(s)
	}
	if at == 0 || at >= len(s)-1 || s[at] != '@' {
		return 0, 0, false
	}
	domain := s[at+1:]
	if domain[0] != '[' {
		n := mailAtom(domain)
		return at, at + 1 + n, n > 0
	}
	for i := 1; i < len(domain); i++ {
		c := domain[i]
		if c == ']' {
			return at, at + 1 + i + 1, true
		}
		if c < 33 || c > 126 || c == '[' || c == '\\' {
			break
		}
	}
	return 0, 0, false
}

func mailtoPathCount(raw string) (int, bool) {
	text, ok := mailtoComponent(raw)
	if !ok {
		return 0, false
	}
	count := 0
	for len(text) > 0 {
		at, end, ok := mailtoAddrSpec(text)
		if !ok {
			return 0, false
		}
		// The @ between parts and the comma between recipients are literal
		// URI delimiters. An escaped comma in a quoted mailbox is data.
		for i := 0; i < end; i++ {
			if raw[0] == '%' {
				if i == at {
					return 0, false
				}
				raw = raw[3:]
			} else {
				raw = raw[1:]
			}
		}
		count++
		if len(raw) == 0 {
			break
		}
		if raw[0] != ',' || len(raw) == 1 {
			return 0, false
		}
		raw, text = raw[1:], text[end+1:]
	}
	return count, true
}

func mailtoFieldText(s string, body bool) bool {
	for i := 0; i < len(s); i++ {
		c := s[i]
		if body && c == '\r' && i+1 < len(s) && s[i+1] == '\n' {
			i++
			continue
		}
		if c < 32 && c != '\t' || c == 0x7f {
			return false
		}
	}
	return true
}

// RFC 5322 permits Bcc with only whitespace and nested comments. Header
// control characters have already been checked by mailtoFieldText.
func emptyBcc(s string) bool {
	depth := 0
	for i := 0; i < len(s); i++ {
		switch {
		case s[i] == '(':
			depth++
		case depth > 0 && s[i] == ')':
			depth--
		case depth > 0 && s[i] == '\\':
			i++
		case depth == 0 && s[i] != ' ' && s[i] != '\t':
			return false
		}
	}
	return depth == 0
}

// Bare recipients have the same addr-spec grammar in the path and in To.
// Header values can also contain display names, whitespace and groups.
func mailtoHeaderCount(s string) (int, bool) {
	text := s
	count := 0
	for len(text) > 0 {
		_, end, ok := mailtoAddrSpec(text)
		if !ok {
			break
		}
		count++
		if end == len(text) {
			return count, true
		}
		if text[end] != ',' {
			break
		}
		text = text[end+1:]
	}
	addrs, err := parseMailAddresses(s, false)
	return len(addrs), err == nil
}

// Validate the scheme-specific URI, prior to mail composition or delivery.
func validateMailto(uri string) (int, bool) {
	scheme, rest, found := strings.Cut(uri, ":")
	if !found || !strings.EqualFold(scheme, "mailto") {
		return 0, false
	}
	path, query, hasQuery := strings.Cut(rest, "?")
	count, ok := mailtoPathCount(path)
	if !ok || !hasQuery {
		return count, ok
	}
	seen := make(map[string]bool)
	for field := range strings.SplitSeq(query, "&") {
		key, val, eq := strings.Cut(field, "=")
		key, ok = mailtoComponent(key)
		if !eq || !ok || key == "" {
			return 0, false
		}
		for i := 0; i < len(key); i++ {
			if key[i] < 33 || key[i] > 126 || key[i] == ':' {
				return 0, false
			}
		}
		key = strings.ToLower(key)
		val, ok = mailtoComponent(val)
		if !ok || !mailtoFieldText(val, key == "body") {
			return 0, false
		}
		switch key {
		case "to", "cc", "bcc", "subject", "body", "from", "sender", "date",
			"reply-to", "message-id", "in-reply-to", "references":
			if seen[key] {
				return 0, false
			}
			seen[key] = true
		}
		switch key {
		case "to", "cc", "bcc":
			if key == "bcc" && emptyBcc(val) {
				continue
			}
			recipients, ok := mailtoHeaderCount(val)
			if !ok {
				return 0, false
			}
			count += recipients
		}
	}
	return count, true
}
