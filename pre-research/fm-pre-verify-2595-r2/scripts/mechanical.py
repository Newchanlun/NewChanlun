import re
def strip_comments_raw(src: bytes) -> bytes:
    """Strictly strip Lean line comments, nested block comments, and docstrings; do NOT alter whitespace or blank lines."""
    pat = re.compile(rb'"(?:[^"\\]|\\.)*"|--[^\n]*|/-')
    out = bytearray()
    i = 0
    while True:
        m = pat.search(src, i)
        if not m:
            break
        out.extend(src[i:m.start()])
        i = m.end()
        tok = m.group(0)
        if tok.startswith(b'"'):
            out.extend(tok)
        elif tok == b"/-":
            depth = 1
            for z in re.finditer(rb"/-|-/", src[i:]):
                depth += 1 if z.group(0) == b"/-" else -1
                if depth == 0:
                    i += z.end()
                    break
            else:
                raise ValueError("Unclosed block comment")
    out.extend(src[i:])
    return bytes(out)

