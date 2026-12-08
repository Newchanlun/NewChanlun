import re, os, sys, glob

root = "repo/formal_math"
decl_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|noncomputable|partial|unsafe|nonrec)\s+)*(theorem|lemma|def|abbrev|structure|inductive|class|instance|opaque|axiom)\s+([^\s:({\[]+)")
ns_re = re.compile(r"^\s*namespace\s+(\S+)")
end_re = re.compile(r"^\s*end(?:\s+(\S+))?\s*$")
sec_re = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)*(?:public\s+|noncomputable\s+)*section(?:\s+(\S+))?\s*$")
field_re = re.compile(r"^\s{2,}([A-Za-z_][A-Za-z0-9_'?!]*)\s*:")
ctor_re = re.compile(r"^\s*\|\s*([A-Za-z_][A-Za-z0-9_'?!]*)")

names = {}
for path in glob.glob(root + "/**/*.lean", recursive=True):
    stack = []  # entries: ("ns", name) or ("sec", name)
    in_struct = None
    with open(path, encoding="utf-8") as f:
        lines = f.read().split("\n")
    in_comment = 0
    for ln, line in enumerate(lines, 1):
        s = line
        if in_comment:
            if "-/" in s:
                in_comment = 0
            continue
        if s.lstrip().startswith("/-") and "-/" not in s:
            in_comment = 1
            continue
        m = ns_re.match(s)
        if m:
            stack.append(("ns", m.group(1)))
            in_struct = None
            continue
        m = sec_re.match(s)
        if m and not s.strip().startswith("section_"):
            stack.append(("sec", m.group(1)))
            in_struct = None
            continue
        m = end_re.match(s)
        if m:
            if stack:
                stack.pop()
            in_struct = None
            continue
        prefix = ".".join(n for k, n in stack if k == "ns" for n in n.split(".")) if False else ".".join(n for k, n in stack if k == "ns")
        m = decl_re.match(s)
        if m:
            kind, nm = m.groups()
            if nm.startswith("_root_."):
                full = nm[len("_root_."):]
            else:
                full = (prefix + "." + nm) if prefix else nm
            names.setdefault(full, []).append((path.replace("repo/", ""), ln, kind))
            in_struct = full if kind in ("structure", "class", "inductive") else None
            continue
        if in_struct:
            m = field_re.match(s)
            if m and not s.strip().startswith("--"):
                names.setdefault(in_struct + "." + m.group(1), []).append((path.replace("repo/", ""), ln, "field"))
            m = ctor_re.match(s)
            if m:
                names.setdefault(in_struct + "." + m.group(1), []).append((path.replace("repo/", ""), ln, "ctor"))

ident = re.compile(r"(?<![A-Za-z0-9_.])((?:Chan|ChanTest)\.[A-Za-z0-9_'?!]+(?:\.[A-Za-z0-9_'?!]+)*)")
for d in sys.argv[1:]:
    txt = open(d, encoding="utf-8").read()
    found = sorted(set(ident.findall(txt)))
    print("##", d, len(found))
    for n in found:
        hit = names.get(n)
        print(("OK  " if hit else "MISS"), n, hit[0] if hit else "")
