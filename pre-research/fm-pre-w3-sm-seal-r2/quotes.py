from pathlib import Path

article = Path("docs/chanlun/text/blog/108-第108课.md").read_bytes().splitlines()
draft = Path("RhythmFused2.lean").read_bytes().splitlines()
expected = {16: 14, 27: 14, 57: 14, 64: 36, 75: 14, 76: 36}
assert [i for i, line in enumerate(draft, 1) if b"[108:" in line] == list(expected)
for i, n in expected.items():
    label = f"[108:{n}] ".encode()
    assert draft[i-1].removesuffix(b" -/") == label + article[n-1]
    print(f"送审稿第 {i} 行与博文正文 108:{n} 逐字相同。")
