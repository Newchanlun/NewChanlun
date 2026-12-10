import ctypes, json, os, random

LIB_PATH = "/Volumes/AgentStorage/fm/tmp/fm-pre-2634-conj3-kline/crr_chan_engine.dylib"
lib = ctypes.CDLL(LIB_PATH)

class ChanEvalOut(ctypes.Structure):
    _fields_ = [
        ("ncuts", ctypes.c_int),
        ("cuts", ctypes.c_int * 64),
        ("ncenters", ctypes.c_int),
        ("sig", ctypes.c_uint8 * 65),
        ("phase", ctypes.c_uint8 * 65),
    ]

lib.enum_zigzag.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int32), ctypes.c_int64]
lib.enum_zigzag.restype = ctypes.c_int64
lib.eval_single_points.argtypes = [ctypes.POINTER(ctypes.c_double), ctypes.c_int, ctypes.POINTER(ChanEvalOut)]

for n in range(3, 10):
    cnt = lib.enum_zigzag(n, None, 0)
    print(f"n={n}: {cnt} dense zigzags")

def gen_random_zigzag(rng, n):
    pts = [rng.randint(0, n)]
    while True:
        b = rng.randint(0, n)
        if b != pts[0]:
            pts.append(b)
            break
    up = pts[1] < pts[0]
    for _ in range(n - 1):
        prev = pts[-1]
        if up:
            x = rng.randint(prev + 1, n + 2)
        else:
            x = rng.randint(0, prev - 1) if prev > 0 else 0
            if x == prev:
                # shift all up
                pts = [p + 1 for p in pts]
                x = 0
        pts.append(x)
        up = not up
    # compress to dense ranks
    vals = sorted(set(pts))
    mp = {v: i for i, v in enumerate(vals)}
    return [mp[v] for v in pts]

def eval_c(pts):
    n = len(pts) - 1
    arr = (ctypes.c_double * len(pts))(*[float(x) for x in pts])
    out = ChanEvalOut()
    lib.eval_single_points(arr, n, ctypes.byref(out))
    cuts = [out.cuts[i] for i in range(out.ncuts)]
    sigs = []
    for cut in range(n + 1):
        m = out.sig[cut]
        if m & 0x0F:
            sigs.append((cut, int(m & 0x0F)))
    return cuts, sigs

rng = random.Random(263400)
cases = []
# All n=4 (22) + sample of n=5,6,8,9,15
for n, take in [(4, 22), (5, 30), (6, 30), (8, 40), (9, 40)]:
    cnt = lib.enum_zigzag(n, None, 0)
    buf = (ctypes.c_int32 * (cnt * (n + 1)))()
    lib.enum_zigzag(n, buf, cnt)
    idxs = list(range(cnt)) if take >= cnt else rng.sample(range(cnt), take)
    for idx in idxs:
        pts = [int(buf[idx * (n + 1) + k]) for k in range(n + 1)]
        cuts, sigs = eval_c(pts)
        cases.append((pts, cuts, sigs))

for _ in range(40):
    pts = gen_random_zigzag(rng, 15)
    cuts, sigs = eval_c(pts)
    cases.append((pts, cuts, sigs))

lean_lines = [
    "import ChanLab.Proved.Signal.Certifier",
    "import ChanLabTools.SmallModel",
    "open Chan.Defs Chan.Defs.Level Chan.Defs.Signal ChanLab.Tower ChanLab.Signal ChanLabTools.SmallModel",
    "def R0 : BlockRule.{0} := carryNineRule CarryNineParams.default",
    "def checkOne (pts : List Nat) (expCuts : List Nat) (expSigs : List (Nat × Nat)) : Bool :=",
    "  match zigzag? pts with",
    "  | none => false",
    "  | some z =>",
    "    let xs := z.toAltSeq.items",
    "    let cuts := walkRow R0 0 xs [] 0",
    "    match decompAtDepth0? .maxExt R0 0 xs with",
    "    | none => false",
    "    | some d =>",
    "      let sigs := (List.range (xs.length + 1)).filterMap fun cut =>",
    "        let m : Nat :=",
    "          (if isPseudoThirdBuy d cut then 1 else 0) +",
    "          (if isPseudoThirdSell d cut then 2 else 0) +",
    "          (if isConfirmedOscillationBuy d cut then 4 else 0) +",
    "          (if isConfirmedOscillationSell d cut then 8 else 0)",
    "        if m == 0 then none else some (cut, m)",
    "      cuts == expCuts && sigs == expSigs",
    "def testCases : List (List Nat × List Nat × List (Nat × Nat)) := [",
]
for i, (pts, cuts, sigs) in enumerate(cases):
    sig_str = "[" + ", ".join(f"({c}, {m})" for c, m in sigs) + "]"
    comma = "," if i + 1 < len(cases) else ""
    lean_lines.append(f"  ({pts}, {cuts}, {sig_str}){comma}")
lean_lines.extend([
    "]",
    "#eval do",
    "  let mut bad := 0",
    "  for (pts, ec, es) in testCases do",
    "    if !(checkOne pts ec es) then",
    "      IO.println s!\"MISMATCH {pts} expCuts={ec} expSigs={es}\"",
    "      bad := bad + 1",
    "  IO.println s!\"CHECKED {testCases.length} MISMATCHES {bad}\"",
])

out_lean = "/Users/silencehan/OrbStack/ubuntu/var/tmp/fm-pre-2634-conj3-kline/check_engine.lean"
with open(out_lean, "w") as f:
    f.write("\n".join(lean_lines) + "\n")
print(f"Wrote {len(cases)} cross-check cases to {out_lean}")
