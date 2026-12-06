import Chan.Defs.Level.Canonical
import Chan.Defs.Level.CarryNine
namespace AuditSmallMarket
open Chan.Defs Chan.Defs.Order Chan.Defs.Alt Chan.Defs.Level
set_option maxRecDepth 200000
set_option maxHeartbeats 40000000
def xs : List (Seg Nat) := [⟨.up,⟨110,177,by decide⟩,⟨0,3,by decide⟩,110,177⟩,
⟨.down,⟨164,194,by decide⟩,⟨4,7,by decide⟩,194,164⟩,
⟨.up,⟨187,194,by decide⟩,⟨8,11,by decide⟩,187,193⟩,
⟨.down,⟨107,193,by decide⟩,⟨12,15,by decide⟩,193,107⟩,
⟨.up,⟨107,161,by decide⟩,⟨16,19,by decide⟩,107,161⟩,
⟨.down,⟨84,172,by decide⟩,⟨20,23,by decide⟩,161,137⟩,
⟨.up,⟨60,163,by decide⟩,⟨24,27,by decide⟩,60,163⟩,
⟨.down,⟨98,147,by decide⟩,⟨28,31,by decide⟩,136,102⟩,
⟨.up,⟨102,143,by decide⟩,⟨32,35,by decide⟩,102,143⟩,
⟨.down,⟨91,175,by decide⟩,⟨36,39,by decide⟩,143,91⟩,
⟨.up,⟨82,126,by decide⟩,⟨40,43,by decide⟩,91,118⟩,
⟨.down,⟨22,118,by decide⟩,⟨44,47,by decide⟩,118,22⟩,
⟨.up,⟨12,62,by decide⟩,⟨48,51,by decide⟩,22,62⟩,
⟨.down,⟨10,78,by decide⟩,⟨52,55,by decide⟩,62,10⟩,
⟨.up,⟨3,44,by decide⟩,⟨56,59,by decide⟩,10,44⟩,
⟨.down,⟨21,44,by decide⟩,⟨60,63,by decide⟩,44,21⟩,
⟨.up,⟨16,65,by decide⟩,⟨64,67,by decide⟩,21,65⟩,
⟨.down,⟨28,65,by decide⟩,⟨68,71,by decide⟩,65,28⟩,
⟨.up,⟨28,64,by decide⟩,⟨72,75,by decide⟩,28,64⟩,
⟨.down,⟨24,88,by decide⟩,⟨76,79,by decide⟩,64,40⟩,
⟨.up,⟨36,66,by decide⟩,⟨80,83,by decide⟩,40,63⟩,
⟨.down,⟨45,79,by decide⟩,⟨84,87,by decide⟩,63,52⟩,
⟨.up,⟨52,71,by decide⟩,⟨88,91,by decide⟩,52,70⟩,
⟨.down,⟨35,73,by decide⟩,⟨92,95,by decide⟩,70,35⟩,
⟨.up,⟨35,53,by decide⟩,⟨96,99,by decide⟩,35,51⟩,
⟨.down,⟨26,51,by decide⟩,⟨100,103,by decide⟩,51,26⟩,
⟨.up,⟨16,46,by decide⟩,⟨104,107,by decide⟩,26,29⟩,
⟨.down,⟨20,42,by decide⟩,⟨108,111,by decide⟩,29,20⟩,
⟨.up,⟨7,23,by decide⟩,⟨112,115,by decide⟩,20,23⟩,
⟨.down,⟨8,27,by decide⟩,⟨116,119,by decide⟩,23,15⟩,
⟨.up,⟨1,38,by decide⟩,⟨120,123,by decide⟩,1,38⟩,
⟨.down,⟨0,18,by decide⟩,⟨124,127,by decide⟩,6,2⟩,
⟨.up,⟨2,9,by decide⟩,⟨128,131,by decide⟩,2,9⟩,
⟨.down,⟨4,9,by decide⟩,⟨132,135,by decide⟩,9,5⟩,
⟨.up,⟨5,19,by decide⟩,⟨136,139,by decide⟩,5,19⟩,
⟨.down,⟨11,47,by decide⟩,⟨140,143,by decide⟩,19,17⟩,
⟨.up,⟨14,34,by decide⟩,⟨144,147,by decide⟩,17,30⟩,
⟨.down,⟨13,30,by decide⟩,⟨148,151,by decide⟩,30,13⟩,
⟨.up,⟨13,57,by decide⟩,⟨152,155,by decide⟩,13,57⟩,
⟨.down,⟨31,57,by decide⟩,⟨156,159,by decide⟩,57,31⟩,
⟨.up,⟨31,56,by decide⟩,⟨160,163,by decide⟩,31,56⟩,
⟨.down,⟨33,56,by decide⟩,⟨164,167,by decide⟩,56,33⟩,
⟨.up,⟨25,48,by decide⟩,⟨168,171,by decide⟩,33,43⟩,
⟨.down,⟨32,100,by decide⟩,⟨172,175,by decide⟩,100,32⟩,
⟨.up,⟨74,112,by decide⟩,⟨176,179,by decide⟩,80,112⟩,
⟨.down,⟨69,112,by decide⟩,⟨180,183,by decide⟩,112,69⟩,
⟨.up,⟨69,89,by decide⟩,⟨184,187,by decide⟩,69,89⟩,
⟨.down,⟨39,108,by decide⟩,⟨188,191,by decide⟩,89,39⟩,
⟨.up,⟨37,77,by decide⟩,⟨192,195,by decide⟩,39,68⟩,
⟨.down,⟨49,72,by decide⟩,⟨196,199,by decide⟩,68,55⟩,
⟨.up,⟨50,85,by decide⟩,⟨200,203,by decide⟩,55,85⟩,
⟨.down,⟨41,85,by decide⟩,⟨204,207,by decide⟩,85,41⟩,
⟨.up,⟨41,75,by decide⟩,⟨208,211,by decide⟩,41,75⟩,
⟨.down,⟨58,75,by decide⟩,⟨212,215,by decide⟩,75,59⟩,
⟨.up,⟨59,94,by decide⟩,⟨216,219,by decide⟩,59,93⟩,
⟨.down,⟨61,105,by decide⟩,⟨220,223,by decide⟩,93,61⟩,
⟨.up,⟨61,104,by decide⟩,⟨224,227,by decide⟩,61,104⟩,
⟨.down,⟨83,104,by decide⟩,⟨228,231,by decide⟩,104,87⟩,
⟨.up,⟨76,103,by decide⟩,⟨232,235,by decide⟩,87,103⟩,
⟨.down,⟨81,103,by decide⟩,⟨236,239,by decide⟩,103,81⟩,
⟨.up,⟨81,176,by decide⟩,⟨240,243,by decide⟩,81,176⟩,
⟨.down,⟨130,176,by decide⟩,⟨244,247,by decide⟩,176,130⟩,
⟨.up,⟨130,171,by decide⟩,⟨248,251,by decide⟩,130,171⟩,
⟨.down,⟨127,171,by decide⟩,⟨252,255,by decide⟩,171,127⟩,
⟨.up,⟨113,167,by decide⟩,⟨256,259,by decide⟩,127,150⟩,
⟨.down,⟨133,160,by decide⟩,⟨260,263,by decide⟩,150,140⟩,
⟨.up,⟨131,158,by decide⟩,⟨264,267,by decide⟩,140,157⟩,
⟨.down,⟨131,165,by decide⟩,⟨268,271,by decide⟩,157,131⟩,
⟨.up,⟨109,155,by decide⟩,⟨272,275,by decide⟩,131,155⟩,
⟨.down,⟨129,192,by decide⟩,⟨276,279,by decide⟩,192,129⟩,
⟨.up,⟨101,191,by decide⟩,⟨280,283,by decide⟩,101,191⟩,
⟨.down,⟨114,168,by decide⟩,⟨284,287,by decide⟩,150,116⟩,
⟨.up,⟨97,142,by decide⟩,⟨288,291,by decide⟩,116,142⟩,
⟨.down,⟨92,142,by decide⟩,⟨292,295,by decide⟩,142,92⟩,
⟨.up,⟨90,155,by decide⟩,⟨296,299,by decide⟩,92,155⟩,
⟨.down,⟨122,170,by decide⟩,⟨300,303,by decide⟩,155,152⟩,
⟨.up,⟨125,184,by decide⟩,⟨304,307,by decide⟩,152,159⟩,
⟨.down,⟨121,159,by decide⟩,⟨308,311,by decide⟩,159,121⟩,
⟨.up,⟨121,154,by decide⟩,⟨312,315,by decide⟩,121,154⟩,
⟨.down,⟨120,154,by decide⟩,⟨316,319,by decide⟩,154,120⟩,
⟨.up,⟨120,174,by decide⟩,⟨320,323,by decide⟩,120,174⟩,
⟨.down,⟨144,181,by decide⟩,⟨324,327,by decide⟩,174,151⟩,
⟨.up,⟨111,179,by decide⟩,⟨328,331,by decide⟩,111,179⟩,
⟨.down,⟨54,146,by decide⟩,⟨332,335,by decide⟩,141,54⟩,
⟨.up,⟨54,106,by decide⟩,⟨336,339,by decide⟩,54,106⟩,
⟨.down,⟨67,117,by decide⟩,⟨340,343,by decide⟩,106,86⟩,
⟨.up,⟨86,119,by decide⟩,⟨344,347,by decide⟩,86,119⟩,
⟨.down,⟨99,128,by decide⟩,⟨348,351,by decide⟩,119,99⟩,
⟨.up,⟨95,134,by decide⟩,⟨352,355,by decide⟩,99,132⟩,
⟨.down,⟨96,169,by decide⟩,⟨356,359,by decide⟩,132,124⟩,
⟨.up,⟨115,162,by decide⟩,⟨360,363,by decide⟩,124,162⟩,
⟨.down,⟨135,173,by decide⟩,⟨364,367,by decide⟩,162,135⟩,
⟨.up,⟨135,166,by decide⟩,⟨368,371,by decide⟩,135,166⟩,
⟨.down,⟨123,166,by decide⟩,⟨372,375,by decide⟩,166,123⟩,
⟨.up,⟨123,183,by decide⟩,⟨376,379,by decide⟩,123,183⟩,
⟨.down,⟨148,183,by decide⟩,⟨380,383,by decide⟩,183,149⟩,
⟨.up,⟨139,180,by decide⟩,⟨384,387,by decide⟩,149,178⟩,
⟨.down,⟨153,185,by decide⟩,⟨388,391,by decide⟩,178,153⟩,
⟨.up,⟨153,182,by decide⟩,⟨392,395,by decide⟩,153,182⟩,
⟨.down,⟨138,186,by decide⟩,⟨396,399,by decide⟩,182,145⟩,
⟨.up,⟨145,189,by decide⟩,⟨400,403,by decide⟩,145,189⟩,
⟨.down,⟨156,189,by decide⟩,⟨404,407,by decide⟩,189,156⟩,
⟨.up,⟨156,221,by decide⟩,⟨408,411,by decide⟩,156,221⟩,
⟨.down,⟨195,221,by decide⟩,⟨412,415,by decide⟩,221,195⟩,
⟨.up,⟨195,202,by decide⟩,⟨416,419,by decide⟩,195,202⟩,
⟨.down,⟨196,219,by decide⟩,⟨420,423,by decide⟩,202,199⟩,
⟨.up,⟨199,218,by decide⟩,⟨424,427,by decide⟩,199,218⟩,
⟨.down,⟨204,218,by decide⟩,⟨428,431,by decide⟩,218,204⟩,
⟨.up,⟨204,217,by decide⟩,⟨432,435,by decide⟩,204,217⟩,
⟨.down,⟨203,220,by decide⟩,⟨436,439,by decide⟩,217,203⟩,
⟨.up,⟨190,227,by decide⟩,⟨440,443,by decide⟩,203,205⟩,
⟨.down,⟨188,213,by decide⟩,⟨444,447,by decide⟩,205,200⟩,
⟨.up,⟨200,211,by decide⟩,⟨448,451,by decide⟩,200,210⟩,
⟨.down,⟨198,212,by decide⟩,⟨452,455,by decide⟩,210,198⟩,
⟨.up,⟨198,208,by decide⟩,⟨456,459,by decide⟩,198,208⟩,
⟨.down,⟨197,214,by decide⟩,⟨460,463,by decide⟩,208,197⟩,
⟨.up,⟨197,209,by decide⟩,⟨464,467,by decide⟩,197,209⟩,
⟨.down,⟨201,215,by decide⟩,⟨468,471,by decide⟩,209,206⟩,
⟨.up,⟨206,216,by decide⟩,⟨472,475,by decide⟩,206,215⟩,
⟨.down,⟨207,222,by decide⟩,⟨476,479,by decide⟩,215,207⟩,
⟨.up,⟨207,229,by decide⟩,⟨480,483,by decide⟩,207,229⟩,
⟨.down,⟨223,229,by decide⟩,⟨484,487,by decide⟩,229,226⟩,
⟨.up,⟨224,230,by decide⟩,⟨488,491,by decide⟩,226,230⟩,
⟨.down,⟨225,231,by decide⟩,⟨492,495,by decide⟩,230,225⟩,
⟨.up,⟨225,232,by decide⟩,⟨496,499,by decide⟩,225,232⟩,
⟨.down,⟨228,232,by decide⟩,⟨500,503,by decide⟩,232,228⟩]
def altBTC : AltSeq Nat := ⟨xs, by decide +kernel⟩
def mkTwoRowTower {P : Type} [LinearOrder P] (r : BlockRule.{0}) (b : AltSeq P)
    (c0 c1 : CutChain b.items.length)
    (hnest : ∀ j ∈ c1.marks, j ∈ c0.marks)
    (hanch0 : c0.anchoredZero) (hanch1 : c1.anchoredZero)
    (hreal : (realize .firstSegment (Stage.bottom b) [c0.marks, c1.marks]).isSome = true) :
    LevelTower r .firstSegment b :=
  ⟨⟨[c0, c1], by intro p hp; simp at hp; subst hp; exact hnest⟩,
   by intro row hrow; simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
      rcases hrow with rfl | rfl; exact hanch0; exact hanch1,
   hreal⟩

/-- 默认九段规则（`Type 0`）。 -/
abbrev rC9 : BlockRule.{0} := carryNineRule CarryNineParams.default

def c0BTC : CutChain altBTC.items.length :=
  ⟨[0, 4, 15, 24, 31, 38, 48, 57, 61, 70, 79, 87, 94, 103, 110, 119],
    by decide +kernel, by decide +kernel, by decide +kernel⟩

def c1BTC : CutChain altBTC.items.length :=
  ⟨[0, 79, 103], by decide +kernel, by decide +kernel, by decide +kernel⟩

def towerBTC : LevelTower rC9 .firstSegment altBTC :=
  mkTwoRowTower rC9 altBTC c0BTC c1BTC (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem priceRead_not_opening_direction :
 ValidDecomp towerBTC = true ∧ IsLocalCanonical towerBTC = true ∧
 (towerBTC.stages?.bind (fun q => q.1[1]?.bind (fun row =>
  row.1.items[0]?.map (fun s => (s.dir,s.priceDir,s.entry,s.exit))))) = some (.up,.down,110,107) := by
 decide +kernel
#print axioms priceRead_not_opening_direction
end AuditSmallMarket
