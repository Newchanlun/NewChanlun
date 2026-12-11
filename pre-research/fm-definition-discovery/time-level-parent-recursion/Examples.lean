import Stair
import Tiles
namespace Reach
/-- 枚举指定前缀的原生实发回执，逐字段比对全部父块和祖块。 -/
def probes := [(2,0),(10,0),(10,1),(10,2),(10,7),(10,8),(18,0),(18,8),(26,0)]
#guard probes.all fun (k,t) => read k t == some (expected k t)
#guard (quotes 10 0).isPrefixOf (quotes 18 0) && (quotes 10 0).isPrefixOf (quotes 10 8)
#eval probes.map fun (k,t) => (k,t,(read k t).map fun (r : Receipt) =>
  (r.lowerLen,r.parents.length,r.seed,r.second,r.upperRaw,r.upper))
#guard (quotes 18 0).isPrefixOf (quotes 26 0) && (quotes 18 0).isPrefixOf (quotes 18 8)
/-- 第 190 段需要第 191 拍的反向才封。去掉最后一拍，原上层仍然没发。 -/
def at190 := readTape (Cross.feed Cross.initial (((quotes 10 8).drop 4).dropLast))
#guard at190.any fun r => r.clock == 191 && r.lowerLen == 189 &&
  r.parents == parentBook 10 7 && r.second.isEmpty && r.upperRaw.isEmpty
#print axioms stair_confirmed
#print axioms stream_depth
#print axioms tiling_walk
end Reach
