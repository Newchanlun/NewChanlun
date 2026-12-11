import Boundary
namespace QSC
open Chan.Defs Chan.Defs.Base Chan.Defs.Center Chan.Defs.Alt Chan.Defs.Order ChanLab.Signal
open ChanLab.Fin.Xidx

abbrev BookId := Nat × Nat × Option Nat × Option Nat × List Nat
def fromId (z : CenterId) : BookId :=
  (z.start,z.stop,z.cover.head?.map (fun s => s.source.first),
    z.cover.getLast?.map (fun s => s.source.last),z.zSegs.map (fun s => s.source.first))
def fromRow (r : CenterRow) : BookId :=
  (r.start,r.stop,some r.firstTick,r.lastTick,r.zStarts)

theorem same_book_row (z : Center ℚ) : fromId (centerId z) = fromRow (ChanLab.Fin.Xidx.row z) := by
  simp only [fromId,fromRow,centerId,ChanLab.Fin.Xidx.row,List.map_map,List.getLast?_map,List.head?_map,Option.map_map]
  rfl

theorem same_book (ss : List (Seg ℚ)) (hi : Nat) :
    (selectRows ss hi).rows.map fromId = (book ss hi).map fromRow := by
  simp only [selectRows,book,List.map_map]
  apply List.map_congr_left
  intro z _
  exact same_book_row z

namespace Markets
/-- 通过一次验票后即可直接替换 Xidx 的两种账本身份投影与原生两枢分支。 -/
theorem xidx_out {v : Quotes} {l out} (h : select v l = some out) :
    let xs := times.map v
    (book (parse xs) (stop xs .full)).map fromRow = out.full.rows.map fromId ∧
    (book (parse xs) (stop xs .ended)).map fromRow = out.ended.rows.map fromId ∧
    fullBranch xs = out.full.branch ∧ branch (parse xs) (stop xs .ended) = out.ended.branch := by
  have he := select_sound _ h
  rw [← he]
  exact ⟨(same_book _ _).symm,(same_book _ _).symm,(native_branch _).symm,(native_ended_branch _).symm⟩
end Markets
end QSC
