import Rows0
import Rows1
import Rows2
import Rows3
import Rows4
import Rows5
import Rows6
import Rows7
import Rows8
open Chan.Defs Chan.Defs.Base Chan.Defs.Order Chan.Exec R2.Future R2.TernObs R2.TernObs.Market R2.Head.Checked
namespace MixedLower
set_option maxRecDepth 22000

set_option maxHeartbeats 0
theorem scoreNat : (n:Nat) → n<135 → tag n=n
 | 0, _ => tag0
 | 1, _ => tag1
 | 2, _ => tag2
 | 3, _ => tag3
 | 4, _ => tag4
 | 5, _ => tag5
 | 6, _ => tag6
 | 7, _ => tag7
 | 8, _ => tag8
 | 9, _ => tag9
 | 10, _ => tag10
 | 11, _ => tag11
 | 12, _ => tag12
 | 13, _ => tag13
 | 14, _ => tag14
 | 15, _ => tag15
 | 16, _ => tag16
 | 17, _ => tag17
 | 18, _ => tag18
 | 19, _ => tag19
 | 20, _ => tag20
 | 21, _ => tag21
 | 22, _ => tag22
 | 23, _ => tag23
 | 24, _ => tag24
 | 25, _ => tag25
 | 26, _ => tag26
 | 27, _ => tag27
 | 28, _ => tag28
 | 29, _ => tag29
 | 30, _ => tag30
 | 31, _ => tag31
 | 32, _ => tag32
 | 33, _ => tag33
 | 34, _ => tag34
 | 35, _ => tag35
 | 36, _ => tag36
 | 37, _ => tag37
 | 38, _ => tag38
 | 39, _ => tag39
 | 40, _ => tag40
 | 41, _ => tag41
 | 42, _ => tag42
 | 43, _ => tag43
 | 44, _ => tag44
 | 45, _ => tag45
 | 46, _ => tag46
 | 47, _ => tag47
 | 48, _ => tag48
 | 49, _ => tag49
 | 50, _ => tag50
 | 51, _ => tag51
 | 52, _ => tag52
 | 53, _ => tag53
 | 54, _ => tag54
 | 55, _ => tag55
 | 56, _ => tag56
 | 57, _ => tag57
 | 58, _ => tag58
 | 59, _ => tag59
 | 60, _ => tag60
 | 61, _ => tag61
 | 62, _ => tag62
 | 63, _ => tag63
 | 64, _ => tag64
 | 65, _ => tag65
 | 66, _ => tag66
 | 67, _ => tag67
 | 68, _ => tag68
 | 69, _ => tag69
 | 70, _ => tag70
 | 71, _ => tag71
 | 72, _ => tag72
 | 73, _ => tag73
 | 74, _ => tag74
 | 75, _ => tag75
 | 76, _ => tag76
 | 77, _ => tag77
 | 78, _ => tag78
 | 79, _ => tag79
 | 80, _ => tag80
 | 81, _ => tag81
 | 82, _ => tag82
 | 83, _ => tag83
 | 84, _ => tag84
 | 85, _ => tag85
 | 86, _ => tag86
 | 87, _ => tag87
 | 88, _ => tag88
 | 89, _ => tag89
 | 90, _ => tag90
 | 91, _ => tag91
 | 92, _ => tag92
 | 93, _ => tag93
 | 94, _ => tag94
 | 95, _ => tag95
 | 96, _ => tag96
 | 97, _ => tag97
 | 98, _ => tag98
 | 99, _ => tag99
 | 100, _ => tag100
 | 101, _ => tag101
 | 102, _ => tag102
 | 103, _ => tag103
 | 104, _ => tag104
 | 105, _ => tag105
 | 106, _ => tag106
 | 107, _ => tag107
 | 108, _ => tag108
 | 109, _ => tag109
 | 110, _ => tag110
 | 111, _ => tag111
 | 112, _ => tag112
 | 113, _ => tag113
 | 114, _ => tag114
 | 115, _ => tag115
 | 116, _ => tag116
 | 117, _ => tag117
 | 118, _ => tag118
 | 119, _ => tag119
 | 120, _ => tag120
 | 121, _ => tag121
 | 122, _ => tag122
 | 123, _ => tag123
 | 124, _ => tag124
 | 125, _ => tag125
 | 126, _ => tag126
 | 127, _ => tag127
 | 128, _ => tag128
 | 129, _ => tag129
 | 130, _ => tag130
 | 131, _ => tag131
 | 132, _ => tag132
 | 133, _ => tag133
 | 134, _ => tag134
 | n+135, hn => by omega
theorem score (i:Fin 135):tag i=i.val:=scoreNat i i.isLt
theorem lower (i j:Fin 135) (ne:i≠j):Distinguishes native (prefixAt i) (prefixAt j):=by
  by_contra no
  have eq:(fun z=>native (prefixAt i++z))=(fun z=>native (prefixAt j++z)):=by
    funext u;by_contra nx;exact no ⟨u,nx⟩
  exact ne (Fin.ext ((score i).symm.trans ((congrArg (fun f=>observe f tree) eq).trans (score j))))

theorem differentBands:∀i:Fin 135, [pt 0,pt 1,pt 2].all (fun b=>decide (b∈prefixAt i))=true:=by decide +kernel
theorem sharedEight:∀i:Fin 8,(prefixAt i).length=19 ∧ (prefixAt i).drop 11=alt 0 1 8:=by decide +kernel
#print axioms lower
#print axioms differentBands
#print axioms sharedEight
end MixedLower
