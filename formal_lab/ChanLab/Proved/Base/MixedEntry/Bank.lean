module

public import ChanLab.Proved.Base.TernaryResidual

/-! 冻结的 135 条可达前史与原生查询树。每个节点都在原前史上单独追加一个后缀。 -/

@[expose] public section

namespace ChanLab.Base.TernaryResidual

open Chan.Defs.Order Guard.Market
namespace Bank
abbrev B:=Bar (Fin 3)
def alt (a b:Fin 3) (n:Nat):List B:=(List.range n).map fun i => if i % 2 = 0 then point a else point b
structure Seed where
  a:Fin 3
  b:Fin 3
  m:Nat
  c:Fin 3
  d:Fin 3
  n:Nat
  deriving Inhabited
def Seed.word (r:Seed):List B:=alt r.a r.b r.m ++ alt r.c r.d r.n
inductive Tree | leaf (i:Nat) | ask (probe:List B) (yes no:Tree)
def observe (f:List B→Bool):Tree→Nat
 | .leaf i=>i
 | .ask u y n=>if f u then observe f y else observe f n
def bank : Array Seed := #[
  ⟨0,2,3,0,1,16⟩,
  ⟨0,2,9,0,1,10⟩,
  ⟨0,2,11,0,1,8⟩,
  ⟨1,2,3,0,1,16⟩,
  ⟨1,2,11,0,1,8⟩,
  ⟨2,0,3,0,1,16⟩,
  ⟨2,0,5,0,1,14⟩,
  ⟨2,0,7,0,1,12⟩,
  ⟨0,1,3,2,1,1⟩,
  ⟨0,2,2,0,1,2⟩,
  ⟨1,0,3,2,0,1⟩,
  ⟨1,2,3,0,2,1⟩,
  ⟨2,0,2,0,1,2⟩,
  ⟨2,0,3,1,2,1⟩,
  ⟨2,1,3,0,1,1⟩,
  ⟨0,1,3,2,1,2⟩,
  ⟨0,2,3,1,0,2⟩,
  ⟨1,0,3,2,0,2⟩,
  ⟨1,2,3,0,1,2⟩,
  ⟨1,2,3,0,2,2⟩,
  ⟨2,0,3,0,1,2⟩,
  ⟨2,0,3,1,2,2⟩,
  ⟨0,1,3,2,1,3⟩,
  ⟨0,2,2,0,1,4⟩,
  ⟨1,0,3,2,0,3⟩,
  ⟨1,2,3,0,2,3⟩,
  ⟨2,0,2,0,1,4⟩,
  ⟨2,0,3,1,2,3⟩,
  ⟨2,1,3,0,1,3⟩,
  ⟨0,1,3,2,1,4⟩,
  ⟨0,2,6,1,0,1⟩,
  ⟨1,0,3,2,0,4⟩,
  ⟨1,2,3,0,1,4⟩,
  ⟨1,2,3,0,2,4⟩,
  ⟨0,1,3,2,1,5⟩,
  ⟨0,1,6,2,1,2⟩,
  ⟨1,0,3,2,0,5⟩,
  ⟨1,2,3,0,2,5⟩,
  ⟨2,0,2,0,1,6⟩,
  ⟨2,1,3,0,1,5⟩,
  ⟨0,1,3,2,1,6⟩,
  ⟨0,1,6,2,1,3⟩,
  ⟨0,2,3,1,0,6⟩,
  ⟨1,0,3,2,0,6⟩,
  ⟨1,2,3,0,1,6⟩,
  ⟨1,2,3,0,2,6⟩,
  ⟨2,0,7,0,1,2⟩,
  ⟨0,1,3,2,1,7⟩,
  ⟨0,1,6,2,1,4⟩,
  ⟨0,2,8,0,1,2⟩,
  ⟨1,0,3,2,0,7⟩,
  ⟨1,2,3,0,2,7⟩,
  ⟨2,0,2,0,1,8⟩,
  ⟨2,0,9,1,2,1⟩,
  ⟨2,1,3,0,1,7⟩,
  ⟨2,1,4,0,1,6⟩,
  ⟨0,1,3,2,1,8⟩,
  ⟨0,1,6,2,1,5⟩,
  ⟨0,2,3,1,0,8⟩,
  ⟨0,2,9,1,0,2⟩,
  ⟨1,0,3,2,0,8⟩,
  ⟨1,0,9,2,0,2⟩,
  ⟨1,2,3,0,1,8⟩,
  ⟨1,2,3,0,2,8⟩,
  ⟨1,2,9,0,2,2⟩,
  ⟨2,0,3,0,1,8⟩,
  ⟨2,0,7,0,1,4⟩,
  ⟨2,0,9,1,2,2⟩,
  ⟨0,1,3,2,1,9⟩,
  ⟨0,1,6,2,1,6⟩,
  ⟨1,0,3,2,0,9⟩,
  ⟨1,0,9,2,0,3⟩,
  ⟨1,2,3,0,2,9⟩,
  ⟨1,2,9,0,2,3⟩,
  ⟨2,0,2,0,1,10⟩,
  ⟨2,1,3,0,1,9⟩,
  ⟨2,1,10,0,1,2⟩,
  ⟨0,1,6,2,1,7⟩,
  ⟨0,1,12,2,1,1⟩,
  ⟨0,2,3,1,0,10⟩,
  ⟨0,2,12,1,0,1⟩,
  ⟨1,0,3,2,0,10⟩,
  ⟨1,0,9,2,0,4⟩,
  ⟨1,2,3,0,2,10⟩,
  ⟨1,2,9,0,2,4⟩,
  ⟨1,2,12,0,2,1⟩,
  ⟨2,0,3,0,1,10⟩,
  ⟨2,0,7,0,1,6⟩,
  ⟨0,1,3,2,1,11⟩,
  ⟨0,1,6,2,1,8⟩,
  ⟨0,1,12,2,1,2⟩,
  ⟨0,2,12,0,1,2⟩,
  ⟨0,2,12,1,0,2⟩,
  ⟨1,0,3,2,0,11⟩,
  ⟨1,0,9,2,0,5⟩,
  ⟨1,0,12,2,0,2⟩,
  ⟨1,2,9,0,2,5⟩,
  ⟨1,2,12,0,2,2⟩,
  ⟨2,0,2,0,1,12⟩,
  ⟨2,1,3,0,1,11⟩,
  ⟨2,1,10,0,1,4⟩,
  ⟨0,1,3,2,1,12⟩,
  ⟨0,1,6,2,1,9⟩,
  ⟨0,1,12,2,1,3⟩,
  ⟨0,2,3,1,0,12⟩,
  ⟨0,2,12,1,0,3⟩,
  ⟨1,0,3,2,0,12⟩,
  ⟨1,2,3,0,2,12⟩,
  ⟨1,2,12,0,2,3⟩,
  ⟨2,0,3,0,1,12⟩,
  ⟨2,0,12,1,2,3⟩,
  ⟨2,0,13,0,1,2⟩,
  ⟨0,1,3,2,1,13⟩,
  ⟨0,1,6,2,1,10⟩,
  ⟨0,1,12,2,1,4⟩,
  ⟨0,2,12,1,0,4⟩,
  ⟨1,0,3,2,0,13⟩,
  ⟨1,0,12,2,0,4⟩,
  ⟨1,2,12,0,2,4⟩,
  ⟨2,1,3,0,1,13⟩,
  ⟨0,1,3,2,1,14⟩,
  ⟨0,1,6,2,1,11⟩,
  ⟨0,1,12,2,1,5⟩,
  ⟨0,2,3,1,0,14⟩,
  ⟨1,2,12,0,2,5⟩,
  ⟨2,0,13,0,1,4⟩,
  ⟨2,0,15,0,1,2⟩,
  ⟨0,1,3,2,1,15⟩,
  ⟨0,1,6,2,1,12⟩,
  ⟨0,1,12,2,1,6⟩,
  ⟨2,1,3,0,1,15⟩,
  ⟨0,1,3,2,1,16⟩,
  ⟨0,1,6,2,1,13⟩,
  ⟨0,2,3,1,0,16⟩,
  ⟨0,1,6,2,1,14⟩]
def tree:Tree:=
  (.ask (alt 2 0 7)
  (.ask (alt 1 0 10)
    (.ask (alt 2 1 12)
      (.ask (alt 1 0 13)
        (.ask (alt 2 1 14)
          (.ask (alt 0 1 14)
            (.ask (alt 1 0 15)
              (.leaf 14)
              (.leaf 8))
            (.ask (alt 2 0 13)
              (.leaf 15)
              (.leaf 9)))
          (.ask (alt 1 2 13)
            (.ask (alt 0 2 13)
              (.leaf 12)
              (.leaf 13))
            (.ask (alt 0 2 13)
              (.leaf 28)
              (.leaf 10))))
        (.ask (alt 0 1 12)
          (.ask (alt 1 2 13)
            (.ask (alt 2 0 13)
              (.leaf 22)
              (.leaf 11))
            (.ask (alt 0 2 13)
              (.leaf 16)
              (.leaf 21)))
          (.ask (alt 2 1 13)
            (.ask (alt 2 1 15)
              (.ask (alt 1 2 16)
                (.leaf 18)
                (.leaf 19))
              (.leaf 30))
            (.ask (alt 1 2 12)
              (.leaf 29)
              (.leaf 34)))))
      (.ask (alt 1 2 10)
        (.ask (alt 0 1 12)
          (.ask (alt 0 1 13)
            (.ask (alt 0 1 15)
              (.leaf 17)
              (.leaf 20))
            (.ask (alt 1 0 12)
              (.leaf 26)
              (.leaf 39)))
          (.ask (alt 0 2 12)
            (.ask (alt 0 1 11)
              (.leaf 27)
              (.leaf 38))
            (.ask (alt 2 1 11)
              (.leaf 23)
              (.leaf 40))))
        (.ask (alt 1 2 8)
          (.ask (alt 1 0 11)
            (.ask (alt 0 1 12)
              (.leaf 64)
              (.leaf 33))
            (.ask (alt 2 1 9)
              (.leaf 25)
              (.leaf 32)))
          (.ask (alt 0 2 8)
            (.ask (alt 1 0 11)
              (.leaf 73)
              (.leaf 37))
            (.ask (alt 0 1 12)
              (.leaf 84)
              (.leaf 45))))))
    (.ask (alt 2 1 9)
      (.ask (alt 1 2 11)
        (.ask (alt 1 0 8)
          (.ask (alt 0 1 9)
            (.ask (alt 2 1 12)
              (.leaf 61)
              (.leaf 31))
            (.ask (alt 2 0 8)
              (.leaf 52)
              (.leaf 46)))
          (.ask (alt 0 1 7)
            (.ask (alt 2 0 8)
              (.leaf 71)
              (.ask (alt 2 1 12)
                (.leaf 82)
                (.leaf 43)))
            (.leaf 94)))
        (.ask (alt 1 2 10)
          (.ask (alt 0 1 7)
            (.ask (alt 1 0 8)
              (.ask (alt 0 1 9)
                (.leaf 24)
                (.leaf 35))
              (.leaf 36))
            (.ask (alt 2 1 10)
              (.leaf 50)
              (.leaf 53)))
          (.ask (alt 0 1 9)
            (.ask (alt 1 0 8)
              (.leaf 54)
              (.leaf 47))
            (.ask (alt 0 1 7)
              (.leaf 41)
              (.leaf 67)))))
      (.ask (alt 1 2 5)
        (.ask (alt 1 2 7)
          (.ask (alt 1 2 8)
            (.ask (alt 2 1 8)
              (.leaf 56)
              (.leaf 48))
            (.ask (alt 0 1 7)
              (.leaf 42)
              (.ask (alt 2 1 7)
                (.leaf 68)
                (.leaf 66))))
          (.ask (alt 1 2 6)
            (.ask (alt 2 1 6)
              (.leaf 57)
              (.leaf 69))
            (.ask (alt 2 1 5)
              (.leaf 88)
              (.leaf 101))))
        (.ask (alt 2 1 2)
          (.ask (alt 1 2 4)
            (.ask (alt 2 1 4)
              (.leaf 77)
              (.leaf 89))
            (.ask (alt 1 0 3)
              (.leaf 102)
              (.leaf 112)))
          (.ask []
            (.ask [A]
              (.leaf 113)
              (.leaf 121))
            (.ask [(⟨0,2,by decide⟩ : B),Guard.Market.E]
              (.leaf 128)
              (.leaf 132)))))))
  (.ask (alt 0 2 4)
    (.ask (alt 1 0 6)
      (.ask (alt 0 1 9)
        (.ask (alt 1 2 5)
          (.ask (alt 0 1 10)
            (.ask (alt 0 1 11)
              (.ask (alt 1 0 11)
                (.leaf 96)
                (.leaf 51))
              (.leaf 55))
            (.ask (alt 1 0 9)
              (.leaf 49)
              (.leaf 59)))
          (.ask (alt 2 1 4)
            (.ask (alt 0 2 5)
              (.leaf 85)
              (.leaf 97))
            (.ask (alt 1 2 3)
              (.leaf 76)
              (.leaf 108))))
        (.ask (alt 0 1 7)
          (.ask (alt 0 1 8)
            (.ask (alt 1 0 8)
              (.leaf 65)
              (.leaf 75))
            (.ask (alt 1 0 7)
              (.leaf 44)
              (.leaf 58)))
          (.ask (alt 1 2 5)
            (.ask (alt 0 1 6)
              (.ask (alt 2 1 7)
                (.leaf 74)
                (.leaf 86))
              (.leaf 62))
            (.leaf 70))))
      (.ask (alt 0 1 5)
        (.ask (alt 2 0 6)
          (.ask (alt 0 2 6)
            (.ask (alt 1 0 5)
              (.leaf 99)
              (.leaf 79))
            (.ask (alt 1 2 6)
              (.leaf 78)
              (.leaf 63)))
          (.ask (alt 1 0 5)
            (.ask (alt 1 2 3)
              (.leaf 60)
              (.leaf 81))
            (.ask (alt 2 1 7)
              (.leaf 95)
              (.leaf 72))))
        (.ask (alt 1 0 3)
          (.ask (alt 1 0 5)
            (.ask (alt 2 1 4)
              (.ask (alt 2 1 7)
                (.leaf 98)
                (.leaf 109))
              (.leaf 87))
            (.ask (alt 1 2 3)
              (.leaf 2)
              (.leaf 119)))
          (.ask []
            (.ask [C1]
              (.ask (alt 0 1 2)
                (.leaf 104)
                (.leaf 1))
              (.leaf 123))
            (.ask [(⟨0,2,by decide⟩ : B),A]
              (.leaf 0)
              (.leaf 133))))))
    (.ask (alt 2 1 2)
      (.ask (alt 0 1 2)
        (.ask (alt 1 0 3)
          (.ask (alt 1 2 3)
            (.ask (alt 2 0 3)
              (.ask (alt 2 1 5)
                (.leaf 90)
                (.leaf 80))
              (.leaf 91))
            (.ask (alt 0 1 7)
              (.leaf 118)
              (.leaf 93)))
          (.ask (alt 2 0 3)
            (.ask (alt 1 2 6)
              (.leaf 103)
              (.leaf 83))
            (.ask (alt 2 1 7)
              (.leaf 117)
              (.leaf 92))))
        (.ask [(⟨0,1,by decide⟩ : B),Guard.Market.E]
          (.ask (alt 2 1 3)
            (.ask (alt 2 1 7)
              (.leaf 114)
              (.leaf 105))
            (.leaf 120))
          (.ask (alt 1 2 6)
            (.ask [(⟨0,2,by decide⟩ : B),Guard.Market.E]
              (.leaf 122)
              (.leaf 129))
            (.ask (alt 1 2 2)
              (.leaf 107)
              (.leaf 127)))))
      (.ask (alt 1 0 3)
        (.ask [D,A]
          (.ask (alt 0 1 5)
            (.ask (alt 0 1 7)
              (.leaf 100)
              (.leaf 110))
            (.ask (alt 0 1 3)
              (.leaf 111)
              (.leaf 6)))
          (.ask [(⟨0,2,by decide⟩ : B),A]
            (.ask (alt 1 0 6)
              (.leaf 124)
              (.leaf 106))
            (.ask (alt 0 1 3)
              (.ask (alt 0 1 5)
                (.leaf 4)
                (.leaf 126))
              (.leaf 125))))
        (.ask [(⟨0,1,by decide⟩ : B)]
          (.ask [Guard.Market.E]
            (.ask [A]
              (.leaf 130)
              (.leaf 5))
            (.ask [C1]
              (.leaf 131)
              (.leaf 115)))
          (.ask [(⟨0,2,by decide⟩ : B),Guard.Market.E]
            (.ask []
              (.leaf 116)
              (.leaf 134))
            (.ask [D,A]
              (.leaf 3)
              (.leaf 7))))))))
def prefixAt (i : Fin 135) : List B := (bank[i.val]'(show i.val < bank.size from i.isLt)).word
def tag (i : Fin 135) : Nat := observe (fun z => TernaryResidual.observe (prefixAt i++z)) tree
end Bank

end ChanLab.Base.TernaryResidual
