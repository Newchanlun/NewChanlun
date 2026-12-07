structure ByteDemo where
  ledger : Nat
  /-- 这是字段说明。
  指向收笔。 -/closingDir? : Nat → Option Nat
  atBase : True

#check ByteDemo.closingDir?
