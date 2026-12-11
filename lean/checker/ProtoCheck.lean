import ProtoData

@[inline] def popc' (x : UInt64) : UInt64 :=
  let m1 : UInt64 := 0x5555555555555555
  let m2 : UInt64 := 0x3333333333333333
  let m4 : UInt64 := 0x0f0f0f0f0f0f0f0f
  let h : UInt64 := 0x0101010101010101
  let x : UInt64 := x - ((x >>> (1 : UInt64)) &&& m1)
  let x : UInt64 := (x &&& m2) + ((x >>> (2 : UInt64)) &&& m2)
  let x : UInt64 := (x + (x >>> (4 : UInt64))) &&& m4
  (x * h) >>> (56 : UInt64)

/-- A terminating version of stage 1: count the classes with at most 21 violated lines. -/
def stage1Loop : Nat → UInt64 → UInt64 → UInt64 → Nat → Nat
  | 0, _, _, _, cnt => cnt
  | fuel + 1, i, a, b, cnt =>
    let rec ctz (n : Nat) (j : UInt64) (k : Nat) : Nat :=
      match n with
      | 0 => k
      | n + 1 => if j &&& (1 : UInt64) == 0 then ctz n (j >>> (1 : UInt64)) (k + 1) else k
    let k := ctz 64 i 0
    let a := a ^^^ mH[2*k]!
    let b := b ^^^ mH[2*k+1]!
    stage1Loop fuel (i + 1) a b (if popc' a + popc' b ≤ 21 then cnt + 1 else cnt)

def stage1Count : Nat :=
  stage1Loop (2^25 - 1) 1 s1[0]! s1[1]! (if popc' s1[0]! + popc' s1[1]! ≤ 21 then 1 else 0)
