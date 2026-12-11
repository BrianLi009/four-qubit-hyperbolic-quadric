import ProtoData

@[inline] def popc (x : UInt64) : UInt64 :=
  let m1 : UInt64 := 0x5555555555555555
  let m2 : UInt64 := 0x3333333333333333
  let m4 : UInt64 := 0x0f0f0f0f0f0f0f0f
  let h : UInt64 := 0x0101010101010101
  let x : UInt64 := x - ((x >>> (1 : UInt64)) &&& m1)
  let x : UInt64 := (x &&& m2) + ((x >>> (2 : UInt64)) &&& m2)
  let x : UInt64 := (x + (x >>> (4 : UInt64))) &&& m4
  (x * h) >>> (56 : UInt64)

@[inline] def ctz (i : UInt64) : Nat := Id.run do
  let mut k := 0
  let mut j := i
  while j &&& (1 : UInt64) == 0 do
    j := j >>> (1 : UInt64)
    k := k + 1
  return k

/-- stage 1: classes of assignments of the hyperplane with at most 21 violated lines -/
def stage1 : Nat := Id.run do
  let mut a := s1[0]!
  let mut b := s1[1]!
  let mut cnt := if popc a + popc b ≤ 21 then 1 else 0
  for i in [1:2^25] do
    let k := ctz i.toUInt64
    a := a ^^^ mH[2*k]!
    b := b ^^^ mH[2*k+1]!
    if popc a + popc b ≤ 21 then cnt := cnt + 1
  return cnt

/-- stage 2 for the zero assignment of the hyperplane: completions with at most 92 violated lines -/
def stage2 (steps : Nat) : Nat := Id.run do
  let mut a := sS[0]!
  let mut b := sS[1]!
  let mut c := sS[2]!
  let mut d := sS[3]!
  let mut e := sS[4]!
  let mut cnt := 0
  for i in [1:steps] do
    let k := ctz i.toUInt64
    a := a ^^^ mO[5*k]!
    b := b ^^^ mO[5*k+1]!
    c := c ^^^ mO[5*k+2]!
    d := d ^^^ mO[5*k+3]!
    e := e ^^^ mO[5*k+4]!
    if popc a + popc b + popc c + popc d + popc e ≤ 92 then cnt := cnt + 1
  return cnt

def main (args : List String) : IO Unit := do
  let t0 ← IO.monoMsNow
  IO.println s!"stage 1: {stage1} classes with at most 21 violated lines"
  let t1 ← IO.monoMsNow
  IO.println s!"  {t1 - t0} ms"
  let n := (args.headD "26").toNat!
  IO.println s!"stage 2, 2^{n} steps: {stage2 (2^n)}"
  let t2 ← IO.monoMsNow
  IO.println s!"  {t2 - t1} ms"
