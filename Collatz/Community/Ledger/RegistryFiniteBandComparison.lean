import Collatz.Community.Ledger.RegistryWeightTable
import Collatz.Community.Ledger.RegistryTransferNumerics

/-! Finite middle-band comparison for the original row-zero argument, against the shared
registry signature table. The literal row-zero signature is added to its 350 other groups.
The histogram's connection to the physical paper requests is checked separately. -/
namespace CollatzConjecture.RegistryFiniteBandComparison
open RegistryEndpointCounts RegistryTransferNumerics RegistryWeightTable FullHorizonOccupancy

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

def sourceGate (a o i v : ℕ) : Bool :=
  decide (99*2^(a+i) ≤ 100*3^(o+v))

def upper (a b o L : ℕ) : ℕ :=
  if L ≤ b then 1 else (ballotRow (sourceGate a o) (L-b)).sum

def denominatorGate (m i v : ℕ) : Bool :=
  decide (2^(6+i) < 3^(5+v)) &&
    (if i=m then decide (32*2^(6+i) ≤ 3^(5+v)) else true)

def denominator (L : ℕ) : ℕ :=
  (ballotRow (denominatorGate (L-8)) (L-8)).sum

private theorem decideIff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · simp [hp,h.mp hp]
  · have hq : ¬q := fun v => hp (h.mpr v)
    simp [hp,hq]

private theorem weak_nat (a o i v : ℕ) :
    weakGate (sourceStart a o) i v = sourceGate a o i v := by
  unfold weakGate sourceStart height sourceGate
  apply decideIff
  have eq : (100 / 99 : ℚ) * (3 ^ o / 2 ^ a) * (3 ^ v / 2 ^ i) =
      (100 * 3^(o+v)) / (99 * 2^(a+i)) := by
    rw [pow_add,pow_add]
    field_simp
    <;> ring
  rw [eq,le_div_iff₀ (by positivity),one_mul]
  norm_cast

private theorem head_height (i v : ℕ) :
    headStart * height i v = (3:ℚ)^(5+v)/2^(6+i) := by
  unfold headStart height
  rw [pow_add,pow_add]
  field_simp
  <;> ring

private theorem strict_nat (i v : ℕ) :
    strictGate headStart i v = decide (2^(6+i) < (3:ℕ)^(5+v)) := by
  unfold strictGate
  apply decideIff
  rw [head_height,lt_div_iff₀ (by positivity),one_mul]
  norm_cast

private theorem end_nat (i v : ℕ) :
    endGate headStart i v = decide (32*2^(6+i) ≤ (3:ℕ)^(5+v)) := by
  unfold endGate
  apply decideIff
  rw [head_height,le_div_iff₀ (by positivity)]
  norm_cast
private theorem source_compatible (a b o L : ℕ) :
    (if L≤b then 1 else count (weakGate (sourceStart a o)) (L-b) (fun _ => true))
      = upper a b o L := by
  unfold upper
  split
  · rfl
  · rename_i h
    have pos : L-b≠0 := by omega
    have gate : terminalGate (weakGate (sourceStart a o)) (L-b) (fun _ => true) =
        sourceGate a o := by
      funext i v
      simp [terminalGate,weak_nat]
    simp [count,pos,gate]

private theorem denominator_compatible (L : ℕ) (lo : 8<L) :
    count (strictGate headStart) (L-8) (endGate headStart (L-8)) = denominator L := by
  have pos : L-8≠0 := by omega
  have gate : terminalGate (strictGate headStart) (L-8) (endGate headStart (L-8)) =
      denominatorGate (L-8) := by
    funext i v
    by_cases same : i=L-8 <;> simp [terminalGate,denominatorGate,strict_nat,end_nat,same]
  simp [count,denominator,pos,gate]

def numericUpper (L : ℕ) : ℕ :=
  upper 6 7 5 L + (entries.map fun e => e.mult * upper e.a e.b e.o L).sum

def sourceWords (a b o L : ℕ) : ℕ :=
  if L≤b then 1 else count (weakGate (sourceStart a o)) (L-b) (fun _ => true)

def allSourceWords (L : ℕ) : ℕ :=
  sourceWords 6 7 5 L + (entries.map fun e => e.mult * sourceWords e.a e.b e.o L).sum

private theorem check_22 : numericUpper 22 ≤ 94 * denominator 22 := by decide +kernel
private theorem check_23 : numericUpper 23 ≤ 94 * denominator 23 := by decide +kernel
private theorem check_24 : numericUpper 24 ≤ 94 * denominator 24 := by decide +kernel
private theorem check_25 : numericUpper 25 ≤ 94 * denominator 25 := by decide +kernel
private theorem check_26 : numericUpper 26 ≤ 94 * denominator 26 := by decide +kernel
private theorem check_27 : numericUpper 27 ≤ 94 * denominator 27 := by decide +kernel
private theorem check_28 : numericUpper 28 ≤ 94 * denominator 28 := by decide +kernel
private theorem check_29 : numericUpper 29 ≤ 94 * denominator 29 := by decide +kernel
private theorem check_30 : numericUpper 30 ≤ 94 * denominator 30 := by decide +kernel
private theorem check_31 : numericUpper 31 ≤ 94 * denominator 31 := by decide +kernel
private theorem check_32 : numericUpper 32 ≤ 94 * denominator 32 := by decide +kernel
private theorem check_33 : numericUpper 33 ≤ 94 * denominator 33 := by decide +kernel
private theorem check_34 : numericUpper 34 ≤ 94 * denominator 34 := by decide +kernel
private theorem check_35 : numericUpper 35 ≤ 94 * denominator 35 := by decide +kernel
private theorem check_36 : numericUpper 36 ≤ 94 * denominator 36 := by decide +kernel
private theorem check_37 : numericUpper 37 ≤ 94 * denominator 37 := by decide +kernel
private theorem check_38 : numericUpper 38 ≤ 94 * denominator 38 := by decide +kernel
private theorem check_39 : numericUpper 39 ≤ 94 * denominator 39 := by decide +kernel
private theorem check_40 : numericUpper 40 ≤ 94 * denominator 40 := by decide +kernel
private theorem check_41 : numericUpper 41 ≤ 94 * denominator 41 := by decide +kernel
private theorem check_42 : numericUpper 42 ≤ 94 * denominator 42 := by decide +kernel
private theorem check_43 : numericUpper 43 ≤ 94 * denominator 43 := by decide +kernel
private theorem check_44 : numericUpper 44 ≤ 94 * denominator 44 := by decide +kernel
private theorem check_45 : numericUpper 45 ≤ 94 * denominator 45 := by decide +kernel
private theorem check_46 : numericUpper 46 ≤ 94 * denominator 46 := by decide +kernel
private theorem check_47 : numericUpper 47 ≤ 94 * denominator 47 := by decide +kernel

/-- Every one of the 26 bands uses the exact same source and destination gate definitions
as the large-band proof. The range contains both endpoints 22 and 47. -/
theorem middle_bound {L : ℕ} (lo : 22 ≤ L) (hi : L < 48) :
    allSourceWords L ≤ 94 * count (strictGate headStart) (L-8) (endGate headStart (L-8)) := by
  have eqn : allSourceWords L=numericUpper L := by
    simp only [allSourceWords,numericUpper,sourceWords,source_compatible]
  rw [eqn,denominator_compatible L (by omega)]
  interval_cases L
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36
  · exact check_37
  · exact check_38
  · exact check_39
  · exact check_40
  · exact check_41
  · exact check_42
  · exact check_43
  · exact check_44
  · exact check_45
  · exact check_46
  · exact check_47

/-- The ceiling 94 is attained at band 24 by the two word counts. -/
theorem band24 : allSourceWords 24 = 63584 ∧
    count (strictGate headStart) (24-8) (endGate headStart (24-8)) = 680 := by
  have eqn : allSourceWords 24=numericUpper 24 := by
    simp only [allSourceWords,numericUpper,sourceWords,source_compatible]
  rw [eqn,denominator_compatible 24 (by decide)]
  decide +kernel

end CollatzConjecture.RegistryFiniteBandComparison
