import Collatz.Community.Ledger.RationalTowerGradeReset

/-!
# Rational tower returns at every positive residual

The strict return from RationalTowerGradeReset does not require the two
spare binary digits used there to make the landing odd. An earlier binary
edge pays the landing at its actual index, of either parity. All ordinary
clocks and the original bound on the input grade are retained.
-/

namespace CollatzConjecture.RationalTowerEarlierReturn

open Function
open private transfer_scale from Collatz.Community.Ledger.RationalTowerGradeReset

/-- The rational return has a strictly smaller binary index without any
divisibility or parity hypothesis on its positive residual. -/
theorem return_to_smaller_index {s w a k : ℕ}
    (wp : 0 < w) (ap : 0 < a) (depth : s ≤ 9 * k)
    (lift : 55 * (3^(s+2) * w - 1) = 8 + 4096^(k+1) * a) :
    ∃ v : ℕ, 0 < v ∧ v % 3 = 1 ∧
      2048 * v ≤ 81 * (2^s * w) ∧ v < 2^s * w ∧
      shortcutStep^[12*(k+1)] (3^(s+2)*w-1) = 9*v-1 ∧
      shortcutStep^[12*(k+1)] (3^(s+3)*w-1) = 27*v-1 := by
  let x := 3^(s+2)*w-1
  let lx := shortcutStep^[12*(k+1)] x
  change 55*x=8+4096^(k+1)*a at lift
  have src : x+1=9*3^s*w := by
    have pos : 0<3^(s+2)*w := by positivity
    dsimp [x]
    rw [Nat.sub_add_cancel pos, Nat.pow_add]
    ring
  obtain ⟨lo,_,pair⟩ := RationalTowerGradeReset.pair_iterates lift
  change 55*lx=8+81^(k+1)*a at lo
  change shortcutStep^[12*(k+1)] (3*x+2)=3*lx+2 at pair
  have z : 55*(lx+1)=63+81*(81^k*a) := by
    rw [Nat.pow_succ] at lo
    have e : 81^k*81*a=81*(81^k*a) := by ring
    rw [e] at lo
    omega
  let v := (lx+1)/9
  have normalized : lx+1=9*v := by dsimp [v]; omega
  have decomp : 55*v=7+9*(81^k*a) := by omega
  have residue : v%3=1 := by omega
  have src' : 55*(9*3^s*w)=63+4096^(k+1)*a := by rw [←src]; omega
  have positiveA : 0<81^k*a := by positivity
  have target : 55*(lx+1)≤2*81^(k+1)*a := by
    have e : 2*81^(k+1)*a=162*(81^k*a) := by rw [Nat.pow_succ]; ring
    rw [e]
    omega
  have bound := transfer_scale (r:=1) depth src' target
  rw [normalized] at bound
  change 4096*(9*v) ≤ 2*9*81*(2^s*w) at bound
  have scaled : 2048*v≤81*(2^s*w) := by omega
  have strict : v<2^s*w := by
    have up : 0<2^s*w := by positivity
    omega
  have right : 3^(s+3)*w-1=3*x+2 := by
    have h : 3^(s+3)*w=3*(x+1) := by rw [src,Nat.pow_add]; ring
    omega
  have vp : 0<v := by clear * - normalized; omega
  have left : lx=9*v-1 := Nat.eq_sub_of_add_eq normalized
  have last : 3*lx+2=27*v-1 := by clear * - normalized; omega
  refine ⟨v,vp,residue,scaled,strict,left,?_⟩
  rw [right,pair,last]

private theorem label_iterate {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n)) (n j : ℕ) :
    P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem odd_clock (v : ℕ) (vp : 0 < v) :
    shortcutStep (2*v-1)=3*v-1 := by
  have h : ¬Even (2*v-1) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right h]
  omega

private theorem left_clock (v : ℕ) (vp : 0 < v) :
    shortcutStep^[2] (4*v-1)=9*v-1 := by
  change shortcutStep (shortcutStep (4*v-1))=9*v-1
  have a := odd_clock (2*v) (by positivity)
  have b := odd_clock (3*v) (by positivity)
  have a' : shortcutStep (4*v-1)=6*v-1 := by simpa only [←Nat.mul_assoc] using a
  have b' : shortcutStep (6*v-1)=9*v-1 := by simpa only [←Nat.mul_assoc] using b
  rw [a',b']

private theorem right_clock (v : ℕ) (vp : 0 < v) :
    shortcutStep^[3] (8*v-1)=27*v-1 := by
  change shortcutStep (shortcutStep (shortcutStep (8*v-1)))=27*v-1
  have a := odd_clock (4*v) (by positivity)
  have b := odd_clock (6*v) (by positivity)
  have c := odd_clock (9*v) (by positivity)
  have a' : shortcutStep (8*v-1)=12*v-1 := by simpa only [←Nat.mul_assoc] using a
  have b' : shortcutStep (12*v-1)=18*v-1 := by simpa only [←Nat.mul_assoc] using b
  have c' : shortcutStep (18*v-1)=27*v-1 := by simpa only [←Nat.mul_assoc] using c
  rw [a',b',c']

/-- Earlier binary edges pay the returned pair even when its index is even.
Every premise refers to the original binary price 2^s*w. -/
theorem relay_of_earlier {P : ℕ → Prop}
    (hp : ∀ n : ℕ, P n ↔ P (shortcutStep n))
    {s w a k : ℕ} (wp : 0 < w) (ap : 0 < a) (depth : s ≤ 9 * k)
    (lift : 55 * (3^(s+2) * w - 1) = 8 + 4096^(k+1) * a)
    (earlier : ∀ v : ℕ, 0 < v → v < 2^s*w →
      (P (4*v-1) ↔ P (8*v-1))) :
    P (3^(s+2)*w-1) ↔ P (3^(s+3)*w-1) := by
  obtain ⟨v,vp,_,_,lt,lo,hi⟩ := return_to_smaller_index wp ap depth lift
  have edge := earlier v vp lt
  have a := label_iterate hp (4*v-1) 2
  have b := label_iterate hp (8*v-1) 3
  rw [left_clock v vp] at a
  rw [right_clock v vp] at b
  have paid := a.symm.trans (edge.trans b)
  have l := label_iterate hp (3^(s+2)*w-1) (12*(k+1))
  have r := label_iterate hp (3^(s+3)*w-1) (12*(k+1))
  rw [lo] at l
  rw [hi] at r
  exact l.trans (paid.trans r.symm)

#print axioms return_to_smaller_index
#print axioms relay_of_earlier

end CollatzConjecture.RationalTowerEarlierReturn
