import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.TiedSixForwardContact
open Function
open private shortcutStep_add_double from Collatz.Ledger.MixedResiduesMore

/-- The first and second coordinates are the intercept and stride of a physical progression. -/
abbrev Row := ℕ × ℕ

def evalRow (r : Row) (q : ℕ) := r.1 + r.2 * q

private def nextRow (r : Row) : Row :=
  if r.1 % 2 = 0 then (r.1/2, r.2/2) else ((3*r.1+1)/2, 3*r.2/2)

private def safe (b r : Row) : Bool :=
  decide (b.1 < r.1 ∧ b.2 ≤ r.2 ∧
    ((9*b.1 < r.1 ∧ 9*b.2 ≤ r.2) ∨ (r.1 % 81 ≠ 8 ∧ r.2 % 81 = 0)))

private def scan (b r : Row) : ℕ → Bool
  | 0 => safe b r
  | n+1 => safe b r && decide (r.2 % 2 = 0) && scan b (nextRow r) n

private theorem advance (r : Row) (q : ℕ) (hs : r.2 % 2 = 0) :
    shortcutStep (evalRow r q) = evalRow (nextRow r) q := by
  obtain ⟨a,s⟩ := r
  change s % 2 = 0 at hs
  obtain ⟨u, hu⟩ := Nat.even_iff.mpr hs
  rw [show s = 2*u by omega]
  change shortcutStep (a+(2*u)*q) = _
  rw [Nat.mul_assoc, shortcutStep_add_double]
  by_cases e : a%2=0
  · have ea := Nat.even_iff.mpr e
    simp [evalRow, nextRow, e, ea, shortcutStep, Nat.mul_div_cancel_left]
  · have ea : ¬Even a := fun h => e (Nat.even_iff.mp h)
    simp [evalRow, nextRow, e, ea, shortcutStep,
      show 3*(2*u)=2*(3*u) by ring, Nat.mul_div_cancel_left, Nat.mul_assoc]

private theorem safe_at {b r : Row} (hs : safe b r = true) (q : ℕ) :
    evalRow b q < evalRow r q ∧ (9*evalRow b q < evalRow r q ∨ evalRow r q % 81 ≠ 8) := by
  obtain ⟨base, stride, gate⟩ := of_decide_eq_true hs
  refine ⟨Nat.add_lt_add_of_lt_of_le base (Nat.mul_le_mul_right q stride), ?_⟩
  rcases gate with ⟨a,s⟩ | ⟨a,s⟩
  · left
    simpa [evalRow, Nat.mul_add, ← Nat.mul_assoc] using
      Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right q s)
  · right
    simpa [evalRow, Nat.add_mod, Nat.mul_mod, s] using a

private theorem scan_sound {b r : Row} {n : ℕ} (ok : scan b r n = true)
    (q i : ℕ) (hi : i ≤ n) :
    let y := shortcutStep^[i] (evalRow r q)
    evalRow b q < y ∧ (9*evalRow b q < y ∨ y%81 ≠ 8) := by
  induction n generalizing r i with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact safe_at ok q
  | succ n ih =>
    change (safe b r && decide (r.2%2=0) && scan b (nextRow r) n) = true at ok
    obtain ⟨both,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨head,even⟩ := Bool.and_eq_true_iff.mp both
    cases i with
    | zero => exact safe_at head q
    | succ i =>
      simp only [iterate_succ_apply, advance r q (of_decide_eq_true even)]
      exact ih tail i (by omega)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def physicalBase (h v : ℕ) : Row :=
  ((32*2^h*v-37)/9,32*2^(4*h))

private def physicalUpper (h v : ℕ) : Row :=
  (243*2^(h-5)*v-7,243*2^(h-5)*9*2^(3*h))

/-- Uniform forward first-contact exclusion on the physical progression at height 57. -/
theorem prefix57 (q i : ℕ) (hi : i ≤ 223) :
    let b := evalRow (physicalBase 57 4869875723844598811624947789223951776809776927369611) q
    let y := shortcutStep^[i] (evalRow (physicalUpper 57 4869875723844598811624947789223951776809776927369611) q)
    b < y ∧ (9*b < y ∨ y%81 ≠ 8) := by
  exact scan_sound (b := physicalBase 57 4869875723844598811624947789223951776809776927369611)
    (r := physicalUpper 57 4869875723844598811624947789223951776809776927369611) (n := 223) (by decide +kernel) q i hi

/-- Uniform forward first-contact exclusion on the physical progression at height 59. -/
theorem prefix59 (q i : ℕ) (hi : i ≤ 231) :
    let b := evalRow (physicalBase 59 1002582995008578898616591051664922793739797652110678515) q
    let y := shortcutStep^[i] (evalRow (physicalUpper 59 1002582995008578898616591051664922793739797652110678515) q)
    b < y ∧ (9*b < y ∨ y%81 ≠ 8) := by
  exact scan_sound (b := physicalBase 59 1002582995008578898616591051664922793739797652110678515)
    (r := physicalUpper 59 1002582995008578898616591051664922793739797652110678515) (n := 231) (by decide +kernel) q i hi

/-- Uniform forward first-contact exclusion on the physical progression at height 66. -/
theorem prefix66 (q i : ℕ) (hi : i ≤ 259) :
    let b := evalRow (physicalBase 66 95373460736927191817620034421898540475218454833065887168825) q
    let y := shortcutStep^[i] (evalRow (physicalUpper 66 95373460736927191817620034421898540475218454833065887168825) q)
    b < y ∧ (9*b < y ∨ y%81 ≠ 8) := by
  exact scan_sound (b := physicalBase 66 95373460736927191817620034421898540475218454833065887168825)
    (r := physicalUpper 66 95373460736927191817620034421898540475218454833065887168825) (n := 259) (by decide +kernel) q i hi

/-- Uniform forward first-contact exclusion on the physical progression at height 72. -/
theorem prefix72 (q i : ℕ) (hi : i ≤ 283) :
    let b := evalRow (physicalBase 72 507845722752669670811366146483652878719263303750258106887363325281) q
    let y := shortcutStep^[i] (evalRow (physicalUpper 72 507845722752669670811366146483652878719263303750258106887363325281) q)
    b < y ∧ (9*b < y ∨ y%81 ≠ 8) := by
  exact scan_sound (b := physicalBase 72 507845722752669670811366146483652878719263303750258106887363325281)
    (r := physicalUpper 72 507845722752669670811366146483652878719263303750258106887363325281) (n := 283) (by decide +kernel) q i hi

#print axioms prefix57
#print axioms prefix59
#print axioms prefix66
#print axioms prefix72
end CollatzConjecture.TiedSixForwardContact
