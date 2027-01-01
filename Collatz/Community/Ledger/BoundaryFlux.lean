import Mathlib

/- Boundary-flux numerators + o'-death = 0 + e2-parity formula
(lean-69edfab5a5cd, source n-a9c1ba2de0). Abstract exact finite pieces,
hypotheses explicit; route-object identification is the consumer's job. -/

namespace BoundaryFlux

/-- Bad-branch numerator at k = 0. -/
def badNum0 (p q m0odd m0even m1odd m1even : ℝ) : ℝ :=
  q * m0odd + p * m0even + p * m1odd + q * m1even

/-- Bad-branch numerator at k = 1. -/
def badNum1 (p q m1odd m1even m2odd m2even : ℝ) : ℝ :=
  q * m1odd + p * m1even + p * m2odd + q * m2even

/-- Good-branch numerator at k = 0. -/
def goodNum0 (p q m0odd m0even : ℝ) : ℝ :=
  p * m0odd + q * m0even

/-- Good-branch numerator at k = 1. -/
def goodNum1 (p q m0odd m0even m1odd m1even : ℝ) : ℝ :=
  q * m0odd + p * m0even + p * m1odd + q * m1even

theorem badNum0_eq (p q m0odd m0even m1odd m1even : ℝ) :
    badNum0 p q m0odd m0even m1odd m1even
      = q * (m0odd + m1even) + p * (m0even + m1odd) := by
  unfold badNum0; ring

theorem badNum1_eq (p q m1odd m1even m2odd m2even : ℝ) :
    badNum1 p q m1odd m1even m2odd m2even
      = q * (m1odd + m2even) + p * (m1even + m2odd) := by
  unfold badNum1; ring

theorem goodNum1_eq_badNum0 (p q m0odd m0even m1odd m1even : ℝ) :
    goodNum1 p q m0odd m0even m1odd m1even
      = badNum0 p q m0odd m0even m1odd m1even := rfl

/-- With p + q = 1 the good k=0 numerator is the p/q convex mix. -/
theorem goodNum0_mix {p q m0odd m0even : ℝ} (hpq : p + q = 1) :
    goodNum0 p q m0odd m0even = m0even + p * (m0odd - m0even) := by
  unfold goodNum0
  have hq : q = 1 - p := by linarith
  rw [hq]; ring

/-- Total bad+good numerator mass at k=0 when p+q=1. -/
theorem bad_add_good0 {p q m0odd m0even m1odd m1even : ℝ}
    (hpq : p + q = 1) :
    badNum0 p q m0odd m0even m1odd m1even + goodNum0 p q m0odd m0even
      = (m0odd + m0even) + p * m1odd + q * m1even := by
  unfold badNum0 goodNum0
  linear_combination (m0odd + m0even) * hpq

/-- o'-death on a good step: omin unchanged and op2 ≥ omin force the
death term max(omin - op2, 0) to be exactly 0. -/
theorem oprime_death_zero {omin op op2 : ℝ}
    (h1 : omin ≤ op) (h2 : op ≤ op2) :
    max (omin - op2) 0 = 0 := by
  apply max_eq_right
  linarith

/-- Same with omin' = omin stated explicitly. -/
theorem oprime_death_zero' {omin omin' op op2 : ℝ}
    (homin : omin' = omin) (h1 : omin ≤ op) (h2 : op ≤ op2) :
    max (omin' - op2) 0 = 0 := by
  rw [homin]
  exact oprime_death_zero h1 h2

/-- e2-parity, boolean form: e2odd = u XOR (c AND v). -/
def e2odd (u c v : Bool) : Bool := xor u (c && v)

theorem e2odd_cases (u c v : Bool) :
    e2odd u c v = (u != (c && v)) := by
  cases u <;> cases c <;> cases v <;> rfl

/-- Coefficient selection c = a if g ≥ 0 else b, with a XOR b = epar:
the two branches differ exactly when epar is true. -/
theorem coeff_branch {a b epar : Bool} {g : ℤ}
    (hab : xor a b = epar) :
    (if 0 ≤ g then a else b) = b ∨ epar = true := by
  by_cases hg : 0 ≤ g
  · rw [if_pos hg]
    by_cases hb : a = b
    · left; exact hb
    · right
      cases a <;> cases b <;> simp_all
  · rw [if_neg hg]; left; rfl

/-- Integer parity form: (u + c*v) mod 2 for bits u c v ∈ {0,1}
equals the boolean xor-and value cast to ℤ. -/
theorem e2_parity_int {u c v : ℤ}
    (hu : u = 0 ∨ u = 1) (hc : c = 0 ∨ c = 1) (hv : v = 0 ∨ v = 1) :
    (u + c * v) % 2 = if (u = 1) ≠ (c = 1 ∧ v = 1) then 1 else 0 := by
  rcases hu with rfl | rfl <;> rcases hc with rfl | rfl <;>
    rcases hv with rfl | rfl <;> decide

end BoundaryFlux
