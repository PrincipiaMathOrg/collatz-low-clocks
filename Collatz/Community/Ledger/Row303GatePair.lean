import Collatz.Community.Ledger.Row303HeightFiveMixedBook

/-!
Row 303 height 5, callers `B = 523 + 576*k` with `k = 58 + 192*t`, i.e. `B = 33931 + 110592*t`.
The two smaller numbers `c1 = (B-7)/12 = 2827 + 9216*t` (again row 303 height 5) and
`c2 = (9*B+29)/128 = 2386 + 7776*t` (row 314) join `B` to `9*B-1` by shared shortcut endpoints:
`T^12 B = T^5 (9*c2-1)`, `T^5 c2 = T^10 c1`, `T^10 (9*c1-1) = T^12 (9*B-1)`.
-/

namespace CollatzConjecture.Row303GatePair

open Function TriplingNineStackedThree
open ThreeHeightSixGateCertificates
open ThreeCompanionSevenRank (Cheap7)
open private endpoints_labels from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000

def caller : Form := ⟨33931, 110592⟩
def inner : Form := ⟨2827, 9216⟩
def outer : Form := ⟨2386, 7776⟩

theorem shape (t : ℕ) :
    33931 + 110592*t = 523 + 576*(58 + 192*t) ∧
    12*(2827 + 9216*t) + 7 = 33931 + 110592*t ∧
    128*(2386 + 7776*t) = 9*(33931 + 110592*t) + 29 ∧
    2827 + 9216*t = 523 + 576*(4 + 16*t) := by
  omega

/-- The inner gate is never again a caller of this shape: its index is `4 mod 16`,
the shape needs index `58 mod 64`. -/
theorem inner_leaves_shape (t s : ℕ) : 2827 + 9216*t ≠ 33931 + 110592*s := by
  omega

/-- The orbit identity: the two gate comparisons give the caller's comparison, for every `t`. -/
theorem pair_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (g1 : P (2827 + 9216*t) ↔ P (9*(2827 + 9216*t) - 1))
    (g2 : P (2386 + 7776*t) ↔ P (9*(2386 + 7776*t) - 1)) :
    P (33931 + 110592*t) ↔ P (9*(33931 + 110592*t) - 1) := by
  have hB := endpoints_labels inv (f := caller) (j := 12) (k := t) (by decide +kernel) (by decide +kernel)
  have h1 := endpoints_labels inv (f := inner) (j := 10) (k := t) (by decide +kernel) (by decide +kernel)
  have h2 := endpoints_labels inv (f := outer) (j := 5) (k := t) (by decide +kernel) (by decide +kernel)
  have e1 : endpoint caller 12 = endpoint (upper outer) 5 := by decide +kernel
  have e2 : endpoint outer 5 = endpoint inner 10 := by decide +kernel
  have e3 : endpoint (upper inner) 10 = endpoint (upper caller) 12 := by decide +kernel
  have g1' : P (value inner t) ↔ P (9*value inner t - 1) := g1
  have g2' : P (value outer t) ↔ P (9*value outer t - 1) := g2
  have a : P (value caller t) ↔ P (value (endpoint (upper outer) 5) t) := by
    rw [← e1]; exact hB.1
  have b : P (value outer t) ↔ P (value (endpoint inner 10) t) := by
    rw [← e2]; exact h2.1
  have c : P (9*value inner t - 1) ↔ P (value (endpoint (upper caller) 12) t) := by
    rw [← e3]; exact h1.2
  have all : P (value caller t) ↔ P (9*value caller t - 1) :=
    a.trans (h2.2.symm.trans (g2'.symm.trans (b.trans (h1.1.symm.trans
      (g1'.trans (c.trans hB.2.symm))))))
  exact all

theorem inner_cheap (t : ℕ) :
    Cheap7 (2827 + 9216*t) ∧ (2827 + 9216*t) % 9 = 1 := by
  have h := safe_at (f := inner) (by decide +kernel) t
  exact ⟨h.1, h.2.2⟩

theorem outer_cheap (t : ℕ) (own : t % 32 ≠ 3) (companion : t % 16 ≠ 9)
    (seed : t % 131072 ≠ 101585) : Cheap7 (2386 + 7776*t) := by
  have q : (2386 + 7776*t) / 288 = 8 + 27*t := by omega
  refine Or.inr (Or.inr ⟨by omega, ?_, ?_, ?_⟩)
  · rw [q]
    rintro ⟨u, hu⟩
    change 46 + 162*(8 + 27*t) = 64*u at hu
    omega
  · rw [q]
    rintro ⟨u, hu⟩
    change 56 + 216*(8 + 27*t) = 128*u at hu
    omega
  · rintro ⟨u, hu⟩
    change 3*(2386 + 7776*t) - 278 = 4194304*u at hu
    omega

/-- Closure with gates strictly smaller than the caller: one row-303 height-5 member and
one row-314 member. -/
theorem pay_below {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (own : t % 32 ≠ 3) (companion : t % 16 ≠ 9) (seed : t % 131072 ≠ 101585)
    (buy : ∀ c, Cheap7 c → 0 < c → c % 9 = 1 → 12*c < 33931 + 110592*t + 1 →
      (P c ↔ P (9*c - 1))) :
    P (33931 + 110592*t) ↔ P (9*(33931 + 110592*t) - 1) := by
  obtain ⟨cheap1, unit1⟩ := inner_cheap t
  exact pair_pay inv t (buy _ cheap1 (by omega) unit1 (by omega))
    (buy _ (outer_cheap t own companion seed) (by omega) (by omega) (by omega))

#print axioms pair_pay
#print axioms pay_below
end CollatzConjecture.Row303GatePair
