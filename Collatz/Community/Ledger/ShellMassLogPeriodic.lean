import Collatz.Community.Ledger.SignedPoleChartUnion

-- Exact shell mass and log-periodic price law for a finite port
-- portfolio (abstract core). Type counts, shell-residue constancy,
-- tail separation, partitioned mass additivity and the periodic
-- scaling of the mu(g) summand. Physical centre/shell/address
-- identification and the ceil-log phase evaluation are explicit
-- caller hypotheses, NOT claimed. Row-314 callbacks and both open
-- steps (noDivergentOrbit, noNontrivialCycle) remain open.
-- Collatz not proved.

namespace CollatzConjecture.ShellMassLogPeriodic

/-- The 66/63/19 resulting types total 148. -/
theorem type_counts : 66 + 63 + 19 = 148 ∧ 148 - 66 = 82 ∧
    82 - 63 = 19 := by
  norm_num

/-- Shell constancy interface: if every centre on a shell carries
the same translated unit residue, the residue function is constant
on that shell. Caller supplies the physical identification. -/
theorem shell_constant {Centre Residue : Type*} (res : Centre → Residue)
    (shell : Centre → Prop) (unit : Residue)
    (h : ∀ c, shell c → res c = unit) :
    ∀ c d, shell c → shell d → res c = res d := by
  intro c d hc hd
  rw [h c hc, h d hd]

/-- Tail separation interface: distinct centre tails give distinct
residues, so the residue map is injective on the centre set.
Caller supplies separation of the physical tails. -/
theorem tail_separation {Centre Residue : Type*}
    (res : Centre → Residue)
    (h : ∀ c d, res c = res d → c = d) :
    Function.Injective res := fun c d hcd => h c d hcd

/-- One summand of mu(g) = (3/2) * sum of 3^(-a - e), written with
a natural exponent e standing for ceil(log_{3/2}(2^g * P)). -/
def term (a e : ℕ) : ℚ := (3 / 2) * (1 / 3) ^ (a + e)

theorem term_pos (a e : ℕ) : 0 < term a e := by
  unfold term
  positivity

/-- Larger phase exponent gives a strictly smaller summand: the
price law decays as the shell index grows. -/
theorem term_strictAnti (a : ℕ) : StrictAnti (term a) := by
  intro e₁ e₂ h
  unfold term
  apply mul_lt_mul_of_pos_left _ (by norm_num : (0 : ℚ) < 3 / 2)
  apply pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num)
  omega

/-- Log-periodicity scaling: shifting the phase exponent by c
scales the summand by exactly (1/3)^c. Caller supplies the phase
shift coming from the ceil-log evaluation. -/
theorem term_shift (a e c : ℕ) :
    term a (e + c) = term a e * (1 / 3) ^ c := by
  unfold term
  rw [show a + (e + c) = (a + e) + c by omega, pow_add]
  ring

/-- Partitioned mass additivity over disjoint type groups: the
66/63/19 split of the portfolio contributes additively to mu. -/
theorem mass_partition {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (hdisj : Disjoint s t) (w : ι → ℚ) :
    ∑ i ∈ s ∪ t, w i = (∑ i ∈ s, w i) + ∑ i ∈ t, w i :=
  Finset.sum_union hdisj

/-- Finite portfolio mass is positive when every type contributes
a positive summand and the portfolio is nonempty. -/
theorem mass_pos {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℚ) (hw : ∀ i ∈ s, 0 < w i) :
    0 < ∑ i ∈ s, w i :=
  Finset.sum_pos hw hs

/-- Exact rational spot values of the summand. -/
theorem term_values : term 0 0 = 3 / 2 ∧ term 1 0 = 1 / 2 ∧
    term 0 1 = 1 / 2 ∧ term 2 1 = 1 / 18 := by
  unfold term
  norm_num

end CollatzConjecture.ShellMassLogPeriodic
