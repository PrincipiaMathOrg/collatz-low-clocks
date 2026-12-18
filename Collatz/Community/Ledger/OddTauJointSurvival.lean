import Mathlib

/-!
# Odd and `2 mod 4` joint survival vanishing

Formalization statement for part `lean-c56a5c91af82`: under the staying
definitions of notes `n-abbd60892b` / `n-bf5fcaf48d` / `n-fb43f0c23c`
(shortcut `T(2m)=m`, `T(2m+1)=3m+2`; `A_H` = residues mod `2^H` whose
partial heights `S_j = o_j log 3 - j log 2` are positive for all
`1 <= j <= H`, where `o_j` counts odd steps among the first `j` iterates;
`J_H(tau) = #{a in A_H : a + tau in A_H}`), we prove

* `J_H(tau) = 0` for odd `tau` (and `H >= 1`): survival at `j = 1`
  forces the first step odd, so every `a in A_H` is odd, while `a + tau`
  is even.
* `J_H(tau) = 0` for `tau % 4 = 2` (and `H >= 2`): survival at `j = 2`
  forces the first two steps odd for both `a` and `a + tau`; but for odd
  `a = 2m+1`, `T(a) = 3m+2` is odd iff `m` is odd, and `a + tau = a + 2
  (mod 4)` flips the parity of `m`, so exactly one of `T(a)`, `T(a+tau)`
  is even — contradiction.

The bounds on `H` are necessary: for `H = 1` and `tau % 4 = 2` one has
`tau % 2^1 = 0` and `J_1(tau) = W_1 > 0`.

Height positivity is encoded over the naturals as `2^j < 3^(o_j)`,
equivalent over `R` to `S_j > 0` by monotonicity of `log`. The landed
`MergingTauCore` module explicitly does not define surviving words, so
the staying definitions are given here directly. Scope limits: this
proves only the two vanishing statements above. It does not treat
merging prefixes, `J_H(4)`, exponents, or `StepOnS` itself; both
row-314 callbacks and ChartAsk remain open (notes `n-fb43f0c23c` §3,
`n-a27fe3b7c5`).
-/

namespace CollatzConjecture.OddTauJointSurvival

/-- The shortcut step `T(2m) = m`, `T(2m+1) = 3m+2`, written as
`if Even n then n / 2 else (3 * n + 1) / 2` (for odd `n = 2m+1`,
`(3n+1)/2 = 3m+2`). -/
def step (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

/-- On odd inputs `step (2m+1) = 3m+2`. -/
theorem step_odd (m : ℕ) : step (2 * m + 1) = 3 * m + 2 := by
  unfold step
  rw [if_neg (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)]
  omega

/-- Number of odd steps among the first `j` iterates of `a`. -/
def oddCount (j a : ℕ) : ℕ :=
  ((Finset.range j).filter (fun i => Odd (step^[i] a))).card

theorem oddCount_le (j a : ℕ) : oddCount j a ≤ j := by
  unfold oddCount
  calc ((Finset.range j).filter (fun i => Odd (step^[i] a))).card
      ≤ (Finset.range j).card := Finset.card_filter_le _ _
    _ = j := Finset.card_range j

theorem oddCount_one (a : ℕ) : oddCount 1 a = if Odd a then 1 else 0 := by
  unfold oddCount
  have hset : (Finset.range 1).filter (fun i => Odd (step^[i] a))
      = if Odd a then {0} else ∅ := by
    ext i
    by_cases ha : Odd a
    · rw [if_pos ha]
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨hi, -⟩
        omega
      · intro hi
        subst hi
        exact ⟨by norm_num, ha⟩
    · rw [if_neg ha]
      simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨hi, hodd⟩
      apply ha
      have hi0 : i = 0 := by omega
      subst hi0
      exact hodd
  rw [hset]
  by_cases ha : Odd a <;> simp [ha]

/-- Staying (survival) test as a boolean: all partial heights positive,
encoded as `2^j < 3^(o_j)`. -/
def stayingB (H a : ℕ) : Bool :=
  decide (∀ j ∈ Finset.Icc 1 H, 2 ^ j < 3 ^ (oddCount j a))

theorem stayingB_true_iff {H a : ℕ} :
    stayingB H a = true ↔ ∀ j, 1 ≤ j → j ≤ H → 2 ^ j < 3 ^ (oddCount j a) := by
  unfold stayingB
  rw [decide_eq_true_eq]
  constructor
  · intro h j hj1 hjH
    exact h j (Finset.mem_Icc.mpr ⟨hj1, hjH⟩)
  · intro h j hj
    rw [Finset.mem_Icc] at hj
    exact h j hj.1 hj.2

/-- Surviving residues mod `2^H`. -/
def survSet (H : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ H)).filter (fun a => stayingB H a = true)

/-- The joint survival count `J_H(tau)`. -/
def jointSurv (H tau : ℕ) : ℕ :=
  ((survSet H).filter (fun a => (a + tau) % 2 ^ H ∈ survSet H)).card

theorem mem_survSet_iff {H a : ℕ} :
    a ∈ survSet H ↔ a < 2 ^ H ∧ ∀ j, 1 ≤ j → j ≤ H → 2 ^ j < 3 ^ (oddCount j a) := by
  unfold survSet
  rw [Finset.mem_filter, Finset.mem_range, stayingB_true_iff]

/-- Survival at horizon `>= 1` forces the first step odd, i.e. `a` odd. -/
theorem odd_of_staying_one {H a : ℕ} (hH : 1 ≤ H)
    (h : ∀ j, 1 ≤ j → j ≤ H → 2 ^ j < 3 ^ (oddCount j a)) : Odd a := by
  have h1 := h 1 le_rfl hH
  rw [oddCount_one] at h1
  by_contra ha
  rw [if_neg ha] at h1
  norm_num at h1

/-- Survival at horizon `>= 2` forces the first two steps odd. -/
theorem odd_and_step_odd_of_staying_two {H a : ℕ} (hH : 2 ≤ H)
    (h : ∀ j, 1 ≤ j → j ≤ H → 2 ^ j < 3 ^ (oddCount j a)) :
    Odd a ∧ Odd (step a) := by
  have hodd : Odd a := odd_of_staying_one (by omega) h
  have h2 := h 2 (by norm_num) hH
  have hge2 : 2 ≤ oddCount 2 a := by
    rcases (by omega : oddCount 2 a = 0 ∨ oddCount 2 a = 1 ∨ 2 ≤ oddCount 2 a) with h0 | h1 | hge
    · rw [h0] at h2; norm_num at h2
    · rw [h1] at h2; norm_num at h2
    · exact hge
  have hle2 : oddCount 2 a ≤ 2 := oddCount_le 2 a
  have heq : oddCount 2 a = 2 := by omega
  have hfilter : (Finset.range 2).filter (fun i => Odd (step^[i] a))
      = Finset.range 2 := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    rw [Finset.card_range]
    unfold oddCount at heq
    omega
  have hmem : (1 : ℕ) ∈ (Finset.range 2).filter (fun i => Odd (step^[i] a)) := by
    rw [hfilter]
    simp
  rw [Finset.mem_filter] at hmem
  exact ⟨hodd, by simpa using hmem.2⟩

/-- `J_H(tau) = 0` for odd `tau` and `H >= 1`. -/
theorem jointSurv_odd_eq_zero (H tau : ℕ) (hH : 1 ≤ H) (hτ : Odd tau) :
    jointSurv H tau = 0 := by
  unfold jointSurv
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [Finset.mem_filter] at ha
  obtain ⟨haA, haτ⟩ := ha
  rw [mem_survSet_iff] at haA haτ
  have hodd_a : Odd a := odd_of_staying_one hH haA.2
  have hodd_b : Odd ((a + tau) % 2 ^ H) := odd_of_staying_one hH haτ.2
  have hdvd : (2 : ℕ) ∣ 2 ^ H := by
    have hstatus := pow_dvd_pow (2 : ℕ) hH
    simpa using hstatus
  have hmod : ((a + tau) % 2 ^ H) % 2 = (a + tau) % 2 :=
    Nat.mod_mod_of_dvd (a + tau) hdvd
  have h1 : a % 2 = 1 := Nat.odd_iff.mp hodd_a
  have h2 : (a + tau) % 2 = 1 := by
    have hodd_b2 := Nat.odd_iff.mp hodd_b
    omega
  have h3 : tau % 2 = 1 := Nat.odd_iff.mp hτ
  have h4 := Nat.add_mod a tau 2
  omega

/-- `J_H(tau) = 0` for `tau % 4 = 2` and `H >= 2`. -/
theorem jointSurv_two_mod_four_eq_zero (H tau : ℕ) (hH : 2 ≤ H)
    (hτ : tau % 4 = 2) : jointSurv H tau = 0 := by
  unfold jointSurv
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  rw [Finset.mem_filter] at ha
  obtain ⟨haA, haτ⟩ := ha
  rw [mem_survSet_iff] at haA haτ
  obtain ⟨hodd_a, hstep_a⟩ := odd_and_step_odd_of_staying_two hH haA.2
  obtain ⟨hodd_b, hstep_b⟩ := odd_and_step_odd_of_staying_two hH haτ.2
  obtain ⟨m, hm⟩ := hodd_a
  obtain ⟨m', hm'⟩ := hodd_b
  have hstep_a' : step a = 3 * m + 2 := by rw [hm]; exact step_odd m
  have hstep_b' : step ((a + tau) % 2 ^ H) = 3 * m' + 2 := by
    rw [hm']; exact step_odd m'
  have hm_odd : m % 2 = 1 := by
    have h1 : (3 * m + 2) % 2 = 1 := by
      rw [← hstep_a']; exact Nat.odd_iff.mp hstep_a
    omega
  have hm'_odd : m' % 2 = 1 := by
    have h1 : (3 * m' + 2) % 2 = 1 := by
      rw [← hstep_b']; exact Nat.odd_iff.mp hstep_b
    omega
  have hdvd4 : (4 : ℕ) ∣ 2 ^ H := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact pow_dvd_pow (2 : ℕ) hH
  have hb4 : ((a + tau) % 2 ^ H) % 4 = (a + tau) % 4 :=
    Nat.mod_mod_of_dvd (a + tau) hdvd4
  have ha4 : a % 4 = 3 := by omega
  have hb4' : ((a + tau) % 2 ^ H) % 4 = 3 := by omega
  have hsum := Nat.add_mod a tau 4
  omega

end CollatzConjecture.OddTauJointSurvival
