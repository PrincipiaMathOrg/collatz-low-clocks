import Mathlib

/-! N-block steering potential (delegate lean-0523ab0102e2;
source thinking-b n-block potential note, script
audit/verify_thinking_b_nblock_potential.py).

Abstract formalization: the finite level classification for odd
residues mod 2^26 (levels 0, -1, -2, -3, -4 with complete lists,
no levels -5 or -6, otherwise level at most -7) and the landing
exclusions for optimal blocks are explicit hypotheses here; the
finite DP certificate itself is not duplicated (coordinate
lean-db70bc4b7f44 two-block and lean-f60de97913eb classification).
Given those hypotheses, every block satisfies
score + Phi(landing) - Phi(start) at most -3 for
Phi = (4, 3, 1, 0, 2, 0) on levels (0, -1, -2, -3, -4, deep),
n consecutive blocks have total scaled score at most -3n + 4,
and the finite ratio bound 625 * A_tot at most 147 * S_tot + 100
(the integer form behind the limiting A/S at most 147/625,
Gamma_inf at most about 1.5944; the Gamma corollary itself,
which needs the affine constant bound, is not formalized here). -/

namespace CollatzConjecture.NBlockPotential

/-- Potential by level: 4, 3, 1, 0, 2 on levels 0, -1, -2, -3, -4,
and 0 on deep levels (at most -7). -/
def phi (v : ℤ) : ℤ :=
  if v = 0 then 4
  else if v = -1 then 3
  else if v = -2 then 1
  else if v = -4 then 2
  else 0

theorem phi_nonneg (v : ℤ) : 0 ≤ phi v := by
  unfold phi
  split_ifs <;> omega

theorem phi_le_four (v : ℤ) : phi v ≤ 4 := by
  unfold phi
  split_ifs <;> omega

theorem phi_eq_zero {v : ℤ} (h0 : v ≠ 0) (h1 : v ≠ -1)
    (h2 : v ≠ -2) (h4 : v ≠ -4) : phi v = 0 := by
  simp [phi, h0, h1, h2, h4]

theorem phi_le_one_of {w : ℤ} (h0 : w ≠ 0) (h1 : w ≠ -1)
    (h4 : w ≠ -4) : phi w ≤ 1 := by
  unfold phi
  split_ifs <;> omega

theorem phi_le_three_of {w : ℤ} (h0 : w ≠ 0) : phi w ≤ 3 := by
  unfold phi
  split_ifs <;> omega

/-- Landing exclusions for an optimal block, by starting level.
Hard blocks choose a non-hard landing, never level -1 or -4;
level -1 never lands at level at least -1 or at -4 (encoded as
landing level distinct from 0, -1, -4, using no levels -5, -6);
level -2 lands deep; level -3 lands at -3 or deep;
level -4 lands at -1 or deep. -/
def LandingOK (v w : ℤ) : Prop :=
  (v = 0 → w ≠ 0 ∧ w ≠ -1 ∧ w ≠ -4) ∧
  (v = -1 → w ≠ 0 ∧ w ≠ -1 ∧ w ≠ -4) ∧
  (v = -2 → w ≤ -7) ∧
  (v = -3 → w = -3 ∨ w ≤ -7) ∧
  (v = -4 → w = -1 ∨ w ≤ -7)

/-- Optimal (S, A) per level gives scaled score 25A - 6S equal
to the level: (25,6), (21,5), (17,4), (13,3), (9,2). -/
theorem optimal_scores :
    25 * 6 - 6 * 25 = (0 : ℤ) ∧ 25 * 5 - 6 * 21 = -1 ∧
    25 * 4 - 6 * 17 = -2 ∧ 25 * 3 - 6 * 13 = -3 ∧
    25 * 2 - 6 * 9 = -4 := by
  norm_num

/-- Per-block potential inequality. The chosen block has scaled
score at most its starting level v (equality for optimal blocks),
v is a classified level (at most 0, never -5 or -6), and the
landing level w satisfies the exclusions. -/
theorem per_block {v w score : ℤ} (hv : v ≤ 0) (hv5 : v ≠ -5)
    (hv6 : v ≠ -6) (hscore : score ≤ v) (hw : LandingOK v w) :
    score + phi w - phi v ≤ -3 := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := hw
  by_cases hc0 : v = 0
  · subst hc0
    obtain ⟨hw0, hw1, hw4⟩ := h0 rfl
    have hphi : phi (0 : ℤ) = 4 := by norm_num [phi]
    have := phi_le_one_of hw0 hw1 hw4
    omega
  by_cases hc1 : v = -1
  · subst hc1
    obtain ⟨hw0, hw1, hw4⟩ := h1 rfl
    have hphi : phi (-1 : ℤ) = 3 := by norm_num [phi]
    have := phi_le_one_of hw0 hw1 hw4
    omega
  by_cases hc2 : v = -2
  · subst hc2
    have hwle : w ≤ -7 := h2 rfl
    have hphi : phi (-2 : ℤ) = 1 := by norm_num [phi]
    have hphw : phi w = 0 :=
      phi_eq_zero (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hc3 : v = -3
  · subst hc3
    have hphi : phi (-3 : ℤ) = 0 := by norm_num [phi]
    have hphw : phi w = 0 := by
      rcases h3 rfl with rfl | hwle
      · norm_num [phi]
      · exact phi_eq_zero (by omega) (by omega) (by omega) (by omega)
    omega
  by_cases hc4 : v = -4
  · subst hc4
    have hphi : phi (-4 : ℤ) = 2 := by norm_num [phi]
    have hphw : phi w ≤ 3 := by
      rcases h4 rfl with rfl | hwle
      · norm_num [phi]
      · have : phi w = 0 :=
          phi_eq_zero (by omega) (by omega) (by omega) (by omega)
        omega
    omega
  · -- Deep level: v at most -7.
    have hvdeep : v ≤ -7 := by omega
    have hphi : phi v = 0 :=
      phi_eq_zero hc0 hc1 hc2 hc4
    have := phi_le_four w
    omega

/-- Lambda 3 is optimal for this level structure: the hard,
level -2, and deep constraints already force lambda at most 3
for any potential values p0, p2, pdeep. -/
theorem lambda_le_three {p0 p2 pdeep lam : ℤ}
    (hhard : 0 + p2 - p0 ≤ -lam)
    (hm2 : -2 + pdeep - p2 ≤ -lam)
    (hdeep : -7 + p0 - pdeep ≤ -lam) : lam ≤ 3 := by
  omega

/-- Existence form: if every state m has a returning block with
S in [8, 25], scaled score at most its level, classified level,
and landing exclusions, then every m has such a block with
score + Phi(landing) - Phi(m) at most -3. -/
theorem exists_block {M : Type*} (level : M → ℤ)
    (hblock : ∀ m : M, ∃ (S A : ℤ) (m' : M),
      8 ≤ S ∧ S ≤ 25 ∧ 25 * A - 6 * S ≤ level m ∧
      level m ≤ 0 ∧ level m ≠ -5 ∧ level m ≠ -6 ∧
      LandingOK (level m) (level m')) (m : M) :
    ∃ (S A : ℤ) (m' : M),
      8 ≤ S ∧ S ≤ 25 ∧
      (25 * A - 6 * S) + phi (level m') - phi (level m) ≤ -3 := by
  obtain ⟨S, A, m', hS8, hS25, hscore, hv, hv5, hv6, hw⟩ := hblock m
  exact ⟨S, A, m', hS8, hS25,
    per_block hv hv5 hv6 hscore hw⟩

/-- Telescoping: per-step score + Phi(next) - Phi(current)
at most -3 gives total score at most -3n + Phi(0) - Phi(n). -/
theorem telescope {n : ℕ} {score phiseq : ℕ → ℤ}
    (h : ∀ i : ℕ, i < n →
      score i + phiseq (i + 1) - phiseq i ≤ -3) :
    ∑ i ∈ Finset.range n, score i ≤
      -3 * (n : ℤ) + phiseq 0 - phiseq n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    push_cast
    omega

/-- N-block bound: n consecutive blocks, each with S in [8, 25]
and per-block potential inequality, have total scaled score
25 * A_tot - 6 * S_tot at most -3n + 4, S_tot between 8n and
25n, and the finite ratio bound 625 * A_tot at most
147 * S_tot + 100 (integer form of limiting A/S at most
147/625). -/
theorem n_block_bound {n : ℕ} {S A : ℕ → ℤ} {phiseq : ℕ → ℤ}
    (hS : ∀ i : ℕ, i < n → 8 ≤ S i ∧ S i ≤ 25)
    (hphi : ∀ i : ℕ, 0 ≤ phiseq i ∧ phiseq i ≤ 4)
    (hstep : ∀ i : ℕ, i < n →
      (25 * A i - 6 * S i) + phiseq (i + 1) - phiseq i ≤ -3) :
    25 * (∑ i ∈ Finset.range n, A i) -
        6 * (∑ i ∈ Finset.range n, S i) ≤ -3 * (n : ℤ) + 4 ∧
    8 * (n : ℤ) ≤ ∑ i ∈ Finset.range n, S i ∧
    (∑ i ∈ Finset.range n, S i) ≤ 25 * (n : ℤ) ∧
    625 * (∑ i ∈ Finset.range n, A i) ≤
      147 * (∑ i ∈ Finset.range n, S i) + 100 := by
  have hphi0 : phiseq 0 ≤ 4 := (hphi 0).2
  have hphin : 0 ≤ phiseq n := (hphi n).1
  have htele := telescope (score := fun i => 25 * A i - 6 * S i)
    (phiseq := phiseq) hstep
  have hsum : ∑ i ∈ Finset.range n, (25 * A i - 6 * S i) =
      25 * (∑ i ∈ Finset.range n, A i) -
        6 * (∑ i ∈ Finset.range n, S i) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hSlo : 8 * (n : ℤ) ≤ ∑ i ∈ Finset.range n, S i := by
    have h := Finset.sum_le_sum (s := Finset.range n)
      (f := fun _ => (8 : ℤ)) (g := S)
      (fun i hi => (hS i (Finset.mem_range.mp hi)).1)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    omega
  have hShi : (∑ i ∈ Finset.range n, S i) ≤ 25 * (n : ℤ) := by
    have h := Finset.sum_le_sum (s := Finset.range n)
      (f := S) (g := fun _ => (25 : ℤ))
      (fun i hi => (hS i (Finset.mem_range.mp hi)).2)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    omega
  refine ⟨by omega, hSlo, hShi, by omega⟩

end CollatzConjecture.NBlockPotential
