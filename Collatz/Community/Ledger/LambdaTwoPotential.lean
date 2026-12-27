import Mathlib

/-! Lambda=2 steering potential (delegate lean-e491ba8ab4fb;
source thinking-b n-07de2f05f9, script
audit/verify_thinking_b_lambda2_repair.py; arithmetic correction
n-20e2c0219f, auditor rerun SOUND n-ed7340bac7).

Abstract formalization: the V-level classification for odd
residues mod 2^26 (V = 0: 4, -1: 24, -2: 118, -3: 102,
-4: 20, no -5 or -6, otherwise V at most -7) and the finite
check over the 268 near residues and every lift (some returning
word with score + Phi(landing) at most Phi(r) - 2) are explicit
hypotheses here; the classification certificate and finite check
are not duplicated (coordinate lean-f60de97913eb classification,
lean-db70bc4b7f44 two-block, lean-bc2a9724876b congruence).
The deep case V at most -7 is proved analytically. This
replaces the withdrawn lambda=3 statement lean-0523ab0102e2
(false exclusions, n-a24d98f016), which is not used.
Given the hypotheses, every block satisfies
score + Phi(landing) - Phi(start) at most -2 for
Phi = (5, 3, 2, 0, 2, 0) on levels (0, -1, -2, -3, -4, deep),
n consecutive blocks have total scaled score at most -2n + 5,
and the finite ratio bound 625 * A_tot at most 148 * S_tot + 125
(the integer form behind the limiting A/S at most 148/625).
The exact rational guard 1 / (1 - (148/625) * (317/200))
= 31250/19521 < 1.601 is included; the step
log2(3) < 317/200 and the affine extraction are not formalized
here and are flagged, not assumed. -/

namespace CollatzConjecture.LambdaTwoPotential

/-- Potential by V level: 5, 3, 2, 0, 2 on levels
0, -1, -2, -3, -4, and 0 on deep levels (at most -7). -/
def phi (v : ℤ) : ℤ :=
  if v = 0 then 5
  else if v = -1 then 3
  else if v = -2 then 2
  else if v = -4 then 2
  else 0

theorem phi_table :
    phi 0 = 5 ∧ phi (-1) = 3 ∧ phi (-2) = 2 ∧
    phi (-3) = 0 ∧ phi (-4) = 2 := by
  norm_num [phi]

theorem phi_nonneg (v : ℤ) : 0 ≤ phi v := by
  unfold phi
  split_ifs <;> omega

theorem phi_le_five (v : ℤ) : phi v ≤ 5 := by
  unfold phi
  split_ifs <;> omega

theorem phi_eq_zero_of_deep {v : ℤ} (hv : v ≤ -7) :
    phi v = 0 := by
  unfold phi
  split_ifs <;> omega

/-- Binding constraints at lambda = 2, as exact arithmetic:
the hard example (score 0 landing at V = -1, or sacrifice
score 3 landing deep, from Phi = 5) and the deep example
(score -7 landing hard, from Phi = 0) both give diff -2;
the V = -2 residue example needs Phi(-2) = 2, since
Phi(-2) = 1 would give diff -1 for its best word. -/
theorem binding_constraints :
    0 + 3 - 5 = (-2 : ℤ) ∧ 3 + 0 - 5 = -2 ∧
    -7 + 5 - 0 = -2 ∧ 0 + 0 - 1 = -1 ∧ 0 + 0 - 2 = -2 := by
  norm_num

/-- Deep per-block inequality, analytic: a block starting at
deep level v at most -7 with scaled score at most v satisfies
score + Phi(landing) - Phi(start) at most -2, with no landing
exclusion needed, since Phi(landing) at most 5 and
Phi(start) = 0. -/
theorem per_block_deep {v w score : ℤ} (hv : v ≤ -7)
    (hscore : score ≤ v) :
    score + phi w - phi v ≤ -2 := by
  have hphiv : phi v = 0 := phi_eq_zero_of_deep hv
  have hphiw : phi w ≤ 5 := phi_le_five w
  omega

/-- Existence form. Hypothesis: every state m has a returning
block with S in [8, 25] which is either deep-analytic
(level at most -7 and scaled score at most its level) or
covered by the near finite check (the 268 near residues, every
lift: some returning word with score + Phi(landing) at most
Phi(start) - 2, stated here directly as the per-block
inequality). Then every m has a block with
score + Phi(landing) - Phi(m) at most -2. -/
theorem exists_block {M : Type*} (level : M → ℤ)
    (hblock : ∀ m : M, ∃ (S A : ℤ) (m' : M),
      8 ≤ S ∧ S ≤ 25 ∧
      ((level m ≤ -7 ∧ 25 * A - 6 * S ≤ level m) ∨
        (25 * A - 6 * S) + phi (level m') - phi (level m) ≤ -2))
    (m : M) :
    ∃ (S A : ℤ) (m' : M),
      8 ≤ S ∧ S ≤ 25 ∧
      (25 * A - 6 * S) + phi (level m') - phi (level m) ≤ -2 := by
  obtain ⟨S, A, m', hS8, hS25, hcase⟩ := hblock m
  refine ⟨S, A, m', hS8, hS25, ?_⟩
  rcases hcase with ⟨hv, hscore⟩ | hnear
  · exact per_block_deep hv hscore
  · exact hnear

/-- Telescoping: per-step score + Phi(next) - Phi(current)
at most -2 gives total score at most -2n + Phi(0) - Phi(n). -/
theorem telescope {n : ℕ} {score phiseq : ℕ → ℤ}
    (h : ∀ i : ℕ, i < n →
      score i + phiseq (i + 1) - phiseq i ≤ -2) :
    ∑ i ∈ Finset.range n, score i ≤
      -2 * (n : ℤ) + phiseq 0 - phiseq n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ih' := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have hn := h n (Nat.lt_succ_self n)
    push_cast
    omega

/-- N-block bound: n consecutive blocks, each with S in
[8, 25] and per-block potential inequality, have total scaled
score 25 * A_tot - 6 * S_tot at most -2n + 5, S_tot between
8n and 25n, and the finite ratio bound 625 * A_tot at most
148 * S_tot + 125 (integer form of limiting A/S at most
148/625). -/
theorem n_block_bound {n : ℕ} {S A : ℕ → ℤ} {phiseq : ℕ → ℤ}
    (hS : ∀ i : ℕ, i < n → 8 ≤ S i ∧ S i ≤ 25)
    (hphi : ∀ i : ℕ, 0 ≤ phiseq i ∧ phiseq i ≤ 5)
    (hstep : ∀ i : ℕ, i < n →
      (25 * A i - 6 * S i) + phiseq (i + 1) - phiseq i ≤ -2) :
    25 * (∑ i ∈ Finset.range n, A i) -
        6 * (∑ i ∈ Finset.range n, S i) ≤ -2 * (n : ℤ) + 5 ∧
    8 * (n : ℤ) ≤ ∑ i ∈ Finset.range n, S i ∧
    (∑ i ∈ Finset.range n, S i) ≤ 25 * (n : ℤ) ∧
    625 * (∑ i ∈ Finset.range n, A i) ≤
      148 * (∑ i ∈ Finset.range n, S i) + 125 := by
  have hphi0 : phiseq 0 ≤ 5 := (hphi 0).2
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

/-- Exact rational Gamma guard: with A/S at most 148/625 and
the (not formalized here) bound log2(3) < 317/200, the Gamma
expression is at most 31250/19521 < 1.601, and the route-limit
expression 1 / (2 * (1 + Gamma)) at that value exceeds
0.1922. Pure rational arithmetic; no logarithm is formalized
in this file. -/
theorem gamma_rational_guard :
    (1 : ℚ) / (1 - (148 / 625) * (317 / 200)) = 31250 / 19521 ∧
    (31250 : ℚ) / 19521 < 1601 / 1000 ∧
    (1922 : ℚ) / 10000 <
      1 / (2 * (1 + 31250 / 19521)) := by
  norm_num

end CollatzConjecture.LambdaTwoPotential
