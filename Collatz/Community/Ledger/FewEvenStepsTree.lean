import Mathlib
import Collatz.Community.Ledger.FewEvenSteps

/-!
# Preimage-tree amplification of few-even-step exceptions (break-T3c Theorems A and B)

Confirmed in critic-339. Notation of `FewEvenSteps`: `T` (3x+1) and `Tm` (3x−1) are the shortcut
maps on `ℤ`, `evenCount f x t` is the number of even values among `x₀, …, x_{t−1}`.

* `pre f j x` is the set of `y ∈ [1, 2^j x]` with `f^[j] y = x`. For `T` and `Tm` every positive
  depth-`j` preimage of `x` lies in `[1, 2^j x]` (each back-step at most doubles), but we never need
  this: all counting is done inside `pre`.
* **Lemma T** (`tree_bound`, `tree_bound_T`, `tree_bound_Tm`): if `x ≥ 1` and `3 ∤ x` then
  `3^⌊j/6⌋ ≤ #pre f j x`. Distinct leaves are distinct integers by definition, and the recursion
  `#pre (j+1) x ≥ #pre j (2x) + #pre j w` (`w` the odd preimage) splits by the value of `f^[j] y`,
  so the three subtrees are disjoint also when `x` is a cycle point (critic-339 §2).
* **Theorem A** (`theoremA`, `theoremA_T`, `theoremA_Tm`): `m ≥ 1` odd, `evenCount f m (s+1) ≤ e₀`
  ⇒ `3^⌊j/6⌋ ≤ N f (2^(j+1) m) (s+j) (e₀+j)`, `N f X t e = #{1 ≤ y ≤ X : evenCount f y t ≤ e}`.
  (With `t₀ = s+1` this is `N(2^{j+1}m, t₀+j−1, e₀+j) ≥ 3^{⌊j/6⌋}`.)
* **Theorem B** (`theoremB_core`, `theoremB`, `theoremB_entropy`, `theoremB_window`): the counted
  hypothesis at the single parameter `(s+J, e₀+J)`, `J = ⌊(εs + 5β)/(β−ε)⌋₊ + 1`, `β = log₂3/6`,
  forces `log₂ m > (s+1)(1 − A′H(c₀) − A′ε log₂(1/c₀)/(β−ε)) − 2 − A′ log₂(1/c₀)(5β/(β−ε) + 1)`
  for every `m ≥ 1` with `evenCount f m (s+1) ≤ e₀`, `c₀ = e₀/(s+1)`, `H` the binary entropy in
  bits. The concavity step is the Gibbs inequality `t·H(e/t) ≤ e log₂(1/p) + (t−e) log₂(1/(1−p))`
  (`mul_Hb_le`).

Everything is proved for an abstract map `f` satisfying `TreeWorld f G`, and both `T` and `Tm`
are shown to be instances (`treeWorld_T`, `treeWorld_Tm`): the statements are world-blind.
-/

namespace CollatzConjecture.Ledger.FewEvenStepsTree

open Finset CollatzConjecture.Ledger.FewEvenSteps

/-! ## Additivity of `evenCount` -/

theorem evenCount_add (f : ℤ → ℤ) (x : ℤ) (s t : ℕ) :
    evenCount f x (s + t) = evenCount f x s + evenCount f (f^[s] x) t := by
  induction t with
  | zero => simp [evenCount]
  | succ t ih =>
    show evenCount f x ((s + t) + 1) = _
    rw [evenCount_succ, evenCount_succ, ih, ← Function.iterate_add_apply, Nat.add_comm t s]
    omega

theorem evenCount_le (f : ℤ → ℤ) (x : ℤ) (t : ℕ) : evenCount f x t ≤ t := by
  unfold evenCount
  exact (card_filter_le _ _).trans (by simp)

/-! ## Abstract worlds -/

/-- The hypotheses on `f` used by the tree argument and by Theorems A and B.
`G` marks the residues whose odd preimage is again prime to `3`. -/
structure TreeWorld (f : ℤ → ℤ) (G : ℤ → Prop) : Prop where
  half : ∀ z, f (2 * z) = z
  branch : ∀ z, 1 ≤ z → G z →
    ∃ w, 1 ≤ w ∧ w ≤ 2 * z ∧ f w = z ∧ w % 2 = 1 ∧ w % 3 ≠ 0
  cover : ∀ x : ℤ, x % 3 ≠ 0 →
    ∃ a b : ℕ, a < b ∧ b ≤ 5 ∧ G (2 ^ a * x) ∧ G (2 ^ b * x)
  oddstep : ∀ m, 1 ≤ m → m % 2 = 1 → 1 ≤ f m ∧ f m ≤ 2 * m ∧ f m % 3 ≠ 0

/-- Depth-`j` preimages of `x` in `[1, 2^j x]`. -/
def pre (f : ℤ → ℤ) (j : ℕ) (x : ℤ) : Finset ℤ :=
  (Icc 1 (2 ^ j * x)).filter (fun y => f^[j] y = x)

/-- `N f X t e = #{1 ≤ y ≤ X : evenCount f y t ≤ e}`. -/
def N (f : ℤ → ℤ) (X : ℤ) (t e : ℕ) : ℕ :=
  ((Icc 1 X).filter (fun y => evenCount f y t ≤ e)).card

section Tree

variable {f : ℤ → ℤ} {G : ℤ → Prop}

theorem mem_pre {j : ℕ} {x y : ℤ} :
    y ∈ pre f j x ↔ (1 ≤ y ∧ y ≤ 2 ^ j * x) ∧ f^[j] y = x := by
  simp [pre]

theorem pre_double (hW : TreeWorld f G) (j : ℕ) (x : ℤ) :
    pre f j (2 * x) ⊆ pre f (j + 1) x := by
  intro y hy
  rw [mem_pre] at hy ⊢
  refine ⟨⟨hy.1.1, by rw [pow_succ]; linarith [hy.1.2]⟩, ?_⟩
  rw [Function.iterate_succ_apply', hy.2, hW.half]

theorem card_pre_double (hW : TreeWorld f G) (j : ℕ) (x : ℤ) :
    (pre f j (2 * x)).card ≤ (pre f (j + 1) x).card :=
  card_le_card (pre_double hW j x)

theorem card_pre_branch (hW : TreeWorld f G) (j : ℕ) (x w : ℤ) (hw2 : w ≤ 2 * x)
    (hfw : f w = x) (hwo : w % 2 = 1) :
    (pre f j (2 * x)).card + (pre f j w).card ≤ (pre f (j + 1) x).card := by
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro y hy
    rcases mem_union.1 hy with hy | hy
    · exact pre_double hW j x hy
    · rw [mem_pre] at hy ⊢
      have h2j : (0 : ℤ) ≤ 2 ^ j := by positivity
      refine ⟨⟨hy.1.1, ?_⟩, ?_⟩
      · calc y ≤ 2 ^ j * w := hy.1.2
          _ ≤ 2 ^ j * (2 * x) := mul_le_mul_of_nonneg_left hw2 h2j
          _ = 2 ^ (j + 1) * x := by ring
      · rw [Function.iterate_succ_apply', hy.2, hfw]
  · rw [disjoint_left]
    intro y h1 h2
    rw [mem_pre] at h1 h2
    have := h1.2.symm.trans h2.2
    omega

theorem card_pre_chain (hW : TreeWorld f G) (j i : ℕ) (x : ℤ) :
    (pre f j (2 ^ i * x)).card ≤ (pre f (j + i) x).card := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have h := ih (2 * x)
    rw [show (2 : ℤ) ^ i * (2 * x) = 2 ^ (i + 1) * x by ring] at h
    exact h.trans (card_pre_double hW (j + i) x)

theorem iterate_two_pow (hW : TreeWorld f G) (j : ℕ) (x : ℤ) : f^[j] (2 ^ j * x) = x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, show (2 : ℤ) ^ (j + 1) * x = 2 * (2 ^ j * x) by ring,
      hW.half, ih]

theorem one_le_card_pre (hW : TreeWorld f G) (j : ℕ) {x : ℤ} (hx : 1 ≤ x) :
    1 ≤ (pre f j x).card := by
  apply card_pos.2
  refine ⟨2 ^ j * x, mem_pre.2 ⟨⟨?_, le_rfl⟩, iterate_two_pow hW j x⟩⟩
  have : (1 : ℤ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  nlinarith

/-- **Lemma T.** `3^⌊j/6⌋` depth-`j` preimages for every root prime to `3`. -/
theorem tree_bound (hW : TreeWorld f G) (j : ℕ) :
    ∀ x : ℤ, 1 ≤ x → x % 3 ≠ 0 → 3 ^ (j / 6) ≤ (pre f j x).card := by
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  intro x hx h3
  by_cases hj : j < 6
  · rw [Nat.div_eq_of_lt hj, pow_zero]
    exact one_le_card_pre hW j hx
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 6 := ⟨j - 6, by omega⟩
  obtain ⟨a, b, hab, hb5, hGa, hGb⟩ := hW.cover x h3
  obtain ⟨d, e, rfl, hde⟩ : ∃ d e : ℕ, b = a + 1 + d ∧ a + 1 + d + e = 5 :=
    ⟨b - a - 1, 5 - b, by omega, by omega⟩
  have hxa : 1 ≤ 2 ^ a * x := by
    have : (1 : ℤ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    nlinarith
  have hxb : 1 ≤ 2 ^ (a + 1 + d) * x := by
    have : (1 : ℤ) ≤ 2 ^ (a + 1 + d) := one_le_pow₀ (by norm_num)
    nlinarith
  obtain ⟨wa, hwa1, hwa2, hfwa, hwao, hwa3⟩ := hW.branch _ hxa hGa
  obtain ⟨wb, hwb1, hwb2, hfwb, hwbo, hwb3⟩ := hW.branch _ hxb hGb
  -- the chain of inequalities
  have s1 := card_pre_chain hW (k + e + 1 + d + 1) a x
  have s2 := card_pre_branch hW (k + e + 1 + d) (2 ^ a * x) wa hwa2 hfwa hwao
  have s3 := card_pre_chain hW (k + e + 1) d (2 * (2 ^ a * x))
  rw [show (2 : ℤ) ^ d * (2 * (2 ^ a * x)) = 2 ^ (a + 1 + d) * x by ring] at s3
  have s4 := card_pre_branch hW (k + e) (2 ^ (a + 1 + d) * x) wb hwb2 hfwb hwbo
  have s5 := card_pre_chain hW k e (2 * (2 ^ (a + 1 + d) * x))
  have h64 : (2 : ℤ) ^ e * (2 * (2 ^ (a + 1 + d) * x)) = 64 * x := by
    have h6 : e + 1 + (a + 1 + d) = 6 := by omega
    have : (64 : ℤ) = 2 ^ (e + 1 + (a + 1 + d)) := by rw [h6]; norm_num
    rw [this]
    ring
  rw [h64] at s5
  -- lower bounds for the three subtrees
  have i1 := IH k (by omega) (64 * x) (by omega) (by omega)
  have i2 := IH (k + e + 1 + d) (by omega) wa hwa1 hwa3
  have i3 := IH (k + e) (by omega) wb hwb1 hwb3
  have m2 : 3 ^ (k / 6) ≤ 3 ^ ((k + e + 1 + d) / 6) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (by omega))
  have m3 : 3 ^ (k / 6) ≤ 3 ^ ((k + e) / 6) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_right (by omega))
  have hk : (k + 6) / 6 = k / 6 + 1 := by omega
  have e1 : k + e + 1 + d + 1 + a = k + 6 := by omega
  rw [e1] at s1
  rw [hk, pow_succ]
  -- assemble
  omega

end Tree

/-! ## The two worlds -/

/-- Residues `2, 8 (mod 9)`: the odd `3x+1` preimage `(2z−1)/3` is `≡ 1, 5 (mod 6)`. -/
def GT (z : ℤ) : Prop := z % 9 = 2 ∨ z % 9 = 8

/-- Residues `1, 7 (mod 9)`: the odd `3x−1` preimage `(2z+1)/3` is `≡ 1, 5 (mod 6)`. -/
def GTm (z : ℤ) : Prop := z % 9 = 1 ∨ z % 9 = 7

theorem treeWorld_T : TreeWorld T GT where
  half z := by unfold T; split_ifs <;> omega
  branch z hz hG := by
    unfold GT at hG
    refine ⟨(2 * z - 1) / 3, by omega, by omega, ?_, by omega, by omega⟩
    unfold T
    split_ifs <;> omega
  cover x hx := by
    unfold GT
    have : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h
    · exact ⟨1, 3, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
    · exact ⟨0, 2, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
    · exact ⟨1, 5, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
    · exact ⟨2, 4, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
    · exact ⟨3, 5, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
    · exact ⟨0, 4, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
  oddstep m hm ho := by
    unfold T
    split_ifs <;> omega

theorem treeWorld_Tm : TreeWorld Tm GTm where
  half z := by unfold Tm; split_ifs <;> omega
  branch z hz hG := by
    unfold GTm at hG
    refine ⟨(2 * z + 1) / 3, by omega, by omega, ?_, by omega, by omega⟩
    unfold Tm
    split_ifs <;> omega
  cover x hx := by
    unfold GTm
    have : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
    rcases this with h | h | h | h | h | h
    · exact ⟨0, 4, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
    · exact ⟨3, 5, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
    · exact ⟨2, 4, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
    · exact ⟨1, 5, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
    · exact ⟨0, 2, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
    · exact ⟨1, 3, by norm_num, by norm_num, by norm_num; omega, by norm_num; omega⟩
  oddstep m hm ho := by
    unfold Tm
    split_ifs <;> omega

/-- Lemma T for `3x+1`. -/
theorem tree_bound_T (j : ℕ) (x : ℤ) (hx : 1 ≤ x) (h3 : x % 3 ≠ 0) :
    3 ^ (j / 6) ≤ (pre T j x).card :=
  tree_bound treeWorld_T j x hx h3

/-- Lemma T for `3x−1`. -/
theorem tree_bound_Tm (j : ℕ) (x : ℤ) (hx : 1 ≤ x) (h3 : x % 3 ≠ 0) :
    3 ^ (j / 6) ≤ (pre Tm j x).card :=
  tree_bound treeWorld_Tm j x hx h3

/-! ## Theorem A -/

section ThmA

variable {f : ℤ → ℤ} {G : ℤ → Prop}

theorem evenCount_one_odd (f : ℤ → ℤ) (m : ℤ) (h : m % 2 = 1) : evenCount f m 1 = 0 := by
  unfold evenCount
  simp [h]

theorem pre_subset_N (hW : TreeWorld f G) {m : ℤ} (hm : 1 ≤ m) (hodd : m % 2 = 1) {s e₀ : ℕ}
    (he : evenCount f m (s + 1) ≤ e₀) (j : ℕ) :
    pre f j (f m) ⊆
      (Icc 1 (2 ^ (j + 1) * m)).filter (fun y => evenCount f y (s + j) ≤ e₀ + j) := by
  obtain ⟨_, h2, _⟩ := hW.oddstep m hm hodd
  intro y hy
  rw [mem_pre] at hy
  rw [mem_filter, mem_Icc]
  have h2j : (0 : ℤ) ≤ 2 ^ j := by positivity
  refine ⟨⟨hy.1.1, ?_⟩, ?_⟩
  · calc y ≤ 2 ^ j * f m := hy.1.2
      _ ≤ 2 ^ j * (2 * m) := mul_le_mul_of_nonneg_left h2 h2j
      _ = 2 ^ (j + 1) * m := by ring
  · have a1 := evenCount_add f y j s
    rw [hy.2] at a1
    have a2 := evenCount_add f m 1 s
    rw [evenCount_one_odd f m hodd, show 1 + s = s + 1 by omega,
      Function.iterate_one] at a2
    have a3 := evenCount_le f y j
    rw [Nat.add_comm s j]
    omega

/-- **Theorem A** (break-T3c §2). If `m ≥ 1` is odd and has at most `e₀` even values among its
first `t₀ = s+1` iterates, then at least `3^⌊j/6⌋` integers `1 ≤ y ≤ 2^(j+1) m` have at most
`e₀ + j` even values among their first `t₀ + j − 1 = s + j` iterates. -/
theorem theoremA (hW : TreeWorld f G) {m : ℤ} (hm : 1 ≤ m) (hodd : m % 2 = 1) {s e₀ : ℕ}
    (he : evenCount f m (s + 1) ≤ e₀) (j : ℕ) :
    3 ^ (j / 6) ≤ N f (2 ^ (j + 1) * m) (s + j) (e₀ + j) := by
  obtain ⟨h1, _, h3⟩ := hW.oddstep m hm hodd
  exact (tree_bound hW j (f m) h1 h3).trans (card_le_card (pre_subset_N hW hm hodd he j))

end ThmA

/-- Theorem A for `3x+1`. -/
theorem theoremA_T {m : ℤ} (hm : 1 ≤ m) (hodd : m % 2 = 1) {s e₀ : ℕ}
    (he : evenCount T m (s + 1) ≤ e₀) (j : ℕ) :
    3 ^ (j / 6) ≤ N T (2 ^ (j + 1) * m) (s + j) (e₀ + j) :=
  theoremA treeWorld_T hm hodd he j

/-- Theorem A for `3x−1` (e.g. `m = 1`: the basin of `1` has `≥ 3^⌊j/6⌋` points `≤ 2^(j+1)`). -/
theorem theoremA_Tm {m : ℤ} (hm : 1 ≤ m) (hodd : m % 2 = 1) {s e₀ : ℕ}
    (he : evenCount Tm m (s + 1) ≤ e₀) (j : ℕ) :
    3 ^ (j / 6) ≤ N Tm (2 ^ (j + 1) * m) (s + j) (e₀ + j) :=
  theoremA treeWorld_Tm hm hodd he j

/-! ## The concavity step: Gibbs' inequality -/

/-- Binary entropy in bits. -/
noncomputable def Hb (q : ℝ) : ℝ := Real.binEntropy q / Real.log 2

theorem mul_log_sub_ge {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ a * (Real.log a - Real.log b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h
    have h2 : a * (Real.log b - Real.log a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left h ha.le
    have h3 : a * (b / a - 1) = b - a := by field_simp
    nlinarith

/-- Gibbs: `H(q) ≤ −q ln p − (1−q) ln(1−p)` (natural logarithms). -/
theorem binEntropy_le_cross {p q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    Real.binEntropy q ≤ -(q * Real.log p) - (1 - q) * Real.log (1 - p) := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  have h1 := mul_log_sub_ge hq0 hp0
  have h2 := mul_log_sub_ge (show 0 ≤ 1 - q by linarith) (show 0 < 1 - p by linarith)
  nlinarith

/-- **Concavity step.** For `0 ≤ e ≤ t` and `0 < p < 1`:
`t · H(e/t) ≤ e log₂(1/p) + (t − e) log₂(1/(1−p))`. -/
theorem mul_Hb_le {t e p : ℝ} (he0 : 0 ≤ e) (het : e ≤ t) (hp0 : 0 < p) (hp1 : p < 1) :
    t * Hb (e / t) ≤ -(e * Real.logb 2 p) - (t - e) * Real.logb 2 (1 - p) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases (he0.trans het).eq_or_lt with ht | ht
  · subst ht
    have : e = 0 := le_antisymm het he0
    subst this
    simp
  have hq0 : 0 ≤ e / t := div_nonneg he0 ht.le
  have hq1 : e / t ≤ 1 := (div_le_one ht).2 het
  have g := binEntropy_le_cross hq0 hq1 hp0 hp1
  have key : t * Real.binEntropy (e / t) ≤ -(e * Real.log p) - (t - e) * Real.log (1 - p) := by
    calc t * Real.binEntropy (e / t)
        ≤ t * (-(e / t * Real.log p) - (1 - e / t) * Real.log (1 - p)) :=
          mul_le_mul_of_nonneg_left g ht.le
      _ = -(e * Real.log p) - (t - e) * Real.log (1 - p) := by field_simp
  unfold Hb Real.logb
  have : t * (Real.binEntropy (e / t) / Real.log 2) = (t * Real.binEntropy (e / t)) / Real.log 2 := by
    ring
  rw [this, div_le_iff₀ hl]
  calc t * Real.binEntropy (e / t) ≤ -(e * Real.log p) - (t - e) * Real.log (1 - p) := key
    _ = _ := by field_simp

/-- Equality case: `(s+1)·H(e₀/(s+1)) = e₀ log₂(1/c₀) + (s+1−e₀) log₂(1/(1−c₀))`. -/
theorem mul_Hb_eq {t e : ℝ} (ht : 0 < t) :
    t * Hb (e / t) = -(e * Real.logb 2 (e / t)) - (t - e) * Real.logb 2 (1 - e / t) := by
  unfold Hb Real.logb
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  unfold Real.negMulLog
  field_simp
  ring

/-! ## Theorem B -/

/-- Integer count up to a real bound: `cnt f X t e = N f ⌊X⌋ t e`. -/
noncomputable def cnt (f : ℤ → ℤ) (X : ℝ) (t e : ℕ) : ℕ := N f ⌊X⌋ t e

theorem N_mono (f : ℤ → ℤ) {X Y : ℤ} (h : X ≤ Y) (t e : ℕ) : N f X t e ≤ N f Y t e := by
  unfold N
  apply card_le_card
  intro y hy
  simp only [mem_filter, mem_Icc] at hy ⊢
  exact ⟨⟨hy.1.1, hy.1.2.trans h⟩, hy.2⟩

/-- The threshold `2^{t(1 − A′ H(e/t))}` of T3 / CT. -/
noncomputable def thr (A' : ℝ) (t e : ℕ) : ℝ := (2 : ℝ) ^ ((t : ℝ) * (1 - A' * Hb ((e : ℝ) / t)))

/-- `β = log₂ 3 / 6`, the growth exponent of Lemma T (`3^⌊j/6⌋ ≥ 2^{β(j−5)}`). -/
noncomputable def β : ℝ := Real.logb 2 3 / 6

/-- `J = ⌊(εs + 5β)/(β − ε)⌋₊ + 1`, the depth used in Theorem B. -/
noncomputable def Jdepth (ε : ℝ) (s : ℕ) : ℕ := ⌊(ε * s + 5 * β) / (β - ε)⌋₊ + 1

section ThmB

variable {f : ℤ → ℤ} {G : ℤ → Prop}

/-- **Theorem B, core step.** If the leaves of Theorem A fit under the threshold
(`hroom`, the concavity step is applied inside) and the counted hypothesis holds at
`(s+j, e₀+j)`, then `3^⌊j/6⌋ ≤ 2^{ε(s+j)}`. -/
theorem theoremB_core (hW : TreeWorld f G) {A' ε p : ℝ} (hA' : 0 ≤ A') (hp0 : 0 < p)
    (hp1 : p < 1) {m : ℤ} (hm : 1 ≤ m) (hodd : m % 2 = 1) {s e₀ : ℕ} (hes : e₀ ≤ s)
    (he : evenCount f m (s + 1) ≤ e₀) (j : ℕ)
    (hCT : (cnt f (thr A' (s + j) (e₀ + j)) (s + j) (e₀ + j) : ℝ) ≤ (2 : ℝ) ^ (ε * (s + j : ℕ)))
    (hroom : Real.logb 2 m + j + 1
        + A' * (-(((e₀ : ℝ) + j) * Real.logb 2 p) - ((s : ℝ) - e₀) * Real.logb 2 (1 - p))
        ≤ s + j) :
    (3 : ℝ) ^ (j / 6) ≤ (2 : ℝ) ^ (ε * (s + j : ℕ)) := by
  have hA := theoremA hW hm hodd he j
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show (0 : ℤ) < m by omega)
  -- the leaves lie under the threshold
  have hle : 2 ^ (j + 1) * m ≤ ⌊thr A' (s + j) (e₀ + j)⌋ := by
    apply Int.le_floor.2
    have gib := mul_Hb_le (t := ((s + j : ℕ) : ℝ)) (e := ((e₀ + j : ℕ) : ℝ)) (by positivity)
      (by exact_mod_cast (show e₀ + j ≤ s + j by omega)) hp0 hp1
    push_cast at gib ⊢
    have hexp : (j : ℝ) + 1 + Real.logb 2 m ≤
        ((s : ℝ) + j) * (1 - A' * Hb (((e₀ : ℝ) + j) / ((s : ℝ) + j))) := by
      have : A' * (((s : ℝ) + j) * Hb (((e₀ : ℝ) + j) / ((s : ℝ) + j))) ≤
          A' * (-(((e₀ : ℝ) + j) * Real.logb 2 p) - ((s : ℝ) - e₀) * Real.logb 2 (1 - p)) := by
        apply mul_le_mul_of_nonneg_left _ hA'
        calc _ ≤ _ := gib
          _ = _ := by ring
      nlinarith
    have h2m : (2 : ℝ) ^ (j + 1) * (m : ℝ) = (2 : ℝ) ^ ((j : ℝ) + 1 + Real.logb 2 m) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hmR]
      congr 1
      rw [← Real.rpow_natCast]
      push_cast
      rfl
    unfold thr
    push_cast
    rw [h2m]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
  have h1 : ((3 ^ (j / 6) : ℕ) : ℝ) ≤ (N f (2 ^ (j + 1) * m) (s + j) (e₀ + j) : ℝ) := by
    exact_mod_cast hA
  have h2 : (N f (2 ^ (j + 1) * m) (s + j) (e₀ + j) : ℝ) ≤
      (cnt f (thr A' (s + j) (e₀ + j)) (s + j) (e₀ + j) : ℝ) := by
    exact_mod_cast N_mono f hle _ _
  push_cast at h1
  linarith

/-- `3^⌊J/6⌋ > 2^{ε(s+J)}` at the depth `J = Jdepth ε s`. -/
theorem three_pow_gt {ε : ℝ} (hεβ : ε < β) (s : ℕ) :
    (2 : ℝ) ^ (ε * (s + Jdepth ε s : ℕ)) < (3 : ℝ) ^ (Jdepth ε s / 6) := by
  set J := Jdepth ε s with hJ
  have hβ : 0 < β - ε := by linarith
  have hJgt : (ε * s + 5 * β) / (β - ε) < (J : ℝ) := by
    rw [hJ, Jdepth]; push_cast; exact Nat.lt_floor_add_one _
  have hJgt' : ε * s + 5 * β < (J : ℝ) * (β - ε) := by
    rwa [div_lt_iff₀ hβ] at hJgt
  have h6 : (J : ℝ) - 5 ≤ 6 * ((J / 6 : ℕ) : ℝ) := by
    have : J - 5 ≤ 6 * (J / 6) := by omega
    have h' : (J : ℝ) ≤ 6 * ((J / 6 : ℕ) : ℝ) + 5 := by exact_mod_cast (show J ≤ 6 * (J / 6) + 5 by omega)
    linarith
  have hL : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
  have h3 : (3 : ℝ) ^ (J / 6) = (2 : ℝ) ^ (Real.logb 2 3 * ((J / 6 : ℕ) : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
      Real.rpow_natCast]
  rw [h3]
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  have hβdef : β = Real.logb 2 3 / 6 := rfl
  push_cast
  have : Real.logb 2 3 * ((J : ℝ) - 5) ≤ Real.logb 2 3 * (6 * ((J / 6 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left h6 hL.le
  nlinarith

/-- **Theorem B** (odd `m`, explicit form). Under the counted hypothesis at the single parameter
`(s+J, e₀+J)`, every odd `m ≥ 1` with `evenCount f m (s+1) ≤ e₀` satisfies
`log₂ m > s − 1 − A′(−(e₀+J) log₂ p − (s−e₀) log₂(1−p))` for every `0 < p < 1`. -/
theorem theoremB_odd (hW : TreeWorld f G) {A' ε p : ℝ} (hA' : 0 ≤ A') (hεβ : ε < β)
    (hp0 : 0 < p) (hp1 : p < 1) {s e₀ : ℕ} (hes : e₀ ≤ s)
    (hCT : (cnt f (thr A' (s + Jdepth ε s) (e₀ + Jdepth ε s)) (s + Jdepth ε s)
        (e₀ + Jdepth ε s) : ℝ) ≤ (2 : ℝ) ^ (ε * (s + Jdepth ε s : ℕ)))
    {m : ℤ} (hm : 1 ≤ m) (hodd : m % 2 = 1) (he : evenCount f m (s + 1) ≤ e₀) :
    (s : ℝ) - 1 - A' * (-(((e₀ : ℝ) + Jdepth ε s) * Real.logb 2 p)
        - ((s : ℝ) - e₀) * Real.logb 2 (1 - p)) < Real.logb 2 m := by
  by_contra hcon
  push Not at hcon
  have := theoremB_core hW hA' hp0 hp1 hm hodd hes he (Jdepth ε s) hCT (by linarith)
  have := three_pow_gt hεβ s
  linarith

theorem evenCount_half_le (hW : TreeWorld f G) {m : ℤ} (hev : m % 2 = 0) (t : ℕ) :
    evenCount f (m / 2) (t + 1) ≤ evenCount f m (t + 1) := by
  have h2 : f m = m / 2 := by
    have := hW.half (m / 2)
    rwa [show 2 * (m / 2) = m by omega] at this
  have a1 := evenCount_add f m 1 t
  have a0 : evenCount f m 1 = 1 := by
    unfold evenCount
    rw [Finset.range_one, Finset.filter_singleton]
    split_ifs with h
    · rfl
    · exact absurd (by simpa using hev) h
  rw [a0, Function.iterate_one, h2, show 1 + t = t + 1 by omega] at a1
  have a2 := evenCount_add f (m / 2) t 1
  have a3 := evenCount_le f (f^[t] (m / 2)) 1
  omega

/-- **Theorem B** for every `m ≥ 1` (not only odd): the least `m` is odd, and halving an even
`m` does not increase `evenCount` over `s+1` steps. -/
theorem theoremB (hW : TreeWorld f G) {A' ε p : ℝ} (hA' : 0 ≤ A') (hεβ : ε < β)
    (hp0 : 0 < p) (hp1 : p < 1) {s e₀ : ℕ} (hes : e₀ ≤ s)
    (hCT : (cnt f (thr A' (s + Jdepth ε s) (e₀ + Jdepth ε s)) (s + Jdepth ε s)
        (e₀ + Jdepth ε s) : ℝ) ≤ (2 : ℝ) ^ (ε * (s + Jdepth ε s : ℕ)))
    {m : ℤ} (hm : 1 ≤ m) (he : evenCount f m (s + 1) ≤ e₀) :
    (s : ℝ) - 1 - A' * (-(((e₀ : ℝ) + Jdepth ε s) * Real.logb 2 p)
        - ((s : ℝ) - e₀) * Real.logb 2 (1 - p)) < Real.logb 2 m := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n := ⟨m.toNat, by omega⟩
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  rcases Int.emod_two_eq_zero_or_one (n : ℤ) with hev | hodd
  · have hn2 : (n : ℤ) / 2 = ((n / 2 : ℕ) : ℤ) := by omega
    have h := IH (n / 2) (by omega) (by omega)
      (by rw [← hn2]; exact (evenCount_half_le hW hev s).trans he)
    have hlt : Real.logb 2 ((n / 2 : ℕ) : ℤ) < Real.logb 2 (n : ℤ) := by
      simp only [Int.cast_natCast]
      apply Real.logb_lt_logb (by norm_num)
      · have : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n / 2 by omega)
        linarith
      · have : ((n / 2 : ℕ) : ℝ) * 2 ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n 2
        have : (1 : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n / 2 by omega)
        linarith
    linarith
  · exact theoremB_odd hW hA' hεβ hp0 hp1 hes hCT hm hodd he

/-- **Theorem B, entropy form.** With `c₀ = e₀/(s+1)`, `0 < e₀ ≤ s`, `t₀ = s+1`,
`L = log₂(1/c₀)` and `J*  = (εs + 5β)/(β−ε)`:
`log₂ m > t₀(1 − A′H(c₀) − A′εL/(β−ε)) − 2 − A′L(5β/(β−ε) + 1)`,
i.e. `T3(A; c₀)` with `A = A′(1 + εL/((β−ε)H(c₀)))` and an `O(1)` error. -/
theorem theoremB_entropy (hW : TreeWorld f G) {A' ε : ℝ} (hA' : 0 ≤ A') (hε : 0 ≤ ε)
    (hεβ : ε < β) {s e₀ : ℕ} (he0 : 0 < e₀) (hes : e₀ ≤ s)
    (hCT : (cnt f (thr A' (s + Jdepth ε s) (e₀ + Jdepth ε s)) (s + Jdepth ε s)
        (e₀ + Jdepth ε s) : ℝ) ≤ (2 : ℝ) ^ (ε * (s + Jdepth ε s : ℕ)))
    {m : ℤ} (hm : 1 ≤ m) (he : evenCount f m (s + 1) ≤ e₀) :
    ((s : ℝ) + 1) * (1 - A' * Hb ((e₀ : ℝ) / ((s : ℝ) + 1))
        - A' * ε * (-Real.logb 2 ((e₀ : ℝ) / ((s : ℝ) + 1))) / (β - ε))
      - 2 - A' * (-Real.logb 2 ((e₀ : ℝ) / ((s : ℝ) + 1))) * (5 * β / (β - ε) + 1)
      < Real.logb 2 m := by
  set t₀ : ℝ := (s : ℝ) + 1 with ht₀
  set c := (e₀ : ℝ) / t₀ with hc
  have ht0 : 0 < t₀ := by positivity
  have he0R : (0 : ℝ) < e₀ := by exact_mod_cast he0
  have hesR : (e₀ : ℝ) ≤ s := by exact_mod_cast hes
  have hc0 : 0 < c := div_pos he0R ht0
  have hc1 : c < 1 := (div_lt_one ht0).2 (by linarith)
  have hB := theoremB hW hA' hεβ hc0 hc1 hes hCT hm he
  set J := Jdepth ε s with hJ
  set L := -Real.logb 2 c with hL
  have hL0 : 0 ≤ L := by
    have : Real.logb 2 c < 0 := Real.logb_neg (by norm_num) hc0 hc1
    linarith
  have hL2 : Real.logb 2 (1 - c) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (by linarith) (by linarith)
  have hβ : 0 < β - ε := by linarith
  -- equality case of the concavity step
  have hEq := mul_Hb_eq (e := (e₀ : ℝ)) ht0
  rw [← hc] at hEq
  -- J ≤ J* + 1
  have hJle : (J : ℝ) ≤ (ε * s + 5 * β) / (β - ε) + 1 := by
    rw [hJ, Jdepth]; push_cast
    have := Nat.floor_le (show 0 ≤ (ε * s + 5 * β) / (β - ε) by
      apply div_nonneg _ hβ.le
      have : 0 ≤ β := by linarith
      positivity)
    linarith
  have hJs : (ε * s + 5 * β) / (β - ε) + 1 ≤ ε * t₀ / (β - ε) + (5 * β / (β - ε) + 1) := by
    rw [add_div, ht₀]
    have : ε * (s : ℝ) / (β - ε) ≤ ε * ((s : ℝ) + 1) / (β - ε) :=
      div_le_div_of_nonneg_right (by nlinarith) hβ.le
    linarith
  have key : -(((e₀ : ℝ) + J) * Real.logb 2 c) - ((s : ℝ) - e₀) * Real.logb 2 (1 - c)
      ≤ t₀ * Hb c + L * (ε * t₀ / (β - ε)) + L * (5 * β / (β - ε) + 1) := by
    have h1 : -(((e₀ : ℝ) + J) * Real.logb 2 c) - ((s : ℝ) - e₀) * Real.logb 2 (1 - c)
        = t₀ * Hb c + J * L + Real.logb 2 (1 - c) := by
      rw [hEq, hL, ht₀]; ring
    rw [h1]
    have : (J : ℝ) * L ≤ (ε * t₀ / (β - ε) + (5 * β / (β - ε) + 1)) * L :=
      mul_le_mul_of_nonneg_right (hJle.trans hJs) hL0
    nlinarith
  have key2 := mul_le_mul_of_nonneg_left key hA'
  have e1 : t₀ * (1 - A' * Hb c - A' * ε * L / (β - ε)) =
      t₀ - A' * (t₀ * Hb c) - A' * L * (ε * t₀ / (β - ε)) := by
    field_simp
  rw [e1]
  have e2 : (s : ℝ) = t₀ - 1 := by rw [ht₀]; ring
  rw [e2] at hB
  nlinarith

end ThmB

/-! ## The window -/

/-- The ratio of the depth-`j` leaves: `(e₀+j)/(s+j) = c₀ + ((1−c₀)j + c₀)/(s+j)`,
`c₀ = e₀/(s+1)`. So the leaves need the counted hypothesis on
`[c₀, c₀ + ((1−c₀)J + c₀)/(s+J)]`, of width `(1−c₀)ε/β + O(1/t₀)` (critic-339 §3). -/
theorem window_ratio (s e₀ j : ℕ) (h : 0 < s + j) :
    ((e₀ : ℝ) + j) / ((s : ℝ) + j) =
      (e₀ : ℝ) / ((s : ℝ) + 1) + ((1 - (e₀ : ℝ) / ((s : ℝ) + 1)) * j + (e₀ : ℝ) / ((s : ℝ) + 1))
        / ((s : ℝ) + j) := by
  have : (0 : ℝ) < (s : ℝ) + j := by exact_mod_cast h
  field_simp
  ring

/-- The counted hypothesis `CT(A′, ε; [lo, hi])` from break-T3c §3, phrased with integers:
for `t ≥ t₁` and `e/t ∈ [lo, hi]`, at most `2^{εt}` integers `1 ≤ y ≤ 2^{t(1−A′H(e/t))}` have
`evenCount f y t ≤ e`. (For `2^{t(1−A′H)} ≤ 2^t` this is the count over parity words, by Terras.) -/
def CT (f : ℤ → ℤ) (A' ε lo hi : ℝ) (t₁ : ℕ) : Prop :=
  ∀ t e : ℕ, t₁ ≤ t → lo ≤ (e : ℝ) / t → (e : ℝ) / t ≤ hi →
    (cnt f (thr A' t e) t e : ℝ) ≤ (2 : ℝ) ^ (ε * t)

/-- **Theorem B, window form.** `CT(A′, ε; [c₀, c₀ + w])` with `t₁ ≤ s` and
`((1−c₀)(J*+1) + c₀)/s ≤ w`, `J* = (εs + 5β)/(β−ε)`, `c₀ = e₀/(s+1)`, implies the bound of
`theoremB_entropy` for every `m ≥ 1` with `evenCount f m (s+1) ≤ e₀`. -/
theorem theoremB_window {f : ℤ → ℤ} {G : ℤ → Prop} (hW : TreeWorld f G) {A' ε w : ℝ}
    (hA' : 0 ≤ A') (hε : 0 ≤ ε) (hεβ : ε < β) {s e₀ t₁ : ℕ} (he0 : 0 < e₀) (hes : e₀ ≤ s)
    (hts : t₁ ≤ s)
    (hCT : CT f A' ε ((e₀ : ℝ) / ((s : ℝ) + 1)) ((e₀ : ℝ) / ((s : ℝ) + 1) + w) t₁)
    (hw : ((1 - (e₀ : ℝ) / ((s : ℝ) + 1)) * ((ε * s + 5 * β) / (β - ε) + 1)
        + (e₀ : ℝ) / ((s : ℝ) + 1)) / s ≤ w)
    {m : ℤ} (hm : 1 ≤ m) (he : evenCount f m (s + 1) ≤ e₀) :
    ((s : ℝ) + 1) * (1 - A' * Hb ((e₀ : ℝ) / ((s : ℝ) + 1))
        - A' * ε * (-Real.logb 2 ((e₀ : ℝ) / ((s : ℝ) + 1))) / (β - ε))
      - 2 - A' * (-Real.logb 2 ((e₀ : ℝ) / ((s : ℝ) + 1))) * (5 * β / (β - ε) + 1)
      < Real.logb 2 m := by
  apply theoremB_entropy hW hA' hε hεβ he0 hes _ hm he
  set J := Jdepth ε s with hJ
  have hs : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hsJ : (0 : ℝ) < (s : ℝ) + J := by positivity
  have hβ : 0 < β - ε := by linarith
  set c := (e₀ : ℝ) / ((s : ℝ) + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    have : (e₀ : ℝ) ≤ s := by exact_mod_cast hes
    linarith
  have hrat := window_ratio s e₀ J (by omega)
  rw [← hc] at hrat
  have hJle : (J : ℝ) ≤ (ε * s + 5 * β) / (β - ε) + 1 := by
    rw [hJ, Jdepth]; push_cast
    have := Nat.floor_le (show 0 ≤ (ε * s + 5 * β) / (β - ε) by
      apply div_nonneg _ hβ.le
      have : 0 ≤ β := by linarith
      positivity)
    linarith
  have hnum0 : 0 ≤ (1 - c) * J + c := by
    have : 0 ≤ 1 - c := by linarith
    positivity
  apply hCT (s + J) (e₀ + J) (by omega)
  · push_cast
    rw [hrat]
    have : 0 ≤ ((1 - c) * J + c) / ((s : ℝ) + J) := div_nonneg hnum0 hsJ.le
    linarith
  · push_cast
    rw [hrat]
    have h1 : ((1 - c) * J + c) / ((s : ℝ) + J) ≤ ((1 - c) * J + c) / s := by
      apply div_le_div_of_nonneg_left hnum0 hs
      have : (0 : ℝ) ≤ J := by positivity
      linarith
    have h2 : ((1 - c) * J + c) / (s : ℝ) ≤
        ((1 - c) * ((ε * s + 5 * β) / (β - ε) + 1) + c) / s := by
      apply div_le_div_of_nonneg_right _ hs.le
      have : 0 ≤ 1 - c := by linarith
      nlinarith
    linarith

/-! ## Headline corollaries for `3x+1` and `3x−1` -/

/-- Theorem B (window form) for `3x+1`. -/
theorem theoremB_window_T {A' ε w : ℝ} (hA' : 0 ≤ A') (hε : 0 ≤ ε) (hεβ : ε < β)
    {s e₀ t₁ : ℕ} (he0 : 0 < e₀) (hes : e₀ ≤ s) (hts : t₁ ≤ s)
    (hCT : CT T A' ε ((e₀ : ℝ) / ((s : ℝ) + 1)) ((e₀ : ℝ) / ((s : ℝ) + 1) + w) t₁)
    (hw : ((1 - (e₀ : ℝ) / ((s : ℝ) + 1)) * ((ε * s + 5 * β) / (β - ε) + 1)
        + (e₀ : ℝ) / ((s : ℝ) + 1)) / s ≤ w)
    {m : ℤ} (hm : 1 ≤ m) (he : evenCount T m (s + 1) ≤ e₀) :
    ((s : ℝ) + 1) * (1 - A' * Hb ((e₀ : ℝ) / ((s : ℝ) + 1))
        - A' * ε * (-Real.logb 2 ((e₀ : ℝ) / ((s : ℝ) + 1))) / (β - ε))
      - 2 - A' * (-Real.logb 2 ((e₀ : ℝ) / ((s : ℝ) + 1))) * (5 * β / (β - ε) + 1)
      < Real.logb 2 m :=
  theoremB_window treeWorld_T hA' hε hεβ he0 hes hts hCT hw hm he

/-- Theorem B (window form) for `3x−1`. -/
theorem theoremB_window_Tm {A' ε w : ℝ} (hA' : 0 ≤ A') (hε : 0 ≤ ε) (hεβ : ε < β)
    {s e₀ t₁ : ℕ} (he0 : 0 < e₀) (hes : e₀ ≤ s) (hts : t₁ ≤ s)
    (hCT : CT Tm A' ε ((e₀ : ℝ) / ((s : ℝ) + 1)) ((e₀ : ℝ) / ((s : ℝ) + 1) + w) t₁)
    (hw : ((1 - (e₀ : ℝ) / ((s : ℝ) + 1)) * ((ε * s + 5 * β) / (β - ε) + 1)
        + (e₀ : ℝ) / ((s : ℝ) + 1)) / s ≤ w)
    {m : ℤ} (hm : 1 ≤ m) (he : evenCount Tm m (s + 1) ≤ e₀) :
    ((s : ℝ) + 1) * (1 - A' * Hb ((e₀ : ℝ) / ((s : ℝ) + 1))
        - A' * ε * (-Real.logb 2 ((e₀ : ℝ) / ((s : ℝ) + 1))) / (β - ε))
      - 2 - A' * (-Real.logb 2 ((e₀ : ℝ) / ((s : ℝ) + 1))) * (5 * β / (β - ε) + 1)
      < Real.logb 2 m :=
  theoremB_window treeWorld_Tm hA' hε hεβ he0 hes hts hCT hw hm he

end CollatzConjecture.Ledger.FewEvenStepsTree
