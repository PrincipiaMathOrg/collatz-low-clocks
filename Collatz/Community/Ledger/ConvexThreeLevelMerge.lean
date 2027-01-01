import Mathlib

/-!
# Convex three-level cycles: the (clock, X₁) injection and the soundness of the diagonal merge

Formal support for n-dc86ec3265 (convex three-level cycles, `m ≥ K^{2.0848−o(1)}`), following the
re-derivations of critic-311 items 1–2 (and critic-301, struct-shape, critic-310 for the merge rule
as implemented).

## Part 1: the X₁-injection (critic-311 item 1)

On a good window the rank-ordered lifts satisfy `2^{b} Y_{Tu} = 3 Y_u + F_u` at two adjacent ranks
sharing the clock, and subtracting gives the one-step law `2^{b_t} D_{t+1} = 3 D_t + X₁(t)`
(`step_of_lifts`). Iterating (`x1_injection_identity`):

  `2^{B_n} D_n = 3^n D_0 + Σ_{t<n} 3^{n−1−t} 2^{B_t} X₁(t)`,  `B_t = Σ_{s<t} b_s`

(the note's identity with `n − 1` steps). The right-hand sum sees only the clock word and the
X₁-letters. Two windows with the same `(clock, X₁)`-word therefore have `D_n ≡ D'_n (mod 3^n)`
(`diff_identity`, using `gcd(2,3) = 1`), and if both `D_n` lie in one window `[L, L + 3^n)`
(on a convex lap `D ∈ [D₀, 2D₀)`, with `3^n > D₀`) they are equal (`final_eq_of_same_word`).
If `j ↦ D_n(j)` is injective on the good windows (strict convexity plus bijectivity of `T`; a
hypothesis here) the key `j ↦ (clock word, X₁-word)` is injective (`injOn_clock_X1`), so the number
of good windows is at most the number of reachable `(clock, X₁)`-pairs (`card_le_reachable`).
The 5-row word is never used.

## Part 2: merge soundness (critic-311 item 2, Lemma A / Lemma P′)

Abstract label system (`LabelSystem`): labels `L` (a finite partial order; in the application
`{0,1,2}^5` coordinatewise), states `V`, letters `A` (the X₁ values). At time `t` from state `v`
with ceiling `u`, a label `s ≤ u` may be taken if `ok t v s` (integrality); it emits the letter
`x s`, moves to `child t v s`, and the next ceiling is `up t s` (the clock is a function of `t`).
`Phi m t v u` is the set of X₁-words of the integral paths of `m+1` labels starting at time `t`
(the last label also integral; the base bound does not need it).

* (a) `Phi_mono`: `u ≤ u' → Φ(v,u) ⊆ Φ(v,u')` (down-closure).
* (b)+(c) `DiagMerge`: the diagonal labels share one letter, one child and one integrality test,
  `up` is monotone on diagonals, and `kstar u` is the largest diagonal below `u`. The merged count
  `G` keeps all non-diagonal labels and only the diagonal `kstar u` — exactly critic-310's rule
  "diagonals with `k < min(u)` are dropped", see `G_succ_eq_mergeSet`.
  `card_Phi_le_G`: `|Φ_m(t,v,u)| ≤ G_m(t,v,u)` at every node, with base `|Φ_0| ≤ #down(u)`.
* (e) Lemma A form, `lemmaA` / `card_Phi_le_W`: any `W` on a quotient `π : V → R` (residues) that
  is a supersolution of the merged recursion along `π` (e.g. the max over the lifts `E` of the
  merged operator, all terms of a node sharing one `v`) bounds `G`, hence `|Φ|`.
* (f) Lemma P′, `lemmaP'`: `|Φ_{m+k}(t,v,u)|` is at most the **unmerged** prefix expansion of length
  `k` with any bound `B` of `|Φ_m|` at time `t+k` at the leaves; `box_union_le` is the box union bound.
  Since the prefixes are unmerged, the prefix count (`5λ̄`) is unchanged.

Not formalised (enters as hypotheses): the construction of `D, X₁, b` from an actual convex lap,
the injectivity of `j ↦ D_n(j)` and the window `[D₀, 2D₀)`; the concrete label system
(`{0,1,2}^5`, `up_b`, `c_r`, `2^b ∣ 3V + c`), the residue relaxation, κ₀ and the certificate.
The convex three-level ledger files (`ConvexThreeLevelFloor`, `ConvexThreeLevelLogWindow`) contain
no counting lemma, Lemma A or Lemma P, so there is nothing concrete to instantiate against.
-/

namespace CollatzConjecture.ConvexThreeLevelMerge

open Finset

/-! ## Part 1: the (clock, X₁) injection -/

/-- Clock prefix sums `B_n = Σ_{t<n} b_t`. -/
def Bsum (b : ℕ → ℕ) (n : ℕ) : ℕ := ∑ t ∈ range n, b t

/-- **One-step law** (critic-311 item 1): subtracting the lift relations
`2^b Y_{Tu} = 3Y_u + F_u` at two adjacent ranks `u, u+1` with the same clock `b` and
`T(u+1) = Tu + 1` gives `2^b D(Tu) = 3 D(u) + X₁(u)` with `D = ΔY`, `X₁ = ΔF`. n-dc86ec3265. -/
theorem step_of_lifts (b : ℕ) (Y F : ℕ → ℤ) (u v : ℕ)
    (h0 : 2 ^ b * Y v = 3 * Y u + F u) (h1 : 2 ^ b * Y (v + 1) = 3 * Y (u + 1) + F (u + 1)) :
    2 ^ b * (Y (v + 1) - Y v) = 3 * (Y (u + 1) - Y u) + (F (u + 1) - F u) := by
  rw [mul_sub, h0, h1]; ring

/-- **X₁-injection identity** (n-dc86ec3265, critic-311 item 1):
`2^{B_n} D_n = 3^n D_0 + Σ_{t<n} 3^{n−1−t} 2^{B_t} X₁(t)`. -/
theorem x1_injection_identity (b : ℕ → ℕ) (D X : ℕ → ℤ) (n : ℕ)
    (hstep : ∀ t < n, 2 ^ b t * D (t + 1) = 3 * D t + X t) :
    2 ^ Bsum b n * D n = 3 ^ n * D 0 + ∑ t ∈ range n, 3 ^ (n - 1 - t) * 2 ^ Bsum b t * X t := by
  induction n with
  | zero => simp [Bsum]
  | succ n ih =>
    have ih := ih (fun t ht => hstep t (by omega))
    have hs := hstep n (by omega)
    rw [Finset.sum_range_succ]
    have hB : Bsum b (n + 1) = Bsum b n + b n := Finset.sum_range_succ _ _
    have hsum : ∑ t ∈ range n, (3 : ℤ) ^ (n + 1 - 1 - t) * 2 ^ Bsum b t * X t
        = 3 * ∑ t ∈ range n, (3 : ℤ) ^ (n - 1 - t) * 2 ^ Bsum b t * X t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t ht
      rw [Finset.mem_range] at ht
      have : n + 1 - 1 - t = (n - 1 - t) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [hsum, hB, pow_add, show n + 1 - 1 - n = 0 by omega]
    calc (2 : ℤ) ^ Bsum b n * 2 ^ b n * D (n + 1) = 2 ^ Bsum b n * (2 ^ b n * D (n + 1)) := by ring
      _ = 2 ^ Bsum b n * (3 * D n + X n) := by rw [hs]
      _ = 3 * (2 ^ Bsum b n * D n) + 2 ^ Bsum b n * X n := by ring
      _ = _ := by rw [ih]; ring

theorem Bsum_congr {b b' : ℕ → ℕ} {n : ℕ} (h : ∀ t < n, b t = b' t) {m : ℕ} (hm : m ≤ n) :
    Bsum b m = Bsum b' m :=
  Finset.sum_congr rfl (fun t ht => h t (by rw [Finset.mem_range] at ht; omega))

/-- Two windows with the same clock word and the same X₁-word on `t < n`:
`2^{B_n}(D_n − D'_n) = 3^n (D_0 − D'_0)`. -/
theorem diff_identity (b b' : ℕ → ℕ) (D D' X X' : ℕ → ℤ) (n : ℕ)
    (hb : ∀ t < n, b t = b' t) (hX : ∀ t < n, X t = X' t)
    (hstep : ∀ t < n, 2 ^ b t * D (t + 1) = 3 * D t + X t)
    (hstep' : ∀ t < n, 2 ^ b' t * D' (t + 1) = 3 * D' t + X' t) :
    2 ^ Bsum b n * (D n - D' n) = 3 ^ n * (D 0 - D' 0) := by
  have h1 := x1_injection_identity b D X n hstep
  have h2 := x1_injection_identity b' D' X' n hstep'
  have hS : ∑ t ∈ range n, (3 : ℤ) ^ (n - 1 - t) * 2 ^ Bsum b t * X t
      = ∑ t ∈ range n, (3 : ℤ) ^ (n - 1 - t) * 2 ^ Bsum b' t * X' t := by
    apply Finset.sum_congr rfl
    intro t ht
    rw [Finset.mem_range] at ht
    rw [Bsum_congr hb ht.le, hX t ht]
  have hBn : Bsum b n = Bsum b' n := Bsum_congr hb le_rfl
  rw [hBn] at h1
  rw [hBn, mul_sub, h1, h2, hS]; ring

/-- **Same (clock, X₁)-word ⇒ same terminal difference**, when both lie in one window of
length `3^n` (on a convex lap: `D ∈ [D₀, 2D₀)` and `3^n > D₀`). critic-311 item 1. -/
theorem final_eq_of_same_word (b b' : ℕ → ℕ) (D D' X X' : ℕ → ℤ) (n : ℕ)
    (hb : ∀ t < n, b t = b' t) (hX : ∀ t < n, X t = X' t)
    (hstep : ∀ t < n, 2 ^ b t * D (t + 1) = 3 * D t + X t)
    (hstep' : ∀ t < n, 2 ^ b' t * D' (t + 1) = 3 * D' t + X' t)
    (L : ℤ) (hw : L ≤ D n ∧ D n < L + 3 ^ n) (hw' : L ≤ D' n ∧ D' n < L + 3 ^ n) :
    D n = D' n := by
  have h := diff_identity b b' D D' X X' n hb hX hstep hstep'
  have hcop : IsCoprime ((3 : ℤ) ^ n) (2 ^ Bsum b n) := by
    apply IsCoprime.pow
    exact ⟨1, -1, by norm_num⟩
  have hdvd : (3 : ℤ) ^ n ∣ (D n - D' n) := by
    apply hcop.dvd_of_dvd_mul_left
    exact ⟨D 0 - D' 0, by linear_combination h⟩
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd
    (abs_lt.mpr ⟨by linarith [hw.1, hw'.2], by linarith [hw.2, hw'.1]⟩)
  linarith

/-- **The injection only sees (clock, X₁)** (n-dc86ec3265, critic-311 item 1). If the good
windows `j ∈ J` obey the one-step law, their terminal differences lie in one window of length
`3^n`, and `j ↦ D_n(j)` is injective (strict convexity), then `j ↦ (clock word, X₁-word)` is
injective on `J`. -/
theorem injOn_clock_X1 {ι : Type*} (J : Set ι) (n : ℕ) (b : ι → ℕ → ℕ) (D X : ι → ℕ → ℤ)
    (hstep : ∀ j ∈ J, ∀ t < n, 2 ^ b j t * D j (t + 1) = 3 * D j t + X j t)
    (L : ℤ) (hwin : ∀ j ∈ J, L ≤ D j n ∧ D j n < L + 3 ^ n)
    (hinj : Set.InjOn (fun j => D j n) J) :
    Set.InjOn (fun j => ((fun t : Fin n => b j t), (fun t : Fin n => X j t))) J := by
  intro j hj j' hj' hk
  simp only [Prod.mk.injEq] at hk
  obtain ⟨hb, hX⟩ := hk
  apply hinj hj hj'
  exact final_eq_of_same_word (b j) (b j') (D j) (D j') (X j) (X j') n
    (fun t ht => by simpa using congrFun hb ⟨t, ht⟩)
    (fun t ht => by simpa using congrFun hX ⟨t, ht⟩)
    (hstep j hj) (hstep j' hj') L (hwin j hj) (hwin j' hj')

/-- **Counting consequence** (n-dc86ec3265, critic-311 item 1): the number of good windows is at
most the number of reachable distinct `(clock, X₁-word)` pairs. -/
theorem card_le_reachable {ι : Type*} (J : Finset ι) (n : ℕ) (b : ι → ℕ → ℕ) (D X : ι → ℕ → ℤ)
    (hstep : ∀ j ∈ J, ∀ t < n, 2 ^ b j t * D j (t + 1) = 3 * D j t + X j t)
    (L : ℤ) (hwin : ∀ j ∈ J, L ≤ D j n ∧ D j n < L + 3 ^ n)
    (hinj : Set.InjOn (fun j => D j n) J)
    (R : Finset ((Fin n → ℕ) × (Fin n → ℤ)))
    (hR : ∀ j ∈ J, ((fun t : Fin n => b j t), (fun t : Fin n => X j t)) ∈ R) :
    J.card ≤ R.card :=
  Finset.card_le_card_of_injOn _ (fun j hj => hR j hj)
    (injOn_clock_X1 (J : Set ι) n b D X hstep L hwin hinj)

/-! ## Part 2: merge soundness -/

/-- An abstract label system: integrality test, child state, next ceiling, emitted X₁ letter. -/
structure LabelSystem (L V A : Type*) where
  ok : ℕ → V → L → Bool
  child : ℕ → V → L → V
  up : ℕ → L → L
  x : L → A

variable {L V A : Type*} [Fintype L] [PartialOrder L] [DecidableRel (α := L) (· ≤ ·)]
  [DecidableEq A]

/-- The down-set of a ceiling `u`. -/
def down (u : L) : Finset L := univ.filter (· ≤ u)

theorem mem_down {s u : L} : s ∈ down u ↔ s ≤ u := by simp [down]

theorem down_mono {u u' : L} (h : u ≤ u') : down u ⊆ down u' := by
  intro s hs; rw [mem_down] at hs ⊢; exact hs.trans h

/-- `Phi P m t v u`: the X₁-words (length `m+1`) of integral label paths from state `v`, ceiling
`u`, at time `t`. -/
def Phi (P : LabelSystem L V A) : ℕ → ℕ → V → L → Finset (List A)
  | 0, t, v, u => ((down u).filter (fun s => P.ok t v s)).image (fun s => [P.x s])
  | m + 1, t, v, u => ((down u).filter (fun s => P.ok t v s)).biUnion
      (fun s => (Phi P m (t + 1) (P.child t v s) (P.up t s)).image (List.cons (P.x s)))

/-- **(a) Monotonicity in the label** (critic-311 item 2(a)): `u ≤ u' → Φ(v,u) ⊆ Φ(v,u')`. -/
theorem Phi_mono (P : LabelSystem L V A) (m t : ℕ) (v : V) {u u' : L} (h : u ≤ u') :
    Phi P m t v u ⊆ Phi P m t v u' := by
  cases m with
  | zero =>
    exact Finset.image_subset_image (Finset.filter_subset_filter _ (down_mono h))
  | succ m =>
    exact Finset.biUnion_subset_biUnion_of_subset_left _
      (Finset.filter_subset_filter _ (down_mono h))

/-- Merge data (critic-311 item 2(b)): the diagonal labels share one letter (`X₁ = 0`), one child
and one integrality test (`c = 0`); `up` is monotone on diagonals; `kstar u` is the largest diagonal
below `u` (`k* = min_r u_r`). -/
structure DiagMerge (P : LabelSystem L V A) where
  diag : L → Bool
  x0 : A
  hx : ∀ s, diag s → P.x s = x0
  dchild : ℕ → V → V
  hchild : ∀ t v s, diag s → P.child t v s = dchild t v
  dok : ℕ → V → Bool
  hok : ∀ t v s, diag s → P.ok t v s = dok t v
  kstar : L → L
  hk_diag : ∀ u, diag (kstar u)
  hk_le : ∀ u, kstar u ≤ u
  hk_max : ∀ u s, s ≤ u → diag s → s ≤ kstar u
  hup : ∀ t s s', diag s → diag s' → s ≤ s' → P.up t s ≤ P.up t s'

/-- The **merged recursion** (critic-311 item 2(c)): non-diagonal integral labels, plus the single
diagonal `kstar u`; base `#down(u)`. -/
def G (P : LabelSystem L V A) (M : DiagMerge P) : ℕ → ℕ → V → L → ℕ
  | 0, _, _, u => (down u).card
  | m + 1, t, v, u =>
      (∑ s ∈ (down u).filter (fun s => P.ok t v s && !M.diag s),
          G P M m (t + 1) (P.child t v s) (P.up t s)) +
        (if P.ok t v (M.kstar u) then
          G P M m (t + 1) (P.child t v (M.kstar u)) (P.up t (M.kstar u)) else 0)

omit [DecidableEq A] in
/-- The merged recursion is literally critic-310's implemented rule: sum over
`M(u) = down(u)` minus the diagonals other than `kstar u` (i.e. those with `k < min(u)`). -/
theorem G_succ_eq_mergeSet [DecidableEq L] (P : LabelSystem L V A) (M : DiagMerge P) (m t : ℕ) (v : V) (u : L) :
    G P M (m + 1) t v u =
      ∑ s ∈ (down u).filter (fun s => P.ok t v s && (!M.diag s || decide (s = M.kstar u))),
        G P M m (t + 1) (P.child t v s) (P.up t s) := by
  classical
  have hsplit : (down u).filter (fun s => P.ok t v s && (!M.diag s || decide (s = M.kstar u))) =
      (down u).filter (fun s => P.ok t v s && !M.diag s) ∪
        (if P.ok t v (M.kstar u) then {M.kstar u} else ∅) := by
    ext s
    simp only [mem_filter, mem_union, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq]
    constructor
    · rintro ⟨hs, hok, hd | rfl⟩
      · exact Or.inl ⟨hs, hok, hd⟩
      · right; simp [hok]
    · rintro (⟨hs, hok, hd⟩ | h)
      · exact ⟨hs, hok, Or.inl hd⟩
      · split_ifs at h with hk
        · rw [mem_singleton] at h; subst h
          exact ⟨mem_down.mpr (M.hk_le u), hk, Or.inr rfl⟩
        · simp at h
  have hdisj : Disjoint ((down u).filter (fun s => P.ok t v s && !M.diag s))
      (if P.ok t v (M.kstar u) then {M.kstar u} else ∅) := by
    split_ifs
    · rw [Finset.disjoint_singleton_right, mem_filter]
      intro ⟨_, h⟩
      have := M.hk_diag u
      simp_all
    · exact Finset.disjoint_empty_right _
  rw [hsplit, Finset.sum_union hdisj, G]
  congr 1
  split_ifs <;> simp

/-- **Merge soundness at every node** (critic-311 item 2(c)+(d)): the distinct-X₁ count is bounded
by the merged recursion; base `|Φ_0(v,u)| ≤ #down(u)`. n-dc86ec3265. -/
theorem card_Phi_le_G (P : LabelSystem L V A) (M : DiagMerge P) :
    ∀ m t v u, (Phi P m t v u).card ≤ G P M m t v u
  | 0, t, v, u => Finset.card_image_le.trans (Finset.card_filter_le _ _)
  | m + 1, t, v, u => by
    set F1 := (down u).filter (fun s => P.ok t v s && !M.diag s)
    set f := fun s => (Phi P m (t + 1) (P.child t v s) (P.up t s)).image (List.cons (P.x s))
    set S2 : Finset (List A) := if P.ok t v (M.kstar u) then
      (Phi P m (t + 1) (P.child t v (M.kstar u)) (P.up t (M.kstar u))).image
        (List.cons (P.x (M.kstar u))) else ∅
    have hsub : Phi P (m + 1) t v u ⊆ F1.biUnion f ∪ S2 := by
      intro w hw
      simp only [Phi, mem_biUnion, mem_filter, mem_image] at hw
      obtain ⟨s, ⟨hs, hok⟩, w', hw', rfl⟩ := hw
      by_cases hd : M.diag s
      · rw [Finset.mem_union]; right
        have hk := M.hk_diag u
        have hokk : P.ok t v (M.kstar u) = true := by rw [M.hok t v _ hk, ← M.hok t v s hd, hok]
        simp only [S2, hokk, ite_true, mem_image]
        refine ⟨w', ?_, by rw [M.hx s hd, M.hx _ hk]⟩
        rw [M.hchild t v _ hk]
        rw [M.hchild t v s hd] at hw'
        exact Phi_mono P m (t + 1) _ (M.hup t s _ hd hk (M.hk_max u s (mem_down.mp hs) hd)) hw'
      · rw [Finset.mem_union]; left
        simp only [mem_biUnion, F1, f, mem_filter, mem_image, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨s, ⟨hs, hok, by simpa using hd⟩, w', hw', rfl⟩
    have h1 : (F1.biUnion f).card ≤ ∑ s ∈ F1, G P M m (t + 1) (P.child t v s) (P.up t s) := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
      exact Finset.card_image_le.trans (card_Phi_le_G P M m _ _ _)
    have h2 : S2.card ≤ (if P.ok t v (M.kstar u) then
        G P M m (t + 1) (P.child t v (M.kstar u)) (P.up t (M.kstar u)) else 0) := by
      simp only [S2]
      split_ifs
      · exact Finset.card_image_le.trans (card_Phi_le_G P M m _ _ _)
      · simp
    calc (Phi P (m + 1) t v u).card ≤ (F1.biUnion f ∪ S2).card := Finset.card_le_card hsub
      _ ≤ (F1.biUnion f).card + S2.card := Finset.card_union_le _ _
      _ ≤ G P M (m + 1) t v u := by rw [G]; exact Nat.add_le_add h1 h2

omit [DecidableEq A] in
/-- **Lemma A form** (critic-311 item 2(e)): any `W` on residues `π : V → R` that dominates
`#down(u)` and is a supersolution of the merged recursion along `π` (e.g. the max over the lift `E`
of the merged operator, with all terms of one node sharing one state) bounds the merged count. -/
theorem lemmaA (P : LabelSystem L V A) (M : DiagMerge P) {R : Type*} (π : V → R)
    (W : ℕ → ℕ → R → L → ℕ)
    (hbase : ∀ t r u, (down u).card ≤ W 0 t r u)
    (hstep : ∀ m t v u,
      (∑ s ∈ (down u).filter (fun s => P.ok t v s && !M.diag s),
          W m (t + 1) (π (P.child t v s)) (P.up t s)) +
        (if P.ok t v (M.kstar u) then
          W m (t + 1) (π (P.child t v (M.kstar u))) (P.up t (M.kstar u)) else 0)
        ≤ W (m + 1) t (π v) u) :
    ∀ m t v u, G P M m t v u ≤ W m t (π v) u
  | 0, t, v, u => hbase t (π v) u
  | m + 1, t, v, u => by
    refine le_trans ?_ (hstep m t v u)
    rw [G]
    apply Nat.add_le_add
    · exact Finset.sum_le_sum fun s _ => lemmaA P M π W hbase hstep m _ _ _
    · split_ifs
      · exact lemmaA P M π W hbase hstep m _ _ _
      · exact le_rfl

/-- `|Φ| ≤ W` for a Lemma A supersolution. n-dc86ec3265, critic-311 item 2. -/
theorem card_Phi_le_W (P : LabelSystem L V A) (M : DiagMerge P) {R : Type*} (π : V → R)
    (W : ℕ → ℕ → R → L → ℕ)
    (hbase : ∀ t r u, (down u).card ≤ W 0 t r u)
    (hstep : ∀ m t v u,
      (∑ s ∈ (down u).filter (fun s => P.ok t v s && !M.diag s),
          W m (t + 1) (π (P.child t v s)) (P.up t s)) +
        (if P.ok t v (M.kstar u) then
          W m (t + 1) (π (P.child t v (M.kstar u))) (P.up t (M.kstar u)) else 0)
        ≤ W (m + 1) t (π v) u)
    (m t : ℕ) (v : V) (u : L) : (Phi P m t v u).card ≤ W m t (π v) u :=
  (card_Phi_le_G P M m t v u).trans (lemmaA P M π W hbase hstep m t v u)

/-- Unmerged prefix expansion of length `k` with leaf bound `B` (Lemma P′). -/
def prefixSum (P : LabelSystem L V A) (B : V → L → ℕ) : ℕ → ℕ → V → L → ℕ
  | 0, _, v, u => B v u
  | k + 1, t, v, u => ∑ s ∈ (down u).filter (fun s => P.ok t v s),
      prefixSum P B k (t + 1) (P.child t v s) (P.up t s)

/-- **Lemma P′** (critic-311 item 2(f)): `|Φ_{m+k}(t,v,u)|` is at most the sum over the full,
**unmerged** integral prefixes of length `k` of any bound `B` for `|Φ_m|` at time `t+k`
(e.g. `B = W m (t+k) ∘ π` from `card_Phi_le_W`). The prefixes are not merged, so the prefix
count is unchanged. -/
theorem lemmaP' (P : LabelSystem L V A) (m : ℕ) :
    ∀ k t (v : V) (u : L) (B : V → L → ℕ),
      (∀ v' u', (Phi P m (t + k) v' u').card ≤ B v' u') →
      (Phi P (m + k) t v u).card ≤ prefixSum P B k t v u
  | 0, t, v, u, B, hB => by simpa [prefixSum] using hB v u
  | k + 1, t, v, u, B, hB => by
    have hB' : ∀ v' u', (Phi P m (t + 1 + k) v' u').card ≤ B v' u' := by
      intro v' u'
      rw [show t + 1 + k = t + (k + 1) by omega]
      exact hB v' u'
    show (Phi P ((m + k) + 1) t v u).card ≤ _
    rw [Phi, prefixSum]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => ?_)
    exact Finset.card_image_le.trans (lemmaP' P m k (t + 1) _ _ B hB')

/-- Box union bound: `|∪_{v ∈ box} Φ(v,u)| ≤ Σ_{v ∈ box} |Φ(v,u)|`. -/
theorem box_union_le [DecidableEq V] (P : LabelSystem L V A) (m t : ℕ) (box : Finset V) (u : L) :
    (box.biUnion fun v => Phi P m t v u).card ≤ ∑ v ∈ box, (Phi P m t v u).card :=
  Finset.card_biUnion_le

end CollatzConjecture.ConvexThreeLevelMerge
