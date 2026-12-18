import Collatz.Community.Ledger.AdjSqrtRemainder
import Collatz.Community.Ledger.AdjSqrtCoreHelpers

/-!
# One dilation `x ↦ ⌊3^h x / 4^h⌋` preserves a finite-defect label off a small set

Label-blind step (S2) for the core of `collatz_of_adjChanges_sqrt_saving`
(part lean-15b24a1b4fab; paper route @anton n-221245c85d pp. 2, 4, 5).

Let `g : ℕ → Bool` satisfy `FinDefect g D₀`, and suppose every octave `[2^k, 2^(k+1))` with
`k ≥ k₁` contains at most `θ · 2^k` adjacent changes `g y ≠ g (y+1)`. Then, for
`0 < T ≤ h` with `3^(h+T) ≤ 4^h`, `k₁ ≤ h - T`, `0 < D` and `(D+1) · 4^h ≤ Z`,
`dilation_count` bounds

  `#{x < Z : g x ≠ g (3^h x / 4^h)}`
    `≤ (D₀+1) · 4^h + Z · (4 e^{-T²/h} + 40/√D + 24 θ (6T + (2T+1)(D+1)))`.

Mechanism. Write `x = 4^h m + r` with `r < 4^h` and `J = oddCount (2h) r`.
`finDefect_terras_divmod` gives `g x = g y` with `4^h y = 3^J x + rem (2h) r`
(`AdjSqrtRemainder.rem_spec`), so `y` lies within `rem/4^h + 1` above `⌊3^J x/4^h⌋`.
The levels `Q ℓ x = ⌊3^ℓ x / 4^h⌋` satisfy `Q (ℓ+1) x ∈ 3 Q ℓ x + {0,1,2}`, and
`FinDefect` gives `g v = g (2v)`, `g (2v+1) = g (3v+2)`, so consecutive levels carry the same
label unless one of `2v, 3v, 3v+1` is an adjacent change (`label_chain`).
Hence a disagreement forces `|J - h| ≥ T` (Hoeffding, `FairLowBits.concentration`),
`rem/4^h > D` (Markov, `AdjSqrtRemainder.card_rem_gt_le`), or an adjacent change at one of
the fixed dilations `c · Q ℓ x + e`. The last are counted through fibres
(`card_fibre_le`): the union bound runs over levels `ℓ`, not over pairs `(J, ℓ)`.

No property of `g` beyond `FinDefect` and the octave bound is used. This alone proves
neither `noNontrivialCycle` nor `noDivergentOrbit`.
-/

namespace CollatzConjecture.AdjSqrtDilation

open Finset Function CollatzConjecture.FairLowBits CollatzConjecture.AdjSqrtRemainder
  CollatzConjecture.AdjSqrtCore CollatzConjecture.AffineCriterion

/-- `y` is an adjacent change of `g`. -/
abbrev adj (g : ℕ → Bool) (y : ℕ) : Prop := g y ≠ g (y + 1)

/-- One of `2v, 3v, 3v+1` is an adjacent change of `g`. -/
abbrev Bad3 (g : ℕ → Bool) (v : ℕ) : Prop := adj g (2 * v) ∨ adj g (3 * v) ∨ adj g (3 * v + 1)

/-- Adjacent changes of `g` in `[a, b)`. -/
def adjCount (g : ℕ → Bool) (a b : ℕ) : ℕ :=
  ((Ico a b).filter (fun y => g y ≠ g (y + 1))).card

/-! ### Counting tools -/

/-- Fibres of `x ↦ A x / M` have at most `M / A + 2` points. -/
theorem card_fibre_le (A M q : ℕ) (hA : 0 < A) (hM : 0 < M) (s : Finset ℕ) :
    (s.filter (fun x => A * x / M = q)).card ≤ M / A + 2 := by
  have hsub : s.filter (fun x => A * x / M = q) ⊆ Icc (M * q / A) (M * q / A + M / A + 1) := by
    intro x hx
    rw [mem_filter] at hx
    obtain ⟨-, hxq⟩ := hx
    rw [mem_Icc]
    have h1 : M * q ≤ A * x := by
      rw [← hxq]; exact Nat.mul_div_le (A * x) M
    have h2 : A * x < M * (q + 1) := by
      rw [← hxq]; exact Nat.lt_mul_div_succ (A * x) hM
    constructor
    · exact Nat.div_le_of_le_mul h1
    · by_contra hlt
      push Not at hlt
      have e1 := Nat.div_add_mod (M * q) A
      have e2 := Nat.div_add_mod M A
      have m1 := Nat.mod_lt (M * q) hA
      have m2 := Nat.mod_lt M hA
      have h3 := Nat.mul_le_mul_left A hlt
      nlinarith
  calc (s.filter (fun x => A * x / M = q)).card
      ≤ (Icc (M * q / A) (M * q / A + M / A + 1)).card := card_le_card hsub
    _ = M / A + 2 := by
        rw [Nat.card_Icc]
        generalize M * q / A = a
        generalize M / A = b
        omega

/-- Residue classes: `#{x < Z : P (x % n)} ≤ (Z/n + 1) · #{r < n : P r}`. -/
theorem card_filter_mod_le (n Z : ℕ) (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P] :
    ((range Z).filter (fun x => P (x % n))).card ≤ (Z / n + 1) * ((range n).filter P).card := by
  apply card_le_mul_card_image_of_maps_to (f := fun x => x % n)
  · intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨Nat.mod_lt x hn, hx.2⟩
  · intro r _
    calc (((range Z).filter (fun x => P (x % n))).filter (fun x => x % n = r)).card
        ≤ (range (Z / n + 1)).card := by
          apply card_le_card_of_injOn (fun x => x / n)
          · intro x hx
            simp only [coe_filter, mem_filter, mem_range, Set.mem_setOf_eq, coe_range,
              Set.mem_Iio] at hx ⊢
            have := Nat.div_le_div_right (c := n) hx.1.1.le
            omega
          · intro x hx y hy hxy
            simp only [coe_filter, mem_filter, mem_range, Set.mem_setOf_eq] at hx hy hxy
            have ex := Nat.div_add_mod x n
            have ey := Nat.div_add_mod y n
            rw [hx.2, hxy] at ex
            rw [hy.2] at ey
            omega
      _ = Z / n + 1 := card_range _

/-- Adjacent changes above `2^k₁` grow at most like `2θ B`. -/
theorem adjCount_le {g : ℕ → Bool} {θ : ℝ} (hθ : 0 ≤ θ) {k₁ : ℕ}
    (hoct : ∀ k ≥ k₁, (adjCount g (2 ^ k) (2 ^ (k + 1)) : ℝ) ≤ θ * 2 ^ k) (B : ℕ) :
    (adjCount g (2 ^ k₁) B : ℝ) ≤ 2 * θ * B := by
  have hpow : ∀ n, (adjCount g (2 ^ k₁) (2 ^ (k₁ + n)) : ℝ) ≤ θ * 2 ^ (k₁ + n) := by
    intro n
    induction n with
    | zero => simp only [add_zero, adjCount, Ico_self, filter_empty, card_empty, Nat.cast_zero]; positivity
    | succ n ih =>
      have hsplit : adjCount g (2 ^ k₁) (2 ^ (k₁ + (n + 1)))
          ≤ adjCount g (2 ^ k₁) (2 ^ (k₁ + n)) + adjCount g (2 ^ (k₁ + n)) (2 ^ (k₁ + n + 1)) := by
        unfold adjCount
        rw [show k₁ + (n + 1) = k₁ + n + 1 by ring,
          ← Ico_union_Ico_eq_Ico (Nat.pow_le_pow_right (by norm_num) (by omega : k₁ ≤ k₁ + n))
            (Nat.pow_le_pow_right (by norm_num) (by omega : k₁ + n ≤ k₁ + n + 1)), filter_union]
        exact card_union_le _ _
      have h2 := hoct (k₁ + n) (by omega)
      calc (adjCount g (2 ^ k₁) (2 ^ (k₁ + (n + 1))) : ℝ)
          ≤ adjCount g (2 ^ k₁) (2 ^ (k₁ + n)) + adjCount g (2 ^ (k₁ + n)) (2 ^ (k₁ + n + 1)) := by
            exact_mod_cast hsplit
        _ ≤ θ * 2 ^ (k₁ + n) + θ * 2 ^ (k₁ + n) := add_le_add ih h2
        _ = θ * 2 ^ (k₁ + (n + 1)) := by ring
  rcases Nat.eq_zero_or_pos B with hB | hB
  · subst hB
    simp only [adjCount, Ico_eq_empty_of_le (Nat.zero_le _), filter_empty, card_empty,
      Nat.cast_zero, mul_zero, le_refl]
  · obtain ⟨K, hK1, hK2⟩ : ∃ K, B < 2 ^ K ∧ 2 ^ K ≤ 2 * B := by
      refine ⟨Nat.log 2 B + 1, Nat.lt_pow_succ_log_self (by norm_num) B, ?_⟩
      have := Nat.pow_log_le_self 2 (by omega : B ≠ 0)
      rw [pow_succ]; omega
    by_cases hK : K ≤ k₁
    · have h0 : adjCount g (2 ^ k₁) B = 0 := by
        unfold adjCount
        rw [Ico_eq_empty_of_le (hK1.le.trans (Nat.pow_le_pow_right (by norm_num) hK))]
        simp
      rw [h0, Nat.cast_zero]; positivity
    · push Not at hK
      obtain ⟨n, hn⟩ : ∃ n, K = k₁ + n := ⟨K - k₁, by omega⟩
      have hmono : adjCount g (2 ^ k₁) B ≤ adjCount g (2 ^ k₁) (2 ^ (k₁ + n)) := by
        unfold adjCount
        exact card_le_card (filter_subset_filter _ (Ico_subset_Ico_right (by rw [← hn]; omega)))
      have hK2' : (2 : ℝ) ^ (k₁ + n) ≤ 2 * B := by rw [← hn]; exact_mod_cast hK2
      calc (adjCount g (2 ^ k₁) B : ℝ) ≤ adjCount g (2 ^ k₁) (2 ^ (k₁ + n)) := by exact_mod_cast hmono
        _ ≤ θ * 2 ^ (k₁ + n) := hpow n
        _ ≤ θ * (2 * B) := mul_le_mul_of_nonneg_left hK2' hθ
        _ = 2 * θ * B := by ring

/-! ### Labels along the levels `3^ℓ x / 4^h` -/

theorem div_mul_three_bounds (a M : ℕ) (hM : 0 < M) :
    3 * (a / M) ≤ 3 * a / M ∧ 3 * a / M ≤ 3 * (a / M) + 2 := by
  constructor
  · exact Nat.mul_div_le_mul_div_assoc 3 a M
  · have h := Nat.lt_mul_div_succ a hM
    have h' : 3 * a < M * (3 * (a / M) + 3) := by nlinarith
    have := Nat.div_lt_of_lt_mul h'
    omega

/-- One level step: if `g (3v+e) ≠ g v` with `e ≤ 2`, one of `2v, 3v, 3v+1` is an adjacent
change. -/
theorem label_step {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀) {v e : ℕ} (he : e ≤ 2)
    (hv : D₀ ≤ 2 * v) (hne : g (3 * v + e) ≠ g v) : Bad3 g v := by
  have h1 := finDefect_even hg hv
  have h2 := finDefect_odd hg (by omega : D₀ ≤ 2 * v + 1)
  by_contra hcon
  simp only [Bad3, adj, not_or, not_not] at hcon
  obtain ⟨a1, a2, a3⟩ := hcon
  have e32 : 3 * v + 1 + 1 = 3 * v + 2 := by ring
  rw [e32] at a3
  apply hne
  interval_cases e
  · rw [add_zero, a2, a3, h2, ← a1, ← h1]
  · rw [a3, h2, ← a1, ← h1]
  · rw [h2, ← a1, ← h1]

/-- Along the levels `3^ℓ x / 4^h`, if no level in `[a, b)` is bad, the labels at levels `a`
and `b` agree. -/
theorem label_chain {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀) (h x a : ℕ)
    (hx : D₀ ≤ 2 * (x / 4 ^ h)) :
    ∀ b, a ≤ b → (∀ ℓ ∈ Ico a b, ¬ Bad3 g (3 ^ ℓ * x / 4 ^ h)) →
      g (3 ^ a * x / 4 ^ h) = g (3 ^ b * x / 4 ^ h) := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; rfl
  | succ b hab ih =>
    intro hgood
    rw [ih (fun ℓ hℓ => hgood ℓ (by simp only [mem_Ico] at hℓ ⊢; omega))]
    by_contra hne
    have hv2 : D₀ ≤ 2 * (3 ^ b * x / 4 ^ h) := by
      have : x / 4 ^ h ≤ 3 ^ b * x / 4 ^ h :=
        Nat.div_le_div_right (Nat.le_mul_of_pos_left x (by positivity))
      omega
    have hw : 3 ^ (b + 1) * x / 4 ^ h = 3 * (3 ^ b * x) / 4 ^ h := by
      rw [pow_succ, mul_comm (3 ^ b) 3, mul_assoc]
    obtain ⟨lo, hi⟩ := div_mul_three_bounds (3 ^ b * x) (4 ^ h) (by positivity)
    have key : g (3 * (3 ^ b * x / 4 ^ h) + (3 ^ (b + 1) * x / 4 ^ h - 3 * (3 ^ b * x / 4 ^ h)))
        ≠ g (3 ^ b * x / 4 ^ h) := by
      rw [show 3 * (3 ^ b * x / 4 ^ h) + (3 ^ (b + 1) * x / 4 ^ h - 3 * (3 ^ b * x / 4 ^ h))
        = 3 ^ (b + 1) * x / 4 ^ h by omega]
      exact fun h' => hne h'.symm
    exact hgood b (by simp only [mem_Ico]; omega) (label_step hg (by omega) hv2 key)

theorem two_pow_two_mul (h : ℕ) : (2 : ℕ) ^ (2 * h) = 4 ^ h := by
  rw [pow_mul]; norm_num

/-- Terras top: above the defect bound, `g x = g y` for some `y` within `rem/4^h + 1` above
`3^J x / 4^h`, `J = oddCount (2h) (x % 4^h)`. -/
theorem label_top {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀) (h x : ℕ)
    (hx : D₀ ≤ x / 4 ^ h) :
    ∃ y, g x = g y ∧ 3 ^ oddCount (2 * h) (x % 4 ^ h) * x / 4 ^ h ≤ y ∧
      y ≤ 3 ^ oddCount (2 * h) (x % 4 ^ h) * x / 4 ^ h + rem (2 * h) (x % 4 ^ h) / 4 ^ h + 1 := by
  have h4 := two_pow_two_mul h
  have hpos : 0 < 4 ^ h := by positivity
  have ht := finDefect_terras_divmod hg (2 * h) x (by rw [h4]; exact hx)
  rw [h4] at ht
  refine ⟨_, ht, ?_⟩
  have hs := rem_spec (2 * h) (x % 4 ^ h)
  rw [h4] at hs
  have hx' := Nat.div_add_mod x (4 ^ h)
  have key : 3 ^ oddCount (2 * h) (x % 4 ^ h) * x + rem (2 * h) (x % 4 ^ h)
      = (3 ^ oddCount (2 * h) (x % 4 ^ h) * (x / 4 ^ h) + shortcutStep^[2 * h] (x % 4 ^ h))
        * 4 ^ h := by
    calc 3 ^ oddCount (2 * h) (x % 4 ^ h) * x + rem (2 * h) (x % 4 ^ h)
        = 3 ^ oddCount (2 * h) (x % 4 ^ h) * (4 ^ h * (x / 4 ^ h) + x % 4 ^ h)
          + rem (2 * h) (x % 4 ^ h) := by rw [hx']
      _ = 3 ^ oddCount (2 * h) (x % 4 ^ h) * (4 ^ h * (x / 4 ^ h))
          + (3 ^ oddCount (2 * h) (x % 4 ^ h) * (x % 4 ^ h) + rem (2 * h) (x % 4 ^ h)) := by ring
      _ = 3 ^ oddCount (2 * h) (x % 4 ^ h) * (4 ^ h * (x / 4 ^ h))
          + 4 ^ h * shortcutStep^[2 * h] (x % 4 ^ h) := by rw [hs]
      _ = _ := by ring
  have hy := Nat.div_eq_of_eq_mul_left hpos key
  rw [← hy, Nat.add_div hpos]
  constructor
  · exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · split_ifs
    · exact le_refl _
    · exact Nat.add_le_add_left (Nat.zero_le 1) _

/-- The four ways a disagreement `g x ≠ g (3^h x / 4^h)` can arise. -/
theorem bad_cases {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀) (h T D x : ℕ)
    (hT : T ≤ h) (hx : D₀ ≤ x / 4 ^ h) (hne : g x ≠ g (3 ^ h * x / 4 ^ h)) :
    (T : ℝ) ≤ |(oddCount (2 * h) (x % 4 ^ h) : ℝ) - ((2 * h : ℕ) : ℝ) / 2| ∨
    (D : ℝ) < R (2 * h) (x % 4 ^ h) ∨
    (∃ ℓ ∈ Ico (h - T) (h + T), Bad3 g (3 ^ ℓ * x / 4 ^ h)) ∨
    (∃ J ∈ Icc (h - T) (h + T), ∃ e ∈ range (D + 1), adj g (1 * (3 ^ J * x / 4 ^ h) + e)) := by
  by_contra hcon
  simp only [not_or, not_le, not_lt, not_exists, not_and] at hcon
  obtain ⟨c1, c2, c3, c4⟩ := hcon
  set J := oddCount (2 * h) (x % 4 ^ h) with hJ
  have hpos : 0 < 4 ^ h := by positivity
  have hh : ((2 * h : ℕ) : ℝ) / 2 = h := by push_cast; ring
  rw [hh] at c1
  obtain ⟨c1a, c1b⟩ := abs_lt.mp c1
  have hJ1 : J < h + T := by
    have : (J : ℝ) < h + T := by linarith
    exact_mod_cast this
  have hJ2 : h < J + T := by
    have : (h : ℝ) < J + T := by linarith
    exact_mod_cast this
  -- the remainder is at most `D · 4^h`
  have hrem : rem (2 * h) (x % 4 ^ h) / 4 ^ h ≤ D := by
    apply Nat.div_le_of_le_mul
    have : (rem (2 * h) (x % 4 ^ h) : ℝ) ≤ D * 2 ^ (2 * h) := by
      unfold R at c2
      rwa [div_le_iff₀ (by positivity)] at c2
    have h4 : ((2 : ℝ) ^ (2 * h)) = ((4 ^ h : ℕ) : ℝ) := by
      rw [← two_pow_two_mul]; push_cast; ring
    rw [h4] at this
    have : rem (2 * h) (x % 4 ^ h) ≤ D * 4 ^ h := by exact_mod_cast this
    linarith
  obtain ⟨y, hgy, hy1, hy2⟩ := label_top hg h x hx
  rw [← hJ] at hy1 hy2
  have hx2 : D₀ ≤ 2 * (x / 4 ^ h) := by omega
  by_cases hyJ : g y = g (3 ^ J * x / 4 ^ h)
  · apply hne
    rw [hgy, hyJ]
    rcases le_total J h with hle | hle
    · exact label_chain hg h x J hx2 h hle (fun ℓ hℓ hb => by
        obtain ⟨n1, n2, n3⟩ := c3 ℓ (by simp only [mem_Ico] at hℓ ⊢; omega)
        rcases hb with hb | hb | hb <;> contradiction)
    · exact (label_chain hg h x h hx2 J hle (fun ℓ hℓ hb => by
        obtain ⟨n1, n2, n3⟩ := c3 ℓ (by simp only [mem_Ico] at hℓ ⊢; omega)
        rcases hb with hb | hb | hb <;> contradiction)).symm
  · obtain ⟨j, hj, hjadj⟩ := exists_adj_change g (3 ^ J * x / 4 ^ h)
      (y - 3 ^ J * x / 4 ^ h) (by
        rw [Nat.add_sub_cancel' hy1]; exact fun h' => hyJ h'.symm)
    exact c4 J (by simp only [mem_Icc]; omega) j (by simp only [mem_range]; omega)
      (by simpa only [one_mul] using hjadj)

/-- One fixed dilation event `adj g (c · (3^ℓ x / 4^h) + e)` above `Z₀` occurs for at most
`24 θ Z` points `x < Z`. -/
theorem event_le {g : ℕ → Bool} {θ : ℝ} (hθ : 0 ≤ θ) {k₁ : ℕ}
    (hoct : ∀ k ≥ k₁, (adjCount g (2 ^ k) (2 ^ (k + 1)) : ℝ) ≤ θ * 2 ^ k)
    (h ℓ c e Z Z₀ D : ℕ) (hc1 : 1 ≤ c) (hc3 : c ≤ 3) (he : e ≤ D) (hℓ : 3 ^ ℓ ≤ 4 ^ h)
    (hZ : (D + 1) * 4 ^ h ≤ Z) (hlo : 2 ^ k₁ ≤ 3 ^ ℓ * Z₀ / 4 ^ h) :
    ((((range Z).filter (fun x => Z₀ ≤ x)).filter
      (fun x => adj g (c * (3 ^ ℓ * x / 4 ^ h) + e))).card : ℝ) ≤ 24 * θ * Z := by
  have hpos : 0 < 4 ^ h := by positivity
  have h3pos : 0 < 3 ^ ℓ := by positivity
  set B := c * (3 ^ ℓ * Z / 4 ^ h) + e + 1 with hB
  have hcount : (((range Z).filter (fun x => Z₀ ≤ x)).filter
      (fun x => adj g (c * (3 ^ ℓ * x / 4 ^ h) + e))).card
      ≤ (4 ^ h / 3 ^ ℓ + 2) * adjCount g (2 ^ k₁) B := by
    unfold adjCount
    apply card_le_mul_card_image_of_maps_to (f := fun x => c * (3 ^ ℓ * x / 4 ^ h) + e)
    · intro x hx
      simp only [mem_filter, mem_range, mem_Ico] at hx ⊢
      obtain ⟨⟨hxZ, hxZ₀⟩, hadj⟩ := hx
      refine ⟨⟨?_, ?_⟩, hadj⟩
      · have : 3 ^ ℓ * Z₀ / 4 ^ h ≤ 3 ^ ℓ * x / 4 ^ h :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hxZ₀)
        have := Nat.le_mul_of_pos_left (3 ^ ℓ * x / 4 ^ h) (by omega : 0 < c)
        omega
      · have : 3 ^ ℓ * x / 4 ^ h ≤ 3 ^ ℓ * Z / 4 ^ h :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ hxZ.le)
        have := Nat.mul_le_mul_left c this
        omega
    · intro y _
      calc ((((range Z).filter (fun x => Z₀ ≤ x)).filter
            (fun x => adj g (c * (3 ^ ℓ * x / 4 ^ h) + e))).filter
            (fun x => c * (3 ^ ℓ * x / 4 ^ h) + e = y)).card
          ≤ ((((range Z).filter (fun x => Z₀ ≤ x)).filter
            (fun x => adj g (c * (3 ^ ℓ * x / 4 ^ h) + e))).filter
            (fun x => 3 ^ ℓ * x / 4 ^ h = (y - e) / c)).card := by
            apply card_le_card
            intro x hx
            simp only [mem_filter] at hx ⊢
            refine ⟨hx.1, ?_⟩
            rw [← hx.2, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega)]
        _ ≤ 4 ^ h / 3 ^ ℓ + 2 := card_fibre_le _ _ _ h3pos hpos _
  have hnat : (4 ^ h / 3 ^ ℓ + 2) * B ≤ 12 * Z := by
    have ha : 4 ^ h / 3 ^ ℓ * 3 ^ ℓ ≤ 4 ^ h := Nat.div_mul_le_self _ _
    have hb : 3 ^ ℓ * Z / 4 ^ h * 4 ^ h ≤ 3 ^ ℓ * Z := Nat.div_mul_le_self _ _
    have ha4 : 4 ^ h / 3 ^ ℓ ≤ 4 ^ h := Nat.div_le_self _ _
    have hab : 4 ^ h / 3 ^ ℓ * (3 ^ ℓ * Z / 4 ^ h) ≤ Z := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc 4 ^ h / 3 ^ ℓ * (3 ^ ℓ * Z / 4 ^ h) * 4 ^ h
          = 4 ^ h / 3 ^ ℓ * (3 ^ ℓ * Z / 4 ^ h * 4 ^ h) := by ring
        _ ≤ 4 ^ h / 3 ^ ℓ * (3 ^ ℓ * Z) := Nat.mul_le_mul_left _ hb
        _ = 4 ^ h / 3 ^ ℓ * 3 ^ ℓ * Z := by ring
        _ ≤ 4 ^ h * Z := Nat.mul_le_mul_right _ ha
        _ = Z * 4 ^ h := by ring
    have hbZ : 3 ^ ℓ * Z / 4 ^ h ≤ Z := by
      apply Nat.le_of_mul_le_mul_right _ hpos
      calc 3 ^ ℓ * Z / 4 ^ h * 4 ^ h ≤ 3 ^ ℓ * Z := hb
        _ ≤ 4 ^ h * Z := Nat.mul_le_mul_right _ hℓ
        _ = Z * 4 ^ h := by ring
    have h1 : c * (4 ^ h / 3 ^ ℓ * (3 ^ ℓ * Z / 4 ^ h)) ≤ 3 * Z := Nat.mul_le_mul hc3 hab
    have h2 : 2 * c * (3 ^ ℓ * Z / 4 ^ h) ≤ 2 * 3 * Z :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc3) hbZ
    have h3 : (4 ^ h / 3 ^ ℓ + 2) * (e + 1) ≤ (3 * 4 ^ h) * (D + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    calc (4 ^ h / 3 ^ ℓ + 2) * B
        = c * (4 ^ h / 3 ^ ℓ * (3 ^ ℓ * Z / 4 ^ h)) + 2 * c * (3 ^ ℓ * Z / 4 ^ h)
          + (4 ^ h / 3 ^ ℓ + 2) * (e + 1) := by rw [hB]; ring
      _ ≤ 3 * Z + 2 * 3 * Z + (3 * 4 ^ h) * (D + 1) := add_le_add (add_le_add h1 h2) h3
      _ ≤ 12 * Z := by nlinarith
  have hadjB := adjCount_le hθ hoct B
  calc ((((range Z).filter (fun x => Z₀ ≤ x)).filter
        (fun x => adj g (c * (3 ^ ℓ * x / 4 ^ h) + e))).card : ℝ)
      ≤ ((4 ^ h / 3 ^ ℓ + 2 : ℕ) : ℝ) * (adjCount g (2 ^ k₁) B : ℝ) := by exact_mod_cast hcount
    _ ≤ ((4 ^ h / 3 ^ ℓ + 2 : ℕ) : ℝ) * (2 * θ * B) :=
        mul_le_mul_of_nonneg_left hadjB (by positivity)
    _ = 2 * θ * (((4 ^ h / 3 ^ ℓ + 2) * B : ℕ) : ℝ) := by push_cast; ring
    _ ≤ 2 * θ * ((12 * Z : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast hnat
    _ = 24 * θ * Z := by push_cast; ring

/-- **One dilation.** For a finite-defect label with at most `θ · 2^k` adjacent changes in each
octave `k ≥ k₁`, the dilation `x ↦ 3^h x / 4^h` changes the label at few points below `Z`. -/
theorem dilation_count {g : ℕ → Bool} {D₀ : ℕ} (hg : FinDefect g D₀) {θ : ℝ} (hθ : 0 ≤ θ)
    {k₁ : ℕ} (hoct : ∀ k ≥ k₁, (adjCount g (2 ^ k) (2 ^ (k + 1)) : ℝ) ≤ θ * 2 ^ k)
    (h T D Z : ℕ) (hT0 : 0 < T) (hT : T ≤ h) (h34 : 3 ^ (h + T) ≤ 4 ^ h) (hk : k₁ ≤ h - T)
    (hD : 0 < D) (hZ : (D + 1) * 4 ^ h ≤ Z) :
    (((range Z).filter (fun x => g x ≠ g (3 ^ h * x / 4 ^ h))).card : ℝ)
      ≤ (D₀ + 1) * 4 ^ h + Z * (4 * Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ))
          + 40 / Real.sqrt D + 24 * θ * (6 * T + (2 * T + 1) * (D + 1))) := by
  have hpos : 0 < 4 ^ h := by positivity
  set Z₀ := (D₀ + 1) * 4 ^ h with hZ₀
  set S := (range Z).filter (fun x => Z₀ ≤ x) with hS
  set U0 := (range Z).filter (fun x => x < Z₀) with hU0
  set U1 := (range Z).filter
    (fun x => (T : ℝ) ≤ |(oddCount (2 * h) (x % 4 ^ h) : ℝ) - ((2 * h : ℕ) : ℝ) / 2|) with hU1
  set U2 := (range Z).filter (fun x => (D : ℝ) < R (2 * h) (x % 4 ^ h)) with hU2
  set U3 := (Ico (h - T) (h + T)).biUnion
    (fun ℓ => S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))) with hU3
  set U4 := (Icc (h - T) (h + T)).biUnion (fun J => (range (D + 1)).biUnion
      (fun e => S.filter (fun x => adj g (1 * (3 ^ J * x / 4 ^ h) + e)))) with hU4
  have hsub : (range Z).filter (fun x => g x ≠ g (3 ^ h * x / 4 ^ h))
      ⊆ U0 ∪ U1 ∪ U2 ∪ U3 ∪ U4 := by
    intro x hx
    rw [mem_filter] at hx
    by_cases hxZ : x < Z₀
    · simp only [mem_union]
      left; left; left; left
      exact mem_filter.mpr ⟨hx.1, hxZ⟩
    · push Not at hxZ
      have hxd : D₀ ≤ x / 4 ^ h := by
        rw [Nat.le_div_iff_mul_le hpos]
        calc D₀ * 4 ^ h ≤ (D₀ + 1) * 4 ^ h := Nat.mul_le_mul_right _ (Nat.le_succ _)
          _ ≤ x := hxZ
      have hxS : x ∈ S := mem_filter.mpr ⟨hx.1, hxZ⟩
      simp only [mem_union]
      rcases bad_cases hg h T D x hT hxd hx.2 with h1 | h2 | ⟨ℓ, hℓ, hb⟩ | ⟨J, hJ, e, he, ha⟩
      · left; left; left; right; exact mem_filter.mpr ⟨hx.1, h1⟩
      · left; left; right; exact mem_filter.mpr ⟨hx.1, h2⟩
      · left; right; exact mem_biUnion.mpr ⟨ℓ, hℓ, mem_filter.mpr ⟨hxS, hb⟩⟩
      · right
        exact mem_biUnion.mpr ⟨J, hJ, mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hxS, ha⟩⟩⟩
  -- the pieces
  have hZ4 : 4 ^ h ≤ Z := le_trans (by nlinarith) hZ
  have hres : ((Z / 4 ^ h + 1 : ℕ) : ℝ) * (4 : ℝ) ^ h ≤ 2 * Z := by
    have : (Z / 4 ^ h + 1) * 4 ^ h ≤ 2 * Z := by
      have := Nat.div_mul_le_self Z (4 ^ h)
      nlinarith
    exact_mod_cast this
  have h4 := two_pow_two_mul h
  have h4r : (2 : ℝ) ^ (2 * h) = 4 ^ h := by rw [pow_mul]; norm_num
  have b0 : (U0.card : ℝ) ≤ Z₀ := by
    have : U0.card ≤ Z₀ := by
      calc U0.card ≤ (range Z₀).card := by
            apply card_le_card
            intro x hx
            simp only [hU0, mem_filter, mem_range] at hx ⊢
            exact hx.2
        _ = Z₀ := card_range _
    exact_mod_cast this
  have b1 : (U1.card : ℝ) ≤ Z * (4 * Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ))) := by
    have hc := card_filter_mod_le (4 ^ h) Z hpos
      (fun r => (T : ℝ) ≤ |(oddCount (2 * h) r : ℝ) - ((2 * h : ℕ) : ℝ) / 2|)
    have conc := concentration (2 * h) (T : ℝ) (by exact_mod_cast hT0)
    rw [h4, h4r] at conc
    have hexp : 0 ≤ Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ)) := (Real.exp_pos _).le
    calc (U1.card : ℝ) ≤ ((Z / 4 ^ h + 1 : ℕ) : ℝ) * ((range (4 ^ h)).filter
          (fun r => (T : ℝ) ≤ |(oddCount (2 * h) r : ℝ) - ((2 * h : ℕ) : ℝ) / 2|)).card := by
          exact_mod_cast hc
      _ ≤ ((Z / 4 ^ h + 1 : ℕ) : ℝ) * (2 * (4 : ℝ) ^ h *
            Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left conc (by positivity)
      _ = 2 * (((Z / 4 ^ h + 1 : ℕ) : ℝ) * (4 : ℝ) ^ h) *
            Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ)) := by ring
      _ ≤ 2 * (2 * Z) * Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ)) := by gcongr
      _ = Z * (4 * Real.exp (-2 * (T : ℝ) ^ 2 / ((2 * h : ℕ) : ℝ))) := by ring
  have b2 : (U2.card : ℝ) ≤ Z * (40 / Real.sqrt D) := by
    have hc := card_filter_mod_le (4 ^ h) Z hpos (fun r => (D : ℝ) < R (2 * h) r)
    have mk := card_rem_gt_le (2 * h) (D := (D : ℝ)) (by exact_mod_cast hD)
    rw [h4, h4r] at mk
    have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    calc (U2.card : ℝ) ≤ ((Z / 4 ^ h + 1 : ℕ) : ℝ) *
          ((range (4 ^ h)).filter (fun r => (D : ℝ) < R (2 * h) r)).card := by
          exact_mod_cast hc
      _ ≤ ((Z / 4 ^ h + 1 : ℕ) : ℝ) * (20 * (4 : ℝ) ^ h / Real.sqrt D) :=
          mul_le_mul_of_nonneg_left mk (by positivity)
      _ = 20 * (((Z / 4 ^ h + 1 : ℕ) : ℝ) * (4 : ℝ) ^ h) / Real.sqrt D := by ring
      _ ≤ 20 * (2 * Z) / Real.sqrt D := by gcongr
      _ = Z * (40 / Real.sqrt D) := by ring
  have hlo : ∀ ℓ, h - T ≤ ℓ → 2 ^ k₁ ≤ 3 ^ ℓ * Z₀ / 4 ^ h := by
    intro ℓ hℓ
    rw [hZ₀, show 3 ^ ℓ * ((D₀ + 1) * 4 ^ h) = 3 ^ ℓ * (D₀ + 1) * 4 ^ h by ring,
      Nat.mul_div_cancel _ hpos]
    calc 2 ^ k₁ ≤ 2 ^ (h - T) := Nat.pow_le_pow_right (by norm_num) hk
      _ ≤ 3 ^ (h - T) := Nat.pow_le_pow_left (by norm_num) _
      _ ≤ 3 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ
      _ ≤ 3 ^ ℓ * (D₀ + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hℓ34 : ∀ ℓ, ℓ ≤ h + T → 3 ^ ℓ ≤ 4 ^ h := fun ℓ hℓ =>
    le_trans (Nat.pow_le_pow_right (by norm_num) hℓ) h34
  have b3 : (U3.card : ℝ) ≤ (2 * T) * (3 * (24 * θ * Z)) := by
    have hcard : (Ico (h - T) (h + T)).card = 2 * T := by rw [Nat.card_Ico]; omega
    have hU : U3.card ≤ ∑ ℓ ∈ Ico (h - T) (h + T),
        (S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))).card := card_biUnion_le
    have hterm : ∀ ℓ ∈ Ico (h - T) (h + T),
        ((S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))).card : ℝ) ≤ 3 * (24 * θ * Z) := by
      intro ℓ hℓ
      rw [mem_Ico] at hℓ
      have e1 := event_le hθ hoct h ℓ 2 0 Z Z₀ D (by norm_num) (by norm_num) (Nat.zero_le _)
        (hℓ34 ℓ (by omega)) hZ (hlo ℓ hℓ.1)
      have e2 := event_le hθ hoct h ℓ 3 0 Z Z₀ D (by norm_num) (by norm_num) (Nat.zero_le _)
        (hℓ34 ℓ (by omega)) hZ (hlo ℓ hℓ.1)
      have e3 := event_le hθ hoct h ℓ 3 1 Z Z₀ D (by norm_num) (by norm_num) (by omega)
        (hℓ34 ℓ (by omega)) hZ (hlo ℓ hℓ.1)
      have hsub3 : S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))
          ⊆ (S.filter (fun x => adj g (2 * (3 ^ ℓ * x / 4 ^ h) + 0)) ∪
            S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 0))) ∪
            S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 1)) := by
        intro x hx
        simp only [mem_filter, mem_union, add_zero] at hx ⊢
        rcases hx.2 with h1 | h1 | h1
        · left; left; exact ⟨hx.1, h1⟩
        · left; right; exact ⟨hx.1, h1⟩
        · right; exact ⟨hx.1, h1⟩
      have := card_le_card hsub3
      have hu : ((S.filter (fun x => adj g (2 * (3 ^ ℓ * x / 4 ^ h) + 0)) ∪
            S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 0))) ∪
            S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 1))).card
          ≤ (S.filter (fun x => adj g (2 * (3 ^ ℓ * x / 4 ^ h) + 0))).card +
            (S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 0))).card +
            (S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 1))).card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have : ((S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))).card : ℝ)
          ≤ (S.filter (fun x => adj g (2 * (3 ^ ℓ * x / 4 ^ h) + 0))).card +
            (S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 0))).card +
            (S.filter (fun x => adj g (3 * (3 ^ ℓ * x / 4 ^ h) + 1))).card := by
        exact_mod_cast this.trans hu
      linarith
    calc (U3.card : ℝ) ≤ ∑ ℓ ∈ Ico (h - T) (h + T),
          ((S.filter (fun x => Bad3 g (3 ^ ℓ * x / 4 ^ h))).card : ℝ) := by exact_mod_cast hU
      _ ≤ ∑ _ℓ ∈ Ico (h - T) (h + T), 3 * (24 * θ * Z) := sum_le_sum hterm
      _ = (2 * T) * (3 * (24 * θ * Z)) := by
          rw [sum_const, hcard, nsmul_eq_mul]; push_cast; ring
  have b4 : (U4.card : ℝ) ≤ (2 * T + 1) * ((D + 1) * (24 * θ * Z)) := by
    have hcard : (Icc (h - T) (h + T)).card = 2 * T + 1 := by rw [Nat.card_Icc]; omega
    have hU : U4.card ≤ ∑ J ∈ Icc (h - T) (h + T), ∑ e ∈ range (D + 1),
        (S.filter (fun x => adj g (1 * (3 ^ J * x / 4 ^ h) + e))).card :=
      card_biUnion_le.trans (sum_le_sum (fun J _ => card_biUnion_le))
    have hterm : ∀ J ∈ Icc (h - T) (h + T), ∀ e ∈ range (D + 1),
        ((S.filter (fun x => adj g (1 * (3 ^ J * x / 4 ^ h) + e))).card : ℝ) ≤ 24 * θ * Z := by
      intro J hJ e he
      rw [mem_Icc] at hJ
      rw [mem_range] at he
      exact event_le hθ hoct h J 1 e Z Z₀ D le_rfl (by norm_num) (by omega)
        (hℓ34 J hJ.2) hZ (hlo J hJ.1)
    calc (U4.card : ℝ) ≤ ∑ J ∈ Icc (h - T) (h + T), ∑ e ∈ range (D + 1),
          ((S.filter (fun x => adj g (1 * (3 ^ J * x / 4 ^ h) + e))).card : ℝ) := by
          exact_mod_cast hU
      _ ≤ ∑ _J ∈ Icc (h - T) (h + T), ∑ _e ∈ range (D + 1), 24 * θ * Z :=
          sum_le_sum (fun J hJ => sum_le_sum (fun e he => hterm J hJ e he))
      _ = (2 * T + 1) * ((D + 1) * (24 * θ * Z)) := by
          rw [sum_const, sum_const, hcard, card_range, nsmul_eq_mul, nsmul_eq_mul]; push_cast; ring
  have htot := card_le_card hsub
  have hun : (U0 ∪ U1 ∪ U2 ∪ U3 ∪ U4).card ≤
      U0.card + U1.card + U2.card + U3.card + U4.card := by
    calc (U0 ∪ U1 ∪ U2 ∪ U3 ∪ U4).card ≤ (U0 ∪ U1 ∪ U2 ∪ U3).card + U4.card := card_union_le _ _
      _ ≤ (U0 ∪ U1 ∪ U2).card + U3.card + U4.card := by
          gcongr; exact card_union_le _ _
      _ ≤ (U0 ∪ U1).card + U2.card + U3.card + U4.card := by
          gcongr; exact card_union_le _ _
      _ ≤ U0.card + U1.card + U2.card + U3.card + U4.card := by
          gcongr; exact card_union_le _ _
  have hreal : (((range Z).filter (fun x => g x ≠ g (3 ^ h * x / 4 ^ h))).card : ℝ) ≤
      U0.card + U1.card + U2.card + U3.card + U4.card := by exact_mod_cast htot.trans hun
  have hZ₀r : (Z₀ : ℝ) = (D₀ + 1) * 4 ^ h := by rw [hZ₀]; push_cast; ring
  rw [hZ₀r] at b0
  nlinarith [b0, b1, b2, b3, b4]

#print axioms card_fibre_le
#print axioms adjCount_le
#print axioms label_chain
#print axioms label_top
#print axioms bad_cases
#print axioms event_le
#print axioms dilation_count

end CollatzConjecture.AdjSqrtDilation
