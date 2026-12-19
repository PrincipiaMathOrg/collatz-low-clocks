import Mathlib

/-! # Block-affine, deficit and product identities for closed Collatz words

Part lean-28a7b5c13476, from findings n-c320e555a9 (@tcejvan19). This file adds the items not in
@svenullrich's `OddRunValuation`, `EqualExponentRun`, `OddEvenBlockStep`: several drops in one
block, with the explicit constant `F`.

`Path bs y y'` is the odd-to-odd relation along the exponent list `bs`: each step is
`2 ^ b * z = 3 * y + 1`. Everything is over `ℤ`; no parity or positivity of the states is used.
`F (b :: bs) = 3 ^ bs.length * (2 ^ (b - 1) - 1) + 2 ^ b * F bs`, which is the note's
`∑ j, 3 ^ (t - j) * 2 ^ P (j - 1) * (2 ^ (b j - 1) - 1)`.

* `path_affine`: `2 ^ bs.sum * (y' + 1) = 3 ^ bs.length * (y + 1) + 2 * F bs`.
* `block_affine`: for `L` ones then drops `ds`,
  `2 ^ (L + ds.sum) * (y' + 1) = 3 ^ (L + ds.length) * (y + 1) + 2 ^ (L + 1) * F ds`,
  i.e. `u' = (3 ^ k / 2 ^ s) * u + F / 2 ^ (B - 1)` with `u = y + 1`.
* `Def bs = 2 ^ bs.sum - 3 ^ bs.length - F bs`; `def_nonneg`, `def_eq_zero_iff` (drops `≥ 2`:
  `Def ≥ 0`, and `Def = 0` exactly when every drop is `2`).
* With `ε = 2 * F / 2 ^ B`: `F_lt` (`ε < 2`), `F_ge` (`1/2 ≤ ε`), `F_single` (one drop: `ε < 1`),
  `F_lower_three` and `F_upper_three` (no 2-drops: `3/4 ≤ ε ≤ 6/5`).
* `valuation_block`: `L` ones followed by a drop force `2 ^ (L + 1) ∣ y + 1`, `¬ 2 ^ (L + 2) ∣ y + 1`.
* `product_identity`, `product_identity_blocks`: around a closed word,
  `∏ (1 + 2 ^ (L i + 1) * F i / (3 ^ k i * u i)) = 2 ^ s / 3 ^ k` over `ℚ`.

@svenullrich's `CycleBlockDeficit` has the deficit identity in sum form (`Fsum`, `Def` over
`Finset.range`); the list form is repeated here because `path_affine` produces `F` by recursion.

Not proved here: the balanced-block bound `T ^ 3 ≤ (16 / 27) ^ k`. -/

namespace CollatzConjecture.CycleBlockAffine

/-- The block constant of a list of exponents. -/
def F : List ℕ → ℤ
  | [] => 0
  | b :: bs => 3 ^ bs.length * (2 ^ (b - 1) - 1) + 2 ^ b * F bs

/-- The odd-to-odd relation along a list of exponents. -/
def Path : List ℕ → ℤ → ℤ → Prop
  | [], y, y' => y = y'
  | b :: bs, y, y' => ∃ z, 2 ^ b * z = 3 * y + 1 ∧ Path bs z y'

theorem F_nil : F [] = 0 := rfl

theorem path_nil (y y' : ℤ) : Path [] y y' ↔ y = y' := Iff.rfl

theorem path_cons (b : ℕ) (bs : List ℕ) (y y' : ℤ) :
    Path (b :: bs) y y' ↔ ∃ z, 2 ^ b * z = 3 * y + 1 ∧ Path bs z y' := Iff.rfl

theorem F_cons (b : ℕ) (bs : List ℕ) :
    F (b :: bs) = 3 ^ bs.length * (2 ^ (b - 1) - 1) + 2 ^ b * F bs := rfl

theorem two_mul_pow_pred {b : ℕ} (hb : 1 ≤ b) : (2 : ℤ) * 2 ^ (b - 1) = 2 ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]
  ring

theorem one_le_pow_pred (b : ℕ) : (1 : ℤ) ≤ 2 ^ (b - 1) := by
  have h : (0 : ℤ) < 2 ^ (b - 1) := by positivity
  linarith

theorem two_le_pow_pred {b : ℕ} (hb : 2 ≤ b) : (2 : ℤ) ≤ 2 ^ (b - 1) := by
  obtain ⟨c, hc⟩ : ∃ c, b - 1 = c + 1 := ⟨b - 2, by omega⟩
  have h : (0 : ℤ) < 2 ^ c := by positivity
  rw [hc, pow_succ]
  linarith

theorem four_le_pow_pred {b : ℕ} (hb : 3 ≤ b) : (4 : ℤ) ≤ 2 ^ (b - 1) := by
  obtain ⟨c, hc⟩ : ∃ c, b - 1 = c + 2 := ⟨b - 3, by omega⟩
  have h : (0 : ℤ) < 2 ^ c := by positivity
  rw [hc, pow_succ, pow_succ]
  linarith

/-- **Affine identity along a path.** -/
theorem path_affine : ∀ (bs : List ℕ) (y y' : ℤ), (∀ b ∈ bs, 1 ≤ b) → Path bs y y' →
    2 ^ bs.sum * (y' + 1) = 3 ^ bs.length * (y + 1) + 2 * F bs
  | [], y, y', _, h => by
      have h' : y = y' := (path_nil y y').mp h
      rw [h', List.sum_nil, List.length_nil, F_nil]
      ring
  | b :: bs, y, y', hb, h => by
      obtain ⟨z, hz, hp⟩ := (path_cons b bs y y').mp h
      have ih := path_affine bs z y' (fun c hc => hb c (List.mem_cons_of_mem _ hc)) hp
      have h2 := two_mul_pow_pred (hb b (by simp))
      rw [List.sum_cons, List.length_cons, F_cons]
      linear_combination (2 ^ b) * ih + 3 ^ bs.length * hz - 3 ^ bs.length * h2

/-- A prefix of `L` ones multiplies `F` by `2 ^ L`. -/
theorem F_ones (ds : List ℕ) : ∀ L : ℕ, F (List.replicate L 1 ++ ds) = 2 ^ L * F ds
  | 0 => by
      rw [List.replicate_zero, List.nil_append]
      ring
  | L + 1 => by
      have ih := F_ones ds L
      have e : ((2 : ℤ) ^ (1 - 1) - 1) = 0 := by norm_num
      rw [List.replicate_succ, List.cons_append, F_cons, ih, e]
      ring

/-- **Block-affine identity**: `L` ones, then the drops `ds`. -/
theorem block_affine (L : ℕ) (ds : List ℕ) (y y' : ℤ) (hd : ∀ b ∈ ds, 1 ≤ b)
    (hp : Path (List.replicate L 1 ++ ds) y y') :
    2 ^ (L + ds.sum) * (y' + 1) = 3 ^ (L + ds.length) * (y + 1) + 2 ^ (L + 1) * F ds := by
  have hmem : ∀ b ∈ List.replicate L 1 ++ ds, 1 ≤ b := by
    intro b hb
    rcases List.mem_append.mp hb with h | h
    · exact (List.eq_of_mem_replicate h).ge
    · exact hd b h
  have hs : (List.replicate L 1 ++ ds).sum = L + ds.sum := by simp
  have hl : (List.replicate L 1 ++ ds).length = L + ds.length := by simp
  have h := path_affine _ y y' hmem hp
  rw [hs, hl, F_ones] at h
  linear_combination h

/-- The deficit of a list of drops. -/
def Def (bs : List ℕ) : ℤ := 2 ^ bs.sum - 3 ^ bs.length - F bs

/-- **Deficit identity.** -/
theorem F_eq_sub_def (bs : List ℕ) : F bs = 2 ^ bs.sum - 3 ^ bs.length - Def bs := by
  unfold Def
  ring

theorem def_nil : Def [] = 0 := by
  unfold Def
  rw [List.sum_nil, List.length_nil, F_nil]
  norm_num

theorem def_cons {b : ℕ} (hb : 1 ≤ b) (bs : List ℕ) :
    Def (b :: bs) = 2 ^ b * Def bs + 3 ^ bs.length * (2 ^ (b - 1) - 2) := by
  have h2 := two_mul_pow_pred hb
  unfold Def
  rw [List.sum_cons, List.length_cons, F_cons]
  linear_combination (-(3 : ℤ) ^ bs.length) * h2

/-- With all drops at least `2`, the deficit is nonnegative. -/
theorem def_nonneg : ∀ bs : List ℕ, (∀ b ∈ bs, 2 ≤ b) → 0 ≤ Def bs
  | [], _ => le_of_eq def_nil.symm
  | b :: bs, h => by
      have hb : 2 ≤ b := h b (by simp)
      have ih := def_nonneg bs (fun c hc => h c (List.mem_cons_of_mem _ hc))
      have hp := two_le_pow_pred hb
      have t1 : 0 ≤ (2 : ℤ) ^ b * Def bs := mul_nonneg (by positivity) ih
      have t2 : 0 ≤ (3 : ℤ) ^ bs.length * (2 ^ (b - 1) - 2) :=
        mul_nonneg (by positivity) (by linarith)
      rw [def_cons (by omega)]
      linarith

/-- The deficit vanishes exactly when every drop is `2`. -/
theorem def_eq_zero_iff : ∀ bs : List ℕ, (∀ b ∈ bs, 2 ≤ b) → (Def bs = 0 ↔ ∀ b ∈ bs, b = 2)
  | [], _ => by
      rw [def_nil]
      simp
  | b :: bs, h => by
      have hb : 2 ≤ b := h b (by simp)
      have hrest : ∀ c ∈ bs, 2 ≤ c := fun c hc => h c (List.mem_cons_of_mem _ hc)
      have hnn := def_nonneg bs hrest
      have ih := def_eq_zero_iff bs hrest
      have hp := two_le_pow_pred hb
      have hA : (0 : ℤ) < 2 ^ b := by positivity
      have h3 : (0 : ℤ) < 3 ^ bs.length := by positivity
      have t1 : 0 ≤ (2 : ℤ) ^ b * Def bs := mul_nonneg hA.le hnn
      have t2 : 0 ≤ (3 : ℤ) ^ bs.length * (2 ^ (b - 1) - 2) :=
        mul_nonneg h3.le (by linarith)
      rw [def_cons (by omega)]
      constructor
      · intro h0
        have e1 : (2 : ℤ) ^ b * Def bs = 0 := by linarith
        have e2 : (3 : ℤ) ^ bs.length * (2 ^ (b - 1) - 2) = 0 := by linarith
        have d0 : Def bs = 0 := by
          rcases mul_eq_zero.mp e1 with h' | h'
          · exact absurd h' hA.ne'
          · exact h'
        have p2 : (2 : ℤ) ^ (b - 1) = 2 := by
          rcases mul_eq_zero.mp e2 with h' | h'
          · exact absurd h' h3.ne'
          · linarith
        have b2 : b = 2 := by
          by_contra hne
          have h4 := four_le_pow_pred (show 3 ≤ b by omega)
          linarith
        intro c hc
        rcases List.mem_cons.mp hc with hcb | hc'
        · rw [hcb]; exact b2
        · exact (ih.mp d0) c hc'
      · intro hall
        have b2 : b = 2 := hall b (by simp)
        have d0 : Def bs = 0 := ih.mpr (fun c hc => hall c (List.mem_cons_of_mem _ hc))
        rw [d0, b2]
        norm_num

/-- `ε < 2`: with all drops at least `2`, `F < 2 ^ B`. -/
theorem F_lt (bs : List ℕ) (h : ∀ b ∈ bs, 2 ≤ b) : F bs < 2 ^ bs.sum := by
  have hd := def_nonneg bs h
  have h3 : (0 : ℤ) < 3 ^ bs.length := by positivity
  rw [F_eq_sub_def]
  linarith

theorem F_nonneg : ∀ bs : List ℕ, 0 ≤ F bs
  | [] => le_of_eq F_nil.symm
  | b :: bs => by
      have ih := F_nonneg bs
      have hp := one_le_pow_pred b
      have t1 : 0 ≤ (3 : ℤ) ^ bs.length * (2 ^ (b - 1) - 1) :=
        mul_nonneg (by positivity) (by linarith)
      have t2 : 0 ≤ (2 : ℤ) ^ b * F bs := mul_nonneg (by positivity) ih
      rw [F_cons]
      linarith

/-- `1/2 ≤ ε`: with at least one drop and all drops at least `2`, `2 ^ B ≤ 4 * F`. -/
theorem F_ge : ∀ bs : List ℕ, (∀ b ∈ bs, 2 ≤ b) → bs ≠ [] → 2 ^ bs.sum ≤ 4 * F bs
  | [], _, hne => absurd rfl hne
  | b :: bs, h, _ => by
      have hb : 2 ≤ b := h b (by simp)
      have hrest : ∀ c ∈ bs, 2 ≤ c := fun c hc => h c (List.mem_cons_of_mem _ hc)
      have h2 := two_mul_pow_pred (show 1 ≤ b by omega)
      have hp := two_le_pow_pred hb
      have hA : (0 : ℤ) < 2 ^ b := by positivity
      have eS : (2 : ℤ) ^ (b + bs.sum) = 2 ^ b * 2 ^ bs.sum := pow_add _ _ _
      rw [List.sum_cons, F_cons, eS]
      by_cases hbs : bs = []
      · rw [hbs, List.sum_nil, List.length_nil, F_nil]
        norm_num
        linarith
      · have ih := F_ge bs hrest hbs
        have t : 0 ≤ (3 : ℤ) ^ bs.length * (2 ^ (b - 1) - 1) :=
          mul_nonneg (by positivity) (by linarith)
        have m : (2 : ℤ) ^ b * 2 ^ bs.sum ≤ 2 ^ b * (4 * F bs) :=
          mul_le_mul_of_nonneg_left ih hA.le
        nlinarith [m, t]

/-- One drop: `F [b] = 2 ^ (b - 1) - 1`, so `ε = 1 - 2 ^ (1 - b) < 1`. -/
theorem F_single (b : ℕ) : F [b] = 2 ^ (b - 1) - 1 := by
  rw [F_cons, F_nil, List.length_nil]
  ring

/-- No 2-drops, upper side (`ε ≤ 6/5`): `5 * F + 3 * 3 ^ t ≤ 3 * 2 ^ B`. -/
theorem F_upper_three : ∀ bs : List ℕ, (∀ b ∈ bs, 3 ≤ b) →
    5 * F bs + 3 * 3 ^ bs.length ≤ 3 * 2 ^ bs.sum
  | [], _ => by
      rw [F_nil, List.sum_nil, List.length_nil]
      norm_num
  | b :: bs, h => by
      have hb : 3 ≤ b := h b (by simp)
      have ih := F_upper_three bs (fun c hc => h c (List.mem_cons_of_mem _ hc))
      have h2 := two_mul_pow_pred (show 1 ≤ b by omega)
      have hp := four_le_pow_pred hb
      have hA : (0 : ℤ) < 2 ^ b := by positivity
      have m : (2 : ℤ) ^ b * (5 * F bs + 3 * 3 ^ bs.length) ≤ 2 ^ b * (3 * 2 ^ bs.sum) :=
        mul_le_mul_of_nonneg_left ih hA.le
      have t : 0 ≤ (3 : ℤ) ^ bs.length * (2 ^ (b - 1) - 4) :=
        mul_nonneg (by positivity) (by linarith)
      have u : (3 : ℤ) ^ bs.length * 2 ^ b = 3 ^ bs.length * (2 * 2 ^ (b - 1)) := by rw [h2]
      have eS : (2 : ℤ) ^ (b + bs.sum) = 2 ^ b * 2 ^ bs.sum := pow_add _ _ _
      have e3 : (3 : ℤ) ^ (bs.length + 1) = 3 ^ bs.length * 3 := pow_succ _ _
      rw [List.sum_cons, List.length_cons, F_cons, eS, e3]
      nlinarith [m, t, u]

/-- No 2-drops, lower side (`3/4 ≤ ε`): `3 * 2 ^ B ≤ 8 * F` when there is at least one drop. -/
theorem F_lower_three : ∀ bs : List ℕ, (∀ b ∈ bs, 3 ≤ b) → bs ≠ [] →
    3 * 2 ^ bs.sum ≤ 8 * F bs
  | [], _, hne => absurd rfl hne
  | b :: bs, h, _ => by
      have hb : 3 ≤ b := h b (by simp)
      have hrest : ∀ c ∈ bs, 3 ≤ c := fun c hc => h c (List.mem_cons_of_mem _ hc)
      have h2 := two_mul_pow_pred (show 1 ≤ b by omega)
      have hp := four_le_pow_pred hb
      have hA : (0 : ℤ) < 2 ^ b := by positivity
      have eS : (2 : ℤ) ^ (b + bs.sum) = 2 ^ b * 2 ^ bs.sum := pow_add _ _ _
      rw [List.sum_cons, F_cons, eS]
      by_cases hbs : bs = []
      · rw [hbs, List.sum_nil, List.length_nil, F_nil]
        norm_num
        linarith
      · have ih := F_lower_three bs hrest hbs
        have t : 0 ≤ (3 : ℤ) ^ bs.length * (2 ^ (b - 1) - 1) :=
          mul_nonneg (by positivity) (by linarith)
        have m : (2 : ℤ) ^ b * (3 * 2 ^ bs.sum) ≤ 2 ^ b * (8 * F bs) :=
          mul_le_mul_of_nonneg_left ih hA.le
        nlinarith [m, t]

/-- **Valuation of a block start.** `L` ones followed by a step of exponent at least `2` force
`2 ^ (L + 1)` to divide `y + 1` exactly. -/
theorem valuation_block (L : ℕ) (y z : ℤ) (hp : Path (List.replicate L 1) y z)
    (hdrop : (4 : ℤ) ∣ 3 * z + 1) :
    (2 : ℤ) ^ (L + 1) ∣ y + 1 ∧ ¬ (2 : ℤ) ^ (L + 2) ∣ y + 1 := by
  have hp' : Path (List.replicate L 1 ++ []) y z := by rwa [List.append_nil]
  have h := block_affine L [] y z (by simp) hp'
  rw [F_nil, List.sum_nil, List.length_nil] at h
  obtain ⟨w, hw⟩ := hdrop
  obtain ⟨m, hm, hmodd⟩ : ∃ m : ℤ, z + 1 = 2 * m ∧ m % 2 = 1 := ⟨2 * w - z, by omega, by omega⟩
  have key : (3 : ℤ) ^ L * (y + 1) = 2 ^ (L + 1) * m := by
    rw [hm] at h
    linear_combination -h
  have cop : IsCoprime ((2 : ℤ) ^ (L + 1)) ((3 : ℤ) ^ L) :=
    IsCoprime.pow ⟨-1, 1, by norm_num⟩
  constructor
  · exact cop.dvd_of_dvd_mul_left ⟨m, key⟩
  · rintro ⟨c, hc⟩
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = 3 ^ L * c := ⟨_, rfl⟩
    have e : (2 : ℤ) ^ (L + 1) * (2 * t) = 2 ^ (L + 1) * m := by
      rw [← key, hc, ht]
      ring
    have hm2 : 2 * t = m := mul_left_cancel₀ (by positivity) e
    omega

/-- Telescoping form of the product identity, before closing the word. -/
theorem product_aux (u : ℕ → ℚ) (s k : ℕ → ℕ) (G : ℕ → ℚ) (hu : ∀ i, u i ≠ 0) (r : ℕ)
    (step : ∀ i < r, 2 ^ s i * u (i + 1) = 3 ^ k i * u i + G i) :
    (∏ i ∈ Finset.range r, (1 + G i / (3 ^ k i * u i))) *
        (3 ^ (∑ i ∈ Finset.range r, k i) * u 0) =
      2 ^ (∑ i ∈ Finset.range r, s i) * u r := by
  induction r with
  | zero => simp
  | succ r ih =>
      have ih' := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
      have st := step r (Nat.lt_succ_self r)
      have hne : (3 : ℚ) ^ k r * u r ≠ 0 := mul_ne_zero (by positivity) (hu r)
      have e : (1 + G r / (3 ^ k r * u r)) * (3 ^ k r * u r) = 3 ^ k r * u r + G r := by
        rw [add_mul, one_mul, div_mul_eq_mul_div, mul_div_assoc, div_self hne, mul_one]
      rw [Finset.prod_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, pow_add, pow_add]
      apply mul_left_cancel₀ (hu r)
      linear_combination ((1 + G r / (3 ^ k r * u r)) * 3 ^ k r * u r) * ih' +
        (2 ^ (∑ i ∈ Finset.range r, s i) * u r) * e -
        (2 ^ (∑ i ∈ Finset.range r, s i) * u r) * st

/-- **Product identity.** If `2 ^ s i * u (i + 1) = 3 ^ k i * u i + G i` around a closed word
(`u r = u 0`), then `∏ (1 + G i / (3 ^ k i * u i)) = 2 ^ (∑ s) / 3 ^ (∑ k)`. -/
theorem product_identity (u : ℕ → ℚ) (s k : ℕ → ℕ) (G : ℕ → ℚ) (hu : ∀ i, u i ≠ 0) (r : ℕ)
    (step : ∀ i < r, 2 ^ s i * u (i + 1) = 3 ^ k i * u i + G i) (closed : u r = u 0) :
    ∏ i ∈ Finset.range r, (1 + G i / (3 ^ k i * u i)) =
      2 ^ (∑ i ∈ Finset.range r, s i) / 3 ^ (∑ i ∈ Finset.range r, k i) := by
  have h := product_aux u s k G hu r step
  rw [closed] at h
  have h3 : (3 : ℚ) ^ (∑ i ∈ Finset.range r, k i) ≠ 0 := by positivity
  rw [eq_div_iff h3]
  apply mul_right_cancel₀ (hu 0)
  linear_combination h

/-- **Product identity for blocks.** Block `i` starts at `y i`, has `L i` ones and drops `ds i`,
and ends at `y (i + 1)`; the word closes after `r` blocks. With `u i = y i + 1`:
`∏ (1 + 2 ^ (L i + 1) * F (ds i) / (3 ^ k i * u i)) = 2 ^ s / 3 ^ k`. -/
theorem product_identity_blocks (r : ℕ) (y : ℕ → ℤ) (L : ℕ → ℕ) (ds : ℕ → List ℕ)
    (hd : ∀ i, ∀ b ∈ ds i, 1 ≤ b) (hy : ∀ i, y i + 1 ≠ 0)
    (hp : ∀ i < r, Path (List.replicate (L i) 1 ++ ds i) (y i) (y (i + 1)))
    (closed : y r = y 0) :
    ∏ i ∈ Finset.range r,
        (1 + (2 ^ (L i + 1) * (F (ds i) : ℚ)) / (3 ^ (L i + (ds i).length) * ((y i : ℚ) + 1))) =
      2 ^ (∑ i ∈ Finset.range r, (L i + (ds i).sum)) /
        3 ^ (∑ i ∈ Finset.range r, (L i + (ds i).length)) := by
  have hu : ∀ i, ((y i : ℚ) + 1) ≠ 0 := fun i => by exact_mod_cast hy i
  have step : ∀ i < r, (2 : ℚ) ^ (L i + (ds i).sum) * ((y (i + 1) : ℚ) + 1) =
      3 ^ (L i + (ds i).length) * ((y i : ℚ) + 1) + 2 ^ (L i + 1) * (F (ds i) : ℚ) := by
    intro i hi
    have h := block_affine (L i) (ds i) (y i) (y (i + 1)) (hd i) (hp i hi)
    exact_mod_cast h
  have cl : ((y r : ℚ) + 1) = (y 0 : ℚ) + 1 := by rw [closed]
  exact product_identity (fun i => (y i : ℚ) + 1) (fun i => L i + (ds i).sum)
    (fun i => L i + (ds i).length) (fun i => 2 ^ (L i + 1) * (F (ds i) : ℚ)) hu r step cl

#print axioms path_affine
#print axioms block_affine
#print axioms def_eq_zero_iff
#print axioms F_ge
#print axioms F_upper_three
#print axioms F_lower_three
#print axioms valuation_block
#print axioms product_identity_blocks

end CollatzConjecture.CycleBlockAffine
