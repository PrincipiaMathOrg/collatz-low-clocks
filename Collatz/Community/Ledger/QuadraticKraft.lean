import Mathlib

/-!
# Quadratic Kraft inequality for binary words

Weight of a word: `false` contributes a factor `1/4`, `true` a factor
`3/4`, so `phi w = 3 ^ (w.count true) / 4 ^ w.length`.  For a
prefix-free finite set `S` of binary words, `∑ w ∈ S, phi w ≤ 1`
(since `1/4 + 3/4 = 1`).  This is the `γ = 2` Kraft weight used in
the Case B forward-contact bound: profitability `2^m / 3^o ≤ θ`
implies `1 / 3^o ≤ θ^2 * phi w` for a word of length `m` with `o`
odd letters (`slope_corollary`).
-/

namespace CollatzConjecture.QuadraticKraft

/-- Quadratic Kraft weight: `false ↦ 1/4`, `true ↦ 3/4`, multiplicatively. -/
def phi : List Bool → ℚ
  | [] => 1
  | false :: w => (1 / 4) * phi w
  | true :: w => (3 / 4) * phi w

/-- Head-letter weight, so the head split can be done generically in `b`. -/
def wt : Bool → ℚ
  | false => 1 / 4
  | true => 3 / 4

theorem phi_cons (b : Bool) (w : List Bool) : phi (b :: w) = wt b * phi w := by
  cases b <;> rfl

theorem phi_eq (w : List Bool) : phi w = 3 ^ (w.count true) / 4 ^ w.length := by
  -- ⚠ CHECK (7): `simp` must reduce `List.count` on a cons; fallback `rfl`.
  have hcount_false : ∀ t : List Bool, (false :: t).count true = t.count true :=
    fun t => by simp
  have hcount_true : ∀ t : List Bool, (true :: t).count true = t.count true + 1 :=
    fun t => by simp
  induction w with
  | nil => simp [phi]
  | cons b t ih =>
    have h4ne : (4 : ℚ) ^ t.length ≠ 0 := pow_ne_zero _ (by norm_num)
    cases b
    · rw [phi_cons, ih, hcount_false]
      simp [wt, pow_succ] <;> field_simp [h4ne] <;> ring
    · rw [phi_cons, ih, hcount_true]
      simp [wt, pow_succ] <;> field_simp [h4ne] <;> ring

/-- Auxiliary form of `sum_phi_le_one`, strong induction on total length. -/
private theorem sum_phi_le_one_aux :
    ∀ n : ℕ, ∀ S : Finset (List Bool),
      (∑ w ∈ S, w.length) = n →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ x <+: y) →
      ∑ w ∈ S, phi w ≤ 1 := by
  intro n
  -- ⚠ CHECK (1): name / case tag of strong induction.
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hn hpf
    by_cases hnil : ([] : List Bool) ∈ S
    · -- `[]` is a prefix of everything, so prefix-freeness forces `S = {[]}`.
      have hSeq : S = {[]} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hx
          by_contra hxne
          exact hpf [] hnil x hx (fun h => hxne h.symm) ⟨x, by simp⟩
        · intro hx
          rw [hx]
          exact hnil
      rw [hSeq]
      simp [phi]
    · -- No empty word: split by head letter, generically in `b : Bool`.
      -- A word with head `b` is `b :: tail`.  (Avoids `head?_eq_some_iff`
      -- and `exists_cons_of_ne_nil`: plain `cases`.)
      have hcons : ∀ (b : Bool) (w : List Bool),
          w.head? = some b → w = b :: w.tail := by
        intro b w hw
        cases w with
        | nil => simp at hw
        | cons c t =>
          have hcb : c = b := by simpa using hw
          subst hcb
          rfl
      -- `List.tail` is injective on words with a fixed head.
      have hinj : ∀ b : Bool,
          ∀ x ∈ S.filter (fun w => w.head? = some b),
          ∀ y ∈ S.filter (fun w => w.head? = some b),
          x.tail = y.tail → x = y := by
        intro b x hx y hy hxy
        obtain ⟨-, hxhead⟩ := Finset.mem_filter.mp hx
        obtain ⟨-, hyhead⟩ := Finset.mem_filter.mp hy
        rw [hcons b x hxhead, hcons b y hyhead, hxy]
      -- Tails of words with a fixed head are again prefix-free:
      -- a prefix relation between tails lifts to the conses.
      have hpf' : ∀ b : Bool,
          ∀ x ∈ (S.filter (fun w => w.head? = some b)).image List.tail,
          ∀ y ∈ (S.filter (fun w => w.head? = some b)).image List.tail,
          x ≠ y → ¬ x <+: y := by
        intro b x hx y hy hxy hpre
        obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp hx
        obtain ⟨v, hv, hvy⟩ := Finset.mem_image.mp hy
        obtain ⟨hwS, hwhead⟩ := Finset.mem_filter.mp hw
        obtain ⟨hvS, hvhead⟩ := Finset.mem_filter.mp hv
        obtain ⟨t, ht⟩ := hpre
        have hw_eq : w = b :: x := by rw [hcons b w hwhead, hwx]
        have hv_eq : v = b :: y := by rw [hcons b v hvhead, hvy]
        have hne : w ≠ v := by
          intro h
          apply hxy
          rw [← hwx, ← hvy, h]
        exact hpf w hwS v hvS hne ⟨t, by rw [hw_eq, hv_eq]; simp [ht]⟩
      -- Sum over words with head `b` is `wt b` times the sum over their tails.
      have hsum' : ∀ b : Bool,
          (∑ w ∈ S.filter (fun w => w.head? = some b), phi w)
            = wt b * ∑ t ∈ (S.filter (fun w => w.head? = some b)).image List.tail,
                phi t := by
        intro b
        calc (∑ w ∈ S.filter (fun w => w.head? = some b), phi w)
            = ∑ w ∈ S.filter (fun w => w.head? = some b), wt b * phi w.tail :=
              Finset.sum_congr rfl fun w hw => by
                obtain ⟨-, hwhead⟩ := Finset.mem_filter.mp hw
                rw [hcons b w hwhead]
                exact phi_cons b w.tail
          _ = wt b * ∑ w ∈ S.filter (fun w => w.head? = some b), phi w.tail := by
              -- ⚠ CHECK (5): name `Finset.mul_sum` (either direction works).
              rw [Finset.mul_sum]
          _ = wt b * ∑ t ∈ (S.filter (fun w => w.head? = some b)).image List.tail,
                phi t := by
              -- ⚠ CHECK (4): `Finset.sum_image` hypothesis form.
              rw [Finset.sum_image (hinj b)]
      -- Each tail family has `phi`-sum `≤ 1`: trivially if empty, else by the
      -- induction hypothesis, since total length strictly drops (every word
      -- in the family is nonempty, contributing `tail.length + 1`, and the
      -- family is nonempty so at least one `+1` is lost).
      have hbound : ∀ b : Bool,
          ∑ t ∈ (S.filter (fun w => w.head? = some b)).image List.tail, phi t ≤ 1 := by
        intro b
        by_cases hempty : S.filter (fun w => w.head? = some b) = ∅
        · rw [hempty]
          -- ⚠ CHECK (6): `Finset.image_empty` (plain `simp` may do it alone).
          simp [Finset.image_empty]
        · have hlen_eq :
              (∑ w ∈ S.filter (fun w => w.head? = some b), w.length)
                = (∑ t ∈ (S.filter (fun w => w.head? = some b)).image List.tail,
                    t.length)
                  + (S.filter (fun w => w.head? = some b)).card := by
            calc (∑ w ∈ S.filter (fun w => w.head? = some b), w.length)
                = ∑ w ∈ S.filter (fun w => w.head? = some b),
                    (w.tail.length + 1) :=
                  Finset.sum_congr rfl fun w hw => by
                    obtain ⟨-, hwhead⟩ := Finset.mem_filter.mp hw
                    rw [hcons b w hwhead]
                    simp
              _ = (∑ w ∈ S.filter (fun w => w.head? = some b), w.tail.length)
                    + ∑ _w ∈ S.filter (fun w => w.head? = some b), 1 := by
                  -- ⚠ CHECK (5): name `Finset.sum_add_distrib`.
                  rw [Finset.sum_add_distrib]
              _ = (∑ t ∈ (S.filter (fun w => w.head? = some b)).image List.tail,
                      t.length)
                    + (S.filter (fun w => w.head? = some b)).card := by
                  rw [Finset.sum_image (hinj b)]
                  simp
          have hle :
              (∑ w ∈ S.filter (fun w => w.head? = some b), w.length)
                ≤ ∑ w ∈ S, w.length :=
            -- ⚠ CHECK (6): both names.
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun w _ _ => Nat.zero_le _)
          have hcard : 0 < (S.filter (fun w => w.head? = some b)).card :=
            -- ⚠ CHECK (6): both names.
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
          have hlt :
              (∑ t ∈ (S.filter (fun w => w.head? = some b)).image List.tail,
                t.length) < n := by
            omega
          exact ih _ hlt _ rfl (hpf' b)
      -- Partition `S` by head letter.  Every word is nonempty (else branch),
      -- so `head? ≠ some false` iff `head? = some true` on `S`.
      have hfilter_eq :
          S.filter (fun w => ¬ w.head? = some false)
            = S.filter (fun w => w.head? = some true) := by
        -- ⚠ CHECK (3): `Finset.filter_congr` argument form.
        apply Finset.filter_congr
        intro w hw
        cases w with
        | nil => exact absurd hw hnil
        | cons b t => cases b <;> simp
      -- ⚠ CHECK (2): name, and beta-matching in the `rw`.
      have hpart := Finset.sum_filter_add_sum_filter_not S
        (fun w => w.head? = some false) phi
      rw [hfilter_eq] at hpart
      -- hpart : (∑ filter false) + (∑ filter true) = ∑ S
      have hf := hsum' false
      have ht := hsum' true
      rw [show wt false = (1 / 4 : ℚ) from rfl] at hf
      rw [show wt true = (3 / 4 : ℚ) from rfl] at ht
      have hb0 := hbound false
      have hb1 := hbound true
      linarith

/-- Quadratic Kraft: a prefix-free finite set of binary words has total
`phi`-weight at most `1`. -/
theorem sum_phi_le_one (S : Finset (List Bool))
    (hpf : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ x <+: y) :
    ∑ w ∈ S, phi w ≤ 1 :=
  sum_phi_le_one_aux _ S rfl hpf

/-- Slope corollary: if `2^m / 3^o ≤ θ` (with `θ ≥ 0`), then squaring gives
`1 / 3^o ≤ θ^2 * (3^o / 4^m)`, since `(2^m)^2 = 4^m`. -/
theorem slope_corollary (m o : ℕ) (θ : ℚ) (hθ : 0 ≤ θ)
    (h : (2 : ℚ) ^ m / 3 ^ o ≤ θ) :
    1 / 3 ^ o ≤ θ ^ 2 * (3 ^ o / 4 ^ m) := by
  have h3pos : (0 : ℚ) < 3 ^ o := by positivity
  have h4pos : (0 : ℚ) < 4 ^ m := by positivity
  have hx : (0 : ℚ) ≤ (2 : ℚ) ^ m / 3 ^ o := by positivity
  have hsq : ((2 : ℚ) ^ m / 3 ^ o) ^ 2 ≤ θ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hθ hx)]
  have h4eq : ((2 : ℚ) ^ m) ^ 2 = 4 ^ m := by
    rw [← pow_mul, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  have hkey : (0 : ℚ)
      ≤ ((3 : ℚ) ^ o / 4 ^ m) * (θ ^ 2 - ((2 : ℚ) ^ m / 3 ^ o) ^ 2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hsq)
  have heq : ((3 : ℚ) ^ o / 4 ^ m) * (θ ^ 2 - ((2 : ℚ) ^ m / 3 ^ o) ^ 2)
      = θ ^ 2 * (3 ^ o / 4 ^ m) - 1 / 3 ^ o := by
    -- ⚠ CHECK (8): `div_pow` name; `field_simp` with explicit `≠ 0` hyps.
    rw [div_pow, h4eq]
    field_simp [ne_of_gt h3pos, ne_of_gt h4pos] <;> ring
  rw [heq] at hkey
  linarith

end CollatzConjecture.QuadraticKraft
