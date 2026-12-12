import Mathlib

/-! # Free-block counting for prefix-ballot completions

This is the probability step (§5) of the upper-arm equidistribution proof (Principia note
n-da854fcc76). It is the counting input to the Decay Lemma there, which leads toward the
1/1000 share and `noDivergentOrbit`. Everything is finite counting; there is no measure theory.

**States and completions.** A prefix-ballot state `(t, c)` satisfies `2 ^ t < 3 ^ c`.
`comp r t c` is the finset of words `w ∈ {0,1}^r` keeping `2 ^ (t + j) < 3 ^ (c + |w_{<j}|₁)`
for every `j ≤ r` (`mem_comp_iff`). With a horizon `L`, `N L t c := (comp (L - t) t c).card`.

**Results.**
* (a) `card_comp_mono` / `N_mono`: `N` is monotone in `c`.
* (b) `card_comp_succ_le` / `N_succ_le`: `N(t, c+1) ≤ 8 · N(t, c)`. The proof truncates three
  letters, shifts `(t, c+1) → (t+3, c+3)`, and prepends `111`.
* (c) `card_comp_le_128` / `N_le_128`: `N(t,c) ≤ 16 · N(t+4,c+4) ≤ 128 · N(t+4,c+3)`.
  `card_free_eq` / `card_free_eq_N`: exactly `2 · N(t+4,c+3)` completions begin with `1110`
  or `1101`. Together these give `card_comp_le_64_free` / `N_le_64_free`.
* (d) The counting supermartingale. `sum_prod_blockFactor_le` takes general weights:
  `f j (past) ∈ [0,1]` on the free event `E_j`, with `f ≤ 1 - η` on white blocks.
  `sum_prod_free_white_le` is the indicator form `∑_w ∏_j (1-η)^{1[E_j ∧ white_j]} ≤
  N · (1 - η/64)^W`. Here blocks sit at offsets `4j` of the completion, `j < B`, `4B ≤ r`;
  whiteness is any predicate of the prefix before the block; and `W` bounds the number of
  white blocks of every completion from below. The proof is a backward induction over blocks
  (`sum_prod_normFactor_le`), with white blocks normalized by `(1 - η/64)⁻¹`.
  `sum_prod_free_white_le_prefix` restates the bound for words `p ++ w` with blocks at
  absolute positions `|p| + 4j`. For `V_L` take `p = 111011`, `(t, c) = (6, 5)` and
  `r = L - 6`, so that block `j` starts at `t_j = 6 + 4j`.
-/

namespace CollatzConjecture.BallotFreeBlockCount

open Finset

/-- All Boolean words of length `n`. -/
def allWords : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (allWords n).image (List.cons false) ∪ (allWords n).image (List.cons true)

theorem mem_allWords : ∀ {n : ℕ} {w : List Bool}, w ∈ allWords n ↔ w.length = n
  | 0, w => by cases w <;> simp [allWords]
  | n + 1, [] => by simp [allWords]
  | n + 1, b :: w => by
      cases b <;> simp [allWords, mem_allWords]

theorem card_allWords : ∀ n, (allWords n).card = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    rw [allWords, card_union_of_disjoint, card_image_of_injective _ List.cons_injective,
      card_image_of_injective _ List.cons_injective, card_allWords n, pow_succ]
    · ring
    · rw [disjoint_left]
      simp

/-- `good t c w`: starting from time `t` with `c` odd letters, reading `w` keeps the strict
ballot inequality `2 ^ time < 3 ^ count` at every time, the start included. -/
def good : ℕ → ℕ → List Bool → Bool
  | t, c, [] => decide (2 ^ t < 3 ^ c)
  | t, c, false :: w => decide (2 ^ t < 3 ^ c) && good (t + 1) c w
  | t, c, true :: w => decide (2 ^ t < 3 ^ c) && good (t + 1) (c + 1) w

theorem good_head {t c : ℕ} {w : List Bool} (h : good t c w = true) : 2 ^ t < 3 ^ c := by
  cases w with
  | nil => simpa [good] using h
  | cons b w => cases b <;> simp_all [good]

theorem good_append : ∀ (u : List Bool) (t c : ℕ) (v : List Bool),
    good t c (u ++ v) = true ↔
      (good t c u = true ∧ good (t + u.length) (c + u.count true) v = true)
  | [], t, c, v => by
    constructor
    · intro h
      exact ⟨by simpa [good] using good_head h, by simpa using h⟩
    · rintro ⟨-, h⟩
      simpa using h
  | false :: u, t, c, v => by
    have ih := good_append u (t + 1) c v
    have e : t + 1 + u.length = t + (u.length + 1) := by omega
    simp only [List.cons_append, good, Bool.and_eq_true, decide_eq_true_eq, ih, e,
      List.length_cons, List.count_cons]
    simp only [beq_iff_eq, Bool.false_eq_true, if_false, Nat.add_zero]
    tauto
  | true :: u, t, c, v => by
    have ih := good_append u (t + 1) (c + 1) v
    have e : t + 1 + u.length = t + (u.length + 1) := by omega
    have e2 : c + 1 + u.count true = c + (u.count true + 1) := by omega
    simp only [List.cons_append, good, Bool.and_eq_true, decide_eq_true_eq, ih, e, e2,
      List.length_cons, List.count_cons]
    simp only [beq_self_eq_true, if_true]
    tauto

/-- The recursive gate is the prefix condition of the paper. -/
theorem good_iff : ∀ (w : List Bool) (t c : ℕ),
    good t c w = true ↔ ∀ j ≤ w.length, 2 ^ (t + j) < 3 ^ (c + (w.take j).count true)
  | [], t, c => by simp [good]
  | b :: w, t, c => by
    have ih := good_iff w (t + 1) (c + if b then 1 else 0)
    have hg : good t c (b :: w) = true ↔
        2 ^ t < 3 ^ c ∧ good (t + 1) (c + if b then 1 else 0) w = true := by
      cases b <;> simp [good]
    rw [hg, ih]
    constructor
    · rintro ⟨h0, h⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j =>
        have := h j (by simp at hj; omega)
        have e1 : t + (j + 1) = t + 1 + j := by omega
        rw [e1, List.take_succ_cons, List.count_cons]
        cases b
        · simpa using this
        · simp only [ite_true] at this
          simp only [beq_self_eq_true, ite_true]
          convert this using 2
          omega
    · intro h
      refine ⟨by simpa using h 0 (Nat.zero_le _), ?_⟩
      intro j hj
      have := h (j + 1) (by simp; omega)
      have e1 : t + (j + 1) = t + 1 + j := by omega
      rw [e1, List.take_succ_cons, List.count_cons] at this
      cases b <;> simp at this ⊢
      · exact this
      · have e2 : c + 1 + List.count true (List.take j w) =
            c + (List.count true (List.take j w) + 1) := by omega
        rw [e2]; exact this

/-- Completions of length `r` from the state `(t, c)`. -/
def comp (r t c : ℕ) : Finset (List Bool) := (allWords r).filter (fun w => good t c w = true)

theorem mem_comp {r t c : ℕ} {w : List Bool} :
    w ∈ comp r t c ↔ w.length = r ∧ good t c w = true := by
  simp [comp, mem_allWords]

theorem comp_add_eq (k m t c : ℕ) :
    comp (k + m) t c =
      (comp k t c).biUnion (fun u => (comp m (t + k) (c + u.count true)).image (u ++ ·)) := by
  ext w
  simp only [mem_biUnion, mem_image, mem_comp]
  constructor
  · rintro ⟨hl, hg⟩
    have hg' := (good_append (w.take k) t c (w.drop k)).mp (by rw [List.take_append_drop]; exact hg)
    have hk : (w.take k).length = k := by simp; omega
    refine ⟨w.take k, ⟨hk, hg'.1⟩, w.drop k, ⟨by simp; omega, ?_⟩, List.take_append_drop k w⟩
    rw [hk] at hg'
    exact hg'.2
  · rintro ⟨u, ⟨hu, gu⟩, v, ⟨hv, gv⟩, rfl⟩
    refine ⟨by simp; omega, (good_append u t c v).mpr ⟨gu, ?_⟩⟩
    rw [hu]
    exact gv

/-- Splitting a completion into its first `k` letters and the rest. -/
theorem sum_comp_add {β : Type*} [AddCommMonoid β] (F : List Bool → β) (k m t c : ℕ) :
    ∑ w ∈ comp (k + m) t c, F w =
      ∑ u ∈ comp k t c, ∑ v ∈ comp m (t + k) (c + u.count true), F (u ++ v) := by
  rw [comp_add_eq, sum_biUnion]
  · refine sum_congr rfl fun u _ => ?_
    rw [sum_image]
    intro x _ y _ h
    exact List.append_cancel_left h
  · intro u hu u' hu' hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro w h1 h2
    obtain ⟨v, -, rfl⟩ := mem_image.mp h1
    obtain ⟨v', -, h⟩ := mem_image.mp h2
    have l1 := (mem_comp.mp (mem_coe.mp hu)).1
    have l2 := (mem_comp.mp (mem_coe.mp hu')).1
    exact hne (List.append_inj h (by rw [l1, l2])).1.symm

theorem card_comp_add (k m t c : ℕ) :
    (comp (k + m) t c).card =
      ∑ u ∈ comp k t c, (comp m (t + k) (c + u.count true)).card := by
  rw [card_eq_sum_ones, sum_comp_add]
  refine sum_congr rfl fun u _ => ?_
  rw [card_eq_sum_ones]

theorem card_comp_le (r t c : ℕ) : (comp r t c).card ≤ 2 ^ r := by
  rw [← card_allWords r]
  exact card_filter_le _ _

theorem lt_step {t c : ℕ} (h : 2 ^ t < 3 ^ c) (a : ℕ) : 2 ^ (t + a) < 3 ^ (c + a) := by
  rw [pow_add, pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le h (Nat.pow_le_pow_left (by norm_num) a) (by positivity)

theorem lt_shift3 {t c : ℕ} (h : 2 ^ t < 3 ^ c) : 2 ^ (t + 3) < 3 ^ (c + 2) := by
  rw [show 2 ^ (t + 3) = 8 * 2 ^ t by ring, show 3 ^ (c + 2) = 9 * 3 ^ c by ring]
  omega

theorem lt_shift4 {t c : ℕ} (h : 2 ^ t < 3 ^ c) : 2 ^ (t + 4) < 3 ^ (c + 3) := by
  rw [show 2 ^ (t + 4) = 16 * 2 ^ t by ring, show 3 ^ (c + 3) = 27 * 3 ^ c by ring]
  omega

theorem good_mono : ∀ (w : List Bool) (t c : ℕ), good t c w = true → good t (c + 1) w = true
  | [], t, c, h => by
    simp only [good, decide_eq_true_eq] at h ⊢
    exact lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))
  | false :: w, t, c, h => by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by norm_num) (by omega)),
      good_mono w _ _ h.2⟩
  | true :: w, t, c, h => by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨lt_of_lt_of_le h.1 (Nat.pow_le_pow_right (by norm_num) (by omega)),
      good_mono w _ _ h.2⟩

theorem good_mono_le {t c c' : ℕ} (hc : c ≤ c') {w : List Bool} (h : good t c w = true) :
    good t c' w = true := by
  induction c', hc using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact good_mono w t n ih

/-- **(a)** Completion counts are monotone in the count of odd letters. -/
theorem card_comp_mono (r t : ℕ) {c c' : ℕ} (hc : c ≤ c') :
    (comp r t c).card ≤ (comp r t c').card := by
  apply card_le_card
  intro w hw
  rw [mem_comp] at hw ⊢
  exact ⟨hw.1, good_mono_le hc hw.2⟩

theorem good_shift : ∀ (w : List Bool) (t c : ℕ), good t c w = true → good (t + 3) (c + 2) w = true
  | [], t, c, h => by
    simp only [good, decide_eq_true_eq] at h ⊢
    exact lt_shift3 h
  | false :: w, t, c, h => by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨?_, ?_⟩
    · exact lt_shift3 h.1
    · have := good_shift w _ _ h.2
      have e : t + 1 + 3 = t + 3 + 1 := by omega
      rwa [e] at this
  | true :: w, t, c, h => by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨?_, ?_⟩
    · exact lt_shift3 h.1
    · have := good_shift w _ _ h.2
      have e : t + 1 + 3 = t + 3 + 1 := by omega
      have e2 : c + 1 + 2 = c + 2 + 1 := by omega
      rwa [e, e2] at this

theorem good_ones : ∀ (r t c : ℕ), 2 ^ t < 3 ^ c → good t c (List.replicate r true) = true
  | 0, t, c, h => by simpa [good] using h
  | r + 1, t, c, h => by
    simp only [List.replicate_succ, good, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h, good_ones r (t + 1) (c + 1) (lt_step h 1)⟩

theorem good_111 {t c : ℕ} (h : 2 ^ t < 3 ^ c) : good t c [true, true, true] = true := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h, lt_step h 1, lt_step h 2, lt_step h 3⟩

/-- **(b)** One extra odd letter multiplies the completion count by at most `8`. -/
theorem card_comp_succ_le {t c : ℕ} (h : 2 ^ t < 3 ^ c) (r : ℕ) :
    (comp r t (c + 1)).card ≤ 8 * (comp r t c).card := by
  by_cases hr : 3 ≤ r
  · obtain ⟨m, rfl⟩ : ∃ m, r = m + 3 := ⟨r - 3, by omega⟩
    have inj : Function.Injective (fun v : List Bool => [true, true, true] ++ v) :=
      fun a b hab => List.append_cancel_left hab
    calc (comp (m + 3) t (c + 1)).card
        = ∑ u ∈ comp m t (c + 1), (comp 3 (t + m) (c + 1 + u.count true)).card :=
          card_comp_add _ _ _ _
      _ ≤ ∑ u ∈ comp m t (c + 1), 2 ^ 3 := sum_le_sum fun _ _ => card_comp_le _ _ _
      _ = 8 * (comp m t (c + 1)).card := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ 8 * (comp m (t + 3) (c + 3)).card := by
          apply Nat.mul_le_mul_left
          apply card_le_card
          intro w hw
          rw [mem_comp] at hw ⊢
          exact ⟨hw.1, good_shift w t (c + 1) hw.2⟩
      _ = 8 * ((comp m (t + 3) (c + 3)).image (fun v => [true, true, true] ++ v)).card := by
          rw [card_image_of_injective _ inj]
      _ ≤ 8 * (comp (m + 3) t c).card := by
          apply Nat.mul_le_mul_left
          apply card_le_card
          intro w hw
          obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
          rw [mem_comp] at hv ⊢
          refine ⟨by simp only [List.length_append, hv.1, List.length_cons, List.length_nil]; omega,
            (good_append _ t c v).mpr ⟨good_111 h, ?_⟩⟩
          simpa using hv.2
  · have h1 : 1 ≤ (comp r t c).card :=
      card_pos.mpr ⟨List.replicate r true, mem_comp.mpr ⟨by simp, good_ones r t c h⟩⟩
    have h2 := card_comp_le r t (c + 1)
    have h3 : 2 ^ r ≤ 4 := by interval_cases r <;> norm_num
    omega

/-- The `1110`/`1101` patterns of a block (the event `E_j` of the paper). -/
def isFree (b : List Bool) : Prop := b = [true, true, true, false] ∨ b = [true, true, false, true]

instance : DecidablePred isFree := fun b => by unfold isFree; infer_instance

theorem good_1110 {t c : ℕ} (h : 2 ^ t < 3 ^ c) : good t c [true, true, true, false] = true := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h, lt_step h 1, lt_step h 2, lt_step h 3, lt_shift4 h⟩

theorem good_1101 {t c : ℕ} (h : 2 ^ t < 3 ^ c) : good t c [true, true, false, true] = true := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h, lt_step h 1, lt_step h 2, lt_shift3 h, lt_shift4 h⟩

theorem filter_isFree_comp {t c : ℕ} (h : 2 ^ t < 3 ^ c) :
    (comp 4 t c).filter isFree = {[true, true, true, false], [true, true, false, true]} := by
  ext u
  simp only [mem_filter, mem_comp, mem_insert, mem_singleton, isFree]
  constructor
  · rintro ⟨-, hu⟩
    exact hu
  · rintro (rfl | rfl)
    · exact ⟨⟨rfl, good_1110 h⟩, Or.inl rfl⟩
    · exact ⟨⟨rfl, good_1101 h⟩, Or.inr rfl⟩

theorem sum_comp_four_isFree {β : Type*} [AddCommMonoid β] {t c : ℕ} (h : 2 ^ t < 3 ^ c)
    (G : List Bool → β) :
    ∑ u ∈ comp 4 t c, (if isFree u then G u else 0) =
      G [true, true, true, false] + G [true, true, false, true] := by
  rw [← sum_filter, filter_isFree_comp h, sum_pair (by decide)]

theorem take_four_append {u v : List Bool} (hu : u.length = 4) : (u ++ v).take 4 = u := by
  exact List.take_left' hu

/-- Completions from a ballot state beginning with `1110` or `1101`: exactly twice the
completions from `(t + 4, c + 3)`. -/
theorem card_free_eq {t c : ℕ} (h : 2 ^ t < 3 ^ c) (m : ℕ) :
    ((comp (4 + m) t c).filter (fun w => isFree (w.take 4))).card =
      2 * (comp m (t + 4) (c + 3)).card := by
  rw [card_filter, sum_comp_add]
  have : ∀ u ∈ comp 4 t c,
      (∑ v ∈ comp m (t + 4) (c + u.count true), if isFree ((u ++ v).take 4) then 1 else 0) =
        if isFree u then (comp m (t + 4) (c + u.count true)).card else 0 := by
    intro u hu
    simp only [take_four_append (mem_comp.mp hu).1]
    split_ifs <;> simp
  rw [sum_congr rfl this, sum_comp_four_isFree h]
  simp only [List.count_cons, List.count_nil]
  norm_num
  ring

/-- `N(t,c) ≤ 128 · N(t+4,c+3)` from a ballot state, via `16 · N(t+4,c+4)`. -/
theorem card_comp_le_128 {t c : ℕ} (h : 2 ^ t < 3 ^ c) (m : ℕ) :
    (comp (4 + m) t c).card ≤ 128 * (comp m (t + 4) (c + 3)).card := by
  have h4 : 2 ^ (t + 4) < 3 ^ (c + 3) := lt_shift4 h
  calc (comp (4 + m) t c).card
      = ∑ u ∈ comp 4 t c, (comp m (t + 4) (c + u.count true)).card := card_comp_add _ _ _ _
    _ ≤ ∑ u ∈ comp 4 t c, (comp m (t + 4) (c + 3 + 1)).card := by
        refine sum_le_sum fun u hu => card_comp_mono _ _ ?_
        have := List.count_le_length (a := true) (l := u)
        rw [(mem_comp.mp hu).1] at this
        omega
    _ = (comp 4 t c).card * (comp m (t + 4) (c + 3 + 1)).card := by
        rw [sum_const, smul_eq_mul]
    _ ≤ 16 * (8 * (comp m (t + 4) (c + 3)).card) :=
        Nat.mul_le_mul (card_comp_le 4 t c) (card_comp_succ_le h4 m)
    _ = 128 * (comp m (t + 4) (c + 3)).card := by ring

/-- **(c)** At least a `1/64` share of the completions of a ballot state begin with a free
block `1110` or `1101`. -/
theorem card_comp_le_64_free {t c : ℕ} (h : 2 ^ t < 3 ^ c) (m : ℕ) :
    (comp (4 + m) t c).card ≤ 64 * ((comp (4 + m) t c).filter (fun w => isFree (w.take 4))).card := by
  rw [card_free_eq h]
  have := card_comp_le_128 h m
  omega

/-! ### The counting supermartingale -/

/-- Block `j`: the letters at offsets `4j, …, 4j+3` of a completion. -/
def block (j : ℕ) (w : List Bool) : List Bool := (w.drop (4 * j)).take 4

/-- Weight of block `j`: `f j (past)` on the event `E_j` (free block), `1` otherwise. -/
noncomputable def blockFactor (f : ℕ → List Bool → ℝ) (j : ℕ) (w : List Bool) : ℝ :=
  if isFree (block j w) then f j (w.take (4 * j)) else 1

/-- The normalized weight: white blocks are divided by `1 - η / 64`. -/
noncomputable def normFactor (η : ℝ) (white : ℕ → List Bool → Prop)
    [∀ j p, Decidable (white j p)] (f : ℕ → List Bool → ℝ) (j : ℕ) (w : List Bool) : ℝ :=
  blockFactor f j w * (if white j (w.take (4 * j)) then (1 - η / 64)⁻¹ else 1)

theorem block_zero_append {u v : List Bool} (hu : u.length = 4) : block 0 (u ++ v) = u := by
  simp only [block, Nat.mul_zero, List.drop_zero]
  exact take_four_append hu

theorem block_succ_append {u v : List Bool} (hu : u.length = 4) (j : ℕ) :
    block (j + 1) (u ++ v) = block j v := by
  have h1 : u.drop (4 * (j + 1)) = [] := List.drop_eq_nil_of_le (by omega)
  have h2 : 4 * (j + 1) - u.length = 4 * j := by omega
  simp only [block]
  rw [List.drop_append, h1, h2, List.nil_append]

theorem take_succ_append {u v : List Bool} (hu : u.length = 4) (j : ℕ) :
    (u ++ v).take (4 * (j + 1)) = u ++ v.take (4 * j) := by
  have h1 : u.take (4 * (j + 1)) = u := List.take_of_length_le (by omega)
  have h2 : 4 * (j + 1) - u.length = 4 * j := by omega
  rw [List.take_append, h1, h2]

theorem comp_eq_empty {r t c : ℕ} (h : ¬ 2 ^ t < 3 ^ c) : comp r t c = ∅ := by
  ext w
  simp only [mem_comp, Finset.notMem_empty, iff_false, not_and]
  intro _ hg
  exact h (good_head hg)

/-- One block of the supermartingale step, in real numbers: from a ballot state, the free-block
weight `f₀ ∈ [0,1]` and the white normalization `w₀` keep the completion mass. -/
theorem first_block_mass {t c : ℕ} (h : 2 ^ t < 3 ^ c) (m : ℕ) (η : ℝ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (f0 : ℝ) (hf1 : f0 ≤ 1) (white0 : Prop) [Decidable white0]
    (hfw : white0 → f0 ≤ 1 - η) :
    ∑ u ∈ comp 4 t c, ((if isFree u then f0 else 1) *
        (if white0 then (1 - η / 64)⁻¹ else 1)) * ((comp m (t + 4) (c + u.count true)).card : ℝ)
      ≤ ((comp (4 + m) t c).card : ℝ) := by
  have h128 : ((comp (4 + m) t c).card : ℝ) ≤ 128 * ((comp m (t + 4) (c + 3)).card : ℝ) := by
    exact_mod_cast card_comp_le_128 h m
  set N : List Bool → ℝ := fun u => ((comp m (t + 4) (c + u.count true)).card : ℝ) with hN
  set N3 : ℝ := ((comp m (t + 4) (c + 3)).card : ℝ)
  have hS : ((comp (4 + m) t c).card : ℝ) = ∑ u ∈ comp 4 t c, N u := by
    rw [card_comp_add]; push_cast; rfl
  have hfree : ∑ u ∈ comp 4 t c, (if isFree u then N u else 0) = 2 * N3 := by
    rw [sum_comp_four_isFree h]
    simp only [hN, List.count_cons, List.count_nil]
    norm_num
    ring
  have hsplit : ∑ u ∈ comp 4 t c, (if isFree u then f0 else 1) * N u =
      ∑ u ∈ comp 4 t c, N u - (1 - f0) * ∑ u ∈ comp 4 t c, (if isFree u then N u else 0) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  have hN3 : 0 ≤ N3 := Nat.cast_nonneg _
  set S := ((comp (4 + m) t c).card : ℝ)
  have key : ∑ u ∈ comp 4 t c, ((if isFree u then f0 else 1) *
        (if white0 then (1 - η / 64)⁻¹ else 1)) * N u =
      (if white0 then (1 - η / 64)⁻¹ else 1) * (S - (1 - f0) * (2 * N3)) := by
    rw [hS, ← hfree, ← hsplit, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    ring
  change ∑ u ∈ comp 4 t c, ((if isFree u then f0 else 1) *
        (if white0 then (1 - η / 64)⁻¹ else 1)) * N u ≤ S
  rw [key]
  split_ifs with hw
  · have hρ : 0 < 1 - η / 64 := by linarith
    rw [inv_mul_le_iff₀ hρ]
    have := hfw hw
    nlinarith
  · nlinarith

/-- The normalized supermartingale bound: the normalized mass never exceeds the number of
completions. Induction on the number `B` of blocks, peeling the first block. -/
theorem sum_prod_normFactor_le (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    ∀ (B : ℕ) (white : ℕ → List Bool → Prop) [∀ j p, Decidable (white j p)]
      (f : ℕ → List Bool → ℝ), (∀ j p, 0 ≤ f j p) → (∀ j p, f j p ≤ 1) →
      (∀ j p, white j p → f j p ≤ 1 - η) → ∀ (r t c : ℕ), 4 * B ≤ r →
      ∑ w ∈ comp r t c, ∏ j ∈ range B, normFactor η white f j w ≤ ((comp r t c).card : ℝ) := by
  have hρ : 0 < 1 - η / 64 := by linarith
  intro B
  induction B with
  | zero =>
    intro white _ f _ _ _ r t c _
    simp
  | succ B ih =>
    intro white _ f hf0 hf1 hfw r t c hr
    obtain ⟨m, rfl⟩ : ∃ m, r = 4 + m := ⟨r - 4, by omega⟩
    by_cases hv : 2 ^ t < 3 ^ c
    swap
    · simp [comp_eq_empty hv]
    rw [sum_comp_add]
    refine le_trans (sum_le_sum fun u hu => ?_) (first_block_mass hv m η hη0 hη1 (f 0 [])
      (hf1 0 []) (white 0 []) (hfw 0 []))
    have hu4 : u.length = 4 := (mem_comp.mp hu).1
    have hsplit : ∀ v, ∏ j ∈ range (B + 1), normFactor η white f j (u ++ v) =
        (∏ j ∈ range B, normFactor η (fun j p => white (j + 1) (u ++ p))
          (fun j p => f (j + 1) (u ++ p)) j v) *
        ((if isFree u then f 0 [] else 1) * (if white 0 [] then (1 - η / 64)⁻¹ else 1)) := by
      intro v
      rw [prod_range_succ']
      congr 1
      · refine prod_congr rfl fun j _ => ?_
        simp only [normFactor, blockFactor, block_succ_append hu4, take_succ_append hu4]
      · unfold normFactor blockFactor
        rw [block_zero_append hu4]
        by_cases hw0 : white 0 [] <;> simp [hw0]
    simp only [hsplit]
    rw [← sum_mul, mul_comm]
    have hA : 0 ≤ (if isFree u then f 0 [] else 1) * (if white 0 [] then (1 - η / 64)⁻¹ else 1) := by
      apply mul_nonneg
      · split_ifs
        · exact hf0 0 []
        · exact zero_le_one
      · split_ifs
        · exact inv_nonneg.mpr hρ.le
        · exact zero_le_one
    apply mul_le_mul_of_nonneg_left _ hA
    exact ih (fun j p => white (j + 1) (u ++ p)) (fun j p => f (j + 1) (u ++ p))
      (fun j p => hf0 _ _) (fun j p => hf1 _ _) (fun j p hw => hfw _ _ hw) m (t + 4)
      (c + u.count true) (by omega)

/-- **(d) The counting supermartingale, general weights.** Blocks sit at offsets `4j`
(`j < B`, `4B ≤ r`) of the completions of `(t, c)`. Block `j` carries the weight `f j (past)` on
the free event `E_j` and `1` otherwise, where `0 ≤ f ≤ 1` and `f ≤ 1 - η` on white blocks. If
every completion has at least `W` white blocks then the total weight is at most
`N · (1 - η/64)^W`. -/
theorem sum_prod_blockFactor_le (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (white : ℕ → List Bool → Prop) [∀ j p, Decidable (white j p)]
    (f : ℕ → List Bool → ℝ) (hf0 : ∀ j p, 0 ≤ f j p) (hf1 : ∀ j p, f j p ≤ 1)
    (hfw : ∀ j p, white j p → f j p ≤ 1 - η) (B r t c W : ℕ) (hr : 4 * B ≤ r)
    (hW : ∀ w ∈ comp r t c, W ≤ ((range B).filter (fun j => white j (w.take (4 * j)))).card) :
    ∑ w ∈ comp r t c, ∏ j ∈ range B, blockFactor f j w ≤
      ((comp r t c).card : ℝ) * (1 - η / 64) ^ W := by
  have hρ : 0 < 1 - η / 64 := by linarith
  have hρ1 : 1 - η / 64 ≤ 1 := by linarith
  calc ∑ w ∈ comp r t c, ∏ j ∈ range B, blockFactor f j w
      ≤ ∑ w ∈ comp r t c, (∏ j ∈ range B, normFactor η white f j w) * (1 - η / 64) ^ W := by
        refine sum_le_sum fun w hw => ?_
        have hfac : ∀ j, blockFactor f j w = normFactor η white f j w *
            (if white j (w.take (4 * j)) then 1 - η / 64 else 1) := by
          intro j
          unfold normFactor
          split_ifs
          · rw [mul_assoc, inv_mul_cancel₀ hρ.ne', mul_one]
          · ring
        rw [prod_congr rfl fun j _ => hfac j, prod_mul_distrib, prod_ite, prod_const_one,
          mul_one, prod_const]
        have hnn : 0 ≤ ∏ j ∈ range B, normFactor η white f j w := by
          refine prod_nonneg fun j _ => ?_
          unfold normFactor blockFactor
          apply mul_nonneg
          · split_ifs
            · exact hf0 _ _
            · exact zero_le_one
          · split_ifs
            · exact inv_nonneg.mpr hρ.le
            · exact zero_le_one
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1 (hW w hw)) hnn
    _ = (∑ w ∈ comp r t c, ∏ j ∈ range B, normFactor η white f j w) * (1 - η / 64) ^ W := by
        rw [sum_mul]
    _ ≤ ((comp r t c).card : ℝ) * (1 - η / 64) ^ W :=
        mul_le_mul_of_nonneg_right
          (sum_prod_normFactor_le η hη0 hη1 B white f hf0 hf1 hfw r t c hr)
          (pow_nonneg hρ.le W)

/-- **(d) The counting supermartingale, indicator form.** With weight `1 - η` exactly on the
blocks that are free (`1110`/`1101`) and white, and `1` otherwise:
`∑_w ∏_j (1-η)^{1[E_j ∧ white_j]} ≤ N · (1 - η/64)^W`. -/
theorem sum_prod_free_white_le (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (white : ℕ → List Bool → Prop) [∀ j p, Decidable (white j p)] (B r t c W : ℕ)
    (hr : 4 * B ≤ r)
    (hW : ∀ w ∈ comp r t c, W ≤ ((range B).filter (fun j => white j (w.take (4 * j)))).card) :
    ∑ w ∈ comp r t c, ∏ j ∈ range B,
        (if isFree (block j w) ∧ white j (w.take (4 * j)) then 1 - η else 1) ≤
      ((comp r t c).card : ℝ) * (1 - η / 64) ^ W := by
  have h := sum_prod_blockFactor_le η hη0 hη1 white (fun j p => if white j p then 1 - η else 1)
    (fun j p => by split_ifs <;> linarith) (fun j p => by split_ifs <;> linarith)
    (fun j p hw => by simp [hw]) B r t c W hr hW
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun w _ => prod_congr rfl fun j _ => ?_
  unfold blockFactor
  by_cases h1 : isFree (block j w) <;> by_cases h2 : white j (w.take (4 * j)) <;> simp [h1, h2]

/-- **(d), absolute positions.** The same bound for the words `p ++ w`, `w` a completion of
`(t, c)`, with block `j` at absolute position `|p| + 4j` and whiteness read on the absolute
prefix before it. For `V_L` take `p = 111011`, `(t, c) = (6, 5)`, `r = L - 6`: block `j`
starts at `t_j = 6 + 4j`. -/
theorem sum_prod_free_white_le_prefix (p : List Bool) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (white : ℕ → List Bool → Prop) [∀ j q, Decidable (white j q)] (B r t c W : ℕ)
    (hr : 4 * B ≤ r)
    (hW : ∀ v ∈ (comp r t c).image (p ++ ·),
      W ≤ ((range B).filter (fun j => white j (v.take (p.length + 4 * j)))).card) :
    ∑ v ∈ (comp r t c).image (p ++ ·), ∏ j ∈ range B,
        (if isFree ((v.drop (p.length + 4 * j)).take 4) ∧ white j (v.take (p.length + 4 * j))
          then 1 - η else 1) ≤
      ((comp r t c).card : ℝ) * (1 - η / 64) ^ W := by
  have hd : ∀ (w : List Bool) (j : ℕ), (p ++ w).drop (p.length + 4 * j) = w.drop (4 * j) := by
    intro w j
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 1
    omega
  have ht : ∀ (w : List Bool) (j : ℕ), (p ++ w).take (p.length + 4 * j) = p ++ w.take (4 * j) := by
    intro w j
    rw [List.take_append, List.take_of_length_le (by omega)]
    congr 2
    omega
  rw [sum_image (fun a _ b _ hab => List.append_cancel_left hab)]
  have h := sum_prod_free_white_le η hη0 hη1 (fun j q => white j (p ++ q)) B r t c W hr
    (fun w hw => by
      have := hW (p ++ w) (mem_image.mpr ⟨w, hw, rfl⟩)
      simpa only [ht] using this)
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun w _ => prod_congr rfl fun j _ => ?_
  simp only [hd, ht, block]
  exact if_congr Iff.rfl rfl rfl

/-! ### The same statements with the horizon `L` as a parameter -/

/-- `N L t c`: the number of completions `w ∈ {0,1}^{L-t}` of the state `(t, c)` keeping
`3 ^ (c + |w_{<j}|₁) > 2 ^ (t + j)` for every `j ≤ L - t`. -/
def N (L t c : ℕ) : ℕ := (comp (L - t) t c).card

theorem mem_comp_iff {r t c : ℕ} {w : List Bool} :
    w ∈ comp r t c ↔
      w.length = r ∧ ∀ j ≤ r, 2 ^ (t + j) < 3 ^ (c + (w.take j).count true) := by
  rw [mem_comp, good_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h1 ▸ h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h1 ▸ h2⟩

/-- **(a)** `N` is monotone in `c`. -/
theorem N_mono (L t : ℕ) {c c' : ℕ} (hc : c ≤ c') : N L t c ≤ N L t c' :=
  card_comp_mono _ _ hc

/-- **(b)** `N(t, c+1) ≤ 8 · N(t, c)` for every ballot state `(t, c)`. -/
theorem N_succ_le (L : ℕ) {t c : ℕ} (h : 2 ^ t < 3 ^ c) : N L t (c + 1) ≤ 8 * N L t c :=
  card_comp_succ_le h _

/-- `N(t, c) ≤ 16 · N(t+4, c+4) ≤ 128 · N(t+4, c+3)` when `t + 4 ≤ L`. -/
theorem N_le_128 (L : ℕ) {t c : ℕ} (h : 2 ^ t < 3 ^ c) (hL : t + 4 ≤ L) :
    N L t c ≤ 128 * N L (t + 4) (c + 3) := by
  unfold N
  rw [show L - t = 4 + (L - (t + 4)) by omega]
  exact card_comp_le_128 h _

/-- The completions of `(t, c)` beginning with `1110` or `1101` number `2 · N(t+4, c+3)`. -/
theorem card_free_eq_N (L : ℕ) {t c : ℕ} (h : 2 ^ t < 3 ^ c) (hL : t + 4 ≤ L) :
    ((comp (L - t) t c).filter (fun w => isFree (w.take 4))).card = 2 * N L (t + 4) (c + 3) := by
  unfold N
  rw [show L - t = 4 + (L - (t + 4)) by omega]
  exact card_free_eq h _

/-- **(c)** From a ballot state with `t + 4 ≤ L`, at least `N(t,c)/64` completions begin
with `1110` or `1101`. -/
theorem N_le_64_free (L : ℕ) {t c : ℕ} (h : 2 ^ t < 3 ^ c) (hL : t + 4 ≤ L) :
    N L t c ≤ 64 * ((comp (L - t) t c).filter (fun w => isFree (w.take 4))).card := by
  unfold N
  rw [show L - t = 4 + (L - (t + 4)) by omega]
  exact card_comp_le_64_free h _

#print axioms card_comp_succ_le
#print axioms card_comp_le_64_free
#print axioms sum_prod_blockFactor_le
#print axioms sum_prod_free_white_le
#print axioms sum_prod_free_white_le_prefix
#print axioms N_le_64_free

end CollatzConjecture.BallotFreeBlockCount
