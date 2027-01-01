import Collatz.Community.Ledger.SparseBlockKraftCount
import Collatz.Community.Ledger.NineBitTransition
import Collatz.Ledger.MixedResiduesMore

/-! Bundle of three independent results (parts lean-0ecee28b315e, lean-d020e5964a64, lean-80a7b33f4dd8); each keeps its own namespace. -/


/-!
# Kraft leaf depth: counting equivalence and average depth (n-67379a524b, Theorems 1–3)

Abstract statements, no Collatz definitions. A *leaf assignment* of a finite set `S` at depth
`≤ D` is a map `w : α → List Bool` with `|w a| ≤ D` on `S` and `w a` never a prefix of `w b` for
`a ≠ b` in `S` (distinct leaves of one binary tree).

* `card_le_of_leaves` / `leaves_of_card_le` / `leaves_iff`: such an assignment exists iff
  `|S| ≤ 2^D` (Theorem 1; the converse uses words of length exactly `D`, a balanced code).
* `kraft_sum`: a leaf assignment has `∑ (1/2)^|w a| ≤ 1` (from `SparseBlockKraftCount.kraft_scaled`).
* `card_mul_logb_le_sum_depth`: Kraft mass `≤ 1` on `S ≠ ∅` gives
  `|S| · log₂ |S| ≤ ∑ depths` (average depth `≥ log₂ |S|`, Theorem 2).
* `fibre_bound`: a map injective on `S` into a finite label set `P` gives `|S| ≤ |P|` (Theorem 3).
-/

namespace CollatzConjecture.KraftLeafDepth

/-- Distinct leaves of one binary tree: no word of `S` is a prefix of another's. -/
def Leaves {α : Type*} (S : Finset α) (w : α → List Bool) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬ w a <+: w b

theorem injOn_of_leaves {α : Type*} {S : Finset α} {w : α → List Bool} (h : Leaves S w) :
    Set.InjOn w S := fun a ha b hb e => by
  by_contra ne; exact h a ha b hb ne (e ▸ List.prefix_refl _)

theorem image_prefix_free {α : Type*} [DecidableEq α] {S : Finset α} {w : α → List Bool}
    (h : Leaves S w) : ∀ x ∈ S.image w, ∀ y ∈ S.image w, x ≠ y → ¬ x <+: y := by
  simp only [Finset.mem_image]
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ ne
  exact h a ha b hb fun e => ne (e ▸ rfl)

/-- Theorem 1, (i) ⇒ (ii): leaves at depth `≤ D` number at most `2^D`. -/
theorem card_le_of_leaves {α : Type*} [DecidableEq α] {S : Finset α} {w : α → List Bool}
    {D : ℕ} (h : Leaves S w) (depth : ∀ a ∈ S, (w a).length ≤ D) : S.card ≤ 2 ^ D := by
  have hk := SparseBlockKraftCount.kraft_scaled (S.image w) D
    (by simp only [Finset.mem_image]; rintro _ ⟨a, ha, rfl⟩; exact depth a ha)
    (image_prefix_free h)
  rw [← Finset.card_image_of_injOn (injOn_of_leaves h)]
  calc (S.image w).card = ∑ _x ∈ S.image w, 1 := by simp
    _ ≤ ∑ x ∈ S.image w, 2 ^ (D - x.length) := Finset.sum_le_sum fun _ _ => Nat.one_le_two_pow
    _ ≤ 2 ^ D := hk

/-- The first `D` binary digits of `n`. -/
def bits (D n : ℕ) : List Bool := (List.range D).map n.testBit

theorem bits_inj {D m n : ℕ} (hm : m < 2 ^ D) (hn : n < 2 ^ D) (h : bits D m = bits D n) :
    m = n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < D
  · have := congrArg (fun l => l[i]?) h
    simpa [bits, hi] using this
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num)
      (by omega))), Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hn (Nat.pow_le_pow_right
      (by norm_num) (by omega)))]

/-- Theorem 1, (ii) ⇒ (i): `|S| ≤ 2^D` gives leaves all at depth exactly `D`. -/
theorem leaves_of_card_le {α : Type*} {S : Finset α} {D : ℕ} (hS : S.card ≤ 2 ^ D) :
    ∃ w : α → List Bool, Leaves S w ∧ ∀ a ∈ S, (w a).length = D := by
  classical
  obtain ⟨e⟩ : Nonempty (S ↪ Fin (2 ^ D)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hS)
  refine ⟨fun a => if h : a ∈ S then bits D (e ⟨a, h⟩) else [], ?_, fun a ha => by
    simp [ha, bits]⟩
  intro a ha b hb ne pre
  simp only [ha, hb, dite_true] at pre
  have e1 := pre.eq_of_length (by simp [bits])
  exact ne (congrArg Subtype.val (e.injective (Fin.ext (bits_inj (e _).2 (e _).2 e1))))

/-- Theorem 1: a leaf assignment at depth `≤ D` exists iff `|S| ≤ 2^D`. -/
theorem leaves_iff {α : Type*} [DecidableEq α] (S : Finset α) (D : ℕ) :
    (∃ w : α → List Bool, Leaves S w ∧ ∀ a ∈ S, (w a).length ≤ D) ↔ S.card ≤ 2 ^ D :=
  ⟨fun ⟨_, h, d⟩ => card_le_of_leaves h d, fun hS =>
    let ⟨w, h, d⟩ := leaves_of_card_le hS; ⟨w, h, fun a ha => (d a ha).le⟩⟩

/-- Kraft's inequality for a leaf assignment. -/
theorem kraft_sum {α : Type*} [DecidableEq α] {S : Finset α} {w : α → List Bool}
    (h : Leaves S w) : ∑ a ∈ S, (1 / 2 : ℝ) ^ (w a).length ≤ 1 := by
  set L := (S.image fun a => (w a).length).sup id
  have hlen : ∀ a ∈ S, (w a).length ≤ L := fun a ha =>
    Finset.le_sup (f := id) (Finset.mem_image_of_mem _ ha)
  have hk := SparseBlockKraftCount.kraft_scaled (S.image w) L
    (by simp only [Finset.mem_image]; rintro _ ⟨a, ha, rfl⟩; exact hlen a ha)
    (image_prefix_free h)
  rw [Finset.sum_image (injOn_of_leaves h)] at hk
  have hk' : (∑ a ∈ S, (2 : ℝ) ^ (L - (w a).length)) ≤ 2 ^ L := by exact_mod_cast hk
  have term : ∀ a ∈ S, (1 / 2 : ℝ) ^ (w a).length = (2 : ℝ) ^ (L - (w a).length) / 2 ^ L :=
    fun a ha => by
      rw [eq_div_iff (by positivity)]
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hlen a ha)
      rw [hk, Nat.add_sub_cancel_left, pow_add, ← mul_assoc, ← mul_pow]; norm_num
  rw [Finset.sum_congr rfl term, ← Finset.sum_div, div_le_one (by positivity)]
  exact hk'

/-- Theorem 2: Kraft mass `≤ 1` forces average depth `≥ log₂ |S|`. -/
theorem card_mul_logb_le_sum_depth {ι : Type*} (S : Finset ι) (d : ι → ℕ) (hS : S.Nonempty)
    (kraft : ∑ a ∈ S, (1 / 2 : ℝ) ^ d a ≤ 1) :
    (S.card : ℝ) * Real.logb 2 S.card ≤ ∑ a ∈ S, (d a : ℝ) := by
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have key : ∀ a ∈ S, Real.log S.card - d a * Real.log 2 ≤ S.card * (1 / 2 : ℝ) ^ d a - 1 :=
    fun a _ => by
      have hpos : 0 < (S.card : ℝ) * (1 / 2 : ℝ) ^ d a := by positivity
      have := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_mul hN.ne' (by positivity), Real.log_pow, one_div, Real.log_inv,
        mul_neg, ← sub_eq_add_neg] at this
      rw [one_div]; exact this
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  have h1 : (S.card : ℝ) * Real.log S.card ≤ (∑ a ∈ S, (d a : ℝ)) * Real.log 2 := by
    nlinarith [mul_le_mul_of_nonneg_left kraft hN.le]
  rw [Real.logb, mul_div_assoc', div_le_iff₀ hl2]
  exact h1

/-- Theorem 3 (fibre form): a labelling injective on `S` into `P` gives `|S| ≤ |P|`. -/
theorem fibre_bound {α β : Type*} {S : Finset α} {P : Finset β} (f : α → β)
    (maps : ∀ a ∈ S, f a ∈ P) (inj : Set.InjOn f S) : S.card ≤ P.card :=
  Finset.card_le_card_of_injOn f (fun a ha => maps a ha) inj

end CollatzConjecture.KraftLeafDepth


/-!
# Nine-bit simultaneous extension (n-2dbbad1716, n-f89c4aec0d)

`Blocks r n`: each aligned block `T^[9b] n, …, T^[9b+8] n` (`b < r`) of the first `9 r` shortcut
values of `n` has at least six odd values. Main theorem `nine_bit_extension`: for all
`x y i j r`, at least `11^r` integers `z ∈ [512^r, 2·512^r)` make both `x + 3^i z` and
`y + 3^j z` satisfy `Blocks r`.

* `digits_ge`: at least 11 digits `a < 512` keep both first blocks good, from
  `NineBitTransition.transition` through the bijection `q ↦ 3^(127 i) (q - x) mod 512`
  (`3^128 ≡ 1 mod 512`).
* `blocks_digit`: with `z = a + 512 z'` the remaining `r` blocks are those of
  `x' + 3^(i') z'`, `x' = T^[9](x + 3^i a)`, `i' = i + oddCount 9 (x + 3^i a)`.
* `count_ge`: the induction over `r` on `z < 512^r`; `blocks_add` moves it to `[512^r, 2·512^r)`.
-/

namespace CollatzConjecture.NineBitExtension

open NineBitTransition (T oddCount good iter_add_pow good_add good_mod transition)

/-- Every aligned nine-step block among the first `9 r` shortcut values has `≥ 6` odd values. -/
def Blocks (r n : ℕ) : Prop := ∀ b < r, good (T^[9 * b] n)

instance (r : ℕ) : DecidablePred (Blocks r) := fun n =>
  inferInstanceAs (Decidable (∀ b < r, good (T^[9 * b] n)))

theorem blocks_succ (r n : ℕ) : Blocks (r + 1) n ↔ good n ∧ Blocks r (T^[9] n) := by
  unfold Blocks
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by omega), fun b hb => ?_⟩
    have := h (b + 1) (by omega)
    rwa [show 9 * (b + 1) = 9 * b + 9 by ring, Function.iterate_add_apply] at this
  · rintro ⟨h0, h⟩ b hb
    rcases b with _ | b
    · simpa using h0
    · rw [show 9 * (b + 1) = 9 * b + 9 by ring, Function.iterate_add_apply]
      exact h b (by omega)

theorem blocks_add : ∀ r n m, Blocks r (n + 2 ^ (9 * r) * m) ↔ Blocks r n
  | 0, _, _ => by simp [Blocks]
  | r + 1, n, m => by
    have e : n + 2 ^ (9 * (r + 1)) * m = n + 2 ^ 9 * (2 ^ (9 * r) * m) := by ring
    have h3 : T^[9] n + 3 ^ oddCount 9 n * (2 ^ (9 * r) * m) =
        T^[9] n + 2 ^ (9 * r) * (3 ^ oddCount 9 n * m) := by ring
    rw [e, blocks_succ, blocks_succ, good_add, (iter_add_pow 9 n _).1, h3, blocks_add r]

theorem blocks_digit (r x i a z : ℕ) : Blocks (r + 1) (x + 3 ^ i * (a + 512 * z)) ↔
    good (x + 3 ^ i * a) ∧
      Blocks r (T^[9] (x + 3 ^ i * a) + 3 ^ (i + oddCount 9 (x + 3 ^ i * a)) * z) := by
  have e : x + 3 ^ i * (a + 512 * z) = x + 3 ^ i * a + 2 ^ 9 * (3 ^ i * z) := by ring
  have h3 : 3 ^ oddCount 9 (x + 3 ^ i * a) * (3 ^ i * z) =
      3 ^ (i + oddCount 9 (x + 3 ^ i * a)) * z := by ring
  rw [e, blocks_succ, good_add, (iter_add_pow 9 _ _).1, h3]

theorem pow128 (k : ℕ) : 3 ^ (128 * k) % 512 = 1 := by
  rw [pow_mul, Nat.pow_mod]; norm_num

theorem pow_mod128 (n : ℕ) : 3 ^ n % 512 = 3 ^ (n % 128) % 512 := by
  conv_lhs => rw [← Nat.mod_add_div n 128, pow_add, Nat.mul_mod, pow128, mul_one, Nat.mod_mod]

/-- The lift digit `a = 3^(127 i) (q + 512 - x % 512) % 512` hits `q` and `v + u q`. -/
theorem lift_mod {x i y j q u v : ℕ} (hq : q < 512) (hu : u = 3 ^ ((j + 127 * i) % 128) % 512)
    (hv : v = (y + u * (512 - x % 512)) % 512) :
    (x + 3 ^ i * (3 ^ (127 * i) * (q + 512 - x % 512) % 512)) % 512 = q ∧
      (y + 3 ^ j * (3 ^ (127 * i) * (q + 512 - x % 512) % 512)) % 512 = (v + u * q) % 512 := by
  set w := q + 512 - x % 512 with hw
  have one : 3 ^ (128 * i) ≡ 1 [MOD 512] := by unfold Nat.ModEq; simp [pow128]
  have hu' : 3 ^ (j + 127 * i) ≡ u [MOD 512] := by
    unfold Nat.ModEq; rw [hu, Nat.mod_mod, pow_mod128]
  have h1 : 3 ^ i * (3 ^ (127 * i) * w % 512) ≡ w [MOD 512] :=
    calc _ ≡ 3 ^ i * (3 ^ (127 * i) * w) [MOD 512] := Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
      _ = 3 ^ (128 * i) * w := by ring
      _ ≡ 1 * w [MOD 512] := Nat.ModEq.mul_right _ one
      _ = w := one_mul w
  have h2 : 3 ^ j * (3 ^ (127 * i) * w % 512) ≡ u * w [MOD 512] :=
    calc _ ≡ 3 ^ j * (3 ^ (127 * i) * w) [MOD 512] := Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
      _ = 3 ^ (j + 127 * i) * w := by ring
      _ ≡ u * w [MOD 512] := Nat.ModEq.mul_right _ hu'
  have hw' : 512 - x % 512 + q = w := by omega
  have h3 : v + u * q ≡ y + u * w [MOD 512] :=
    calc v + u * q ≡ y + u * (512 - x % 512) + u * q [MOD 512] :=
          Nat.ModEq.add_right _ (by rw [hv]; exact Nat.mod_modEq _ _)
      _ = y + u * w := by rw [add_assoc, ← mul_add, hw']
  constructor
  · have := Nat.ModEq.add_left x h1
    unfold Nat.ModEq at this; rw [this]; omega
  · exact (Nat.ModEq.add_left y h2).trans h3.symm

/-- At least 11 digits `a < 512` keep both first blocks good. -/
theorem digits_ge (x i y j : ℕ) :
    11 ≤ ((Finset.range 512).filter fun a => good (x + 3 ^ i * a) ∧ good (y + 3 ^ j * a)).card := by
  have he : (j + 127 * i) % 128 < 128 := Nat.mod_lt _ (by norm_num)
  have hv : (y + 3 ^ ((j + 127 * i) % 128) % 512 * (512 - x % 512)) % 512 < 512 :=
    Nat.mod_lt _ (by norm_num)
  refine (transition he hv).trans (Finset.card_le_card_of_injOn
    (fun q => 3 ^ (127 * i) * (q + 512 - x % 512) % 512) ?_ ?_)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq ⊢
    obtain ⟨hq, g1, g2⟩ := hq
    obtain ⟨l1, l2⟩ := lift_mod (y := y) (j := j) hq rfl rfl
    exact ⟨Nat.mod_lt _ (by norm_num), by rw [good_mod, l1]; exact g1,
      by rw [good_mod, l2]; exact g2⟩
  · intro q1 hq1 q2 hq2 h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hq1 hq2
    have h' : 3 ^ (127 * i) * (q1 + 512 - x % 512) % 512 =
        3 ^ (127 * i) * (q2 + 512 - x % 512) % 512 := h
    have e1 := (lift_mod (x := x) (i := i) (y := y) (j := j) hq1.1 rfl rfl).1
    have e2 := (lift_mod (x := x) (i := i) (y := y) (j := j) hq2.1 rfl rfl).1
    rw [← e1, ← e2, h']

set_option linter.constructorNameAsVariable false in
theorem count_ge : ∀ r x i y j : ℕ, 11 ^ r ≤ ((Finset.range (512 ^ r)).filter fun z =>
    Blocks r (x + 3 ^ i * z) ∧ Blocks r (y + 3 ^ j * z)).card
  | 0, x, i, y, j => by simp [Blocks]
  | r + 1, x, i, y, j => by
    set A := (Finset.range 512).filter fun a => good (x + 3 ^ i * a) ∧ good (y + 3 ^ j * a)
      with hA
    let F : ℕ → Finset ℕ := fun a => (Finset.range (512 ^ r)).filter fun z =>
      Blocks r (T^[9] (x + 3 ^ i * a) + 3 ^ (i + oddCount 9 (x + 3 ^ i * a)) * z) ∧
      Blocks r (T^[9] (y + 3 ^ j * a) + 3 ^ (j + oddCount 9 (y + 3 ^ j * a)) * z)
    have disj : ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
        Disjoint ((F a).image fun z => a + 512 * z) ((F b).image fun z => b + 512 * z) := by
      intro a ha b hb hab
      simp only [hA, Finset.mem_filter, Finset.mem_range] at ha hb
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_image] at hn1 hn2
      obtain ⟨z1, -, rfl⟩ := hn1
      obtain ⟨z2, -, h⟩ := hn2
      omega
    have sub : (A.biUnion fun a => (F a).image fun z => a + 512 * z) ⊆
        (Finset.range (512 ^ (r + 1))).filter fun z =>
          Blocks (r + 1) (x + 3 ^ i * z) ∧ Blocks (r + 1) (y + 3 ^ j * z) := by
      intro n hn
      simp only [Finset.mem_biUnion, Finset.mem_image] at hn
      obtain ⟨a, ha, z, hz, rfl⟩ := hn
      simp only [hA, Finset.mem_filter, Finset.mem_range] at ha
      simp only [F, Finset.mem_filter, Finset.mem_range] at hz
      simp only [Finset.mem_filter, Finset.mem_range, blocks_digit]
      refine ⟨?_, ⟨ha.2.1, hz.2.1⟩, ⟨ha.2.2, hz.2.2⟩⟩
      rw [pow_succ]; omega
    calc 11 ^ (r + 1) = 11 * 11 ^ r := by ring
      _ ≤ A.card * 11 ^ r := Nat.mul_le_mul_right _ (digits_ge x i y j)
      _ ≤ ∑ a ∈ A, (F a).card := by
        simpa only [smul_eq_mul] using Finset.card_nsmul_le_sum A (fun a => (F a).card) (11 ^ r)
          fun a _ => count_ge r _ _ _ _
      _ = ∑ a ∈ A, ((F a).image fun z => a + 512 * z).card := by
        refine Finset.sum_congr rfl fun a _ => (Finset.card_image_of_injective _ ?_).symm
        intro z1 z2 h; simp only at h; omega
      _ = (A.biUnion fun a => (F a).image fun z => a + 512 * z).card :=
        (Finset.card_biUnion disj).symm
      _ ≤ _ := Finset.card_le_card sub

/-- Nine-bit simultaneous extension: at least `11^r` integers `z ∈ [512^r, 2·512^r)` make both
`x + 3^i z` and `y + 3^j z` have `≥ 6` odd values in each aligned nine-block of the first `9 r`. -/
theorem nine_bit_extension (x y i j r : ℕ) :
    11 ^ r ≤ ((Finset.Ico (512 ^ r) (2 * 512 ^ r)).filter fun z =>
      Blocks r (x + 3 ^ i * z) ∧ Blocks r (y + 3 ^ j * z)).card := by
  refine (count_ge r x i y j).trans ((Finset.card_image_of_injective _
    (add_left_injective (512 ^ r))).symm.le.trans (Finset.card_le_card ?_))
  intro n hn
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hn
  obtain ⟨z, ⟨hz, h1, h2⟩, rfl⟩ := hn
  have key : ∀ c k, Blocks r (c + 3 ^ k * (z + 512 ^ r)) ↔ Blocks r (c + 3 ^ k * z) := by
    intro c k
    rw [show c + 3 ^ k * (z + 512 ^ r) = c + 3 ^ k * z + 2 ^ (9 * r) * 3 ^ k by
      rw [pow_mul]; ring]
    exact blocks_add r _ _
  simp only [Finset.mem_filter, Finset.mem_Ico, key]
  exact ⟨⟨by omega, by omega⟩, h1, h2⟩

end CollatzConjecture.NineBitExtension


/-!
# The alpha-278 bridge on profile (2;1,4), for every clock

Arithmetic core of the parametric comparable-helper family of n-444285df5d
(part lean-80a7b33f4dd8).  For `B(k) = 10 + 144 k` and helper `c = 10 + 144 v`
the shortcut word is: a fixed prefix `OEOO`, then `q` odd steps, then `t`
halvings, then the fixed suffix `278 → 139 → 209 → 314 → 157 → 236 → 118 → 59 → 89`.
So `T^(q+t+12) (9 c - 1) = 9 B(k) - 1` whenever
`3^(q+2) (17 + 243 v) = 2^q (1 + 2^t (278 + 4096 k))`.  Every `q, t` admits a
whole class of `k` modulo `3^(q+7)`, and the clock windows give `v < k` and the
lower ratio.  Membership of `B(k)`, `c` in `S`, and `Paid`, are not claimed.
-/

namespace CollatzConjecture.SparseAlpha278Bridge

open Function

theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  rw [show shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 from rfl]
  simp [Nat.even_iff, h]

theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  rw [show shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 from rfl]
  simp [Nat.even_iff, h]

/-- `t` halvings. -/
theorem iter_halve (t y : ℕ) : shortcutStep^[t] (2 ^ t * y) = y := by
  induction t generalizing y with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply]
    have e : 2 ^ (t + 1) * y = 2 * (2 ^ t * y) := by ring
    rw [e, step_even (by omega), Nat.mul_div_cancel_left _ (by norm_num), ih]

/-- `q` odd steps: `x + 1 = 2^q m` gives `3^q m - 1`. -/
theorem iter_odd (q m : ℕ) (hm : 1 ≤ m) :
    shortcutStep^[q] (2 ^ q * m - 1) = 3 ^ q * m - 1 := by
  induction q generalizing m with
  | zero => simp
  | succ q ih =>
    rw [iterate_succ_apply]
    have hX : 1 ≤ 2 ^ q * m := Nat.mul_pos (by positivity) hm
    have e : 2 ^ (q + 1) * m = 2 * (2 ^ q * m) := by ring
    have h1 : shortcutStep (2 ^ (q + 1) * m - 1) = 2 ^ q * (3 * m) - 1 := by
      rw [e, step_odd (by omega)]
      have : 2 ^ q * (3 * m) = 3 * (2 ^ q * m) := by ring
      omega
    rw [h1, ih (3 * m) (by omega)]
    have : 3 ^ q * (3 * m) = 3 ^ (q + 1) * m := by ring
    rw [this]

theorem prefix4 (v : ℕ) : shortcutStep^[4] (89 + 1296 * v) = 152 + 2187 * v := by
  simp only [iterate_succ_apply', iterate_zero_apply]
  have h1 : shortcutStep (89 + 1296 * v) = 134 + 1944 * v := by
    rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (134 + 1944 * v) = 67 + 972 * v := by
    rw [step_even (by omega)]; omega
  have h3 : shortcutStep (67 + 972 * v) = 101 + 1458 * v := by
    rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (101 + 1458 * v) = 152 + 2187 * v := by
    rw [step_odd (by omega)]; omega
  rw [h1, h2, h3, h4]

theorem suffix8 (k : ℕ) : shortcutStep^[8] (278 + 4096 * k) = 89 + 1296 * k := by
  simp only [iterate_succ_apply', iterate_zero_apply]
  have h1 : shortcutStep (278 + 4096 * k) = 139 + 2048 * k := by
    rw [step_even (by omega)]; omega
  have h2 : shortcutStep (139 + 2048 * k) = 209 + 3072 * k := by
    rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (209 + 3072 * k) = 314 + 4608 * k := by
    rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (314 + 4608 * k) = 157 + 2304 * k := by
    rw [step_even (by omega)]; omega
  have h5 : shortcutStep (157 + 2304 * k) = 236 + 3456 * k := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (236 + 3456 * k) = 118 + 1728 * k := by
    rw [step_even (by omega)]; omega
  have h7 : shortcutStep (118 + 1728 * k) = 59 + 864 * k := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (59 + 864 * k) = 89 + 1296 * k := by
    rw [step_odd (by omega)]; omega
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

/-- The bridge with the intermediate odd factor `w` explicit. -/
theorem bridge_of_w {q t k v w : ℕ} (hw : 17 + 243 * v = 2 ^ q * w)
    (hz : 3 ^ (q + 2) * w = 1 + 2 ^ t * (278 + 4096 * k)) :
    shortcutStep^[q + t + 12] (89 + 1296 * v) = 89 + 1296 * k := by
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, mul_zero] at hz; omega
    · exact h
  have e : q + t + 12 = 8 + (t + (q + 4)) := by omega
  rw [e, iterate_add_apply, iterate_add_apply, iterate_add_apply, prefix4]
  have e1 : 152 + 2187 * v = 2 ^ q * (9 * w) - 1 := by
    have : 2 ^ q * (9 * w) = 9 * (2 ^ q * w) := by ring
    omega
  have e2 : 3 ^ q * (9 * w) - 1 = 2 ^ t * (278 + 4096 * k) := by
    have : 3 ^ q * (9 * w) = 3 ^ (q + 2) * w := by ring
    omega
  rw [e1, iter_odd q (9 * w) (by omega), e2, iter_halve, suffix8]

/-- **Bridge.** `T^(q+t+12) (9 c - 1) = 9 B(k) - 1` for `c = 10+144 v`,
`B(k) = 10+144 k`, under the single Diophantine condition. -/
theorem bridge {q t k v : ℕ}
    (h : 3 ^ (q + 2) * (17 + 243 * v) = 2 ^ q * (1 + 2 ^ t * (278 + 4096 * k))) :
    shortcutStep^[q + t + 12] (9 * (10 + 144 * v) - 1) = 9 * (10 + 144 * k) - 1 := by
  have hcop : Nat.Coprime (2 ^ q) (3 ^ (q + 2)) :=
    Nat.Coprime.pow _ _ (by norm_num)
  have hdvd : 2 ^ q ∣ 17 + 243 * v :=
    hcop.dvd_of_dvd_mul_left ⟨_, h⟩
  obtain ⟨w, hw⟩ := hdvd
  have hz : 3 ^ (q + 2) * w = 1 + 2 ^ t * (278 + 4096 * k) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ q by positivity)
    rw [← h, hw]; ring
  have e1 : 9 * (10 + 144 * v) - 1 = 89 + 1296 * v := by omega
  have e2 : 9 * (10 + 144 * k) - 1 = 89 + 1296 * k := by omega
  rw [e1, e2]
  exact bridge_of_w hw hz

/-- **Address class.** For every `q, t` one class of `k` modulo `3^(q+7)`
solves the bridge condition, for every member. -/
theorem address (q t : ℕ) : ∃ r : ℕ, ∀ j : ℕ, ∃ v : ℕ,
    3 ^ (q + 2) * (17 + 243 * v) =
      2 ^ q * (1 + 2 ^ t * (278 + 4096 * (r + 3 ^ (q + 7) * j))) := by
  set M := 3 ^ (q + 7) with hM
  set c0 := 2 ^ q * 2 ^ t * 4096 with hc0
  set E := 2 ^ q * (1 + 2 ^ t * 278) with hE
  have hM1 : 1 < M := by rw [hM]; exact Nat.one_lt_pow (by omega) (by norm_num)
  have hcop : Nat.Coprime c0 M := by
    rw [hc0, hM]
    have h4096 : (4096 : ℕ) = 2 ^ 12 := by norm_num
    rw [h4096, ← pow_add, ← pow_add]
    exact Nat.Coprime.pow _ _ (by norm_num)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hM1
  have hm0 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hm; simp at hm
    · exact h
  set X := 17 * 3 ^ (q + 2) + (M - 1) * E with hX
  refine ⟨m * X, fun j => ?_⟩
  -- value of the right side
  have hR : 2 ^ q * (1 + 2 ^ t * (278 + 4096 * (m * X + M * j))) =
      E + c0 * m * X + c0 * M * j := by
    rw [hE, hc0]; ring
  have hmod : (E + c0 * m * X + c0 * M * j) % M = (17 * 3 ^ (q + 2)) % M := by
    have a1 : (c0 * m * X) % M = X % M := by
      rw [Nat.mul_mod (c0 * m) X M, hm, one_mul, Nat.mod_mod]
    have a2 : (E + X) % M = (17 * 3 ^ (q + 2)) % M := by
      have : E + X = 17 * 3 ^ (q + 2) + M * E := by
        rw [hX]
        have : (M - 1) * E + E = M * E := by
          rw [Nat.sub_mul, one_mul]
          have : E ≤ M * E := Nat.le_mul_of_pos_left E (by omega)
          omega
        omega
      rw [this, Nat.add_mul_mod_self_left]
    have e : E + c0 * m * X + c0 * M * j = (E + c0 * m * X) + M * (c0 * j) := by ring
    rw [e, Nat.add_mul_mod_self_left, Nat.add_mod, a1, ← Nat.add_mod, a2]
  have hsmall : 17 * 3 ^ (q + 2) < M := by
    have e : M = 243 * 3 ^ (q + 2) := by rw [hM]; ring
    have : 0 < 3 ^ (q + 2) := by positivity
    omega
  have hbig : 17 * 3 ^ (q + 2) ≤ E + c0 * m * X + c0 * M * j := by
    have : 17 * 3 ^ (q + 2) ≤ X := by rw [hX]; omega
    have hc1 : 0 < c0 := by rw [hc0]; positivity
    have : X ≤ c0 * m * X := Nat.le_mul_of_pos_left X (Nat.mul_pos hc1 hm0)
    omega
  rw [Nat.mod_eq_of_lt hsmall] at hmod
  have hdm := Nat.div_add_mod (E + c0 * m * X + c0 * M * j) M
  rw [hmod] at hdm
  generalize (E + c0 * m * X + c0 * M * j) / M = V at hdm
  refine ⟨V, ?_⟩
  rw [hR, ← hdm, hM]
  ring

/-- **Comparable from above.** If `3^q ≥ 2^(q+t+1)` and `k ≥ 2`, then the helper
is strictly below the buyer: `v < k`. -/
theorem helper_lt {q t k v : ℕ} (hk : 2 ≤ k) (hq : 2 ^ (q + t + 1) ≤ 3 ^ q)
    (h : 3 ^ (q + 2) * (17 + 243 * v) = 2 ^ q * (1 + 2 ^ t * (278 + 4096 * k))) :
    v < k := by
  set A := 2 ^ q
  set X := 2 ^ q * 2 ^ t
  set Y := 3 ^ q
  have hAX : A ≤ X := Nat.le_mul_of_pos_right _ (by positivity)
  have hYX : 2 * X ≤ Y := by
    have : 2 ^ (q + t + 1) = 2 * X := by simp only [X, pow_add]; ring
    omega
  have h' : 9 * Y * (17 + 243 * v) = A + 278 * X + 4096 * X * k := by
    have : 3 ^ (q + 2) = 9 * Y := by simp only [Y, pow_add]; ring
    rw [this] at h; rw [h]; simp only [A, X]; ring
  by_contra hv
  have hv' : k ≤ v := by omega
  have h1 : Y * k ≤ Y * v := Nat.mul_le_mul_left _ hv'
  have h2 : 2 * X * k ≤ Y * k := Nat.mul_le_mul_right k hYX
  have h3 : X * 2 ≤ X * k := Nat.mul_le_mul_left X hk
  have hX0 : 0 < X := by positivity
  have h4 : 9 * Y * (17 + 243 * v) = 153 * Y + 2187 * (Y * v) := by ring
  have h5 : 4096 * X * k = 4096 * (X * k) := by ring
  have h6 : 2 * X * k = 2 * (X * k) := by ring
  omega

/-- **Comparable from below.** If `3^q < 3 · 2^(q+t)` (minimal `q`), then
`4096 k < 6561 v + 459`, i.e. `c / B(k) > 4096/6561` up to the additive constant. -/
theorem helper_gt {q t k v : ℕ} (hq : 3 ^ q < 3 * 2 ^ (q + t))
    (h : 3 ^ (q + 2) * (17 + 243 * v) = 2 ^ q * (1 + 2 ^ t * (278 + 4096 * k))) :
    4096 * k < 6561 * v + 459 := by
  set A := 2 ^ q
  set X := 2 ^ q * 2 ^ t
  set Y := 3 ^ q
  have hYX : Y < 3 * X := by
    have : 2 ^ (q + t) = X := by simp only [X, pow_add]
    omega
  have h' : 9 * Y * (17 + 243 * v) = A + 278 * X + 4096 * X * k := by
    have : 3 ^ (q + 2) = 9 * Y := by simp only [Y, pow_add]; ring
    rw [this] at h; rw [h]; simp only [A, X]; ring
  have hY : 0 < Y := by positivity
  nlinarith

end CollatzConjecture.SparseAlpha278Bridge
