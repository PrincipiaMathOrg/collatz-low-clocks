import Mathlib
import Collatz.Ledger.CycleFormula
import Collatz.Community.Ledger.ChristoffelHeights

/-!
# The sparse family T1: validity at every large near-critical shape, and the mod-5 exclusion

Notation of family-valid.md and d-reading.md §3. For a shape `(K, S)` put `q = 2K − S`,
`p = K − q`. The Christoffel path is `t_n = ct S K n = ⌈nS/K⌉` and its heights are
`d_n = heights S K n = (−nS) mod K` (both from `ChristoffelHeights`).

The T1 word has path `P_n = t_n + h(d_n)` with the step function
`h = 1` on `[1, q−2) ∪ [q+5, p) ∪ [K−6, K−3)` and `0` elsewhere on `[0, K)`
(jumps `− + − + − + −` at `0, 1, q−2, q+5, p, K−6, K−3`).

* **Stage 1 (arithmetic).** `crit_of_nearCrit`: if `2^(S−1) < 3^K < 2^(S+1)`, `gcd(S,K) = 1`
  and `K ≥ 69`, then `q ≥ 7`, `2q + 11 ≤ K` and `K + 2 ≤ 3q` (the closed-form T1 criterion).
  Power inequalities `4096·8^K ≤ 9^K` (`K ≥ 71`) and `16·27^K ≤ 32^K` (`K ≥ 17`); `K = 69, 70`
  by a finite check.
* **Stage 2 (validity + defect polynomial).** Under the criterion:
  `letter_mem`: every letter `P_{n+1} − P_n` is `1` or `2`;
  `wordT1_sum`, `wordT1_length`: the word has `K` letters summing to `S`;
  `exponent_eq`: `K·P_i − iS = d_i + K·h(d_i)`;
  `defect_eq`: in any commutative ring with `z^K = 2`,
  `(z − 1)·Σ_{i<K} z^{K P_i − iS} = 1 − z + z^{q−2} − z^{q+5} + z^{p} − z^{K−6} + z^{K−3}`.
* **Stage 3 (mod-5 exclusion, sparse-W).** `five_dvd_D`, `not_five_dvd_wordNumerator`,
  `not_cycle`: if moreover `K ≡ 3`, `S ≡ 1 (mod 4)` then `5 ∣ 2^S − 3^K` but `5 ∤ N₀(T1)`,
  so the T1 word is not a cycle word (`¬ AffineWord w x x` for every `x`).
  `T1_valid_and_not_cycle` packages all three stages at near-critical coprime `K ≥ 69`.
-/

namespace CollatzConjecture.SparseFamilyT1

open Finset CollatzConjecture.Ceiling.SingleSwapTrinomial CollatzConjecture.Ceiling.ChristoffelHeights

/-! ## Stage 1: arithmetic -/

theorem nine_pow_ge (n : ℕ) : 4096 * 8 ^ (71 + n) ≤ 9 ^ (71 + n) := by
  rw [pow_add, pow_add]
  have h1 : 4096 * 8 ^ 71 ≤ 9 ^ 71 := by norm_num
  have h2 : 8 ^ n ≤ 9 ^ n := Nat.pow_le_pow_left (by norm_num) n
  calc 4096 * (8 ^ 71 * 8 ^ n) = (4096 * 8 ^ 71) * 8 ^ n := by ring
    _ ≤ 9 ^ 71 * 9 ^ n := Nat.mul_le_mul h1 h2

theorem thirtytwo_pow_ge (n : ℕ) : 16 * 27 ^ (17 + n) ≤ 32 ^ (17 + n) := by
  rw [pow_add, pow_add]
  have h1 : 16 * 27 ^ 17 ≤ 32 ^ 17 := by norm_num
  have h2 : 27 ^ n ≤ 32 ^ n := Nat.pow_le_pow_left (by norm_num) n
  calc 16 * (27 ^ 17 * 27 ^ n) = (16 * 27 ^ 17) * 27 ^ n := by ring
    _ ≤ 32 ^ 17 * 32 ^ n := Nat.mul_le_mul h1 h2

/-- The closed-form T1 criterion (family-valid §0), with `q = 2K − S`. -/
def Crit (K q : ℕ) : Prop := 7 ≤ q ∧ 2 * q + 11 ≤ K ∧ K + 2 ≤ 3 * q

/-- `3^K < 2^(S+1)` and `K ≥ 17` force `3S + 2 ≤ 5K`, i.e. `K + 2 ≤ 3q`. -/
theorem upper_lin {K S : ℕ} (hK : 17 ≤ K) (h1 : 2 ^ (S - 1) < 3 ^ K) : 3 * S + 2 ≤ 5 * K := by
  by_contra hB
  rw [not_le] at hB
  rcases Nat.eq_zero_or_pos S with h0 | hS
  · subst h0; omega
  obtain ⟨T, rfl⟩ : ∃ T, S = T + 1 := ⟨S - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  have hc : (2 ^ T) ^ 3 < (3 ^ K) ^ 3 := Nat.pow_lt_pow_left h1 (by norm_num)
  rw [← pow_mul, ← pow_mul] at hc
  have h32 : 32 ^ K ≤ 16 * 2 ^ (T * 3) := by
    calc 32 ^ K = 2 ^ (5 * K) := by rw [pow_mul]; norm_num
      _ ≤ 2 ^ (T * 3 + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = 16 * 2 ^ (T * 3) := by rw [pow_add]; ring
  have h27 : 3 ^ (K * 3) = 27 ^ K := by rw [mul_comm, pow_mul]; norm_num
  have := thirtytwo_pow_ge (K - 17)
  rw [show 17 + (K - 17) = K by omega] at this
  omega

/-- The second linear condition: `3K + 11 ≤ 2S` (i.e. `2q + 11 ≤ K`). -/
theorem lower_lin {K S : ℕ} (hK : 69 ≤ K) (h1 : 2 ^ (S - 1) < 3 ^ K) (h2 : 3 ^ K < 2 ^ (S + 1))
    (hc : Nat.Coprime S K) : 3 * K + 11 ≤ 2 * S := by
  by_contra hA
  rw [not_le] at hA
  by_cases hK71 : 71 ≤ K
  · have hsq : (3 ^ K) ^ 2 < (2 ^ (S + 1)) ^ 2 := Nat.pow_lt_pow_left h2 (by norm_num)
    rw [← pow_mul, ← pow_mul] at hsq
    have h9 : 3 ^ (K * 2) = 9 ^ K := by rw [mul_comm, pow_mul]; norm_num
    have h8 : 2 ^ ((S + 1) * 2) ≤ 4096 * 8 ^ K := by
      calc 2 ^ ((S + 1) * 2) ≤ 2 ^ (3 * K + 12) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4096 * 8 ^ K := by rw [pow_add, pow_mul]; norm_num; ring
    have := nine_pow_ge (K - 71)
    rw [show 71 + (K - 71) = K by omega] at this
    omega
  · have hK' : K = 69 ∨ K = 70 := by omega
    rcases hK' with rfl | rfl
    · have : 109 ≤ S := by
        by_contra h; rw [not_le] at h
        have : 2 ^ (S + 1) ≤ 2 ^ 109 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 109 < 3 ^ 69 := by norm_num
        omega
      omega
    · have hlo : 110 ≤ S := by
        by_contra h; rw [not_le] at h
        have : 2 ^ (S + 1) ≤ 2 ^ 110 := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 110 < 3 ^ 70 := by norm_num
        omega
      have hS : S = 110 := by omega
      subst hS
      norm_num at hc

/-- **Stage 1.** Every near-critical coprime shape with `K ≥ 69` satisfies the T1 criterion. -/
theorem crit_of_nearCrit {K S : ℕ} (hK : 69 ≤ K) (h1 : 2 ^ (S - 1) < 3 ^ K)
    (h2 : 3 ^ K < 2 ^ (S + 1)) (hc : Nat.Coprime S K) : Crit K (2 * K - S) := by
  have hA := lower_lin hK h1 h2 hc
  have hB := upper_lin (by omega) h1
  refine ⟨?_, ?_, ?_⟩ <;> omega

/-! ## Stage 2: the T1 word, its letters and its defect polynomial -/

/-- The T1 step function on `[0, K)`: `1` on `[1, q−2) ∪ [q+5, K−q) ∪ [K−6, K−3)`. -/
def hT1 (K q r : ℕ) : ℕ :=
  (if 1 ≤ r ∧ r < q - 2 then 1 else 0) + (if q + 5 ≤ r ∧ r < K - q then 1 else 0) +
    (if K - 6 ≤ r ∧ r < K - 3 then 1 else 0)

/-- The T1 path `P_n = t_n + h(d_n)`, `q = 2K − S`. -/
def pathT1 (S K n : ℕ) : ℤ := ct S K n + hT1 K (2 * K - S) (heights S K n)

/-- The T1 letters `e_n = P_{n+1} − P_n`. -/
def letterT1 (S K n : ℕ) : ℤ := pathT1 S K (n + 1) - pathT1 S K n

/-- The T1 word `e_0 … e_{K−1}` as a list of natural exponents. -/
def wordT1 (S K : ℕ) : List ℕ := (List.range K).map fun n => (letterT1 S K n).toNat

theorem letter_eq (S K n : ℕ) :
    letterT1 S K n = ce S K n + (hT1 K (2 * K - S) (heights S K (n + 1)) : ℤ) -
      hT1 K (2 * K - S) (heights S K n) := by
  unfold letterT1 pathT1; delta ce; ring

/-- **Validity.** Under the criterion every T1 letter is `1` or `2`. -/
theorem letter_mem {S K : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S)) (n : ℕ) :
    letterT1 S K n = 1 ∨ letterT1 S K n = 2 := by
  obtain ⟨h7, hA, hB⟩ := hc
  have hK : 0 < K := by omega
  have hce := K_mul_ce S K hK n
  have d0 := heights_lt S K hK n
  have d1 := heights_lt S K hK (n + 1)
  rw [letter_eq]
  generalize ce (S : ℤ) (K : ℤ) n = c at hce ⊢
  generalize heights S K n = d at hce d0 ⊢
  generalize heights S K (n + 1) = d' at hce d1 ⊢
  have hKz : (0 : ℤ) < K := by exact_mod_cast hK
  have hlo : 0 < c := by
    by_contra h
    rw [not_lt] at h
    have : (K : ℤ) * c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hKz.le h
    omega
  have hhi : c < 3 := by
    by_contra h
    rw [not_lt] at h
    have : (K : ℤ) * 3 ≤ K * c := mul_le_mul_of_nonneg_left h hKz.le
    omega
  have hc12 : c = 1 ∨ c = 2 := by omega
  rcases hc12 with rfl | rfl <;> unfold hT1 <;> push_cast <;> split_ifs <;> omega

theorem letter_pos {S K : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S)) (n : ℕ) :
    0 ≤ letterT1 S K n := by
  rcases letter_mem hS hc n with h | h <;> rw [h] <;> norm_num

theorem ct_zero (S K : ℕ) : ct S K 0 = 0 := by delta ct; simp

theorem ct_self (S K : ℕ) (hK : 0 < K) : ct S K K = S := by
  delta ct
  rw [show -((K : ℕ) * (S : ℤ)) = (K : ℤ) * (-(S : ℤ)) by ring,
    Int.mul_ediv_cancel_left _ (by exact_mod_cast hK.ne')]
  ring

theorem heights_zero (S K : ℕ) : heights S K 0 = 0 := by delta heights; simp

theorem heights_self (S K : ℕ) : heights S K K = 0 := by
  delta heights
  rw [show -((K : ℕ) * (S : ℤ)) = (K : ℤ) * (-(S : ℤ)) by ring, Int.mul_emod_right]
  rfl

theorem hT1_zero {K q : ℕ} (hK : 7 ≤ K) : hT1 K q 0 = 0 := by
  unfold hT1; split_ifs <;> omega

theorem pathT1_zero {S K : ℕ} (hK : 7 ≤ K) : pathT1 S K 0 = 0 := by
  rw [pathT1, ct_zero, heights_zero, hT1_zero hK]; simp

theorem pathT1_self {S K : ℕ} (hK : 7 ≤ K) : pathT1 S K K = S := by
  rw [pathT1, ct_self S K (by omega), heights_self, hT1_zero hK]; simp

theorem list_sum_range (f : ℕ → ℕ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The prefix sums of the T1 word are the path `P_i`. -/
theorem prefix_cast {S K : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S)) (i : ℕ) :
    ((∑ j ∈ range i, (letterT1 S K j).toNat : ℕ) : ℤ) = pathT1 S K i := by
  rw [Nat.cast_sum]
  rw [Finset.sum_congr rfl (fun j _ => Int.toNat_of_nonneg (letter_pos hS hc j))]
  unfold letterT1
  rw [Finset.sum_range_sub (f := pathT1 S K), pathT1_zero (by obtain ⟨_, _, _⟩ := hc; omega)]
  ring

theorem wordT1_length (S K : ℕ) : (wordT1 S K).length = K := by simp [wordT1]

theorem wordT1_sum {S K : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S)) :
    (wordT1 S K).sum = S := by
  have h := prefix_cast hS hc K
  rw [pathT1_self (by obtain ⟨_, _, _⟩ := hc; omega)] at h
  rw [wordT1, list_sum_range]
  exact_mod_cast h

/-- The defect exponents: `K·P_i − iS = d_i + K·h(d_i)`. -/
theorem exponent_eq (S K i : ℕ) (hK : 0 < K) :
    (K : ℤ) * pathT1 S K i - i * S =
      (heights S K i + K * hT1 K (2 * K - S) (heights S K i) : ℕ) := by
  have h := heights_cast S K hK i
  rw [path_christoffel] at h
  rw [pathT1]; push_cast; linarith

/-- Summing over the Christoffel heights is summing over `[0, K)` (coprime case). -/
theorem sum_heights {M : Type*} [AddCommMonoid M] {S K : ℕ} (hcop : Nat.Coprime S K)
    (F : ℕ → M) : ∑ i ∈ range K, F (heights S K i) = ∑ r ∈ range K, F r := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  have hinj : Set.InjOn (heights S K) (range K) := by
    intro a ha b hb hab
    have := heights_injective S K hcop (a₁ := ⟨a, by simpa using ha⟩)
      (a₂ := ⟨b, by simpa using hb⟩) hab
    simpa using congrArg Fin.val this
  have himg : (range K).image (heights S K) = range K := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_image, mem_range] at hx ⊢
      obtain ⟨a, _, rfl⟩ := hx
      exact heights_lt S K hK a
    · rw [card_image_of_injOn hinj]
  rw [← sum_image (f := F) hinj, himg]

theorem sum_ind {A : Type*} [CommRing A] (z : A) (K a b : ℕ) (hb : b ≤ K) :
    ∑ r ∈ range K, ((if a ≤ r ∧ r < b then 1 else 0 : ℕ) : A) * z ^ r =
      ∑ r ∈ Ico a b, z ^ r := by
  push_cast
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_range, mem_Ico]
  omega

theorem mul_geom_Ico {A : Type*} [CommRing A] (z : A) {a b : ℕ} (h : a ≤ b) :
    (z - 1) * ∑ r ∈ Ico a b, z ^ r = z ^ b - z ^ a := by
  rw [mul_comm, geom_sum_Ico_mul z h]

/-- **Defect polynomial** (family-valid Lemma 3, natural-exponent form): in any commutative
ring with `z^K = 2`, `(z − 1)·Σ_{i<K} z^{d_i + K h(d_i)} = G_T1(z)`. -/
theorem defect_eq_nat {A : Type*} [CommRing A] (z : A) {S K : ℕ} (hS : S < 2 * K)
    (hc : Crit K (2 * K - S)) (hcop : Nat.Coprime S K) (hz : z ^ K = 2) :
    (z - 1) * ∑ i ∈ range K, z ^ (heights S K i + K * hT1 K (2 * K - S) (heights S K i)) =
      1 - z + z ^ (2 * K - S - 2) - z ^ (2 * K - S + 5) + z ^ (K - (2 * K - S)) -
        z ^ (K - 6) + z ^ (K - 3) := by
  have e := sum_heights hcop (fun r => z ^ (r + K * hT1 K (2 * K - S) r))
  beta_reduce at e
  rw [e]
  obtain ⟨h7, hA, hB⟩ := hc
  set q := 2 * K - S with hq
  have hpt : ∀ r, z ^ (r + K * hT1 K q r) = z ^ r +
      ((if 1 ≤ r ∧ r < q - 2 then 1 else 0 : ℕ) : A) * z ^ r +
      ((if q + 5 ≤ r ∧ r < K - q then 1 else 0 : ℕ) : A) * z ^ r +
      ((if K - 6 ≤ r ∧ r < K - 3 then 1 else 0 : ℕ) : A) * z ^ r := by
    intro r
    rw [pow_add, pow_mul, hz]
    unfold hT1
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  simp only [hpt, Finset.sum_add_distrib]
  rw [sum_ind z K 1 (q - 2) (by omega), sum_ind z K (q + 5) (K - q) (by omega),
    sum_ind z K (K - 6) (K - 3) (by omega)]
  have g0 : (z - 1) * ∑ r ∈ range K, z ^ r = z ^ K - 1 := by rw [mul_comm, geom_sum_mul]
  have g1 := mul_geom_Ico z (show 1 ≤ q - 2 by omega)
  have g2 := mul_geom_Ico z (show q + 5 ≤ K - q by omega)
  have g3 := mul_geom_Ico z (show K - 6 ≤ K - 3 by omega)
  rw [pow_one] at g1
  linear_combination g0 + g1 + g2 + g3 + hz

/-- **Defect polynomial**, in the Lean-ready form of family-valid §6:
`(z − 1)·Σ_{i<K} z^{K P_i − iS} = 1 − z + z^{q−2} − z^{q+5} + z^{p} − z^{K−6} + z^{K−3}`. -/
theorem defect_eq {A : Type*} [CommRing A] (z : A) {S K : ℕ} (hS : S < 2 * K)
    (hc : Crit K (2 * K - S)) (hcop : Nat.Coprime S K) (hz : z ^ K = 2) :
    (z - 1) * ∑ i ∈ range K, z ^ ((K : ℤ) * pathT1 S K i - i * S).toNat =
      1 - z + z ^ (2 * K - S - 2) - z ^ (2 * K - S + 5) + z ^ (K - (2 * K - S)) -
        z ^ (K - 6) + z ^ (K - 3) := by
  have hK : 0 < K := by obtain ⟨_, _, _⟩ := hc; omega
  simp only [exponent_eq _ _ _ hK, Int.toNat_natCast]
  exact defect_eq_nat z hS hc hcop hz

/-! ## Stage 3: the mod-5 exclusion -/

theorem wordNumerator_range (f : ℕ → ℕ) (n : ℕ) :
    wordNumerator ((List.range n).map f) =
      ∑ i ∈ range n, 3 ^ (n - 1 - i) * 2 ^ (∑ j ∈ range i, f j) := by
  induction n with
  | zero => simp [wordNumerator]
  | succ n ih =>
    rw [List.range_succ, List.map_append, wordNumerator_append, ih, list_sum_range,
      Finset.sum_range_succ]
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, wordNumerator,
      pow_zero, mul_zero, add_zero, zero_add, pow_one, mul_one]
    rw [Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [← mul_assoc, ← pow_succ']
      congr 2
      omega
    · simp

theorem three_pow_mod (n : ℕ) : (3 : ZMod 5) ^ n = 3 ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul]
  rw [show (3 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul]

theorem two_pow_mod (n : ℕ) : (2 : ZMod 5) ^ n = 2 ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul]
  rw [show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow, one_mul]

/-- `5 ∣ D = 2^S − 3^K` on the class `K ≡ 3`, `S ≡ 1 (mod 4)`. -/
theorem five_dvd_D {S K : ℕ} (hK4 : K % 4 = 3) (hS4 : S % 4 = 1) :
    (5 : ℤ) ∣ 2 ^ S - 3 ^ K := by
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ S - 3 ^ K) 5).mp
  apply this
  push_cast
  rw [three_pow_mod, two_pow_mod, hK4, hS4]
  decide

/-- **Sparse-W at p = 5.** On the class `K ≡ 3`, `S ≡ 1 (mod 4)`, `5 ∤ N₀(T1)`. -/
theorem not_five_dvd_wordNumerator {S K : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S))
    (hcop : Nat.Coprime S K) (hK4 : K % 4 = 3) (hS4 : S % 4 = 1) :
    ¬ 5 ∣ wordNumerator (wordT1 S K) := by
  intro h5
  have hK : 0 < K := by obtain ⟨_, _, _⟩ := hc; omega
  have h0 : (wordNumerator (wordT1 S K) : ZMod 5) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h5
  have z2 : (3 : ZMod 5) ^ K = 2 := by rw [three_pow_mod, hK4]; decide
  have z3 : (3 : ZMod 5) ^ S = 3 := by rw [three_pow_mod, hS4]; decide
  rw [wordT1, wordNumerator_range] at h0
  push_cast at h0
  set E : ℕ → ℕ := fun i => heights S K i + K * hT1 K (2 * K - S) (heights S K i) with hE
  have hterm : ∀ i ∈ range K, (3 : ZMod 5) ^ (K - 1 - i) *
      2 ^ (∑ j ∈ range i, (letterT1 S K j).toNat) = 3 ^ (K - 1) * 3 ^ (E i) := by
    intro i hi
    rw [mem_range] at hi
    have hpre : K * (∑ j ∈ range i, (letterT1 S K j).toNat) = i * S + E i := by
      have h1 := prefix_cast hS hc i
      have h2 := exponent_eq S K i hK
      rw [← h1] at h2
      have : ((K * (∑ j ∈ range i, (letterT1 S K j).toNat) : ℕ) : ℤ) = ((i * S + E i : ℕ) : ℤ) := by
        push_cast at h2 ⊢; simp only [hE]; push_cast; linarith
      exact_mod_cast this
    rw [← z2, ← pow_mul, hpre, pow_add, mul_comm i S, pow_mul, z3, ← mul_assoc, ← pow_add,
      show K - 1 - i + i = K - 1 by omega]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at h0
  have hsum : ∑ i ∈ range K, (3 : ZMod 5) ^ (E i) = 0 := by
    have hu : (2 : ZMod 5) ^ (K - 1) * 3 ^ (K - 1) = 1 := by
      rw [← mul_pow, show (2 : ZMod 5) * 3 = 1 by decide, one_pow]
    calc ∑ i ∈ range K, (3 : ZMod 5) ^ (E i)
        = (2 ^ (K - 1) * 3 ^ (K - 1)) * ∑ i ∈ range K, (3 : ZMod 5) ^ (E i) := by rw [hu, one_mul]
      _ = 2 ^ (K - 1) * (3 ^ (K - 1) * ∑ i ∈ range K, (3 : ZMod 5) ^ (E i)) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hG := defect_eq_nat (3 : ZMod 5) hS hc hcop z2
  simp only [hE] at hsum
  rw [hsum, mul_zero] at hG
  obtain ⟨h7, hA, hB⟩ := hc
  rw [three_pow_mod (2 * K - S - 2), three_pow_mod (2 * K - S + 5), three_pow_mod (K - (2 * K - S)),
    three_pow_mod (K - 6), three_pow_mod (K - 3),
    show (2 * K - S - 2) % 4 = 3 by omega, show (2 * K - S + 5) % 4 = 2 by omega,
    show (K - (2 * K - S)) % 4 = 2 by omega, show (K - 6) % 4 = 1 by omega,
    show (K - 3) % 4 = 0 by omega] at hG
  revert hG
  decide

/-- **The T1 word is not a cycle** on the class `K ≡ 3`, `S ≡ 1 (mod 4)`. -/
theorem not_cycle {S K : ℕ} (hS : S < 2 * K) (hc : Crit K (2 * K - S))
    (hcop : Nat.Coprime S K) (hK4 : K % 4 = 3) (hS4 : S % 4 = 1) (x : ℕ) :
    ¬ AffineWord (wordT1 S K) x x := by
  intro hw
  have hf := affineWord_formula hw
  rw [wordT1_sum hS hc, wordT1_length] at hf
  apply not_five_dvd_wordNumerator hS hc hcop hK4 hS4
  rw [← ZMod.natCast_eq_zero_iff]
  have h := congrArg (Nat.cast : ℕ → ZMod 5) hf
  push_cast at h
  rw [two_pow_mod, three_pow_mod, hK4, hS4, show (3 : ZMod 5) ^ 3 = 2 ^ 1 by decide] at h
  linear_combination -h

/-- **Packaged.** At every near-critical coprime shape with `K ≥ 69` the T1 word is a valid
`{1,2}`-word with `K` letters summing to `S` and defect polynomial `G_T1`; if moreover
`K ≡ 3` and `S ≡ 1 (mod 4)`, then `5 ∣ 2^S − 3^K` and the T1 word is not a cycle. -/
theorem T1_valid_and_not_cycle {K S : ℕ} (hK : 69 ≤ K) (h1 : 2 ^ (S - 1) < 3 ^ K)
    (h2 : 3 ^ K < 2 ^ (S + 1)) (hcop : Nat.Coprime S K) :
    (∀ n, letterT1 S K n = 1 ∨ letterT1 S K n = 2) ∧
    (wordT1 S K).length = K ∧ (wordT1 S K).sum = S ∧
    (∀ {A : Type} [CommRing A] (z : A), z ^ K = 2 →
      (z - 1) * ∑ i ∈ range K, z ^ ((K : ℤ) * pathT1 S K i - i * S).toNat =
        1 - z + z ^ (2 * K - S - 2) - z ^ (2 * K - S + 5) + z ^ (K - (2 * K - S)) -
          z ^ (K - 6) + z ^ (K - 3)) ∧
    (K % 4 = 3 → S % 4 = 1 →
      (5 : ℤ) ∣ 2 ^ S - 3 ^ K ∧ ¬ 5 ∣ wordNumerator (wordT1 S K) ∧
        ∀ x, ¬ AffineWord (wordT1 S K) x x) := by
  have hc := crit_of_nearCrit hK h1 h2 hcop
  have hS : S < 2 * K := by
    have := lower_lin hK h1 h2 hcop; have := upper_lin (by omega) h1; omega
  refine ⟨letter_mem hS hc, wordT1_length S K, wordT1_sum hS hc,
    fun z hz => defect_eq z hS hc hcop hz, fun hK4 hS4 => ⟨five_dvd_D hK4 hS4,
      not_five_dvd_wordNumerator hS hc hcop hK4 hS4, not_cycle hS hc hcop hK4 hS4⟩⟩

end CollatzConjecture.SparseFamilyT1
