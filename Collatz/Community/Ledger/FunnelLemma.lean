import Mathlib

/-!
# Funnel lemma for `T_a` (n-8a597c5d38 §B)

For an odd multiplier `a`, let `T_a x = x / 2` for even `x` and `(a x + 1) / 2` for odd `x`.
This file proves the funnel lemma of research note n-8a597c5d38 §B
(fable-strategy (c)1, critic-302, critic-305 (B)), for every odd `a ≥ 3`:

1. **Affine formula** (`affine`, `c_bound`, `iterate_lt`). With `J = J a K x` odd steps among
   the first `K`, `2^K · T^K x = a^J x + c` with `c · 2^J < a^J · 2^K` (that is `c < a^J 2^{K−J}`),
   so `T^K x < 2 a^J` whenever `x < 2^K`.
2. **Shift law** (`shift`, `parity_mod`, `parity_congr`, `mod_eq_of_parity`).
   `T^K (x + 2^K h) = T^K x + a^J h` and `J` is unchanged; the first `K` parities of `x`
   depend exactly on `x mod 2^K`.
3. **Terras count and pigeonhole** (`card_layer`, `exists_heavy_value`, `exists_heavy_layer_value`).
   For general odd `a`, the layer `{x < 2^K : J a K x = j}` has exactly `C(K,j)` elements,
   and some `y₀ < 2a^j` satisfies `C(K,j) ≤ 2a^j · #{x < 2^K : J = j, T^K x = y₀}`.
4. **Steering** (`steer`, `funnel`, `funnel_word`). For any `s` and target `r`, one shift `h₀` sends every
   such `x` to `x + 2^K h₀`, which keeps `j` odd steps among the first `K`, has
   `T^K(x + 2^K h₀) ≡ r (mod 2^s)`, and so continues with the same `s` parities as `r`.

Mathlib only; the Terras bijection is reproved here for general odd `a`
(the ledger's `ParityVectorBijection` is for `a = 3` only).
-/

namespace CollatzConjecture.Ceiling.FunnelLemma

/-- The map `T_a`: `x / 2` for even `x`, `(a x + 1) / 2` for odd `x` (n-8a597c5d38 §B). -/
def T (a x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (a * x + 1) / 2

/-- The number of odd steps among the first `K` steps of `T_a` from `x`. -/
def J (a K x : ℕ) : ℕ := ∑ i ∈ Finset.range K, (T a)^[i] x % 2

/-- The constant `c_w` of the affine formula `2^K T^K x = a^J x + c_w`. -/
def c (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | K + 1, x => a ^ J a K (T a x) * (x % 2) + 2 * c a K (T a x)

variable {a : ℕ}

theorem J_zero (a x : ℕ) : J a 0 x = 0 := by simp [J]

theorem J_succ (a K x : ℕ) : J a (K + 1) x = x % 2 + J a K (T a x) := by
  simp only [J, Finset.sum_range_succ', Function.iterate_succ_apply, Function.iterate_zero, id]
  ring

theorem J_le (a K x : ℕ) : J a K x ≤ K := by
  calc J a K x ≤ ∑ _i ∈ Finset.range K, 1 :=
        Finset.sum_le_sum fun _i _ => Nat.le_of_lt_succ (Nat.mod_lt _ two_pos)
    _ = K := by simp

/-- One step: `2 T_a x = a^{x mod 2} x + (x mod 2)`. -/
theorem two_mul_T (ha : a % 2 = 1) (x : ℕ) : 2 * T a x = a ^ (x % 2) * x + x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · simp only [T, h, ↓reduceIte, pow_zero, one_mul, add_zero]; omega
  · simp only [T, h, one_ne_zero, ↓reduceIte, pow_one]
    have hm : a * x % 2 = 1 := by rw [Nat.mul_mod, ha, h]
    generalize a * x = m at hm ⊢
    omega

theorem mod_two_shift (K x h : ℕ) : (x + 2 ^ (K + 1) * h) % 2 = x % 2 := by
  have : x + 2 ^ (K + 1) * h = x + 2 * (2 ^ K * h) := by ring
  rw [this, Nat.add_mul_mod_self_left]

theorem T_shift (ha : a % 2 = 1) (K x h : ℕ) :
    T a (x + 2 ^ (K + 1) * h) = T a x + 2 ^ K * (a ^ (x % 2) * h) := by
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
  rw [two_mul_T ha, mod_two_shift,
    show 2 * (T a x + 2 ^ K * (a ^ (x % 2) * h)) = 2 * T a x + 2 ^ (K + 1) * (a ^ (x % 2) * h)
      by ring, two_mul_T ha]
  ring

/-- **Shift law** (n-8a597c5d38 §B): `T^K (x + 2^K h) = T^K x + a^J h`, and the number `J`
of odd steps among the first `K` is unchanged. -/
theorem shift (ha : a % 2 = 1) : ∀ K x h : ℕ,
    (T a)^[K] (x + 2 ^ K * h) = (T a)^[K] x + a ^ J a K x * h ∧
      J a K (x + 2 ^ K * h) = J a K x
  | 0, x, h => by simp [J]
  | K + 1, x, h => by
    obtain ⟨h1, h2⟩ := shift ha K (T a x) (a ^ (x % 2) * h)
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_shift ha, h1, J_succ,
        pow_add]
      ring
    · rw [J_succ, J_succ, mod_two_shift, T_shift ha, h2]

/-- The parity at step `i < K` depends only on `x mod 2^K`. -/
theorem parity_mod (ha : a % 2 = 1) {K i : ℕ} (hi : i < K) (x : ℕ) :
    (T a)^[i] x % 2 = (T a)^[i] (x % 2 ^ K) % 2 := by
  set r := x % 2 ^ K
  set q := x / 2 ^ K
  have hx : x = r + 2 ^ i * (2 ^ (K - i) * q) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hi.le]
    exact (Nat.mod_add_div x _).symm
  conv_lhs => rw [hx]
  rw [(shift ha i r _).1]
  obtain ⟨m, hm⟩ : 2 ∣ a ^ J a i r * (2 ^ (K - i) * q) :=
    Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _) _
  rw [hm, Nat.add_mul_mod_self_left]

/-- The number of odd steps among the first `K` depends only on `x mod 2^K`. -/
theorem J_mod (ha : a % 2 = 1) (K x : ℕ) : J a K x = J a K (x % 2 ^ K) :=
  Finset.sum_congr rfl fun _i hi => parity_mod ha (Finset.mem_range.1 hi) x

theorem parity_congr (ha : a % 2 = 1) {K x y : ℕ} (hxy : x % 2 ^ K = y % 2 ^ K) {i : ℕ}
    (hi : i < K) : (T a)^[i] x % 2 = (T a)^[i] y % 2 := by
  rw [parity_mod ha hi x, parity_mod ha hi y, hxy]

/-- Conversely, the first `K` parities determine `x mod 2^K` (`a` odd). -/
theorem mod_eq_of_parity (ha : a % 2 = 1) : ∀ (K x y : ℕ),
    (∀ i < K, (T a)^[i] x % 2 = (T a)^[i] y % 2) → x % 2 ^ K = y % 2 ^ K
  | 0, x, y, _ => by simp [Nat.mod_one]
  | K + 1, x, y, hp => by
    have hb : x % 2 = y % 2 := hp 0 (by omega)
    have ih : T a x % 2 ^ K = T a y % 2 ^ K :=
      mod_eq_of_parity ha K (T a x) (T a y) fun i hi => by
        simpa [Function.iterate_succ_apply] using hp (i + 1) (by omega)
    have h2 : (2 * T a x) % 2 ^ (K + 1) = (2 * T a y) % 2 ^ (K + 1) := by
      rw [pow_succ', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, ih]
    rw [two_mul_T ha, two_mul_T ha, ← hb] at h2
    have h3 : a ^ (x % 2) * x ≡ a ^ (x % 2) * y [MOD 2 ^ (K + 1)] :=
      Nat.ModEq.add_right_cancel' (x % 2) h2
    have hcop : Nat.Coprime (2 ^ (K + 1)) (a ^ (x % 2)) :=
      Nat.Coprime.pow _ _ (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr ha))
    exact Nat.ModEq.cancel_left_of_coprime hcop h3

/-- The set of odd times among the first `K` steps. -/
def oddSet (a K x : ℕ) : Finset (Fin K) :=
  Finset.univ.filter fun i : Fin K => (T a)^[i] x % 2 = 1

theorem card_oddSet (a K x : ℕ) : (oddSet a K x).card = J a K x := by
  rw [oddSet, Finset.card_filter, J, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases Nat.mod_two_eq_zero_or_one ((T a)^[i] x) with h | h <;> simp [h]

theorem oddSet_injOn (ha : a % 2 = 1) (K : ℕ) :
    Set.InjOn (oddSet a K) (Finset.range (2 ^ K) : Set ℕ) := by
  intro x hx y hy hxy
  simp only [Finset.coe_range, Set.mem_Iio] at hx hy
  have hp : ∀ i < K, (T a)^[i] x % 2 = (T a)^[i] y % 2 := by
    intro i hi
    have hm := congrArg (fun S => (⟨i, hi⟩ : Fin K) ∈ S) hxy
    simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    rcases Nat.mod_two_eq_zero_or_one ((T a)^[i] x) with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one ((T a)^[i] y) with h' | h' <;> simp_all
  have := mod_eq_of_parity ha K x y hp
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

/-- **Terras bijection** for `T_a`: every set of odd times is realized below `2^K`. -/
theorem image_oddSet (ha : a % 2 = 1) (K : ℕ) :
    (Finset.range (2 ^ K)).image (oddSet a K) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (oddSet_injOn ha K), Finset.card_range, Fintype.card_finset,
    Fintype.card_fin]

/-- **Terras count**: the layer of residues mod `2^K` with `j` odd steps has `C(K,j)` elements. -/
theorem card_layer (ha : a % 2 = 1) (K j : ℕ) :
    ((Finset.range (2 ^ K)).filter fun x => J a K x = j).card = K.choose j := by
  have : ((Finset.range (2 ^ K)).filter fun x => J a K x = j).card =
      (Finset.powersetCard j (Finset.univ : Finset (Fin K))).card := by
    refine Finset.card_bij (fun x _ => oddSet a K x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx
      simp [Finset.mem_powersetCard, card_oddSet, hx.2]
    · intro x hx y hy hxy
      simp only [Finset.mem_filter] at hx hy
      exact oddSet_injOn ha K (by simpa using hx.1) (by simpa using hy.1) hxy
    · intro S hS
      have hmem : S ∈ (Finset.range (2 ^ K)).image (oddSet a K) := by
        rw [image_oddSet ha]; exact Finset.mem_univ _
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hmem
      refine ⟨x, ?_, rfl⟩
      rw [Finset.mem_powersetCard, card_oddSet] at hS
      simp only [Finset.mem_filter]
      exact ⟨hx, hS.2⟩
  rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Affine formula** (n-8a597c5d38 §B): `2^K T^K x = a^J x + c_w`. -/
theorem affine (ha : a % 2 = 1) : ∀ K x : ℕ,
    2 ^ K * (T a)^[K] x = a ^ J a K x * x + c a K x
  | 0, x => by simp [J, c]
  | K + 1, x => by
    have ih := affine ha K (T a x)
    have h2 := two_mul_T ha x
    rw [Function.iterate_succ_apply, J_succ, c]
    calc 2 ^ (K + 1) * (T a)^[K] (T a x) = 2 * (2 ^ K * (T a)^[K] (T a x)) := by ring
      _ = a ^ J a K (T a x) * (2 * T a x) + 2 * c a K (T a x) := by rw [ih]; ring
      _ = _ := by rw [h2]; ring

/-- **Bound on `c_w`**: `c_w · 2^J < a^J · 2^K`, i.e. `c_w < a^J 2^{K−J}` (`a ≥ 3`). -/
theorem c_bound (ha3 : 3 ≤ a) : ∀ K x : ℕ, c a K x * 2 ^ J a K x < a ^ J a K x * 2 ^ K
  | 0, x => by simp [J, c]
  | K + 1, x => by
    have ih := c_bound ha3 K (T a x)
    have hJ := J_le a K (T a x)
    rw [c, J_succ]
    set J' := J a K (T a x)
    set c' := c a K (T a x)
    have hQR : 2 ^ J' ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hJ
    have hP : 0 < a ^ J' := by positivity
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [h, zero_add]
      have : (a ^ J' * 0 + 2 * c') * 2 ^ J' = 2 * (c' * 2 ^ J') := by ring
      rw [this, pow_succ]
      nlinarith
    · rw [h]
      have h1 : a ^ J' * 2 ^ J' ≤ a ^ J' * 2 ^ K := Nat.mul_le_mul_left _ hQR
      have h3 : 3 * (a ^ J' * 2 ^ K) ≤ a * (a ^ J' * 2 ^ K) := Nat.mul_le_mul_right _ ha3
      have e1 : (a ^ J' * 1 + 2 * c') * 2 ^ (1 + J') =
          2 * (a ^ J' * 2 ^ J') + 4 * (c' * 2 ^ J') := by ring
      have e2 : a ^ (1 + J') * 2 ^ (K + 1) = 2 * (a * (a ^ J' * 2 ^ K)) := by ring
      rw [e1, e2]
      omega

/-- **Funnel range** (n-8a597c5d38 §B): `x < 2^K ⇒ T^K x < 2 a^J`. -/
theorem iterate_lt (ha : a % 2 = 1) (ha3 : 3 ≤ a) {K x : ℕ} (hx : x < 2 ^ K) :
    (T a)^[K] x < 2 * a ^ J a K x := by
  have hA := affine ha K x
  have hc := c_bound ha3 K x
  set A := a ^ J a K x
  set Q := 2 ^ J a K x
  set R := 2 ^ K
  set y := (T a)^[K] x
  set cc := c a K x
  have hQ : 0 < Q := by positivity
  have hR : 0 < R := by positivity
  have hAx : A * x * Q + A * Q ≤ A * R * Q := by
    have : A * (x + 1) * Q ≤ A * R * Q :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hx)
    nlinarith
  have hAQ : A ≤ A * Q := Nat.le_mul_of_pos_right _ hQ
  have key : R * Q * y < R * Q * (2 * A) := by
    have e : R * Q * y = A * x * Q + cc * Q := by
      calc R * Q * y = (R * y) * Q := by ring
        _ = _ := by rw [hA]; ring
    rw [e]
    nlinarith
  exact Nat.lt_of_mul_lt_mul_left key

/-- **Abstract pigeonhole**: if `f` maps `S` into `[0, M)`, some value `y` has
`#S ≤ M · #{x ∈ S : f x = y}`. -/
theorem exists_heavy_value {S : Finset ℕ} {f : ℕ → ℕ} {M : ℕ} (hM : 0 < M)
    (hf : ∀ x ∈ S, f x < M) : ∃ y < M, S.card ≤ M * (S.filter fun x => f x = y).card := by
  by_contra hcon
  push Not at hcon
  have h1 := Finset.card_eq_sum_card_fiberwise (f := f) (s := S) (t := Finset.range M)
    fun x hx => Finset.mem_range.2 (hf x hx)
  have h2 : ∑ y ∈ Finset.range M, M * (S.filter fun x => f x = y).card <
      ∑ _y ∈ Finset.range M, S.card :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.2 hM⟩
      fun y hy => hcon y (Finset.mem_range.1 hy)
  rw [← Finset.mul_sum, ← h1, Finset.sum_const, Finset.card_range, smul_eq_mul] at h2
  omega

/-- **Pigeonhole on the layer** (n-8a597c5d38 §B): some `y₀ < 2a^j` is hit by at least
`C(K,j)/(2a^j)` residues `x < 2^K` with `j` odd steps among the first `K`. -/
theorem exists_heavy_layer_value (ha : a % 2 = 1) (ha3 : 3 ≤ a) (K j : ℕ) :
    ∃ y₀ < 2 * a ^ j, K.choose j ≤
      2 * a ^ j * ((Finset.range (2 ^ K)).filter fun x => J a K x = j ∧ (T a)^[K] x = y₀).card := by
  obtain ⟨y, hy, hcard⟩ := exists_heavy_value (S := (Finset.range (2 ^ K)).filter
      fun x => J a K x = j) (f := (T a)^[K]) (M := 2 * a ^ j) (by positivity) (by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    rw [← hx.2]
    exact iterate_lt ha ha3 hx.1)
  refine ⟨y, hy, ?_⟩
  rw [card_layer ha, Finset.filter_filter] at hcard
  exact hcard

/-- **Steering**: `a` odd, so `a^e` is invertible mod `2^s`; every target residue is reached. -/
theorem steer (ha : a % 2 = 1) (e s y r : ℕ) : ∃ h, (y + a ^ e * h) % 2 ^ s = r % 2 ^ s := by
  have : NeZero (2 ^ s) := ⟨by positivity⟩
  have hcop : Nat.Coprime (a ^ e) (2 ^ s) :=
    Nat.Coprime.pow _ _ (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr ha))
  set u := ZMod.unitOfCoprime (a ^ e) hcop
  have hu : ((a : ZMod (2 ^ s)) ^ e) * ((u⁻¹ : (ZMod (2 ^ s))ˣ) : ZMod (2 ^ s)) = 1 := by
    have := u.mul_inv
    rw [ZMod.coe_unitOfCoprime] at this
    push_cast at this
    exact this
  refine ⟨((((r : ZMod (2 ^ s)) - y) * ((u⁻¹ : (ZMod (2 ^ s))ˣ) : ZMod (2 ^ s))).val), ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination ((r : ZMod (2 ^ s)) - y) * hu

/-- **Funnel lemma** (n-8a597c5d38 §B; fable-strategy (c)1, critic-302, critic-305 (B)).
For odd `a ≥ 3`, every `K, j, s` and every target `r`, there are `y₀ < 2a^j` and `h₀` such that
the set `F = {x < 2^K : J = j, T^K x = y₀}` has `C(K,j) ≤ 2a^j · #F`, and every `x ∈ F`,
shifted to `x + 2^K h₀` (all in the aligned arc `[2^K h₀, 2^K (h₀+1))`), still has `j` odd
steps among the first `K`, has `T^K ≡ r (mod 2^s)`, and continues with the same `s` parities
as `r` (so with any prescribed tail word, taking `r` from the Terras bijection). -/
theorem funnel (ha : a % 2 = 1) (ha3 : 3 ≤ a) (K j s r : ℕ) :
    ∃ y₀ < 2 * a ^ j, ∃ h₀ : ℕ,
      K.choose j ≤
        2 * a ^ j * ((Finset.range (2 ^ K)).filter fun x => J a K x = j ∧ (T a)^[K] x = y₀).card ∧
      ∀ x ∈ (Finset.range (2 ^ K)).filter (fun x => J a K x = j ∧ (T a)^[K] x = y₀),
        2 ^ K * h₀ ≤ x + 2 ^ K * h₀ ∧ x + 2 ^ K * h₀ < 2 ^ K * (h₀ + 1) ∧
        J a K (x + 2 ^ K * h₀) = j ∧
        (T a)^[K] (x + 2 ^ K * h₀) % 2 ^ s = r % 2 ^ s ∧
        ∀ i < s, (T a)^[i] ((T a)^[K] (x + 2 ^ K * h₀)) % 2 = (T a)^[i] r % 2 := by
  obtain ⟨y₀, hy, hcard⟩ := exists_heavy_layer_value ha ha3 K j
  obtain ⟨h₀, hh⟩ := steer ha j s y₀ r
  refine ⟨y₀, hy, h₀, hcard, fun x hx => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hx
  obtain ⟨hxK, hJ, hT⟩ := hx
  obtain ⟨e1, e2⟩ := shift ha K x h₀
  have hmod : (T a)^[K] (x + 2 ^ K * h₀) % 2 ^ s = r % 2 ^ s := by
    rw [e1, hT, hJ]; exact hh
  refine ⟨by omega, by rw [mul_add, mul_one]; omega, by rw [e2, hJ], hmod,
    fun i hi => parity_congr ha hmod hi⟩

/-- **Funnel lemma, tail-word form** (n-8a597c5d38 §B, critic-305 (B)): for any prescribed set
`w` of odd times among the next `s` steps (a tail word of length `s`), one aligned arc
`[2^K h₀, 2^K (h₀+1))` contains at least `C(K,j)/(2a^j)` points with `j` odd steps among the
first `K` steps followed by exactly the tail word `w`. -/
theorem funnel_word (ha : a % 2 = 1) (ha3 : 3 ≤ a) (K j s : ℕ) (w : Finset (Fin s)) :
    ∃ y₀ < 2 * a ^ j, ∃ h₀ : ℕ,
      K.choose j ≤
        2 * a ^ j * ((Finset.range (2 ^ K)).filter fun x => J a K x = j ∧ (T a)^[K] x = y₀).card ∧
      ∀ x ∈ (Finset.range (2 ^ K)).filter (fun x => J a K x = j ∧ (T a)^[K] x = y₀),
        J a K (x + 2 ^ K * h₀) = j ∧ oddSet a s ((T a)^[K] (x + 2 ^ K * h₀)) = w := by
  have hw : w ∈ (Finset.range (2 ^ s)).image (oddSet a s) := by
    rw [image_oddSet ha]; exact Finset.mem_univ _
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨y₀, hy, h₀, hcard, hall⟩ := funnel ha ha3 K j s r
  refine ⟨y₀, hy, h₀, hcard, fun x hx => ?_⟩
  obtain ⟨-, -, hJ, -, hp⟩ := hall x hx
  refine ⟨hJ, ?_⟩
  ext i
  simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hp i i.isLt]

end CollatzConjecture.Ceiling.FunnelLemma
