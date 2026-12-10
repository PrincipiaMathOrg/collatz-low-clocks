import Collatz.Community.Ledger.SparseExponentialFamily

/-! Odd-run rollback at the sparse mixed point (n-bf3288ec06).

Setting (n-4df482a809, `SparseExponentialFamily`): the mixed point
`N₂ = -1`, `N₃ = 2^(-127) - 1`. On the ternary coordinate (a rational with
2-power denominator) the moves are `O y = (3y+1)/2` (forward odd step),
`D y = 2y`, `I y = (2y-1)/3`; an `I` step is legal at `y` when
`y + 1 ∈ 3·ℤ[1/2]` (`Tern3`). On the 2-adic coordinate `-1` every move is
legal and `O` fixes `-1`, so legality of `O^ℓ D^a I^b` is ternary only.

Proved here, for all `ℓ a b` (unbounded):
* `legal_iff_dvd`: `I^b` is legal after `O^ℓ D^a` iff `3^b ∣ M`, where
  `M = 2^a 3^ℓ + (1 - 2^a) 2^(127+ℓ)` (`Ml`), and
  `D^a(O^ℓ N₃) + 1 = M / 2^(127+ℓ)` (`point_spec`);
* `Ml_ne_zero`: `M ≠ 0` for `a ≥ 1`;
* `cancel`: if `3^(ℓ+1) ∣ M` then `v₃(2^a - 1) = ℓ` exactly;
* slope `α = (27/4) 2^a (3/2)^ℓ (2/3)^b` (the note's endpoint slope relative
  to `B`); `α ≤ 9` is `3·2^(a+b)·3^ℓ ≤ 4·2^ℓ·3^b`. `affordable`: a legal
  word with `α ≤ 9` has `a = 0, b = ℓ` (return to `N`) or
  `1 ≤ a ≤ 127, ℓ ≤ 4, b > ℓ`;
* `first_receiver`: the complete list of legal `α ≤ 9` words is
  `(ℓ,a,b) = (ℓ,0,ℓ)`, `(0,1,1) (0,1,2) (0,1,3)`, `(1,2,4)`;
* `R_unique`: with the in-family R screen of `SparseExponentialFamily`
  (signed endpoint `≡ 9 mod 16`, ternary endpoint `≡ 8 mod 81`) only
  `(ℓ,a,b) = (0,1,1)` survives; its helper is `B` itself
  (`SparseExponentialFamily.reverse_offer`);
* `slope_ge_four_all`: every legal word has `α ≥ 4`, so the G screen
  (`α ≤ 1`) is empty;
* `census_counts`: legal `b` counts over `a = 0..127` for `ℓ = 0..4` are
  `225, 225, 224, 226, 226`.
-/
namespace CollatzConjecture.SparseOddRunRollback
open SparseExponentialFamily

/-- Forward odd step on the ternary coordinate. -/
def Oq (y : ℚ) : ℚ := (3*y+1)/2

/-- Ordinary inverse odd step. -/
def Iq (y : ℚ) : ℚ := (2*y-1)/3

theorem Iq_Oq (y : ℚ) : Iq (Oq y) = y := by unfold Iq Oq; ring

theorem Oq_iter (l : ℕ) (x : ℚ) : Oq^[l] x = (3/2)^l*(x+1) - 1 := by
  induction l generalizing x with
  | zero => simp
  | succ l ih => rw [Function.iterate_succ_apply', ih]; unfold Oq; ring

theorem Oq_neg_one (l : ℕ) : Oq^[l] (-1) = -1 := by rw [Oq_iter]; ring

theorem D_iter (a : ℕ) (x : ℚ) : (fun y : ℚ => 2*y)^[a] x = 2^a*x := by
  induction a generalizing x with
  | zero => simp
  | succ a ih => rw [Function.iterate_succ_apply', ih]; ring

theorem Iq_iter (i : ℕ) (y : ℚ) : Iq^[i] y + 1 = (2/3)^i*(y+1) := by
  induction i generalizing y with
  | zero => simp
  | succ i ih =>
    have h : Iq^[i] y = (2/3)^i*(y+1) - 1 := by linarith [ih y]
    rw [Function.iterate_succ_apply', h]; unfold Iq; ring

/-- `q ∈ 3·ℤ[1/2]`. -/
def Tern3 (q : ℚ) : Prop := ∃ m : ℤ, ∃ k : ℕ, q = 3*(m:ℚ)/2^k

/-- `b` consecutive ordinary inverse odd steps are ternary-legal from `y`. -/
def LegalI (b : ℕ) (y : ℚ) : Prop := ∀ i < b, Tern3 (Iq^[i] y + 1)

theorem key23 (i : ℕ) : (2/3:ℚ)^i*3^i = 2^i := by rw [← mul_pow]; norm_num

theorem key32 (l : ℕ) : (3/2:ℚ)^l*2^l = 3^l := by rw [← mul_pow]; norm_num

theorem p3 : Prime (3:ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)

theorem tern3_int (n : ℤ) (K : ℕ) : Tern3 ((n:ℚ)/2^K) ↔ (3:ℤ) ∣ n := by
  constructor
  · rintro ⟨m, k, h⟩
    rw [div_eq_div_iff (by positivity) (by positivity)] at h
    have h3 : n*2^k = 3*m*2^K := by exact_mod_cast h
    have hd : (3:ℤ) ∣ n*2^k := ⟨m*2^K, by rw [h3]; ring⟩
    rcases p3.dvd_or_dvd hd with h1 | h1
    · exact h1
    · have := p3.dvd_of_dvd_pow h1; omega
  · rintro ⟨c, rfl⟩
    exact ⟨c, K, by push_cast; ring⟩

theorem legal_iff (W : ℤ) (K b : ℕ) :
    LegalI b ((W:ℚ)/2^K - 1) ↔ (3:ℤ)^b ∣ W := by
  have hv : ∀ i, Iq^[i] ((W:ℚ)/2^K - 1) + 1 = (2/3)^i*((W:ℚ)/2^K) := by
    intro i; rw [Iq_iter]; ring
  unfold LegalI
  induction b with
  | zero => simp
  | succ b ih =>
    constructor
    · intro h
      obtain ⟨c, hc⟩ := ih.1 (by intro i hi; exact h i (by omega))
      have hb := h b (by omega)
      rw [hv, hc] at hb
      have hb' : Tern3 (((2^b*c : ℤ) : ℚ)/2^K) := by
        convert hb using 1
        push_cast
        linear_combination (-(c:ℚ)/2^K) * key23 b
      rw [tern3_int] at hb'
      have h3c : (3:ℤ) ∣ c := by
        rcases p3.dvd_or_dvd hb' with h1 | h1
        · have := p3.dvd_of_dvd_pow h1; omega
        · exact h1
      obtain ⟨d, rfl⟩ := h3c
      exact ⟨d, by rw [hc]; ring⟩
    · rintro ⟨c, hc⟩ i hi
      rw [hv, hc]
      obtain ⟨j, hj⟩ : ∃ j, b = i + j := ⟨b - i, by omega⟩
      rw [hj]
      refine ⟨2^i*3^j*c, K, ?_⟩
      push_cast
      linear_combination (3*3^j*(c:ℚ)/2^K) * key23 i

/-- The ternary numerator after `O^ℓ D^a` at the mixed point. -/
def Ml (l a : ℕ) : ℤ := 2^a*3^l + (1-2^a)*2^(127+l)

theorem Ml_zero (a : ℕ) : Ml 0 a = Mz a := by
  unfold Ml Mz; rw [Nat.add_zero, pow_zero]; ring

theorem point_spec (l a : ℕ) :
    (fun y : ℚ => 2*y)^[a] (Oq^[l] (((2:ℚ)^127)⁻¹ - 1)) =
      (Ml l a : ℚ)/2^(127+l) - 1 := by
  rw [D_iter, Oq_iter]
  unfold Ml; push_cast
  field_simp
  linear_combination ((2:ℚ)^a*2^127) * key32 l

/-- Ternary legality of `I^b` after `O^ℓ D^a` from `N₃ = 2^(-127) - 1`. -/
theorem legal_iff_dvd (l a b : ℕ) :
    LegalI b ((fun y : ℚ => 2*y)^[a] (Oq^[l] (((2:ℚ)^127)⁻¹ - 1))) ↔
      (3:ℤ)^b ∣ Ml l a := by
  rw [point_spec]; exact legal_iff _ _ _

theorem ternary_endpoint (l a b : ℕ) :
    Iq^[b] ((fun y : ℚ => 2*y)^[a] (Oq^[l] (((2:ℚ)^127)⁻¹ - 1))) =
      (2/3)^b*((Ml l a : ℚ)/2^(127+l)) - 1 := by
  rw [point_spec]
  have h := Iq_iter b ((Ml l a : ℚ)/2^(127+l) - 1)
  rw [sub_add_cancel] at h
  linarith

theorem signed_endpoint (l a b : ℕ) :
    Iq^[b] ((fun y : ℚ => 2*y)^[a] (Oq^[l] (-1))) = (2/3)^b*(1-2^a) - 1 := by
  rw [Oq_neg_one, D_iter]
  have h := Iq_iter b (2^a*(-1))
  linear_combination h

theorem pow3_mod8 (l : ℕ) : (3:ℤ)^l % 8 = 1 ∨ (3:ℤ)^l % 8 = 3 := by
  induction l with
  | zero => left; norm_num
  | succ l ih =>
    rw [pow_succ]
    generalize (3:ℤ)^l = T at ih ⊢
    omega

theorem odd3 (l : ℕ) : (3:ℤ)^l % 2 = 1 :=
  Int.odd_iff.mp (Odd.pow (Int.odd_iff.mpr (by norm_num)))

/-- The numerator never vanishes for `a ≥ 1`. -/
theorem Ml_ne_zero (l a : ℕ) (ha : 1 ≤ a) : Ml l a ≠ 0 := by
  intro h
  unfold Ml at h
  have o3 := odd3 l
  rcases Nat.lt_trichotomy a (127+l) with hlt | heq | hgt
  · obtain ⟨d, hd⟩ : ∃ d, 127 + l = a + (d+1) := ⟨127+l-a-1, by omega⟩
    have hf : (2:ℤ)^a*(3^l + 2*(2^d - 2^a*2^d)) =
        2^a*3^l + (1-2^a)*2^(127+l) := by rw [hd]; ring
    rw [h] at hf
    rcases mul_eq_zero.mp hf with h1 | h1
    · exact absurd h1 (by positivity)
    · generalize (2:ℤ)^d - 2^a*2^d = X at h1
      generalize (3:ℤ)^l = T at h1 o3
      omega
  · subst heq
    have hf : (2:ℤ)^(127+l)*(3^l + 1 - 2^(127+l)) =
        2^(127+l)*3^l + (1-2^(127+l))*2^(127+l) := by ring
    rw [h] at hf
    rcases mul_eq_zero.mp hf with h1 | h1
    · exact absurd h1 (by positivity)
    · have h8 : (2:ℤ)^(127+l) = 8*2^(124+l) := by
        rw [show 127+l = 3+(124+l) by omega, pow_add]; norm_num
      have m8 := pow3_mod8 l
      rw [h8] at h1
      generalize (3:ℤ)^l = T at h1 m8
      generalize (2:ℤ)^(124+l) = Y at h1
      omega
  · obtain ⟨d, hd⟩ : ∃ d, a = 127 + l + (d+1) := ⟨a-127-l-1, by omega⟩
    subst hd
    have hf : (2:ℤ)^(127+l)*(2*(2^d*3^l - 2^d*2^(127+l)) + 1) =
        2^(127+l+(d+1))*3^l + (1-2^(127+l+(d+1)))*2^(127+l) := by ring
    rw [h] at hf
    rcases mul_eq_zero.mp hf with h1 | h1
    · exact absurd h1 (by positivity)
    · generalize (2:ℤ)^d*3^l - 2^d*2^(127+l) = X at h1
      omega

/-- Exact cancellation: `3^(ℓ+1) ∣ M` forces `v₃(2^a - 1) = ℓ`. -/
theorem cancel (l a : ℕ) (hd : (3:ℤ)^(l+1) ∣ Ml l a) :
    (3:ℤ)^l ∣ 2^a - 1 ∧ ¬ (3:ℤ)^(l+1) ∣ 2^a - 1 := by
  have cop : IsCoprime ((3:ℤ)^l) ((2:ℤ)^(127+l)) :=
    IsCoprime.pow ⟨1, -1, by norm_num⟩
  have h1 : (3:ℤ)^l ∣ (2^a - 1)*2^(127+l) := by
    have e : ((2:ℤ)^a - 1)*2^(127+l) = 3^l*2^a - Ml l a := by unfold Ml; ring
    rw [e]
    exact dvd_sub (dvd_mul_right _ _) ((pow_dvd_pow (3:ℤ) (Nat.le_succ l)).trans hd)
  have hu := cop.dvd_of_dvd_mul_right h1
  refine ⟨hu, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨u, hu'⟩ := hu
  have hpos : (3:ℤ)^l ≠ 0 := by positivity
  have huv : u = 3*v := by
    apply mul_left_cancel₀ hpos
    rw [← hu', hv]; ring
  obtain ⟨w, hw⟩ := hd
  have hM : Ml l a = 3^l*(2^a - u*2^(127+l)) := by
    unfold Ml
    have e1 : (1:ℤ) - 2^a = -(3^l*u) := by rw [← hu']; ring
    rw [e1]; ring
  have e : (3:ℤ)^l*(2^a - u*2^(127+l)) = 3^l*(3*w) := by
    rw [← hM, hw]; ring
  have e2 := mul_left_cancel₀ hpos e
  rw [huv] at e2
  have h3 : (3:ℤ) ∣ 2^a := ⟨w + v*2^(127+l), by linear_combination e2⟩
  have := p3.dvd_of_dvd_pow h3
  omega

/-- `b ≤ ℓ` and `a ≥ 1` give slope `> 9` (in fact `≥ 27/2`). -/
theorem small_b (l a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ l) :
    4*2^l*3^b < 3*2^(a+b)*3^l := by
  obtain ⟨d, rfl⟩ : ∃ d, l = b + d := ⟨l-b, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, a = e + 1 := ⟨a-1, by omega⟩
  have h1 : 2^d ≤ 3^d := Nat.pow_le_pow_left (by norm_num) d
  have e1 : 4*2^(b+d)*3^b = 4*(2^b*3^b*2^d) := by ring
  have e2 : 3*2^(e+1+b)*3^(b+d) = 6*(2^e*(2^b*3^b*3^d)) := by ring
  rw [e1, e2]
  have h3 : 2^b*3^b*2^d ≤ 2^b*3^b*3^d := Nat.mul_le_mul_left _ h1
  have h4 : 2^b*3^b*3^d ≤ 2^e*(2^b*3^b*3^d) := Nat.le_mul_of_pos_left _ (by positivity)
  have h5 : 0 < 2^b*3^b*3^d := by positivity
  linarith

theorem key1 (l : ℕ) : 16*((2:ℤ)^l*2^l) < 9*((3:ℤ)^l*3^l) + 9*3^l := by
  rcases l with _ | m
  · norm_num
  · have h : (2:ℤ)^m*2^m ≤ 3^m*3^m :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
        (pow_le_pow_left₀ (by norm_num) (by norm_num) m) (by positivity) (by positivity)
    have h3 : (0:ℤ) < 3^m := by positivity
    rw [pow_succ, pow_succ]
    nlinarith [h, h3]

theorem key2 (l : ℕ) : (2:ℤ)^l*2^l*2^l ≤ 3^l*3^l := by
  calc (2:ℤ)^l*2^l*2^l = (2*2*2)^l := by rw [mul_pow, mul_pow]
    _ ≤ (3*3)^l := pow_le_pow_left₀ (by norm_num) (by norm_num) l
    _ = 3^l*3^l := mul_pow 3 3 l

/-- For `a ≥ 128` every legal word has slope `> 9`, for every `ℓ`. -/
theorem bound_a (l a b : ℕ) (ha : 128 ≤ a) (hd : (3:ℤ)^b ∣ Ml l a) :
    4*2^l*3^b < 3*2^(a+b)*3^l := by
  by_contra H
  push_neg at H
  rcases Nat.lt_or_ge l b with hbl | hbl
  swap
  · exact absurd H (not_le.mpr (small_b l a b (by omega) hbl))
  have hl1 := (cancel l a ((pow_dvd_pow (3:ℤ) hbl).trans hd)).1
  have hM := Ml_ne_zero l a (by omega)
  have Hz : (3:ℤ)*(2^a*2^b)*3^l ≤ 4*2^l*3^b := by
    have h : ((3*2^(a+b)*3^l : ℕ) : ℤ) ≤ ((4*2^l*3^b : ℕ) : ℤ) := Nat.cast_le.mpr H
    push_cast at h; rw [pow_add] at h; exact h
  have hP : (2:ℤ)*2^127 ≤ 2^a := by
    calc (2:ℤ)*2^127 = 2^128 := by norm_num
      _ ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have hTP : (3:ℤ)^l + 1 ≤ 2^a := by
    have h0 : (0:ℤ) < 2^127 := by positivity
    have h1 : (0:ℤ) < 2^a - 1 := by linarith
    have := Int.le_of_dvd h1 hl1; linarith
  have hUV : (3:ℤ)^b ≤ 2^b*2^b := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) b
  have hk1 := key1 l
  have hk2 := key2 l
  have hMb : (3:ℤ)^b ≤ 2^a*3^l ∨ (3:ℤ)^b ≤ (2^a-1)*(2^127*2^l) := by
    have hMexp : Ml l a = 2^a*3^l - (2^a-1)*(2^127*2^l) := by unfold Ml; ring
    obtain ⟨k, hk⟩ := hd
    have hU : (0:ℤ) < 3^b := by positivity
    rcases lt_or_gt_of_ne hM with hneg | hpos
    · right
      have hA : (0:ℤ) ≤ 2^a*3^l := by positivity
      have hk1 : k ≤ -1 := by
        by_contra hc; push_neg at hc
        have : 0 ≤ (3:ℤ)^b*k := mul_nonneg hU.le (by omega)
        linarith
      have : (3:ℤ)^b*1 ≤ 3^b*(-k) := mul_le_mul_of_nonneg_left (by omega) hU.le
      linarith
    · left
      have h0 : (0:ℤ) < 2^127 := by positivity
      have hB : (0:ℤ) ≤ (2^a-1)*(2^127*2^l) := mul_nonneg (by linarith) (by positivity)
      have hk1 : 1 ≤ k := by
        by_contra hc; push_neg at hc
        have : (3:ℤ)^b*k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hU.le (by omega)
        linarith
      have : (3:ℤ)^b*1 ≤ 3^b*k := mul_le_mul_of_nonneg_left hk1 hU.le
      linarith
  have hV : (0:ℤ) < 2^b*2^b := by positivity
  have h1 : (3*(2^a*2^b)*3^l)*(3*(2^a*2^b)*3^l) ≤ ((4:ℤ)*2^l*3^b)*(4*2^l*3^b) :=
    mul_le_mul Hz Hz (by positivity) (by positivity)
  have h2 : (16:ℤ)*(2^l*2^l)*(3^b*3^b) ≤ 16*(2^l*2^l)*(3^b*(2^b*2^b)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUV (by positivity)) (by positivity)
  have h3 : (9:ℤ)*((2^a*3^l)*(2^a*3^l)) ≤ 16*(2^l*2^l)*3^b := by
    by_contra hc; push_neg at hc
    have := mul_lt_mul_of_pos_right hc hV
    linarith
  have hPT : (0:ℤ) < 2^a*3^l := by positivity
  rcases hMb with hA | hB
  · have h4 : (16:ℤ)*(2^l*2^l)*3^b ≤ 16*(2^l*2^l)*(2^a*3^l) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have h5 : (9:ℤ)*(2^a*3^l) ≤ 16*(2^l*2^l) := by
      by_contra hc; push_neg at hc
      have := mul_lt_mul_of_pos_right hc hPT
      linarith
    have h6 : (3:ℤ)^l*(3^l+1) ≤ 3^l*2^a := mul_le_mul_of_nonneg_left hTP (by positivity)
    linarith
  · have hRQ : (0:ℤ) < 2^127*2^l := by positivity
    have hB' : (3:ℤ)^b ≤ 2^a*(2^127*2^l) := by linarith
    have h4 : (16:ℤ)*(2^l*2^l)*3^b ≤ 16*(2^l*2^l)*(2^a*(2^127*2^l)) :=
      mul_le_mul_of_nonneg_left hB' (by positivity)
    have hP0 : (0:ℤ) < 2^a := by positivity
    have h5 : (9:ℤ)*(2^a*(3^l*3^l)) ≤ 16*(2^127*(2^l*2^l*2^l)) := by
      by_contra hc; push_neg at hc
      have := mul_lt_mul_of_pos_right hc hP0
      linarith
    have h6 : (2:ℤ)*2^127*(3^l*3^l) ≤ 2^a*(3^l*3^l) :=
      mul_le_mul_of_nonneg_right hP (by positivity)
    have h7 : (2:ℤ)^127*(2^l*2^l*2^l) ≤ 2^127*(3^l*3^l) :=
      mul_le_mul_of_nonneg_left hk2 (by positivity)
    have h8 : (0:ℤ) < 2^127*(3^l*3^l) := by positivity
    linarith

theorem no243 : ∀ a : ℕ, a < 128 → 1 ≤ a → ((2:ℤ)^a - 1) % 243 ≠ 0 := by
  decide +kernel

/-- Unbounded reduction: a legal `α ≤ 9` word either returns to `N`
(`a = 0, b = ℓ`) or has `1 ≤ a ≤ 127`, `ℓ ≤ 4`, `b > ℓ`. -/
theorem affordable (l a b : ℕ) (hd : (3:ℤ)^b ∣ Ml l a)
    (hα : 3*2^(a+b)*3^l ≤ 4*2^l*3^b) :
    (a = 0 ∧ b = l) ∨ (1 ≤ a ∧ a < 128 ∧ l < 5 ∧ l < b) := by
  rcases Nat.eq_zero_or_pos a with ha0 | ha
  · subst ha0
    left; refine ⟨rfl, ?_⟩
    have hM : Ml l 0 = 3^l := by unfold Ml; simp
    rw [hM] at hd
    have hbl : b ≤ l := by
      by_contra hc; push_neg at hc
      have h1 : (3:ℤ)^b ≤ 3^l := Int.le_of_dvd (by positivity) hd
      have h2 : (3:ℤ)^(l+1) ≤ 3^b := pow_le_pow_right₀ (by norm_num) hc
      have h3 : (3:ℤ)^(l+1) = 3*3^l := by ring
      have : (0:ℤ) < 3^l := by positivity
      linarith
    by_contra hne
    obtain ⟨d, hd'⟩ : ∃ d, l = b + (d+1) := ⟨l - b - 1, by omega⟩
    subst hd'
    have e1 : 3*2^(0+b)*3^(b+(d+1)) = 9*(2^b*3^b*3^d) := by ring
    have e2 : 4*2^(b+(d+1))*3^b = 8*(2^b*3^b*2^d) := by ring
    rw [e1, e2] at hα
    have h4 : 2^b*3^b*2^d ≤ 2^b*3^b*3^d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) d)
    have h5 : 0 < 2^b*3^b*3^d := by positivity
    linarith
  · right
    have hbl : l < b := by
      by_contra hc; push_neg at hc
      exact absurd hα (not_le.mpr (small_b l a b ha hc))
    have ha128 : a < 128 := by
      by_contra hc; push_neg at hc
      exact absurd hα (not_le.mpr (bound_a l a b hc hd))
    refine ⟨ha, ha128, ?_, hbl⟩
    by_contra hc; push_neg at hc
    have h1 := (cancel l a ((pow_dvd_pow (3:ℤ) hbl).trans hd)).1
    have h2 : (243:ℤ) ∣ 2^a - 1 :=
      (show (243:ℤ) = 3^5 by norm_num) ▸ (pow_dvd_pow (3:ℤ) hc).trans h1
    exact no243 a ha128 ha (Int.emod_eq_zero_of_dvd h2)

theorem no2187 : ∀ l : ℕ, l < 5 → ∀ a : ℕ, a < 128 → Ml l a % 2187 ≠ 0 := by
  decide +kernel

theorem b_lt_seven (l a b : ℕ) (hl : l < 5) (ha : a < 128) (hd : (3:ℤ)^b ∣ Ml l a) :
    b < 7 := by
  by_contra h; push_neg at h
  have : (2187:ℤ) ∣ Ml l a :=
    (show (2187:ℤ) = 3^7 by norm_num) ▸ (pow_dvd_pow 3 h).trans hd
  exact no2187 l hl a ha (Int.emod_eq_zero_of_dvd this)

set_option synthInstance.maxSize 4096 in
/-- The finite census `ℓ ≤ 4`, `a ≤ 127`, all legal `b`. -/
theorem census_table : ∀ l : ℕ, l < 5 → ∀ a : ℕ, a < 128 → ∀ b : ℕ, b < 7 →
    Ml l a % 3^b = 0 →
    16*2^l*3^b ≤ 27*2^(a+b)*3^l ∧
    (3*2^(a+b)*3^l ≤ 4*2^l*3^b → (a = 0 ∧ b = l) ∨
        (l = 0 ∧ a = 1 ∧ 1 ≤ b ∧ b ≤ 3) ∨ (l = 1 ∧ a = 2 ∧ b = 4)) ∧
    (((2:ℤ)^b*(1-2^a) - 10*3^b) % 16 = 0 →
      ((2:ℤ)^b*(Ml l a/3^b) - 9*2^(127+l)) % 81 = 0 →
      3*2^(a+b)*3^l ≤ 4*2^l*3^b → l = 0 ∧ a = 1 ∧ b = 1) := by
  decide +kernel

theorem census_counts :
    (List.range 5).map (fun l => ((List.range 128).map (fun a =>
      ((List.range 7).filter (fun b => Ml l a % 3^b == 0)).length)).sum) =
      [225, 225, 224, 226, 226] := by
  decide +kernel

/-- Every legal grouped word `O^ℓ D^a I^b` (any `ℓ a b`) with slope `≤ 9`. -/
theorem first_receiver (l a b : ℕ) (hd : (3:ℤ)^b ∣ Ml l a)
    (hα : 3*2^(a+b)*3^l ≤ 4*2^l*3^b) :
    (a = 0 ∧ b = l) ∨ (l = 0 ∧ a = 1 ∧ 1 ≤ b ∧ b ≤ 3) ∨ (l = 1 ∧ a = 2 ∧ b = 4) := by
  rcases affordable l a b hd hα with h | ⟨_, ha128, hl, _⟩
  · exact Or.inl h
  · exact (census_table l hl a ha128 b (b_lt_seven l a b hl ha128 hd)
      (Int.emod_eq_zero_of_dvd hd)).2.1 hα

/-- The in-family R screen admits only `(ℓ,a,b) = (0,1,1)`, i.e. `B` itself. -/
theorem R_unique (l a b : ℕ) (hd : (3:ℤ)^b ∣ Ml l a)
    (hα : 3*2^(a+b)*3^l ≤ 4*2^l*3^b)
    (sig : ((2:ℤ)^b*(1-2^a) - 10*3^b) % 16 = 0)
    (ter : ((2:ℤ)^b*(Ml l a/3^b) - 9*2^(127+l)) % 81 = 0) :
    l = 0 ∧ a = 1 ∧ b = 1 := by
  rcases affordable l a b hd hα with ⟨ha0, _⟩ | ⟨_, ha128, hl, _⟩
  · exfalso
    subst ha0
    have e : (2:ℤ)^b*(1-2^0) - 10*3^b = -(10*3^b) := by ring
    rw [e] at sig
    have o3 := odd3 b
    generalize (3:ℤ)^b = T at sig o3
    omega
  · exact (census_table l hl a ha128 b (b_lt_seven l a b hl ha128 hd)
      (Int.emod_eq_zero_of_dvd hd)).2.2 sig ter hα

/-- Every legal word has slope `≥ 4`; the G screen (`α ≤ 1`) is empty. -/
theorem slope_ge_four_all (l a b : ℕ) (hd : (3:ℤ)^b ∣ Ml l a) :
    16*2^l*3^b ≤ 27*2^(a+b)*3^l := by
  by_contra H; push_neg at H
  have h0 : 0 ≤ 2^(a+b)*3^l := Nat.zero_le _
  have h0' : 0 ≤ 2^l*3^b := Nat.zero_le _
  have hα : 3*2^(a+b)*3^l ≤ 4*2^l*3^b := by linarith
  rcases first_receiver l a b hd hα with ⟨ha0, hbl⟩ | ⟨rfl, rfl, h1, h2⟩ | ⟨rfl, rfl, rfl⟩
  · subst ha0; rw [hbl] at H
    rw [Nat.zero_add] at H
    have : 0 < 2^l*3^l := by positivity
    linarith
  · interval_cases b <;> norm_num at H
  · norm_num at H

/-- Legality version of `R_unique`, stated on the rational model. -/
theorem R_unique_legal (l a b : ℕ)
    (legal : LegalI b ((fun y : ℚ => 2*y)^[a] (Oq^[l] (((2:ℚ)^127)⁻¹ - 1))))
    (hα : 3*2^(a+b)*3^l ≤ 4*2^l*3^b)
    (sig : ((2:ℤ)^b*(1-2^a) - 10*3^b) % 16 = 0)
    (ter : ((2:ℤ)^b*(Ml l a/3^b) - 9*2^(127+l)) % 81 = 0) :
    l = 0 ∧ a = 1 ∧ b = 1 :=
  R_unique l a b ((legal_iff_dvd l a b).1 legal) hα sig ter

#print axioms legal_iff_dvd
#print axioms Ml_ne_zero
#print axioms cancel
#print axioms affordable
#print axioms first_receiver
#print axioms R_unique
#print axioms R_unique_legal
#print axioms slope_ge_four_all
#print axioms census_counts
end CollatzConjecture.SparseOddRunRollback
