import Mathlib
import Collatz.Community.Ledger.RealPlaceDplusRange
import Collatz.Community.Ledger.TaoFourierDecay

/-! # (D) of n-654253c9bb on both sides: `ε_k(t) ≤ C_A |t|^{-A}` for `0 < |t| ≤ k^{3/4}`

`V k t s` is `V_k(s, t)` of n-654253c9bb §1 for every integer `t`, with the 2-adic phases taken
literally: a pass at level `n` with `r` passes below contributes `3^{t+r}/2^{n+1} ∈ ℚ₂/ℤ₂`, realised
as `[3^{t+r} mod 2^{n+1}] / 2^{n+1}` (`ph`, `u3`), and `ε_k(t) = Σ_s |V_k(s, t)|` (`epsk`). (`ce` is
`e^{-2πi·}`, so `V` is the complex conjugate of the note's; `|·|` is unchanged.)

* `epsk_nat`: for `t ≥ 0`, `ε_k(t) = TV k (3^t/2)` (`Vf_eq_H`), so `RealPlaceDplus` applies.
* `ce_ph_neg` (**adelic split**): for `1 ≤ a ≤ m`, `e₂(3^{-a}/2^d) = e(3^{-a}/2^d) · e_{3^m}(-3^{m-a} 2^{-d})`
  (n-654253c9bb addendum 1 (1), one phase at a time).
* `one_passf`, `two_passf`, `TVf_pair`: the swap/pairing step as for `H`.
* `AF_norm_le`: at an exponent `e = 2j - m ≤ -2` the pair coefficient is Tao's 3-adic pair term at
  `st m j l` with `ξ = -2^{-1}` (`T3`), up to `pas (N+2)·8·3^e/2^{l+1}` from the real parts.
* `TVf_le_Q`: `Σ_s |V| ≤ Q_K(j, l) + 2·5^K (3/4)^L + 8K·3^{2j-m}/2^{l+1}` for Tao's walk program
  (`White m ξ ε`); `tao_Q`: the walk half of `TaoFourier.tao_prop117`.
* `real_place_Dminus`: `ε_k(-m) ≤ C m^{-A}` for `m ≥ 1`, `k ≥ 10 m`.
* `real_place_D`: `ε_k(t) ≤ C |t|^{-A}` for all `t ≠ 0` with `|t|⁴ ≤ k³`.

Not covered here: the window identity of n-654253c9bb §4 itself, (G) (`Σ_t G(t) ≠ 0`), and every
later link ((FL) for generic `e`, (LM), the hold lemma). Collatz is not proved; `noNontrivialCycle`
and `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.RealPlaceDminus
open Real CollatzConjecture.TaoGeom CollatzConjecture.TaoWalk CollatzConjecture.TaoCosine
open CollatzConjecture.TaoTriangles CollatzConjecture.TaoFourier
open CollatzConjecture.RealPlaceFourier CollatzConjecture.RealPlaceDplus

/-! ### The 2-adic phase and the faithful `V_k(s, t)` for every integer `t` -/

lemma three_coprime (d : ℕ) : Nat.Coprime 3 (2 ^ d) :=
  Nat.Coprime.pow_right d (by norm_num)

/-- The unit `3` of `ZMod (2^d)`. -/
def u3 (d : ℕ) : (ZMod (2 ^ d))ˣ := ZMod.unitOfCoprime 3 (three_coprime d)

lemma u3_coe (d : ℕ) : ((u3 d : (ZMod (2 ^ d))ˣ) : ZMod (2 ^ d)) = 3 := by
  simp [u3, ZMod.coe_unitOfCoprime]

/-- The 2-adic phase `3^e / 2^d ∈ ℚ₂/ℤ₂` (any `e : ℤ`), as the real number `[3^e mod 2^d] / 2^d`. -/
noncomputable def ph (e : ℤ) (d : ℕ) : ℝ :=
  ((((u3 d ^ e : (ZMod (2 ^ d))ˣ) : ZMod (2 ^ d)).val : ℕ) : ℝ) / 2 ^ d

/-- `Vf L d e s`: `L` more levels, the next level has denominator `2^{d+1}`, the next pass has
exponent `e`; a pass contributes the 2-adic phase `3^e / 2^{d+1}`. -/
noncomputable def Vf : ℕ → ℕ → ℤ → ℤ → ℂ
  | 0, _, _, s => if s = 0 then 1 else 0
  | L + 1, d, e, s => (1 / 2 : ℂ) * Vf L (d + 1) e s +
      (1 / 2 : ℂ) * (ce (ph e (d + 1)) * Vf L (d + 1) (e + 1) (s - 1))

/-- **`V_k(s, t)` of n-654253c9bb §1**, for every integer `t` (up to complex conjugation, as
`ce y = e^{-2πiy}`): `k` levels indexed `n = 1, …, k` from the bottom; a pass at level `n` with `r`
passes below contributes `3^{t+r}/2^{n+1} ∈ ℚ₂/ℤ₂`. -/
noncomputable def V (k : ℕ) (t s : ℤ) : ℂ := Vf k 1 t s

/-- `ε_k(t) = Σ_s |V_k(s, t)|`. -/
noncomputable def epsk (k : ℕ) (t : ℤ) : ℝ := ∑' s : ℤ, ‖V k t s‖

/-! ### `t ≥ 0`: the phases are real and `V = H` -/

lemma ce_periodic (x : ℝ) (q : ℤ) : ce (x - q) = ce x := by
  rw [sub_eq_add_neg, ce_add, ← Int.cast_neg, ce_int, mul_one]

lemma ce_ph_nat (e d : ℕ) : ce (ph (e : ℤ) d) = ce ((3 : ℝ) ^ e / 2 ^ d) := by
  unfold ph
  rw [zpow_natCast, Units.val_pow_eq_pow_val, u3_coe]
  have hd : ((2 ^ d : ℕ) : ℤ) ∣ (3 ^ e : ℤ) - (((3 : ZMod (2 ^ d)) ^ e).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [ZMod.natCast_zmod_val]; ring
  obtain ⟨q, hq⟩ := hd
  have h : ((((3 : ZMod (2 ^ d)) ^ e).val : ℕ) : ℝ) / 2 ^ d = (3 : ℝ) ^ e / 2 ^ d - q := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hq
    push_cast at this
    field_simp
    linarith
  rw [h, ce_periodic]

theorem Vf_eq_H : ∀ (L d e : ℕ) (s : ℤ), Vf L d (e : ℤ) s = H L ((3 : ℝ) ^ e / 2 ^ d) s := by
  intro L
  induction L with
  | zero => intro d e s; simp [Vf, H]
  | succ L ih =>
    intro d e s
    simp only [Vf, H]
    rw [ih (d + 1) e s, show (e : ℤ) + 1 = ((e + 1 : ℕ) : ℤ) by push_cast; ring,
      ih (d + 1) (e + 1) (s - 1), ce_ph_nat]
    have e1 : (3 : ℝ) ^ e / 2 ^ (d + 1) = (3 : ℝ) ^ e / 2 ^ d / 2 := by rw [pow_succ]; ring
    have e2 : (3 : ℝ) ^ (e + 1) / 2 ^ (d + 1) = 3 * ((3 : ℝ) ^ e / 2 ^ d) / 2 := by
      rw [pow_succ, pow_succ]; ring
    rw [e1, e2]

/-- For `t ≥ 0`, `V_k(s, t) = H k (3^t/2) s`, so `ε_k(t) = TV k (3^t/2)`. -/
theorem epsk_nat (k t : ℕ) : epsk k t = TV k ((3 : ℝ) ^ t / 2) := by
  unfold epsk TV V
  congr 1; funext s
  rw [Vf_eq_H, pow_one]

/-! ### `t < 0`: the adelic split of one phase -/

/-- **Adelic split.** For `1 ≤ a ≤ m` (`e = -a`), the 2-adic phase `3^{-a}/2^d` is the real number
`3^{-a}/2^d` minus the 3-adic phase `2^{-d} 3^{m-a} / 3^m`:
`e₂(3^{-a}/2^d) = e(3^{-a}/2^d) · e_{3^m}(-3^{m-a} 2^{-d})`. -/
theorem ce_ph_neg (m a d : ℕ) (ha : a ≤ m) :
    ce (ph (-(a : ℤ)) d) = ce ((3 : ℝ) ^ (-(a : ℤ)) / 2 ^ d) *
      eM (-((3 : ZMod (3 ^ m)) ^ (m - a) * hf m ^ d)) := by
  set u : ZMod (2 ^ d) := ((u3 d ^ (-(a : ℤ)) : (ZMod (2 ^ d))ˣ) : ZMod (2 ^ d)) with hu
  set z : ZMod (3 ^ m) := (3 : ZMod (3 ^ m)) ^ (m - a) * hf m ^ d with hz
  have hu3 : u * 3 ^ a = 1 := by
    rw [hu, ← u3_coe, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have hz2 : z * 2 ^ d = 3 ^ (m - a) := by
    rw [hz, mul_assoc, ← mul_pow, mul_comm (hf m) 2, two_mul_hf, one_pow, mul_one]
  -- the integer `U 3^m + Z 2^d - 3^{m-a}` is divisible by `2^d` and by `3^m`
  set U : ℤ := (u.val : ℤ)
  set Z : ℤ := (z.val : ℤ)
  have h2 : ((2 ^ d : ℕ) : ℤ) ∣ U * 3 ^ m + Z * 2 ^ d - 3 ^ (m - a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [show ((U : ℤ) : ZMod (2 ^ d)) = u by simp [U, ZMod.natCast_zmod_val]]
    rw [show (2 : ZMod (2 ^ d)) ^ d = 0 by exact_mod_cast ZMod.natCast_self (2 ^ d)]
    rw [show (3 : ZMod (2 ^ d)) ^ m = 3 ^ (m - a) * 3 ^ a by rw [← pow_add]; congr 1; omega]
    linear_combination (3 : ZMod (2 ^ d)) ^ (m - a) * hu3
  have h3 : ((3 ^ m : ℕ) : ℤ) ∣ U * 3 ^ m + Z * 2 ^ d - 3 ^ (m - a) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
    rw [show ((Z : ℤ) : ZMod (3 ^ m)) = z by simp [Z, ZMod.natCast_zmod_val]]
    rw [show (3 : ZMod (3 ^ m)) ^ m = 0 by exact_mod_cast ZMod.natCast_self (3 ^ m)]
    linear_combination hz2
  have hcop : IsCoprime ((2 ^ d : ℕ) : ℤ) ((3 ^ m : ℕ) : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]; exact Nat.Coprime.pow d m (by norm_num)
  obtain ⟨q, hq⟩ := hcop.mul_dvd h2 h3
  -- hence `U/2^d = 3^{-a}/2^d - Z/3^m + q`
  have hreal : (u.val : ℝ) / 2 ^ d = (3 : ℝ) ^ (-(a : ℤ)) / 2 ^ d + (-(z.val : ℝ) / 3 ^ m) + q := by
    have := congrArg (fun w : ℤ => (w : ℝ)) hq
    push_cast at this
    simp only [U, Z, Int.cast_natCast] at this
    have h3a : (3 : ℝ) ^ (-(a : ℤ)) = 3 ^ (m - a) / 3 ^ m := by
      rw [zpow_neg, zpow_natCast, show (3 : ℝ) ^ m = 3 ^ (m - a) * 3 ^ a by
        rw [← pow_add]; congr 1; omega]
      field_simp
    rw [h3a]
    field_simp
    linarith
  have hnegz : eM (-z) = ce (-(z.val : ℝ) / 3 ^ m) := by
    unfold eM ce
    have hd : ((3 ^ m : ℕ) : ℤ) ∣ ((-z).val : ℤ) + z.val := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    obtain ⟨r, hr⟩ := hd
    have : ((-z).val : ℝ) / ((3 ^ m : ℕ) : ℝ) = -(z.val : ℝ) / 3 ^ m + r := by
      have := congrArg (fun w : ℤ => (w : ℝ)) hr
      push_cast at this ⊢
      field_simp
      linarith
    rw [this, exp_shift]
  unfold ph
  rw [← hu, hreal, ce_add, ce_int, mul_one, ce_add, hnegz]

/-! ### Structure of `Vf` (as for `H` in `RealPlaceDplus`) -/

lemma Vf_supp : ∀ (L d : ℕ) (e s : ℤ), (s < 0 ∨ (L : ℤ) < s) → Vf L d e s = 0 := by
  intro L
  induction L with
  | zero => intro d e s hs; simp only [Vf]; rw [if_neg (by omega)]
  | succ L ih =>
    intro d e s hs
    simp only [Vf]
    rw [ih _ _ s (by omega), ih _ _ (s - 1) (by omega)]; simp

lemma Vf_summable (L d : ℕ) (e : ℤ) : Summable fun s : ℤ => ‖Vf L d e s‖ :=
  summable_of_ne_finset_zero (s := Finset.Icc 0 (L : ℤ)) fun s hs => by
    rw [Finset.mem_Icc] at hs
    rw [Vf_supp L d e s (by omega), norm_zero]

/-- `Σ_s |Vf L d e s|`. -/
noncomputable def TVf (L d : ℕ) (e : ℤ) : ℝ := ∑' s : ℤ, ‖Vf L d e s‖

lemma TVf_nonneg (L d : ℕ) (e : ℤ) : 0 ≤ TVf L d e := tsum_nonneg fun _ => norm_nonneg _

lemma TVf_le_one : ∀ (L d : ℕ) (e : ℤ), TVf L d e ≤ 1 := by
  intro L
  induction L with
  | zero =>
    intro d e
    unfold TVf
    have : (fun s : ℤ => ‖Vf 0 d e s‖) = fun s => if s = 0 then 1 else 0 := by
      funext s; simp only [Vf]; split_ifs <;> simp
    rw [this, tsum_ite_eq]
  | succ L ih =>
    intro d e
    unfold TVf
    have hle : ∀ s : ℤ, ‖Vf (L + 1) d e s‖ ≤
        (1 / 2) * ‖Vf L (d + 1) e s‖ + (1 / 2) * ‖Vf L (d + 1) (e + 1) (s - 1)‖ := by
      intro s
      simp only [Vf]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_mul, norm_ce, one_mul]
      norm_num
    have h1 := Vf_summable L (d + 1) e
    have h2 := summable_shift (Vf_summable L (d + 1) (e + 1)) 1
    refine (Summable.tsum_le_tsum hle (Vf_summable _ _ _)
      ((h1.mul_left _).add (h2.mul_left _))).trans ?_
    rw [Summable.tsum_add (h1.mul_left _) (h2.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_shift (fun s => ‖Vf L (d + 1) (e + 1) s‖) 1]
    have := ih (d + 1) e; have := ih (d + 1) (e + 1)
    unfold TVf at *
    linarith

lemma one_passf : ∀ (L d : ℕ) (e s : ℤ), Vf L d e s =
    ∑ a ∈ Finset.range L, (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
      (ce (ph e (d + a + 1)) * Vf (L - a - 1) (d + a + 1) (e + 1) (s - 1)) +
    (((1 / 2 : ℝ) ^ L : ℝ) : ℂ) * (if s = 0 then 1 else 0) := by
  intro L
  induction L with
  | zero => intro d e s; simp [Vf]
  | succ L ih =>
    intro d e s
    rw [Vf, ih (d + 1) e s, Finset.sum_range_succ']
    have e1 : ∀ a : ℕ, d + 1 + a + 1 = d + (a + 1) + 1 := fun a => by omega
    have e3 : ∀ a : ℕ, L + 1 - (a + 1) - 1 = L - a - 1 := fun a => by omega
    simp only [e1, e3]
    rw [show L + 1 - 0 - 1 = L by omega, show d + 0 + 1 = d + 1 by omega]
    push_cast
    rw [mul_add, Finset.mul_sum, pow_one]
    have hs : ∀ a ∈ Finset.range L, (1 / 2 : ℂ) * ((1 / 2) ^ (a + 1) *
        (ce (ph e (d + (a + 1) + 1)) * Vf (L - a - 1) (d + (a + 1) + 1) (e + 1) (s - 1))) =
        (1 / 2) ^ (a + 1 + 1) *
        (ce (ph e (d + (a + 1) + 1)) * Vf (L - a - 1) (d + (a + 1) + 1) (e + 1) (s - 1)) :=
      fun a _ => by ring
    rw [Finset.sum_congr rfl hs]
    ring

/-- The pair coefficient at exponent `e`, denominator offset `d`. -/
noncomputable def AF (d : ℕ) (e : ℤ) (N : ℕ) : ℂ :=
  ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
    (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (ce (ph e (d + kl.1 + 1)) * ce (ph (e + 1) (d + N + 2)))

noncomputable def Bf (L d : ℕ) (e s : ℤ) : ℂ :=
  ∑ a ∈ Finset.range L, (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
    (ce (ph e (d + a + 1)) * ((((1 / 2 : ℝ) ^ (L - a - 1) : ℝ) : ℂ) * (if s - 1 = 0 then 1 else 0)))

lemma two_passf (L d : ℕ) (e s : ℤ) : Vf L d e s =
    ∑ N ∈ Finset.range (L - 1), AF d e N * Vf (L - N - 2) (d + N + 2) (e + 2) (s - 2) +
      Bf L d e s + (((1 / 2 : ℝ) ^ L : ℝ) : ℂ) * (if s = 0 then 1 else 0) := by
  rw [one_passf L d e s]
  congr 1
  have hin : ∀ a ∈ Finset.range L, (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
      (ce (ph e (d + a + 1)) * Vf (L - a - 1) (d + a + 1) (e + 1) (s - 1)) =
      ∑ b ∈ Finset.range (L - a - 1), (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
        (ce (ph e (d + a + 1)) * ((((1 / 2 : ℝ) ^ (b + 1) : ℝ) : ℂ) *
          (ce (ph (e + 1) (d + a + 1 + b + 1)) *
            Vf (L - a - 1 - b - 1) (d + a + 1 + b + 1) (e + 1 + 1) (s - 1 - 1)))) +
      (((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
        (ce (ph e (d + a + 1)) * ((((1 / 2 : ℝ) ^ (L - a - 1) : ℝ) : ℂ) *
          (if s - 1 = 0 then 1 else 0))) := by
    intro a _
    rw [one_passf (L - a - 1) _ (e + 1) (s - 1), mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, sum_regroup, Bf]
  congr 1
  refine Finset.sum_congr rfl fun N hN => ?_
  rw [Finset.mem_range] at hN
  unfold AF
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hkl
  have hq : ((1 / 2 : ℝ) ^ (kl.1 + 1) * (1 / 2) ^ (kl.2 + 1)) = (1 / 2 : ℝ) ^ (N + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [show L - kl.1 - 1 - kl.2 - 1 = L - N - 2 by omega, show s - 1 - 1 = s - 2 by ring,
    show e + 1 + 1 = e + 2 by ring, show d + kl.1 + 1 + kl.2 + 1 = d + N + 2 by omega, ← hq]
  push_cast; ring

lemma Bf_norm (L d : ℕ) (e s : ℤ) :
    ‖Bf L d e s‖ ≤ L * (1 / 2 : ℝ) ^ L * (if s = 1 then 1 else 0) := by
  unfold Bf
  refine (norm_sum_le _ _).trans ?_
  have : ∀ a ∈ Finset.range L, ‖(((1 / 2 : ℝ) ^ (a + 1) : ℝ) : ℂ) *
      (ce (ph e (d + a + 1)) * ((((1 / 2 : ℝ) ^ (L - a - 1) : ℝ) : ℂ) *
        (if s - 1 = 0 then (1 : ℂ) else 0)))‖ = (1 / 2 : ℝ) ^ L * (if s = 1 then 1 else 0) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [norm_mul, norm_mul, norm_mul, norm_ce, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), one_mul, ← mul_assoc, ← pow_add,
      show a + 1 + (L - a - 1) = L by omega]
    congr 1
    by_cases h : s = 1
    · rw [if_pos (by omega), if_pos h]; simp
    · rw [if_neg (by omega), if_neg h]; simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring_nf; exact le_rfl

lemma TVf_pair (L d : ℕ) (e : ℤ) : TVf L d e ≤
    ∑ N ∈ Finset.range (L - 1), ‖AF d e N‖ * TVf (L - N - 2) (d + N + 2) (e + 2) +
      (L + 1) * (1 / 2 : ℝ) ^ L := by
  have hpt : ∀ s : ℤ, ‖Vf L d e s‖ ≤
      ∑ N ∈ Finset.range (L - 1), ‖AF d e N‖ * ‖Vf (L - N - 2) (d + N + 2) (e + 2) (s - 2)‖ +
        (L * (1 / 2 : ℝ) ^ L * (if s = 1 then 1 else 0) +
          (1 / 2 : ℝ) ^ L * (if s = 0 then 1 else 0)) := by
    intro s
    rw [two_passf]
    have h1 := (norm_sum_le (Finset.range (L - 1)) fun N =>
      AF d e N * Vf (L - N - 2) (d + N + 2) (e + 2) (s - 2)).trans (le_of_eq (Finset.sum_congr rfl
        fun N _ => norm_mul _ _))
    have h2 := Bf_norm L d e s
    have h3 : ‖(((1 / 2 : ℝ) ^ L : ℝ) : ℂ) * (if s = 0 then (1 : ℂ) else 0)‖ ≤
        (1 / 2 : ℝ) ^ L * (if s = 0 then 1 else 0) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      split_ifs <;> simp
    have h4 := norm_add₃_le (a := ∑ N ∈ Finset.range (L - 1),
      AF d e N * Vf (L - N - 2) (d + N + 2) (e + 2) (s - 2)) (b := Bf L d e s)
      (c := (((1 / 2 : ℝ) ^ L : ℝ) : ℂ) * (if s = 0 then (1 : ℂ) else 0))
    linarith
  have hsN : ∀ N ∈ Finset.range (L - 1), Summable fun s : ℤ =>
      ‖AF d e N‖ * ‖Vf (L - N - 2) (d + N + 2) (e + 2) (s - 2)‖ :=
    fun N _ => (summable_shift (Vf_summable _ _ _) 2).mul_left _
  have hs1 : Summable fun s : ℤ => (L * (1 / 2 : ℝ) ^ L * (if s = 1 then 1 else 0) +
      (1 / 2 : ℝ) ^ L * (if s = 0 then 1 else 0)) :=
    summable_of_ne_finset_zero (s := {0, 1}) fun s hs => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      rw [if_neg hs.2, if_neg hs.1]; ring
  have hsum := (summable_sum hsN).add hs1
  unfold TVf
  refine (Summable.tsum_le_tsum hpt (Vf_summable _ _ _) hsum).trans (le_of_eq ?_)
  rw [Summable.tsum_add (summable_sum hsN) hs1, Summable.tsum_finsetSum hsN]
  congr 1
  · refine Finset.sum_congr rfl fun N _ => ?_
    rw [tsum_mul_left, tsum_shift (fun s => ‖Vf (L - N - 2) (d + N + 2) (e + 2) s‖) 2]
  · rw [Summable.tsum_add, tsum_mul_left, tsum_mul_left, tsum_ite_eq, tsum_ite_eq]
    · ring
    · exact (summable_of_ne_finset_zero (s := {1}) fun s hs => by
        rw [Finset.mem_singleton] at hs; rw [if_neg hs]; ring)
    · exact (summable_of_ne_finset_zero (s := {0}) fun s hs => by
        rw [Finset.mem_singleton] at hs; rw [if_neg hs]; ring)

/-! ### The pair coefficient at a negative exponent -/

lemma norm_ce_sub_one (x : ℝ) : ‖ce x - 1‖ ≤ 2 * π * |x| := by
  unfold ce
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(2 * π * x))
  rw [show Complex.I * ((-(2 * π * x) : ℝ) : ℂ) = (-(2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring] at this
  refine this.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]

lemma norm_ce_mul_sub_one (x y : ℝ) : ‖ce x * ce y - 1‖ ≤ 2 * π * (|x| + |y|) := by
  have : ce x * ce y - 1 = (ce x - 1) * ce y + (ce y - 1) := by ring
  rw [this]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_ce, mul_one]
  have := norm_ce_sub_one x; have := norm_ce_sub_one y
  linarith

/-- Tao's `ξ` for the 3-adic part: `-2^{-1}` in `ZMod (3^m)`. -/
noncomputable def xi (m : ℕ) : ZMod (3 ^ m) := -hf m

lemma xi_unit (m : ℕ) : IsUnit (xi m) := by
  unfold xi hf; exact (Units.isUnit _).neg

/-- The 3-adic part of the pair coefficient: Tao's regrouped term at `TaoFourier.st m j l`. -/
noncomputable def T3 (m j l N : ℕ) : ℂ :=
  ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
    (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) * (eM (xi m * (TaoFourier.st m j l * hf m ^ (kl.1 + 1))) *
      eM (xi m * (3 * TaoFourier.st m j l * hf m ^ (N + 2))))

lemma T3_norm_le (m j l N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    ‖T3 m j l N‖ ≤ pas (N + 2) * wt (White m (xi m) ε) (π ^ 2 * ε ^ 2 / 2) j l (N + 2) := by
  set w := wt (White m (xi m) ε) (π ^ 2 * ε ^ 2 / 2)
  have hw0 := wt_nonneg (White m (xi m) ε) (π ^ 2 * ε ^ 2 / 2) j l (N + 2)
  have h := inner_norm_le m (xi m) 0 (TaoFourier.st m j l) N (w j l (N + 2)) hw0 (fun hN => by
      subst hN
      by_cases hW : White m (xi m) ε ((j : ℤ) + 1) ((l : ℤ) + 3)
      · have : w j l (1 + 2) = exp (-(π ^ 2 * ε ^ 2 / 2)) := by
          simp only [w, wt]; rw [if_pos ⟨rfl, hW⟩]
        rw [this]
        refine (f3_white (xi m) _ hε ?_).trans (le_of_eq (by ring_nf))
        rw [← theta_eq]; exact hW
      · have : w j l (1 + 2) = 1 := by
          simp only [w, wt]; rw [if_neg (fun h => hW h.2)]
        rw [this, f3_norm]; exact abs_cos_le_one _) (by
      by_cases hN : N = 1
      · exact Or.inr hN
      · left; simp only [w, wt]; rw [if_neg (fun h => hN (by omega))])
  simp only [Sv, mul_one, norm_one] at h
  exact h

/-- **The pair coefficient at exponent `e = 2j - m ≤ -2`** is Tao's 3-adic pair term up to
`pas (N+2) · 8 · 3^e / 2^d` (the real parts of the two phases, `d = l + 1`). -/
lemma AF_norm_le (m j l N : ℕ) (hj : 2 * j + 2 ≤ m) :
    ‖AF (l + 1) ((2 * j : ℕ) - (m : ℤ)) N‖ ≤ ‖T3 m j l N‖ +
      pas (N + 2) * (8 * ((3 : ℝ) ^ ((2 * j : ℕ) - (m : ℤ)) / 2 ^ (l + 1))) := by
  set e : ℤ := (2 * j : ℕ) - (m : ℤ) with he
  set g : ℝ := (3 : ℝ) ^ e / 2 ^ (l + 1) with hg
  have hg0 : 0 ≤ g := by positivity
  have ha1 : e = -((m - 2 * j : ℕ) : ℤ) := by rw [he]; push_cast; omega
  have ha2 : e + 1 = -((m - 2 * j - 1 : ℕ) : ℤ) := by rw [he]; push_cast; omega
  -- each term splits into a real factor and Tao's 3-adic term
  have hsplit : ∀ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
      ce (ph e (l + 1 + kl.1 + 1)) * ce (ph (e + 1) (l + 1 + N + 2)) =
        (ce ((3 : ℝ) ^ e / 2 ^ (l + 1 + kl.1 + 1)) * ce ((3 : ℝ) ^ (e + 1) / 2 ^ (l + 1 + N + 2))) *
        (eM (xi m * (TaoFourier.st m j l * hf m ^ (kl.1 + 1))) * eM (xi m * (3 * TaoFourier.st m j l * hf m ^ (N + 2)))) := by
    intro kl _
    have c1 := ce_ph_neg m (m - 2 * j) (l + 1 + kl.1 + 1) (by omega)
    have c2 := ce_ph_neg m (m - 2 * j - 1) (l + 1 + N + 2) (by omega)
    rw [← ha1] at c1; rw [← ha2] at c2
    rw [c1, c2]
    have e1 : -((3 : ZMod (3 ^ m)) ^ (m - (m - 2 * j)) * hf m ^ (l + 1 + kl.1 + 1)) =
        xi m * (TaoFourier.st m j l * hf m ^ (kl.1 + 1)) := by
      rw [show m - (m - 2 * j) = 2 * j by omega, xi, TaoFourier.st, pow_mul,
        show l + 1 + kl.1 + 1 = 1 + l + (kl.1 + 1) by ring, pow_add, pow_add]; norm_num; ring
    have e2 : -((3 : ZMod (3 ^ m)) ^ (m - (m - 2 * j - 1)) * hf m ^ (l + 1 + N + 2)) =
        xi m * (3 * TaoFourier.st m j l * hf m ^ (N + 2)) := by
      rw [show m - (m - 2 * j - 1) = 2 * j + 1 by omega, xi, TaoFourier.st, pow_succ, pow_mul,
        show l + 1 + N + 2 = 1 + l + (N + 2) by ring, pow_add, pow_add]; norm_num; ring
    rw [e1, e2]; ring
  -- `AF - T3` is a sum of `2^{-(N+2)} (R - 1) T`
  have hdiff : AF (l + 1) e N - T3 m j l N = ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
      (((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) *
        ((ce ((3 : ℝ) ^ e / 2 ^ (l + 1 + kl.1 + 1)) * ce ((3 : ℝ) ^ (e + 1) / 2 ^ (l + 1 + N + 2)) - 1) *
        (eM (xi m * (TaoFourier.st m j l * hf m ^ (kl.1 + 1))) * eM (xi m * (3 * TaoFourier.st m j l * hf m ^ (N + 2))))) := by
    unfold AF T3
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    rw [hsplit kl hkl]; ring
  have hterm : ∀ kl ∈ Finset.HasAntidiagonal.antidiagonal N,
      ‖(((1 / 2 : ℝ) ^ (N + 2) : ℝ) : ℂ) *
        ((ce ((3 : ℝ) ^ e / 2 ^ (l + 1 + kl.1 + 1)) * ce ((3 : ℝ) ^ (e + 1) / 2 ^ (l + 1 + N + 2)) - 1) *
        (eM (xi m * (TaoFourier.st m j l * hf m ^ (kl.1 + 1))) * eM (xi m * (3 * TaoFourier.st m j l * hf m ^ (N + 2)))))‖
        ≤ (1 / 2 : ℝ) ^ (N + 2) * (8 * g) := by
    intro kl _
    rw [norm_mul, norm_mul, norm_mul, norm_eM, norm_eM, mul_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_ce_mul_sub_one _ _).trans ?_
    have h3e : (0 : ℝ) < 3 ^ e := by positivity
    have r1 : |(3 : ℝ) ^ e / 2 ^ (l + 1 + kl.1 + 1)| ≤ g / 2 := by
      rw [abs_of_nonneg (by positivity), hg, div_div, ← pow_succ]
      exact div_le_div_of_nonneg_left h3e.le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have r2 : |(3 : ℝ) ^ (e + 1) / 2 ^ (l + 1 + N + 2)| ≤ 3 * g / 4 := by
      rw [abs_of_nonneg (by positivity), hg, zpow_add₀ (by norm_num), zpow_one,
        show 3 * ((3 : ℝ) ^ e / 2 ^ (l + 1)) / 4 = 3 ^ e * 3 / 2 ^ (l + 1 + 2) by
          rw [pow_add]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by omega))
    have hpi : π < 3.2 := by have := Real.pi_lt_d2; linarith
    nlinarith [Real.pi_pos]
  have hpas : pas (N + 2) = (N + 1) * (1 / 2 : ℝ) ^ (N + 2) := by
    unfold pas; rw [show N + 2 - 1 = N + 1 by omega]; push_cast; ring
  have hb : ‖AF (l + 1) e N - T3 m j l N‖ ≤ pas (N + 2) * (8 * g) := by
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, hpas]; push_cast; ring
  have := norm_sub_norm_le (AF (l + 1) e N) (T3 m j l N)
  linarith

/-! ### The walk dominates `ε_k(-m)` -/

lemma sum_lin_quarter (M : ℕ) :
    ∑ N ∈ Finset.range M, ((N : ℝ) + 1) * (1 / 4 : ℝ) ^ N = 16 / 9 - (12 * M + 16) / 9 * (1 / 4 : ℝ) ^ M := by
  induction M with
  | zero => norm_num
  | succ M ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

lemma sum_pas_le_one (M : ℕ) : ∑ N ∈ Finset.range M, pas (N + 2) ≤ 1 := by
  have h : ∀ M : ℕ, ∑ N ∈ Finset.range M, pas (N + 2) = 1 - (M + 2) * (1 / 2 : ℝ) ^ (M + 1) := by
    intro M
    induction M with
    | zero => norm_num [pas]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      unfold pas; rw [show M + 2 - 1 = M + 1 by omega]; push_cast; ring
  rw [h]; have : (0 : ℝ) ≤ (M + 2) * (1 / 2 : ℝ) ^ (M + 1) := by positivity
  linarith

lemma sum_pas_ninth (M : ℕ) : ∑ N ∈ Finset.range M, pas (N + 2) * (1 / 2 : ℝ) ^ (N + 2) ≤ 1 / 9 := by
  have hterm : ∀ N ∈ Finset.range M, pas (N + 2) * (1 / 2 : ℝ) ^ (N + 2) =
      (1 / 16) * (((N : ℝ) + 1) * (1 / 4 : ℝ) ^ N) := by
    intro N _
    unfold pas; rw [show N + 2 - 1 = N + 1 by omega]; push_cast
    rw [show (1 / 4 : ℝ) ^ N = (1 / 2) ^ N * (1 / 2) ^ N by rw [← mul_pow]; norm_num]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_lin_quarter]
  have : (0 : ℝ) ≤ (12 * M + 16) / 9 * (1 / 4 : ℝ) ^ M := by positivity
  nlinarith

/-- **Tao's paired walk dominates `Σ_s |V|` at negative exponents.** With `ξ = -2^{-1}`, for
`2j + 2K ≤ m`: `TVf L (l+1) (2j - m) ≤ Q_K(j, l) + 2·5^K (3/4)^L + 8K · 3^{2j-m}/2^{l+1}`. -/
theorem TVf_le_Q (m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : ∀ (K j l L : ℕ), 2 * j + 2 * K ≤ m →
    TVf L (l + 1) ((2 * j : ℕ) - (m : ℤ)) ≤
      Qrec (wt (White m (xi m) ε) (π ^ 2 * ε ^ 2 / 2)) (fun _ _ => 1) K j l +
        2 * 5 ^ K * (3 / 4 : ℝ) ^ L + 8 * K * ((3 : ℝ) ^ ((2 * j : ℕ) - (m : ℤ)) / 2 ^ (l + 1)) := by
  have hlam : (0:ℝ) ≤ π ^ 2 * ε ^ 2 / 2 := by positivity
  intro K
  induction K with
  | zero =>
    intro j l L _
    simp only [Qrec, pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have := TVf_le_one L (l + 1) ((2 * j : ℕ) - (m : ℤ))
    have : (0 : ℝ) ≤ (3 / 4) ^ L := by positivity
    linarith
  | succ K ih =>
    intro j l L hjK
    set w := wt (White m (xi m) ε) (π ^ 2 * ε ^ 2 / 2)
    set Q := Qrec w (fun _ _ => (1:ℝ)) K
    set e : ℤ := (2 * j : ℕ) - (m : ℤ) with he
    set g : ℝ := (3 : ℝ) ^ e / 2 ^ (l + 1) with hg
    have hg0 : 0 ≤ g := by positivity
    have hQ : ∀ x y, 0 ≤ Q x y ∧ Q x y ≤ 1 := fun x y =>
      Qrec_bounds (fun _ _ _ => wt_nonneg _ _ _ _ _) (fun _ _ _ => wt_le_one _ hlam _ _ _)
        (fun _ _ => zero_le_one) (fun _ _ => le_rfl) K x y
    have hterm : ∀ N ∈ Finset.range (L - 1),
        ‖AF (l + 1) e N‖ * TVf (L - N - 2) (l + 1 + N + 2) (e + 2) ≤
        pas (N + 2) * (w j l (N + 2) * Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) +
          2 * 5 ^ K * (pas (N + 2) * (3 / 4 : ℝ) ^ (L - N - 2)) +
          8 * K * 9 * g * (pas (N + 2) * (1 / 2 : ℝ) ^ (N + 2)) + 8 * g * pas (N + 2) := by
      intro N _
      have hAF := AF_norm_le m j l N (by omega)
      have hT3 := T3_norm_le m j l N hε
      have hih := ih (j + 1) (l + (N + 2)) (L - N - 2) (by omega)
      have hidx1 : l + 1 + N + 2 = l + (N + 2) + 1 := by ring
      have hidx2 : e + 2 = ((2 * (j + 1) : ℕ) : ℤ) - (m : ℤ) := by rw [he]; push_cast; ring
      rw [hidx1, hidx2]
      have hF : (3 : ℝ) ^ (((2 * (j + 1) : ℕ) : ℤ) - (m : ℤ)) / 2 ^ (l + (N + 2) + 1) =
          9 * g * (1 / 2 : ℝ) ^ (N + 2) := by
        rw [hg, show ((2 * (j + 1) : ℕ) : ℤ) - (m : ℤ) = e + 2 by rw [he]; push_cast; ring,
          zpow_add₀ (by norm_num), show l + (N + 2) + 1 = (l + 1) + (N + 2) by ring, pow_add]
        have h9 : (3 : ℝ) ^ (2 : ℤ) = 9 := by norm_num
        rw [h9, one_div, inv_pow]; field_simp
      rw [hF] at hih
      push_cast at hih
      set T := TVf (L - N - 2) (l + (N + 2) + 1) (((2 * (j + 1) : ℕ) : ℤ) - (m : ℤ))
      have hT0 : 0 ≤ T := TVf_nonneg _ _ _
      have hT1 : T ≤ 1 := TVf_le_one _ _ _
      have hw1 := wt_le_one (White m (xi m) ε) hlam j l (N + 2)
      have hw0 := wt_nonneg (White m (xi m) ε) (π ^ 2 * ε ^ 2 / 2) j l (N + 2)
      have hp := pas_nonneg (N + 2)
      have hAF' : ‖AF (l + 1) e N‖ ≤ pas (N + 2) * w j l (N + 2) + pas (N + 2) * (8 * g) := by
        rw [← he] at hAF; linarith
      have hE : (0 : ℝ) ≤ 2 * 5 ^ K * (3 / 4 : ℝ) ^ (L - N - 2) := by positivity
      have hF0 : (0 : ℝ) ≤ 8 * K * (9 * g * (1 / 2 : ℝ) ^ (N + 2)) := by positivity
      have hQ' := (hQ ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))).1
      calc ‖AF (l + 1) e N‖ * T ≤ (pas (N + 2) * w j l (N + 2) + pas (N + 2) * (8 * g)) * T :=
            mul_le_mul_of_nonneg_right hAF' hT0
        _ = pas (N + 2) * w j l (N + 2) * T + pas (N + 2) * (8 * g) * T := by ring
        _ ≤ pas (N + 2) * w j l (N + 2) * (Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ)) +
              2 * 5 ^ K * (3 / 4 : ℝ) ^ (L - N - 2) + 8 * K * (9 * g * (1 / 2 : ℝ) ^ (N + 2))) +
              pas (N + 2) * (8 * g) * 1 := by
            have hih' : T ≤ Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ)) +
                2 * 5 ^ K * (3 / 4 : ℝ) ^ (L - N - 2) + 8 * K * (9 * g * (1 / 2 : ℝ) ^ (N + 2)) := by
              convert hih using 3 <;> push_cast <;> ring
            exact add_le_add (mul_le_mul_of_nonneg_left hih' (mul_nonneg hp hw0))
              (mul_le_mul_of_nonneg_left hT1 (by positivity))
        _ ≤ _ := by
            have h1 : pas (N + 2) * w j l (N + 2) * (2 * 5 ^ K * (3 / 4 : ℝ) ^ (L - N - 2)) ≤
                pas (N + 2) * (2 * 5 ^ K * (3 / 4 : ℝ) ^ (L - N - 2)) :=
              mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hw1) hE
            have h2 : pas (N + 2) * w j l (N + 2) * (8 * K * (9 * g * (1 / 2 : ℝ) ^ (N + 2))) ≤
                pas (N + 2) * (8 * K * (9 * g * (1 / 2 : ℝ) ^ (N + 2))) :=
              mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hw1) hF0
            nlinarith
    have hsum : Summable fun N : ℕ => pas (N + 2) * (w j l (N + 2) *
        Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) :=
      Summable.of_nonneg_of_le
        (fun N => mul_nonneg (pas_nonneg _) (mul_nonneg (wt_nonneg _ _ _ _ _) (hQ _ _).1))
        (fun N => mul_le_of_le_one_right (pas_nonneg _)
          (mul_le_one₀ (wt_le_one _ hlam _ _ _) (hQ _ _).1 (hQ _ _).2))
        ((summable_nat_add_iff 2).mpr summable_pas)
    have hpart : ∑ N ∈ Finset.range (L - 1), pas (N + 2) * (w j l (N + 2) *
        Q ((j : ℤ) + 1) ((l : ℤ) + (N + 2 : ℕ))) ≤ Qrec w (fun _ _ => 1) (K + 1) j l := by
      rw [Qrec_succ_eq (White m (xi m) ε) hlam K j l]
      exact hsum.sum_le_tsum _ (fun N _ =>
        mul_nonneg (pas_nonneg _) (mul_nonneg (wt_nonneg _ _ _ _ _) (hQ _ _).1))
    have hpair := TVf_pair L (l + 1) e
    have hS := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hS
    simp only [← Finset.mul_sum] at hS
    have htilt := pas_tilt_sum L
    have hlin := lin_half_le L
    have h9 := sum_pas_ninth (L - 1)
    have h1 := sum_pas_le_one (L - 1)
    have h5 : (0 : ℝ) ≤ 2 * 5 ^ K := by positivity
    have hT := mul_le_mul_of_nonneg_left htilt h5
    have hK9 : (0 : ℝ) ≤ 8 * K * 9 * g := by positivity
    have hT9 := mul_le_mul_of_nonneg_left h9 hK9
    have hT1 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 8 * g)
    have h51 : (1 : ℝ) ≤ 5 ^ K := one_le_pow₀ (by norm_num)
    have h34 : (0 : ℝ) ≤ (3 / 4) ^ L := by positivity
    have hX : (3 / 4 : ℝ) ^ L ≤ 5 ^ K * (3 / 4) ^ L := le_mul_of_one_le_left h34 h51
    rw [pow_succ]
    push_cast
    nlinarith

/-! ### Tao's walk bound and (D) for `t < 0` -/

/-- The walk half of `TaoFourier.tao_prop117`: `Q_{⌊n/2⌋}(0,0) ≤ C n^{-A}` for Tao's white set. -/
theorem tao_Q (A : ℝ) : ∃ C : ℝ, ∀ (n : ℕ) (ξ : ZMod (3 ^ n)), 1 ≤ n → IsUnit ξ →
    Qrec (wt (White n ξ (1 / (100 * 18 ^ 5))) (π ^ 2 * (1 / (100 * 18 ^ 5)) ^ 2 / 2))
      (fun _ _ => 1) (n / 2) 0 0 ≤ C * (n : ℝ) ^ (-A) := by
  set ε : ℝ := 1 / (100 * 18 ^ 5) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 100 := by rw [hε]; norm_num
  have hεR : (18 : ℝ) ^ 5 * ε ≤ 1 / 100 := by rw [hε]; norm_num
  set lam : ℝ := π ^ 2 * ε ^ 2 / 2 with hlamd
  have hlam : 0 < lam := by positivity
  set A' : ℝ := max A 1
  have hA' : 1 ≤ A' := le_max_right _ _
  obtain ⟨C, hC⟩ := tao_prop78 hA' hlam
  refine ⟨exp lam * (2 ^ A' * C), fun n ξ hn hξ => ?_⟩
  set K : ℕ := (n + 1) / 2 with hK
  have h2 : Qrec (wt (White n ξ ε) lam) (fun _ _ => 1) (n / 2) 0 0 =
      Qrec (wt (WB (ThBad n ξ ε)) lam) (fun _ _ => 1) (n / 2) 0 0 := by
    apply Qrec_congr_W
    intro x' y' h3 h4
    have e : WB (ThBad n ξ ε) (x' + 1) y' ↔ ¬ ThBad n ξ ε x' (y' - 3) := by simp [WB]
    rw [e]; unfold White ThBad
    rw [show y' - 3 + 3 = y' by ring]
    constructor
    · intro h h'; exact absurd h'.2.2 (not_le.mpr h)
    · intro h; by_contra hc; exact h ⟨h3, by omega, not_lt.mp hc⟩
  set Q := Qrec (wt (WB (ThBad n ξ ε)) lam) (fun _ _ => 1) with hQ
  have hb := Qrec_bounds (wt_nonneg (WB (ThBad n ξ ε)) lam) (wt_le_one (WB (ThBad n ξ ε)) hlam.le)
    (g := fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  have h3 : exp (-lam) * Q (n / 2) 0 0 ≤ Q K 0 0 := by
    rcases (by omega : K = n / 2 ∨ K = n / 2 + 1) with h | h
    · rw [h]
      exact mul_le_of_le_one_left (hb _ _ _).1 (exp_le_one_iff.mpr (by linarith))
    · rw [h]; exact Qrec_succ_ge _ hlam.le _ _ _
  have h4 := hC (ThBad n ξ ε) K (fun x y h => by have := h.2.1; omega)
    (fun x y h => by
      obtain ⟨j, l, u, -, B, T⟩ := theta_blk n ξ ε hn hξ hε0 hε1 5 hεR h
      exact ⟨j, l, u, B, T⟩) K 0 0 (by omega) (by simp)
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnA : (n : ℝ) ^ A' ≤ 2 ^ A' * (K : ℝ) ^ A' := by
    rw [← mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    exact rpow_le_rpow (by linarith) (by exact_mod_cast (by omega : n ≤ 2 * K)) (by linarith)
  have hQ1 : Q (n / 2) 0 0 ≤ exp lam * Q K 0 0 := by
    have : exp lam * (exp (-lam) * Q (n / 2) 0 0) = Q (n / 2) 0 0 := by
      rw [← mul_assoc, ← exp_add]; simp
    calc _ = exp lam * (exp (-lam) * Q (n / 2) 0 0) := this.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (exp_pos _).le
  have hpos : 0 < (n : ℝ) ^ A' := rpow_pos_of_pos (by linarith) _
  have h5 : (n : ℝ) ^ A' * Q K 0 0 ≤ 2 ^ A' * C := by
    calc _ ≤ 2 ^ A' * (K : ℝ) ^ A' * Q K 0 0 := mul_le_mul_of_nonneg_right hnA (hb _ _ _).1
      _ = 2 ^ A' * ((K : ℝ) ^ A' * Q K 0 0) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hC0 : 0 ≤ 2 ^ A' * C := (mul_nonneg hpos.le (hb _ _ _).1).trans h5
  rw [h2]
  calc _ ≤ exp lam * Q K 0 0 := hQ1
    _ ≤ exp lam * (2 ^ A' * C * (n : ℝ) ^ (-A')) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        rw [rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ hpos]; linarith
    _ = exp lam * (2 ^ A' * C) * (n : ℝ) ^ (-A') := by ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (exp_pos _).le hC0)
        exact rpow_le_rpow_of_exponent_le hn0 (neg_le_neg (le_max_left _ _))

lemma epsk_eq_TVf (k : ℕ) (t : ℤ) : epsk k t = TVf k 1 t := rfl

lemma epsk_le_one (k : ℕ) (t : ℤ) : epsk k t ≤ 1 := TVf_le_one k 1 t

/-- **(D) for `t = -m < 0`** (n-654253c9bb addendum 1 (2), via Tao's Prop. 1.17): for every `A`
there is `C` with `ε_k(-m) ≤ C m^{-A}` for all `m ≥ 1` and `k ≥ 10 m`. -/
theorem real_place_Dminus (A : ℝ) : ∃ C : ℝ, ∀ m k : ℕ, 1 ≤ m → 10 * m ≤ k →
    epsk k (-(m : ℤ)) ≤ C * (m : ℝ) ^ (-A) := by
  obtain ⟨C1, hC1⟩ := tao_Q A
  obtain ⟨C2, hC2⟩ := pow_half_le A
  refine ⟨max C1 0 + 6 * max C2 0, fun m k hm hk => ?_⟩
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hnA : 0 ≤ (m : ℝ) ^ (-A) := Real.rpow_nonneg (by linarith) _
  have hε : (0 : ℝ) ≤ 1 / (100 * 18 ^ 5) := by positivity
  have h := TVf_le_Q m hε (m / 2) 0 0 k (by omega)
  simp only [mul_zero, Nat.cast_zero, zero_sub, zero_add, pow_one] at h
  rw [epsk_eq_TVf]
  have hQ := hC1 m (xi m) hm (xi_unit m)
  -- the overflow term
  have hov : 2 * (5 : ℝ) ^ (m / 2) * (3 / 4) ^ k ≤ 2 * (1 / 2) ^ m := by
    have e1 : (5 : ℝ) ^ (m / 2) ≤ 5 ^ m := pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _)
    have e2 : (3 / 4 : ℝ) ^ k ≤ (3 / 4) ^ (10 * m) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    have e3 : (5 : ℝ) ^ m * (3 / 4) ^ (10 * m) = (5 * (3 / 4) ^ 10) ^ m := by
      rw [mul_pow, pow_mul]
    have e4 : (5 * (3 / 4 : ℝ) ^ 10) ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ (by positivity) (by norm_num) m
    have : (5 : ℝ) ^ (m / 2) * (3 / 4) ^ k ≤ (1 / 2) ^ m :=
      (mul_le_mul e1 e2 (by positivity) (by positivity)).trans (e3.le.trans e4)
    linarith
  -- the real-part term
  have hre : 8 * ((m / 2 : ℕ) : ℝ) * ((3 : ℝ) ^ (-(m : ℤ)) / 2) ≤ 4 * (1 / 2) ^ m := by
    have hm2 : ((m / 2 : ℕ) : ℝ) ≤ m / 2 := by
      rw [le_div_iff₀ (by norm_num)]; exact_mod_cast (by omega : m / 2 * 2 ≤ m)
    have h3 : (3 : ℝ) ^ (-(m : ℤ)) = (1 / 3) ^ m := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [h3]
    have hlin := lin_half_le m
    have h23 : (1 / 3 : ℝ) ^ m = (1 / 2) ^ m * (2 / 3) ^ m := by rw [← mul_pow]; norm_num
    have h34 : (3 / 4 : ℝ) ^ m * (2 / 3) ^ m = (1 / 2) ^ m := by rw [← mul_pow]; norm_num
    have hp : (0 : ℝ) ≤ (2 / 3) ^ m := by positivity
    have key : ((m : ℝ) + 1) * (1 / 3) ^ m ≤ 2 * (1 / 2) ^ m := by
      have hx := mul_le_mul_of_nonneg_right hlin hp
      rw [h23]
      calc ((m : ℝ) + 1) * ((1 / 2 : ℝ) ^ m * (2 / 3) ^ m)
          = ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m * (2 / 3) ^ m := by ring
        _ ≤ 2 * (3 / 4 : ℝ) ^ m * (2 / 3) ^ m := hx
        _ = 2 * (1 / 2) ^ m := by rw [mul_assoc, h34]
    have h13 : (0 : ℝ) ≤ (1 / 3) ^ m := by positivity
    have : 8 * ((m / 2 : ℕ) : ℝ) * ((1 / 3 : ℝ) ^ m / 2) ≤ 2 * ((m : ℝ) * (1 / 3) ^ m) := by
      have := mul_le_mul_of_nonneg_right hm2 h13
      nlinarith
    nlinarith
  have hh := hC2 m hm
  have hm1 : C1 * (m : ℝ) ^ (-A) ≤ max C1 0 * (m : ℝ) ^ (-A) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hnA
  have hm2 : C2 * (m : ℝ) ^ (-A) ≤ max C2 0 * (m : ℝ) ^ (-A) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hnA
  push_cast at h
  nlinarith

/-- **(D) on both sides, sublinear range.** For every `A` there is `C` with
`ε_k(t) = Σ_s |V_k(s, t)| ≤ C |t|^{-A}` for every integer `t ≠ 0` with `|t|⁴ ≤ k³`. This is the
decay hypothesis (D) of n-654253c9bb §4 on the range `|t| ≤ 3W = O(√(k log k))` that its window
identity uses (for large `k`). -/
theorem real_place_D (A : ℝ) : ∃ C : ℝ, ∀ (t : ℤ) (k : ℕ), t ≠ 0 → t.natAbs ^ 4 ≤ k ^ 3 →
    epsk k t ≤ C * (t.natAbs : ℝ) ^ (-A) := by
  obtain ⟨Cp, hCp⟩ := RealPlaceDplusRange.real_place_Dplus_sublinear A
  obtain ⟨Cm, hCm⟩ := real_place_Dminus A
  refine ⟨max Cp 0 + max Cm 0 + (1000 : ℝ) ^ (max A 0), fun t k ht hk => ?_⟩
  set n := t.natAbs with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact Int.natAbs_pos.mpr ht
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnp : (0 : ℝ) < n := by linarith
  have hnA : 0 ≤ (n : ℝ) ^ (-A) := Real.rpow_nonneg hnp.le _
  have hP : 0 ≤ max Cp 0 * (n : ℝ) ^ (-A) := mul_nonneg (le_max_right _ _) hnA
  have hM : 0 ≤ max Cm 0 * (n : ℝ) ^ (-A) := mul_nonneg (le_max_right _ _) hnA
  have h1000 : 0 ≤ (1000 : ℝ) ^ (max A 0) * (n : ℝ) ^ (-A) :=
    mul_nonneg (Real.rpow_nonneg (by norm_num) _) hnA
  rcases Int.natAbs_eq t with h | h
  · -- `t = n > 0`
    have := hCp n k hn1 hk
    rw [h, epsk_nat]
    have : Cp * (n : ℝ) ^ (-A) ≤ max Cp 0 * (n : ℝ) ^ (-A) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hnA
    nlinarith
  · -- `t = -n < 0`
    rw [h]
    by_cases h10 : 10 * n ≤ k
    · have := hCm n k hn1 h10
      have : Cm * (n : ℝ) ^ (-A) ≤ max Cm 0 * (n : ℝ) ^ (-A) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hnA
      nlinarith
    · have hk10 : k < 10 * n := by omega
      have hn8 : n < 1000 := by
        by_contra hc
        push_neg at hc
        have h1 : k ^ 3 < (10 * n) ^ 3 := Nat.pow_lt_pow_left hk10 (by norm_num)
        have h2 : (10 * n) ^ 3 = 1000 * n ^ 3 := by ring
        have h3 : 1000 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right _ hc
        have h4 : n * n ^ 3 = n ^ 4 := by ring
        omega
      have hn8r : (n : ℝ) ≤ 1000 := by exact_mod_cast hn8.le
      have key : (1 : ℝ) ≤ (1000 : ℝ) ^ (max A 0) * (n : ℝ) ^ (-A) := by
        rcases le_or_gt 0 A with hA | hA
        · rw [max_eq_left hA, Real.rpow_neg hnp.le, ← div_eq_mul_inv, le_div_iff₀
            (Real.rpow_pos_of_pos hnp A), one_mul]
          exact Real.rpow_le_rpow hnp.le hn8r hA
        · rw [max_eq_right hA.le, Real.rpow_zero, one_mul]
          exact Real.one_le_rpow hnr (by linarith)
      have := epsk_le_one k (-(n : ℤ))
      nlinarith

end CollatzConjecture.RealPlaceDminus
