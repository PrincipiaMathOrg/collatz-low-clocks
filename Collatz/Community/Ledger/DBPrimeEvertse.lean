import Mathlib
import Collatz.Community.Ledger.HV18EvertseDischarge
import Collatz.Community.Ledger.RidoutDepthBound

/-!
# DB′ with no hypothesis, from Evertse's S-unit bound

**Role.** `DBPrime` (from `AbcDepthBound.lean`) is the depth input of the upper-arm
equidistribution argument (findings n-da854fcc76) toward `noDivergentOrbit`. In the ledger it was
proved only conditionally: `dbPrime_of_abc (habc : Released.Statement)` and
`dbPrime_of_ridout (hR : RidoutStatement)`. Here it is proved with **no hypothesis**
(`dbPrime_unconditional`), from Evertse's Corollary 1 over `ℚ`,
`Rat.finite_setOf_sum_eq_zero_of_gcd_eq_one` (`HV18EvertseDischarge.lean`), which the ledger proves
from Ralf Stephan's Lean proof of Evertse's Theorem 2 (`NumberField.exists_pos_forall_placeProd_le`,
`EvertseSUnitBounds.lean`). Paper argument: findings n-be3218d283 §4.

**Derivation.** Fix `n`, put `d = 1 - 1/(n+2)`, `S₀ = {2, 3}`, `c = 1`, `ι = Fin 3`. Given odd `r, s`
with `3^J r ≠ s` and `2^e ∣ 3^J r - s`, write `3^J r = g a`, `s = g b`, `gcd(a, b) = 1` (`g` odd) and
take `y = (a, -b, b - a)`: it sums to `0`, no nonempty proper subsum vanishes, and `gcd y = 1`.
With `N z = |z|·|z|₂·|z|₃`: `N a ≤ |r|`, `N (-b) ≤ |s|`, `N (b - a) ≤ |b - a| / 2^e`.
* If `y` is outside Evertse's finite exceptional set, `max |y_k|^d < N a N(-b) N(b-a)`, and since
  `max |y_k| ≥ |b - a|` this gives `2^(e(n+2)) ≤ (|r||s|)^(n+2) |b - a|`, with
  `|b - a| ≤ 3^J|r| + |s|`.
* If `y` is in the exceptional set, `2^e ∣ b - a ≠ 0` gives `2^e ≤ B`, the largest `|x 2|` over the
  set, and `K = (B+1)^2` works.
`dbPrime_finish` (RidoutDepthBound) assembles both into `DBPrimeAt n K`.
The constant `K` is ineffective (Evertse's finiteness is ineffective); `DBPrime` only asks for
existence.
-/

set_option autoImplicit false

namespace Collatz.AbcChain
namespace EvertseDB

/-- The primes `{2, 3}`. -/
def S23 : Finset Nat.Primes := {⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩}

theorem two_ne_three_primes :
    (⟨2, Nat.prime_two⟩ : Nat.Primes) ≠ ⟨3, Nat.prime_three⟩ := by
  intro h
  have h' : ((⟨2, Nat.prime_two⟩ : Nat.Primes) : ℕ) = ((⟨3, Nat.prime_three⟩ : Nat.Primes) : ℕ) := by
    rw [h]
  exact absurd h' (by decide)

/-- `N z = |z| · |z|₂ · |z|₃`, as a real number. -/
noncomputable def sixNorm (z : ℤ) : ℝ :=
  |(z : ℝ)| * (padicNorm 2 (z : ℚ) : ℝ) * (padicNorm 3 (z : ℚ) : ℝ)

theorem S23_prod (f : Nat.Primes → ℝ) :
    ∏ p ∈ S23, f p = f ⟨2, Nat.prime_two⟩ * f ⟨3, Nat.prime_three⟩ :=
  Finset.prod_pair two_ne_three_primes

theorem term_eq (z : ℤ) :
    (|z| : ℝ) * ∏ p ∈ S23, (padicNorm (p : ℕ) z : ℝ) = sixNorm z := by
  rw [S23_prod, ← mul_assoc]
  rfl

theorem pn_nonneg (p : ℕ) [Fact p.Prime] (z : ℤ) : (0 : ℝ) ≤ (padicNorm p (z : ℚ) : ℝ) := by
  exact_mod_cast padicNorm.nonneg _

theorem pn_le_one (p : ℕ) [Fact p.Prime] (z : ℤ) : (padicNorm p (z : ℚ) : ℝ) ≤ 1 := by
  exact_mod_cast (padicNorm.of_int z : padicNorm p (z : ℚ) ≤ 1)

theorem pn_le_of_dvd (p : ℕ) [Fact p.Prime] (k : ℕ) (z : ℤ) (h : ((p ^ k : ℕ) : ℤ) ∣ z) :
    (padicNorm p (z : ℚ) : ℝ) ≤ ((p : ℝ) ^ k)⁻¹ := by
  have h' := padicNorm.dvd_iff_norm_le.mp h
  rw [zpow_neg, zpow_natCast] at h'
  exact ((Rat.cast_le (K := ℝ)).mpr h').trans_eq (by simp)

theorem sixNorm_nonneg (z : ℤ) : 0 ≤ sixNorm z := by
  unfold sixNorm
  have h2 := pn_nonneg 2 z
  have h3 := pn_nonneg 3 z
  positivity

theorem sixNorm_le_abs (z : ℤ) : sixNorm z ≤ |(z : ℝ)| := by
  unfold sixNorm
  calc |(z : ℝ)| * (padicNorm 2 (z : ℚ) : ℝ) * (padicNorm 3 (z : ℚ) : ℝ)
      ≤ |(z : ℝ)| * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pn_le_one 2 z) (abs_nonneg _)) (pn_le_one 3 z)
          (pn_nonneg 3 z) (by positivity)
    _ = |(z : ℝ)| := by ring

theorem sixNorm_mul (u v : ℤ) : sixNorm (u * v) = sixNorm u * sixNorm v := by
  unfold sixNorm
  push_cast
  rw [abs_mul, padicNorm.mul, padicNorm.mul]
  push_cast
  ring

theorem sixNorm_le_of_two_dvd (e : ℕ) (z : ℤ) (h : (2 : ℤ) ^ e ∣ z) :
    sixNorm z ≤ |(z : ℝ)| * ((2 : ℝ) ^ e)⁻¹ := by
  have h2 := pn_le_of_dvd 2 e z (by push_cast; exact h)
  simp only [Nat.cast_ofNat] at h2
  unfold sixNorm
  calc |(z : ℝ)| * (padicNorm 2 (z : ℚ) : ℝ) * (padicNorm 3 (z : ℚ) : ℝ)
      ≤ |(z : ℝ)| * ((2 : ℝ) ^ e)⁻¹ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) (pn_le_one 3 z)
          (pn_nonneg 3 z) (by positivity)
    _ = |(z : ℝ)| * ((2 : ℝ) ^ e)⁻¹ := by ring

theorem sixNorm_three_pow_mul_le (J : ℕ) (r : ℤ) : sixNorm (3 ^ J * r) ≤ |(r : ℝ)| := by
  have h3 := pn_le_of_dvd 3 J (3 ^ J * r) (by push_cast; exact dvd_mul_right _ _)
  simp only [Nat.cast_ofNat] at h3
  have hpos : (0 : ℝ) < (3 : ℝ) ^ J := by positivity
  unfold sixNorm
  calc |((3 ^ J * r : ℤ) : ℝ)| * (padicNorm 2 ((3 ^ J * r : ℤ) : ℚ) : ℝ)
        * (padicNorm 3 ((3 ^ J * r : ℤ) : ℚ) : ℝ)
      ≤ |((3 ^ J * r : ℤ) : ℝ)| * 1 * ((3 : ℝ) ^ J)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pn_le_one 2 _) (abs_nonneg _)) h3
          (pn_nonneg 3 _) (by positivity)
    _ = |(r : ℝ)| * ((3 : ℝ) ^ J * ((3 : ℝ) ^ J)⁻¹) := by
        push_cast
        rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        ring
    _ = |(r : ℝ)| := by rw [mul_inv_cancel₀ hpos.ne', mul_one]

theorem one_le_sixNorm_of_odd (g : ℤ) (hg : g ≠ 0) (hodd : ¬ (2 : ℤ) ∣ g) : 1 ≤ sixNorm g := by
  have h2 : padicNorm 2 (g : ℚ) = 1 :=
    (padicNorm.int_eq_one_iff (p := 2) g).mpr (by exact_mod_cast hodd)
  have h1 : (1 : ℚ) ≤ |(g : ℚ)| * padicNorm 3 (g : ℚ) := one_le_abs_mul_padicNorm 3 g hg
  have h1' : (1 : ℝ) ≤ |(g : ℝ)| * (padicNorm 3 (g : ℚ) : ℝ) := by exact_mod_cast h1
  unfold sixNorm
  rw [h2, Rat.cast_one, mul_one]
  exact h1'

theorem d_nonneg (n : ℕ) : (0 : ℝ) ≤ 1 - 1 / ((n : ℝ) + 2) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : 1 / ((n : ℝ) + 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  linarith

theorem d_lt_one (n : ℕ) : (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 := by
  have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

/-- The real-variable core of the generic case. -/
theorem evertse_core_real (n : ℕ) (t R S Q Y : ℝ) (ht : 0 < t) (_hRS : 0 ≤ R * S) (hQ : 1 ≤ Q)
    (hQY : Q ≤ Y) (h : Y ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) < R * S * (Q * t⁻¹)) :
    t ^ (n + 2) ≤ (R * S) ^ (n + 2) * Q := by
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : Q ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) ≤ Y ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) :=
    Real.rpow_le_rpow hQ0 hQY (d_nonneg n)
  have hq0 : 0 ≤ Q ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) := Real.rpow_nonneg hQ0 _
  have hpow : (Q ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2))) ^ (n + 2) = Q ^ (n + 1) := by
    rw [← Real.rpow_mul_natCast hQ0]
    have hne : (n : ℝ) + 2 ≠ 0 := by positivity
    have : ((1 : ℝ) - 1 / ((n : ℝ) + 2)) * ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      push_cast
      rw [sub_mul, one_div, inv_mul_cancel₀ hne]
      ring
    rw [this, Real.rpow_natCast]
  have h2 : t * Q ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) < R * S * Q := by
    have := lt_of_le_of_lt h1 h
    calc t * Q ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) < t * (R * S * (Q * t⁻¹)) :=
          mul_lt_mul_of_pos_left this ht
      _ = R * S * Q * (t * t⁻¹) := by ring
      _ = R * S * Q := by rw [mul_inv_cancel₀ ht.ne', mul_one]
  have h3 : (t * Q ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2))) ^ (n + 2) ≤ (R * S * Q) ^ (n + 2) :=
    pow_le_pow_left₀ (by positivity) h2.le _
  have hQn : 0 < Q ^ (n + 1) := by positivity
  have h4 : t ^ (n + 2) * Q ^ (n + 1) ≤ ((R * S) ^ (n + 2) * Q) * Q ^ (n + 1) := by
    calc t ^ (n + 2) * Q ^ (n + 1)
        = (t * Q ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2))) ^ (n + 2) := by rw [mul_pow, hpow]
      _ ≤ (R * S * Q) ^ (n + 2) := h3
      _ = ((R * S) ^ (n + 2) * Q) * Q ^ (n + 1) := by ring
  exact le_of_mul_le_mul_right h4 hQn

end EvertseDB

open EvertseDB in
/-- **DB′ at index `n`, with no hypothesis**, from Evertse's Corollary 1 over `ℚ`. -/
theorem dbPrimeAt_evertse (n : ℕ) : ∃ K : ℕ, DBPrimeAt n K := by
  classical
  have hfin := Rat.finite_setOf_sum_eq_zero_of_gcd_eq_one (Fin 3) S23 (c := 1)
    (d_nonneg n) (d_lt_one n)
  refine ⟨(hfin.toFinset.sup (fun x : Fin 3 → ℤ => (x 2).natAbs) + 1) ^ 2, ?_⟩
  set B := hfin.toFinset.sup (fun x : Fin 3 → ℤ => (x 2).natAbs) with hBdef
  intro J e r s hr hs hne hdvd
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  obtain ⟨g, a, b, hgpos, hab1, hxa, hsb⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_iff.mpr (Or.inr hs0) : 0 < Int.gcd (3 ^ J * r) s)
  -- basic facts
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h0 : (3 : ℤ) ^ J * r = 0 := by rw [hxa]; ring
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (pow_ne_zero _ (by norm_num))
    · exact hr0 h
  have hb0 : b ≠ 0 := by
    rintro rfl
    apply hs0; rw [hsb]; ring
  have hab : a ≠ b := by
    rintro rfl
    apply hne; rw [hxa, hsb]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hgz : (g : ℤ) ≠ 0 := by exact_mod_cast hgpos.ne'
  have hgodd : Odd (g : ℤ) := by
    have h : Odd (b * (g : ℤ)) := by rw [← hsb]; exact hs
    exact (Int.odd_mul.mp h).2
  have hg2 : ¬ (2 : ℤ) ∣ (g : ℤ) := fun h =>
    (Int.not_even_iff_odd.mpr hgodd) (even_iff_two_dvd.mpr h)
  have hcop2 : IsCoprime ((2 : ℤ) ^ e) (g : ℤ) := by
    obtain ⟨k, hk⟩ := hgodd
    exact IsCoprime.pow_left ⟨-k, 1, by rw [hk]; ring⟩
  have hd2 : (2 : ℤ) ^ e ∣ b - a := by
    apply hcop2.dvd_of_dvd_mul_right
    have h : (b - a) * (g : ℤ) = -(3 ^ J * r - s) := by rw [hxa, hsb]; ring
    rw [h]; exact dvd_neg.mpr hdvd
  have hD1 : (1 : ℤ) ≤ 3 ^ J * |r| + |s| := by
    have h1 := Int.one_le_abs hs0
    have h2 : (0 : ℤ) ≤ 3 ^ J * |r| := by positivity
    linarith
  have hQZ : |b - a| ≤ 3 ^ J * |r| + |s| := by
    have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hgpos
    have e1 : (b - a) * (g : ℤ) = s - 3 ^ J * r := by rw [hxa, hsb]; ring
    have e2 : |(3 : ℤ) ^ J * r| = 3 ^ J * |r| := by
      rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
    calc |b - a| ≤ |b - a| * (g : ℤ) := le_mul_of_one_le_right (abs_nonneg _) hg1
      _ = |s - 3 ^ J * r| := by
          rw [← e1, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (g : ℤ))]
      _ ≤ 3 ^ J * |r| + |s| := by
          rw [← e2]
          have h1 := le_abs_self s
          have h2 := neg_abs_le s
          have h3 := le_abs_self ((3 : ℤ) ^ J * r)
          have h4 := neg_abs_le ((3 : ℤ) ^ J * r)
          rw [abs_le]; constructor <;> linarith
  -- the Evertse tuple
  obtain ⟨y, hy0, hy1, hy2⟩ : ∃ y : Fin 3 → ℤ, y 0 = a ∧ y 1 = -b ∧ y 2 = b - a :=
    ⟨![a, -b, b - a], rfl, rfl, rfl⟩
  have hsum : ∑ i, y i = 0 := by
    rw [Fin.sum_univ_three, hy0, hy1, hy2]; ring
  have hsub : ∀ I : Finset (Fin 3), I.Nonempty → I ≠ Finset.univ → ∑ i ∈ I, y i ≠ 0 := by
    intro I hI hIu
    have hall : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have key : ∑ i ∈ I, y i = ∑ i, if i ∈ I then y i else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp
    rw [key, Fin.sum_univ_three, hy0, hy1, hy2]
    split_ifs <;>
      first
        | omega
        | (obtain ⟨i, hi⟩ := hI
           rcases hall i with rfl | rfl | rfl <;> contradiction)
        | (exact absurd (Finset.eq_univ_of_forall fun i => by
              rcases hall i with rfl | rfl | rfl <;> assumption) hIu)
  have hgcd : Finset.univ.gcd y = 1 := by
    have hcop : IsCoprime a (-b) := (Int.isCoprime_iff_gcd_eq_one.mpr hab1).neg_right
    have hu : IsUnit (Finset.univ.gcd y) := hcop.isUnit_of_dvd'
      (by rw [← hy0]; exact Finset.gcd_dvd (Finset.mem_univ 0))
      (by rw [← hy1]; exact Finset.gcd_dvd (Finset.mem_univ 1))
    rw [← Finset.normalize_gcd]
    exact normalize_eq_one.mpr hu
  refine dbPrime_finish n _ e |r| |s| (3 ^ J * |r| + |s|) (Int.one_le_abs hr0)
    (Int.one_le_abs hs0) hD1 (Nat.one_le_pow _ _ (by omega)) ?_
  by_cases hmem : y ∈ hfin.toFinset
  · -- exceptional tuple: `2^e ≤ |b - a| ≤ B`
    left
    have hB : (y 2).natAbs ≤ B := Finset.le_sup (f := fun x : Fin 3 → ℤ => (x 2).natAbs) hmem
    rw [hy2] at hB
    have h2le : (2 : ℤ) ^ e ≤ |b - a| := Int.le_of_dvd (abs_pos.mpr hba) ((dvd_abs _ _).mpr hd2)
    have habsB : |b - a| ≤ (B : ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hB
    have h2B : (2 : ℤ) ^ e ≤ (B : ℤ) + 1 := by linarith
    have hB0 : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
    calc (2 : ℤ) ^ (e * (n + 2)) = ((2 : ℤ) ^ e) ^ (n + 2) := pow_mul _ _ _
      _ ≤ ((B : ℤ) + 1) ^ (n + 2) := pow_le_pow_left₀ (by positivity) h2B _
      _ ≤ ((B : ℤ) + 1) ^ (2 * (n + 1)) := pow_le_pow_right₀ (by linarith) (by omega)
      _ = (((B + 1) ^ 2 : ℕ) : ℤ) ^ (n + 1) := by push_cast; rw [← pow_mul]
      _ ≤ (((B + 1) ^ 2 : ℕ) : ℤ) ^ (n + 1) * (3 ^ J * |r| + |s|) :=
          le_mul_of_one_le_right (by positivity) hD1
  · -- generic tuple: Evertse's inequality
    right
    have hnot : ¬ (∏ k, ((|y k| : ℝ) * ∏ p ∈ S23, (padicNorm (p : ℕ) (y k) : ℝ)) ≤
        1 * ((⨆ k, |y k| : ℤ) : ℝ) ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2))) := by
      intro hle
      apply hmem
      refine hfin.mem_toFinset.mpr ?_
      show _ ∧ _ ∧ _ ∧ _
      exact ⟨hsum, hsub, hgcd, hle⟩
    have hYle : |y 2| ≤ ⨆ k, |y k| := le_ciSup (f := fun k : Fin 3 => |y k|) (Finite.bddAbove_range _) 2
    rw [hy2] at hYle
    have hQY : |((b - a : ℤ) : ℝ)| ≤ ((⨆ k, |y k| : ℤ) : ℝ) := by
      rw [← Int.cast_abs]; exact_mod_cast hYle
    rw [Fin.prod_univ_three, term_eq, term_eq, term_eq, hy0, hy1, hy2, one_mul] at hnot
    have hlt := not_le.mp hnot
    -- the three local bounds
    have hNg : 1 ≤ sixNorm (g : ℤ) := one_le_sixNorm_of_odd _ hgz hg2
    have hNa : sixNorm a ≤ |(r : ℝ)| := by
      have h1 : sixNorm a * sixNorm (g : ℤ) ≤ |(r : ℝ)| := by
        rw [← sixNorm_mul, ← hxa]; exact sixNorm_three_pow_mul_le J r
      calc sixNorm a ≤ sixNorm a * sixNorm (g : ℤ) :=
            le_mul_of_one_le_right (sixNorm_nonneg _) hNg
        _ ≤ _ := h1
    have hNb : sixNorm (-b) ≤ |(s : ℝ)| := by
      refine (sixNorm_le_abs _).trans ?_
      have hsb' : |s| = |b| * (g : ℤ) := by
        rw [hsb, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (g : ℤ))]
      have hg1 : (1 : ℤ) ≤ (g : ℤ) := by exact_mod_cast hgpos
      have hz : |(-b)| ≤ |s| := by
        rw [abs_neg, hsb']; exact le_mul_of_one_le_right (abs_nonneg _) hg1
      have hz' : ((|(-b)| : ℤ) : ℝ) ≤ ((|s| : ℤ) : ℝ) := Int.cast_le.mpr hz
      rw [Int.cast_abs, Int.cast_abs] at hz'
      exact hz'
    have hNc : sixNorm (b - a) ≤ |((b - a : ℤ) : ℝ)| * ((2 : ℝ) ^ e)⁻¹ :=
      sixNorm_le_of_two_dvd e _ hd2
    have hP : sixNorm a * sixNorm (-b) * sixNorm (b - a) ≤
        |(r : ℝ)| * |(s : ℝ)| * (|((b - a : ℤ) : ℝ)| * ((2 : ℝ) ^ e)⁻¹) :=
      mul_le_mul (mul_le_mul hNa hNb (sixNorm_nonneg _) (abs_nonneg _)) hNc
        (sixNorm_nonneg _) (by positivity)
    have hQ1 : (1 : ℝ) ≤ |((b - a : ℤ) : ℝ)| := by
      have h := Int.one_le_abs hba
      have h' : ((1 : ℤ) : ℝ) ≤ ((|b - a| : ℤ) : ℝ) := Int.cast_le.mpr h
      rw [Int.cast_abs, Int.cast_one] at h'
      exact h'
    have hcore := evertse_core_real n ((2 : ℝ) ^ e) |(r : ℝ)| |(s : ℝ)| |((b - a : ℤ) : ℝ)|
      ((⨆ k, |y k| : ℤ) : ℝ) (by positivity) (by positivity) hQ1 hQY (lt_of_lt_of_le hlt hP)
    have hQD : |((b - a : ℤ) : ℝ)| ≤ (3 : ℝ) ^ J * |(r : ℝ)| + |(s : ℝ)| := by
      have h' : ((|b - a| : ℤ) : ℝ) ≤ ((3 ^ J * |r| + |s| : ℤ) : ℝ) := Int.cast_le.mpr hQZ
      rw [Int.cast_abs] at h'
      refine h'.trans (le_of_eq ?_)
      push_cast
      ring
    have hreal : (((2 : ℤ) ^ (e * (n + 2)) : ℤ) : ℝ) ≤
        (((6 * |r| * |s|) ^ (n + 2) * (3 ^ J * |r| + |s|) : ℤ) : ℝ) := by
      push_cast
      calc (2 : ℝ) ^ (e * (n + 2)) = ((2 : ℝ) ^ e) ^ (n + 2) := pow_mul _ _ _
        _ ≤ (|(r : ℝ)| * |(s : ℝ)|) ^ (n + 2) * |((b - a : ℤ) : ℝ)| := hcore
        _ ≤ (6 * |(r : ℝ)| * |(s : ℝ)|) ^ (n + 2) * ((3 : ℝ) ^ J * |(r : ℝ)| + |(s : ℝ)|) := by
          apply mul_le_mul _ hQD (abs_nonneg _) (by positivity)
          apply pow_le_pow_left₀ (by positivity)
          nlinarith [abs_nonneg (r : ℝ), abs_nonneg (s : ℝ),
            mul_nonneg (abs_nonneg (r : ℝ)) (abs_nonneg (s : ℝ))]
    exact_mod_cast hreal

/-- **DB′ with no hypothesis.** Evertse's S-unit bound (proved in the ledger) implies `DBPrime`;
no abc, Ridout or Baker hypothesis remains. -/
theorem dbPrime_unconditional : DBPrime := dbPrimeAt_evertse

end Collatz.AbcChain
