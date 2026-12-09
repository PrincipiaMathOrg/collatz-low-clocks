import Collatz.Community.Ledger.ArcPrimePower
import Collatz.Community.Routes.LargeDenominatorPrimes

/-!
# Prime factors of a homogeneous difference quotient

The route import exposes only the target type for exact comparison. Every
proof below is independent of its draft proof. This is finite arithmetic,
without a prime-existence or cycle-realization theorem.
-/

namespace CollatzConjecture.LargeDenominatorPrimes

def geomDiff (A B : ℕ) : ℕ → ℕ
  | 0 => 0
  | q + 1 => A ^ q + B * geomDiff A B q

def denominatorFactor (A B q : ℕ) : ℕ :=
  (A ^ q - B ^ q) / (A - B)

theorem geomDiff_factor {A B : ℕ} (hBA : B ≤ A) (q : ℕ) :
    (A - B) * geomDiff A B q + B ^ q = A ^ q := by
  induction q with
  | zero => simp [geomDiff]
  | succ q ih =>
    calc
      (A - B) * geomDiff A B (q + 1) + B ^ (q + 1) =
          (A - B) * A ^ q + B * ((A - B) * geomDiff A B q + B ^ q) := by
        simp only [geomDiff, pow_succ]
        ring
      _ = (A - B) * A ^ q + B * A ^ q := by rw [ih]
      _ = (A - B + B) * A ^ q := by ring
      _ = A ^ q * A := by rw [Nat.sub_add_cancel hBA]; ring
      _ = A ^ (q + 1) := (pow_succ _ _).symm

theorem denominatorFactor_eq_geomDiff {A B : ℕ} (hBA : B < A) (q : ℕ) :
    denominatorFactor A B q = geomDiff A B q := by
  have hb := geomDiff_factor hBA.le q
  have hfactor : A ^ q - B ^ q = geomDiff A B q * (A - B) := by
    rw [Nat.mul_comm]
    omega
  unfold denominatorFactor
  rw [hfactor]
  exact Nat.mul_div_cancel _ (by omega : 0 < A - B)

theorem geomDiff_succ_mod {A B : ℕ} (hBA : B ≤ A) (q : ℕ) :
    Nat.ModEq (A - B) (geomDiff A B (q + 1)) ((q + 1) * B ^ q) := by
  have hAB : Nat.ModEq (A - B) A B := by
    change A % (A - B) = B % (A - B)
    have hrep : A = (A - B) + B := by omega
    calc
      A % (A - B) = ((A - B) + B) % (A - B) :=
        congrArg (fun x : ℕ => x % (A - B)) hrep
      _ = B % (A - B) := by
        rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
  induction q with
  | zero => simp [geomDiff, Nat.ModEq]
  | succ q ih =>
    have hBB : Nat.ModEq (A - B) B B := rfl
    have hstep := (hAB.pow (q + 1)).add (hBB.mul ih)
    calc
      geomDiff A B ((q + 1) + 1) ≡
          A ^ (q + 1) + B * geomDiff A B (q + 1) [MOD A - B] := by rfl
      _ ≡ B ^ (q + 1) + B * ((q + 1) * B ^ q) [MOD A - B] := hstep
      _ ≡ ((q + 1) + 1) * B ^ (q + 1) [MOD A - B] := by
        rw [show B ^ (q + 1) + B * ((q + 1) * B ^ q) =
          ((q + 1) + 1) * B ^ (q + 1) by simp only [pow_succ]; ring]

theorem geomDiff_mod {A B : ℕ} (hBA : B ≤ A) (q : ℕ) :
    Nat.ModEq (A - B) (geomDiff A B q) (q * B ^ (q - 1)) := by
  cases q with
  | zero => simp [geomDiff, Nat.ModEq]
  | succ q => simpa only [Nat.add_sub_cancel] using geomDiff_succ_mod hBA q

theorem denominatorFactor_mod {A B : ℕ} (hBA : B < A) (q : ℕ) :
    Nat.ModEq (A - B) (denominatorFactor A B q) (q * B ^ (q - 1)) := by
  rw [denominatorFactor_eq_geomDiff hBA q]
  exact geomDiff_mod hBA.le q

theorem coprime_difference_base {A B : ℕ} (hBA : B ≤ A) (hAB : Nat.Coprime A B) :
    Nat.Coprime (A - B) B := by
  have hleft := Nat.gcd_dvd_left (A - B) B
  have hright := Nat.gcd_dvd_right (A - B) B
  have hA : Nat.gcd (A - B) B ∣ A := by
    have hsum := dvd_add hleft hright
    rwa [Nat.sub_add_cancel hBA] at hsum
  have hdiv := Nat.dvd_gcd hA hright
  rw [hAB.gcd_eq_one] at hdiv
  change Nat.gcd (A - B) B = 1
  simpa using hdiv

theorem denominatorFactor_coprime_difference {A B q : ℕ} (hBA : B < A)
    (hAB : Nat.Coprime A B) (hq : Nat.Prime q) (hlarge : A - B < q) :
    Nat.Coprime (denominatorFactor A B q) (A - B) := by
  have hD : 0 < A - B := by omega
  have hqD : Nat.Coprime q (A - B) := hq.coprime_iff_not_dvd.mpr (by
    intro hd
    have hle := Nat.le_of_dvd hD hd
    omega)
  have hDB := coprime_difference_base hBA.le hAB
  have hprod : Nat.Coprime (A - B) (q * B ^ (q - 1)) :=
    hqD.symm.mul_right (hDB.pow_right (q - 1))
  have hmod := denominatorFactor_mod hBA q
  have hgcd := ArcPrimePower.gcd_eq_of_modEq hmod
  have hDF : Nat.Coprime (A - B) (denominatorFactor A B q) := by
    change Nat.gcd (A - B) (denominatorFactor A B q) = 1
    rw [hgcd]
    exact hprod.gcd_eq_one
  exact hDF.symm

theorem denominatorFactor_balance {A B : ℕ} (hBA : B < A) (q : ℕ) :
    (A - B) * denominatorFactor A B q + B ^ q = A ^ q := by
  rw [denominatorFactor_eq_geomDiff hBA q]
  exact geomDiff_factor hBA.le q

theorem prime_not_dvd_difference {A B q p : ℕ} (hBA : B < A)
    (hAB : Nat.Coprime A B) (hq : Nat.Prime q) (hlarge : A - B < q)
    (hp : Nat.Prime p) (hpF : p ∣ denominatorFactor A B q) :
    ¬ p ∣ A - B := by
  intro hpD
  have hcop := denominatorFactor_coprime_difference hBA hAB hq hlarge
  have hdiv := Nat.dvd_gcd hpF hpD
  rw [hcop.gcd_eq_one] at hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  have hpone := hp.one_lt
  omega

theorem prime_not_dvd_base {A B q p : ℕ} (hBA : B < A)
    (hAB : Nat.Coprime A B) (hq : 0 < q)
    (hp : Nat.Prime p) (hpF : p ∣ denominatorFactor A B q) :
    ¬ p ∣ B := by
  intro hpB
  have hpBpow : p ∣ B ^ q := by
    cases q with
    | zero => omega
    | succ q =>
      rw [pow_succ]
      exact dvd_mul_of_dvd_right hpB _
  have hpFprod : p ∣ (A - B) * denominatorFactor A B q :=
    dvd_mul_of_dvd_right hpF _
  have hpApow := dvd_add hpFprod hpBpow
  rw [denominatorFactor_balance hBA q] at hpApow
  have hpA := hp.dvd_of_dvd_pow hpApow
  have hdiv := Nat.dvd_gcd hpA hpB
  rw [hAB.gcd_eq_one] at hdiv
  have hle := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  have hpone := hp.one_lt
  omega

theorem denominatorFactor_power_congruence {A B q p : ℕ} (hBA : B < A)
    (hpF : p ∣ denominatorFactor A B q) :
    Nat.ModEq p (A ^ q) (B ^ q) := by
  have hbal := denominatorFactor_balance hBA q
  change A ^ q % p = B ^ q % p
  rw [← hbal, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hpF]
  simp

theorem prime_factor_data {A B q p : ℕ} (hBA : B < A)
    (hAB : Nat.Coprime A B) (hq : Nat.Prime q) (hlarge : A - B < q)
    (hp : Nat.Prime p) (hpF : p ∣ denominatorFactor A B q) :
    (¬ p ∣ A - B) ∧ (¬ p ∣ B) ∧ Nat.ModEq p (A ^ q) (B ^ q) := by
  exact ⟨prime_not_dvd_difference hBA hAB hq hlarge hp hpF,
    prime_not_dvd_base hBA hAB hq.pos hp hpF,
    denominatorFactor_power_congruence hBA hpF⟩

theorem prime_gt_of_progression {p q ell : ℕ} (hp : Nat.Prime p)
    (hq : 1 < q) (hpq : q ∣ p - 1)
    (hcong : ∀ d : ℕ, 1 ≤ d → d ≤ ell → d ∣ q - 1) :
    ell * q < p := by
  obtain ⟨j, hj⟩ := hpq
  rw [Nat.mul_comm] at hj
  have hppos := hp.pos
  have hpone := hp.one_lt
  have hpexpr : p = j * q + 1 := by omega
  have hjpos : 0 < j := by
    by_contra h
    have hjzero : j = 0 := by omega
    rw [hjzero, zero_mul, zero_add] at hpexpr
    omega
  by_contra hbound
  have hsmall : p ≤ ell * q := by omega
  have hjell : j < ell := by
    by_contra h
    have hge : ell ≤ j := by omega
    have hm := Nat.mul_le_mul_right q hge
    omega
  have hd : j + 1 ∣ q - 1 := hcong (j + 1) (by omega) (by omega)
  obtain ⟨t, ht⟩ := hd
  have hqrep : q = (j + 1) * t + 1 := by omega
  have hdiv : j + 1 ∣ p := by
    refine ⟨j * t + 1, ?_⟩
    rw [hpexpr, hqrep]
    ring
  have hfull : j + 1 = p := by
    rcases (Nat.dvd_prime hp).mp hdiv with hone | hself
    · omega
    · exact hself
  have hstrict : j < j * q := by
    have hm := Nat.mul_lt_mul_of_pos_left hq hjpos
    simpa using hm
  omega

end CollatzConjecture.LargeDenominatorPrimes

namespace CollatzConjecture.GeometricPrimeFactors

theorem prime_dvd_exponent_of_powers
    {G : Type*} [Monoid G] (u : G) {q N : ℕ}
    (hq : q.Prime) (huq : u ^ q = 1) (hne : u ≠ 1)
    (huN : u ^ N = 1) :
    q ∣ N := by
  have hdiv : orderOf u ∣ q := orderOf_dvd_of_pow_eq_one huq
  have horder : orderOf u = q := by
    rcases (Nat.dvd_prime hq).mp hdiv with hOne | hqOrder
    · exact False.elim (hne (orderOf_eq_one_iff.mp hOne))
    · exact hqOrder
  have hN : orderOf u ∣ N := orderOf_dvd_of_pow_eq_one huN
  simpa only [horder] using hN

theorem prime_dvd_card_sub_one_of_equal_powers
    {K : Type*} [Field K] [Fintype K]
    (a b : K) {q : ℕ} (hq : q.Prime)
    (hpow : a ^ q = b ^ q) (hne : a ≠ b) (hb : b ≠ 0) :
    q ∣ Fintype.card K - 1 := by
  have ha : a ≠ 0 := by
    intro ha0
    have hzero : b ^ q = 0 := by
      rw [← hpow, ha0, zero_pow hq.ne_zero]
    exact (pow_ne_zero q hb) hzero
  let u := a / b
  have hu : u ≠ 0 := div_ne_zero ha hb
  have huneq : u ≠ 1 := by
    intro h
    apply hne
    have hh : a = 1 * b := (div_eq_iff hb).mp h
    simpa only [one_mul] using hh
  have huq : u ^ q = 1 := by
    dsimp only [u]
    rw [div_pow, hpow, div_self (pow_ne_zero q hb)]
  exact prime_dvd_exponent_of_powers u hq huq huneq
    (FiniteField.pow_card_sub_one_eq_one u hu)

theorem prime_dvd_pred_of_zmod_power
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (a b : ZMod p) (hpow : a ^ q = b ^ q)
    (hne : a ≠ b) (hb : b ≠ 0) :
    q ∣ p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  simpa only [ZMod.card] using
    prime_dvd_card_sub_one_of_equal_powers a b hq hpow hne hb

private theorem natCast_mod_remainder (x p : ℕ) :
    ((x % p : ℕ) : ZMod p) = (x : ZMod p) := by
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (Nat.mod_add_div x p)
  simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self,
    zero_mul, add_zero] using h

theorem prime_dvd_pred_of_modEq
    {A B p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hBA : B ≤ A) (hmod : Nat.ModEq p (A ^ q) (B ^ q))
    (hnotD : ¬p ∣ A - B) (hnotB : ¬p ∣ B) :
    q ∣ p - 1 := by
  have hpow : (A : ZMod p) ^ q = (B : ZMod p) ^ q := by
    have h := congrArg (fun n : ℕ => (n : ZMod p))
      (show A ^ q % p = B ^ q % p from hmod)
    simpa only [natCast_mod_remainder, Nat.cast_pow] using h
  have hb : (B : ZMod p) ≠ 0 := by
    intro hzero
    exact hnotB ((ZMod.natCast_eq_zero_iff B p).mp hzero)
  have hne : (A : ZMod p) ≠ (B : ZMod p) := by
    intro heq
    have hzero : ((A - B : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hBA, heq, sub_self]
    exact hnotD ((ZMod.natCast_eq_zero_iff (A - B) p).mp hzero)
  exact prime_dvd_pred_of_zmod_power hp hq
    (A : ZMod p) (B : ZMod p) hpow hne hb

end CollatzConjecture.GeometricPrimeFactors

namespace CollatzConjecture.LargeDenominatorPrimes

/-- Exact finite arithmetic target from the G23 route. -/
theorem prime_divisor_gt_period (A B ell q : ℕ)
    (_hB : 0 < B) (hAB : B < A) (hcop : Nat.Coprime A B)
    (hq : Nat.Prime q) (hgap : A - B < q)
    (hcong : ∀ d : ℕ, 1 ≤ d → d ≤ ell → d ∣ q - 1)
    (p : ℕ) (hp : Nat.Prime p)
    (hdiv : p ∣ (A ^ q - B ^ q) / (A - B)) :
    ell * q < p := by
  have hpF : p ∣ denominatorFactor A B q := hdiv
  obtain ⟨hnotD, hnotB, hmod⟩ := prime_factor_data hAB hcop hq hgap hp hpF
  have hqp := GeometricPrimeFactors.prime_dvd_pred_of_modEq hp hq hAB.le
    hmod hnotD hnotB
  exact prime_gt_of_progression hp hq.one_lt hqp hcong

/-- The source congruence can be supplied by any common multiple of 1..ell. -/
theorem prime_divisor_gt_period_of_common_multiple (A B ell q L : ℕ)
    (hB : 0 < B) (hAB : B < A) (hcop : Nat.Coprime A B)
    (hq : Nat.Prime q) (hgap : A - B < q)
    (hL : ∀ d : ℕ, 1 ≤ d → d ≤ ell → d ∣ L) (hLq : L ∣ q - 1)
    (p : ℕ) (hp : Nat.Prime p)
    (hdiv : p ∣ (A ^ q - B ^ q) / (A - B)) :
    ell * q < p :=
  prime_divisor_gt_period A B ell q hB hAB hcop hq hgap
    (fun d hd hde => dvd_trans (hL d hd hde) hLq) p hp hdiv

end CollatzConjecture.LargeDenominatorPrimes
