import Mathlib
import Collatz.Community.Ledger.PhysicalFirstHitTransfer
import Collatz.Community.Ledger.BasinPhaseAudit
import Collatz.Ledger.PhaseCorrection

/-! A population obstruction to keeping the postlanding reciprocal budget small.
The analytic inputs are explicit propositions, not axioms. They are the finite
setwise law of Weaver102 Theorem1 and Inselmann Corollary3.2 (*-density).
No basin compactness, phase mixing or Collatz conclusion is asserted. -/


/-!
An elementary finite adapter from odd-source windows to all-source
dyadic blocks for predicates invariant under multiplication by two.
-/

namespace CollatzConjecture.PostlandingHorizon

open scoped Classical

def dyadicBlock (k : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ k) (2 ^ (k + 1))

@[simp] theorem mem_dyadicBlock {k n : ℕ} :
    n ∈ dyadicBlock k ↔ 2 ^ k ≤ n ∧ n < 2 ^ (k + 1) := by
  simp only [dyadicBlock, Finset.mem_Ico]

@[simp] theorem card_dyadicBlock (k : ℕ) :
    (dyadicBlock k).card = 2 ^ k := by
  rw [dyadicBlock, Nat.card_Ico, pow_succ]
  omega

/-- Every even source in the next block is twice a unique source in the
preceding block, with the invariant predicate preserved. -/
theorem even_dyadicBlock_filter_eq_image (P : ℕ → Prop)
    (hP : ∀ n, P (2 * n) ↔ P n) (k : ℕ) :
    ((dyadicBlock (k + 1)).filter (fun n => Even n ∧ P n)) =
      ((dyadicBlock k).filter P).image (fun n => 2 * n) := by
  ext n
  simp only [Finset.mem_filter, mem_dyadicBlock, Finset.mem_image]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, heven, hpn⟩
    obtain ⟨m, hm⟩ := heven
    have hn : n = 2 * m := by omega
    clear hm
    subst n
    refine ⟨m, ⟨⟨?_, ?_⟩, (hP m).mp hpn⟩, rfl⟩
    · simp only [pow_succ] at hlo
      omega
    · simp only [pow_succ] at hhi ⊢
      omega
  · rintro ⟨m, ⟨⟨hlo, hhi⟩, hpm⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, ⟨m, by omega⟩, (hP m).mpr hpm⟩
    · simp only [pow_succ]
      omega
    · simp only [pow_succ] at hhi ⊢
      omega

/-- Exact odd/even count decomposition; the even part is the entire
preceding block after halving. -/
theorem allSource_dyadic_count_step (P : ℕ → Prop)
    (hP : ∀ n, P (2 * n) ↔ P n) (k : ℕ) :
    ((dyadicBlock (k + 1)).filter P).card =
      ((dyadicBlock (k + 1)).filter (fun n => Odd n ∧ P n)).card +
        ((dyadicBlock k).filter P).card := by
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := (dyadicBlock (k + 1)).filter P) (fun n => Odd n)
  have hodd : ((dyadicBlock (k + 1)).filter P).filter (fun n => Odd n) =
      (dyadicBlock (k + 1)).filter (fun n => Odd n ∧ P n) := by
    ext n
    simp only [Finset.mem_filter]
    tauto
  have heven : ((dyadicBlock (k + 1)).filter P).filter (fun n => ¬Odd n) =
      (dyadicBlock (k + 1)).filter (fun n => Even n ∧ P n) := by
    ext n
    simp only [Finset.mem_filter, Nat.not_odd_iff_even]
    tauto
  have hinj : Function.Injective (fun n : ℕ => 2 * n) := by
    intro a b h
    change 2 * a = 2 * b at h
    omega
  rw [hodd, heven, even_dyadicBlock_filter_eq_image P hP k,
    Finset.card_image_of_injective _ hinj] at hpartition
  exact hpartition.symm

/-- An odd-source bound above a threshold gives an all-source bound in
every dyadic block. No density, limit, or distribution assumption is used. -/
theorem allSource_dyadic_count_le (P : ℕ → Prop)
    (hP : ∀ n, P (2 * n) ↔ P n) {b : ℝ} (hb : 0 ≤ b)
    {R : ℕ} (hR : 2 ≤ R)
    (hodd : ∀ k : ℕ, R ≤ 2 ^ k →
      (((dyadicBlock k).filter (fun n => Odd n ∧ P n)).card : ℝ) ≤
        b * (2 : ℝ) ^ k) (k : ℕ) :
    (((dyadicBlock k).filter P).card : ℝ) ≤
      b * (2 : ℝ) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (R : ℝ) := by
  have hodd_all : ∀ j : ℕ,
      (((dyadicBlock j).filter (fun n => Odd n ∧ P n)).card : ℝ) ≤
        b * (2 : ℝ) ^ j + (R : ℝ) := by
    intro j
    by_cases hscale : R ≤ 2 ^ j
    · exact (hodd j hscale).trans (le_add_of_nonneg_right (Nat.cast_nonneg R))
    · have hcard : ((dyadicBlock j).filter (fun n => Odd n ∧ P n)).card ≤
          2 ^ j := by
        simpa only [card_dyadicBlock] using
          (Finset.card_filter_le (dyadicBlock j) (fun n => Odd n ∧ P n))
      have hcard_real :
          (((dyadicBlock j).filter (fun n => Odd n ∧ P n)).card : ℝ) ≤
            (2 : ℝ) ^ j := by exact_mod_cast hcard
      have hscale_real : (2 : ℝ) ^ j ≤ (R : ℝ) := by
        exact_mod_cast (show 2 ^ j ≤ R by omega)
      have hbpow : 0 ≤ b * (2 : ℝ) ^ j := by positivity
      linarith
  induction k with
  | zero =>
      have hcard : ((dyadicBlock 0).filter P).card ≤ 1 := by
        simpa only [card_dyadicBlock, pow_zero] using
          (Finset.card_filter_le (dyadicBlock 0) P)
      have hcard_real : (((dyadicBlock 0).filter P).card : ℝ) ≤ 1 := by
        exact_mod_cast hcard
      have hR_real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      norm_num only [Nat.zero_add, Nat.cast_one, one_mul, pow_one]
      nlinarith
  | succ k ih =>
      rw [allSource_dyadic_count_step P hP k, Nat.cast_add]
      calc
        _ ≤ (b * (2 : ℝ) ^ (k + 1) + (R : ℝ)) +
              (b * (2 : ℝ) ^ (k + 1) + ((k + 1 : ℕ) : ℝ) * (R : ℝ)) :=
          add_le_add (hodd_all (k + 1)) ih
        _ = _ := by
          simp only [pow_succ, Nat.cast_add, Nat.cast_one]
          ring

#print axioms allSource_dyadic_count_step
#print axioms allSource_dyadic_count_le

end CollatzConjecture.PostlandingHorizon

namespace CollatzConjecture.PostlandingHorizon

open Function Finset Filter
open scoped BigOperators Topology
open BasinPhaseAudit

attribute [local instance] Classical.propDecidable

private theorem shortcut_double (n : ℕ) : shortcutStep (2*n) = n := by
  simp only [shortcutStep, ite_eq_left (even_two_mul n)]
  omega

private theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  by_cases he : Even n
  · simp only [shortcutStep, ite_eq_left he]
    have := Nat.even_iff.mp he
    omega
  · simp only [shortcutStep, ite_eq_right he]
    omega

theorem shortcut_iterate_pos {n : ℕ} (hn : 0 < n) (j : ℕ) :
    0 < shortcutStep^[j] n := by
  induction j with
  | zero => simpa
  | succ j ih => simpa only [iterate_succ_apply'] using shortcut_pos ih

/-- A positive number below 2^N reaches its odd core in at most N halvings. -/
theorem odd_core {N n : ℕ} (hn : 0 < n) (hbound : n ≤ 2^N) :
    ∃ j ≤ N, Odd (shortcutStep^[j] n) ∧
      shortcutStep^[j] n ≤ n ∧ ∀ i < j, Even (shortcutStep^[i] n) := by
  induction N generalizing n with
  | zero =>
    have hn1 : n = 1 := by simpa using Nat.le_antisymm hbound hn
    subst n
    exact ⟨0, le_rfl, by decide, le_rfl, by simp⟩
  | succ N ih =>
    by_cases he : Even n
    · obtain ⟨m, hm⟩ := he
      have hnm : n = 2*m := by omega
      have hmpos : 0 < m := by omega
      have hmle : m ≤ 2^N := by rw [pow_succ] at hbound; omega
      obtain ⟨j, hj, ho, hle, hbefore⟩ := ih hmpos hmle
      refine ⟨j+1, by omega, ?_, ?_, ?_⟩
      · simpa only [iterate_succ_apply, hnm, shortcut_double] using ho
      · simp only [iterate_succ_apply, hnm, shortcut_double]
        omega
      · intro i hi
        cases i with
        | zero => simp only [iterate_zero_apply, hnm]; exact even_two_mul m
        | succ i =>
          simpa only [iterate_succ_apply, hnm, shortcut_double] using
            hbefore i (by omega)
    · exact ⟨0, by omega, Nat.not_even_iff_odd.mp he, le_rfl, by simp⟩

/-- The first shortcut crossing can be even; the first odd landing follows
within N steps. This records the actual stopped label, including its clock. -/
theorem first_odd_after_first_low {R N n h : ℕ} (hn : 0 < n) (hR : R ≤ 2^N)
    (hLow : shortcutStep^[h] n ≤ R ∧ ∀ i < h, R < shortcutStep^[i] n) :
    ∃ j ≤ N, FirstSmallOdd R n (shortcutStep^[h+j] n) ∧
      Odd (shortcutStep^[h+j] n) ∧ shortcutStep^[h+j] n ≤ R := by
  obtain ⟨j, hj, ho, hle, hbefore⟩ :=
    odd_core (shortcut_iterate_pos hn h) (hLow.1.trans hR)
  have hstate : shortcutStep^[h+j] n = shortcutStep^[j] (shortcutStep^[h] n) := by
    rw [Nat.add_comm h j, iterate_add_apply]
  refine ⟨j, hj, ⟨h+j, rfl, ?_, ?_⟩, hstate ▸ ho, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [hstate]
      exact Nat.odd_iff.mp ho
    · rw [hstate]
      exact hle.trans hLow.1
  · intro i hi hsmall
    by_cases hih : i < h
    · have := hLow.2 i hih
      exact (not_lt_of_ge hsmall.2) this
    · have hhi : h ≤ i := by omega
      have he : Even (shortcutStep^[i] n) := by
        have hh := hbefore (i-h) (by omega)
        rw [← iterate_add_apply, Nat.sub_add_cancel hhi] at hh
        exact hh
      have hod : Odd (shortcutStep^[i] n) := Nat.odd_iff.mpr hsmall.1
      exact (Nat.not_even_iff_odd.mpr hod) he
  · rw [hstate]
    exact hle.trans hLow.1

noncomputable def descentClock (a : ℕ) : ℕ :=
  ⌊Real.logb 2 a / InselmannHeightBand.kappa⌋₊

def DescentGood (eps : ℝ) (a : ℕ) : Prop :=
  (shortcutStep^[descentClock a] a : ℝ) ≤ (a : ℝ)^eps

noncomputable def badLabels (eps : ℝ) (R : ℕ) : Finset ℕ :=
  (Icc 1 R).filter (fun a => ¬DescentGood eps a)

/-- Exact exceptional-set consequence of Inselmann Corollary3.2. This is
an unformalized outside input, retained explicitly in every consumer. -/
def DescentInput (eps : ℝ) : Prop :=
  ∃ C d : ℝ, 0 < C ∧ 0 < d ∧ ∀ R : ℕ, 1 ≤ R →
    ((badLabels eps R).card : ℝ) ≤ C * (R : ℝ)^(1-d)

theorem descentClock_le {N a : ℕ} (ha : 0 < a) (haN : a ≤ 2^N) :
    descentClock a ≤ 8*N := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hl : Real.log (a : ℝ) ≤ N * Real.log 2 := by
    have ht := Real.log_le_log haR (by exact_mod_cast haN : (a : ℝ) ≤ (2 : ℝ)^N)
    simpa only [Real.log_pow] using ht
  have hlog : 0 ≤ Real.logb 2 a :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast ha : (1 : ℝ) ≤ a)) hl2.le
  have hquot : Real.logb 2 a / InselmannHeightBand.kappa ≤ 8*N := by
    apply (div_le_iff₀ InselmannHeightBand.kappa_pos).mpr
    have hk := InselmannHeightBand.kappa_bounds.1
    have hlogle : Real.logb 2 a ≤ N := (div_le_iff₀ hl2).mpr hl
    nlinarith [show (0 : ℝ) ≤ N by positivity]
  have hf := Nat.floor_le (div_nonneg hlog InselmannHeightBand.kappa_pos.le)
  have hfin : (descentClock a : ℝ) ≤ (8*N : ℕ) := by
    dsimp [descentClock]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hf.trans hquot
  exact_mod_cast hfin

/-- Good labels visit a small odd state within the actual finite clock.
The ordinary first crossing, first odd landing and small odd core are separate. -/
theorem small_odd_after_first_low {R N n h a j : ℕ} {eps : ℝ}
    (hn : 0 < n) (hRN : R ≤ 2^N) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hj : j ≤ N) (ha : shortcutStep^[h+j] n = a) (haR : a ≤ R)
    (hgood : DescentGood eps a) :
    ∃ i ≤ 10*N, Odd (shortcutStep^[h+i] n) ∧
      (shortcutStep^[h+i] n : ℝ) ≤ (R : ℝ)^eps := by
  have hapos : 0 < a := ha ▸ shortcut_iterate_pos hn (h+j)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (hapos.trans_le haR)
  have haReal : (0 : ℝ) < a := by exact_mod_cast hapos
  have hmono : (a : ℝ)^eps ≤ (R : ℝ)^eps :=
    Real.rpow_le_rpow haReal.le (by exact_mod_cast haR) heps
  have hpowR : (R : ℝ)^eps ≤ R := by
    calc
      _ ≤ (R : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (show 1 ≤ R from hapos.trans_le haR)) heps1
      _ = _ := Real.rpow_one _
  have hbR : shortcutStep^[descentClock a] a ≤ R := by
    exact_mod_cast (hgood.trans (hmono.trans hpowR))
  obtain ⟨l, hl, ho, hle, _⟩ := odd_core
    (shortcut_iterate_pos hapos (descentClock a)) (hbR.trans hRN)
  have ht := descentClock_le hapos (haR.trans hRN)
  refine ⟨j+descentClock a+l, by omega, ?_, ?_⟩
  · simpa only [show h+(j+descentClock a+l) = l+(descentClock a+(h+j)) by omega,
      iterate_add_apply, ha] using ho
  · have hi : (shortcutStep^[l] (shortcutStep^[descentClock a] a) : ℝ) ≤
        (R : ℝ)^eps := by
      exact (by exact_mod_cast hle :
        (shortcutStep^[l] (shortcutStep^[descentClock a] a) : ℝ) ≤
          shortcutStep^[descentClock a] a).trans (hgood.trans hmono)
    simpa only [show h+(j+descentClock a+l) = l+(descentClock a+(h+j)) by omega,
      iterate_add_apply, ha] using hi

noncomputable def oddReciprocal (n h s : ℕ) : ℝ :=
  ∑ i ∈ range s, if Odd (shortcutStep^[h+i] n) then
    1 / (shortcutStep^[h+i] n : ℝ) else 0

theorem reciprocal_ge_at_odd {n h s i : ℕ} (hn : 0 < n) (hi : i < s)
    (ho : Odd (shortcutStep^[h+i] n)) {B : ℝ}
    (hb : (shortcutStep^[h+i] n : ℝ) ≤ B) :
    1 / B ≤ oddReciprocal n h s := by
  have hp : (0 : ℝ) < shortcutStep^[h+i] n := by
    exact_mod_cast shortcut_iterate_pos hn (h+i)
  apply le_trans (one_div_le_one_div_of_le hp hb)
  unfold oddReciprocal
  have hl := single_le_sum (fun j _ => by positivity :
      ∀ j ∈ range s, (0 : ℝ) ≤ if Odd (shortcutStep^[h+j] n) then
        1 / (shortcutStep^[h+j] n : ℝ) else 0) (mem_range.mpr hi)
  simpa only [ite_eq_left ho] using hl

/-- Actual first odd landing is invariant under an initial doubling. -/
theorem firstSmallOdd_double_iff (R n a : ℕ) :
    FirstSmallOdd R (2*n) a ↔ FirstSmallOdd R n a := by
  constructor
  · rintro ⟨k, hk, hsmall, hbefore⟩
    cases k with
    | zero =>
      have heq : 2*n = a := by simpa using hk
      have := hsmall.1
      omega
    | succ k =>
      refine ⟨k, ?_, hsmall, ?_⟩
      · simpa only [iterate_succ_apply, shortcut_double] using hk
      · intro i hi hs
        apply hbefore (i+1) (by omega)
        simpa only [iterate_succ_apply, shortcut_double] using hs
  · rintro ⟨k, hk, hsmall, hbefore⟩
    refine ⟨k+1, ?_, hsmall, ?_⟩
    · simpa only [iterate_succ_apply, shortcut_double] using hk
    · intro i hi hs
      cases i with
      | zero =>
        have := hs.1
        simp only [iterate_zero_apply] at this
        omega
      | succ i =>
        apply hbefore i (by omega)
        simpa only [iterate_succ_apply, shortcut_double] using hs

def landsIn (R : ℕ) (B : Finset ℕ) (n : ℕ) : Prop :=
  ∃ a ∈ B, FirstSmallOdd R n a

theorem landsIn_double_iff (R : ℕ) (B : Finset ℕ) (n : ℕ) :
    landsIn R B (2*n) ↔ landsIn R B n := by
  simp only [landsIn, firstSmallOdd_double_iff]

def SmallBudget (R : ℕ) (q eta : ℝ) (s n : ℕ) : Prop :=
  0 < n ∧ ∃ h, (shortcutStep^[h] n ≤ R ∧ ∀ i < h, R < shortcutStep^[i] n) ∧
    q * oddReciprocal n h s ≤ eta

/-- A small reciprocal budget at ANY finite first-low time must use an
exceptional landing label. No conditioning on that stopping time is needed. -/
theorem smallBudget_landsIn_bad {R N s n : ℕ} {eps q eta : ℝ}
    (hRN : R ≤ 2^N) (heps : 0 ≤ eps) (heps1 : eps ≤ 1)
    (hq : 0 ≤ q) (hs : 10*N < s) (hgap : eta < q / (R : ℝ)^eps)
    (hsmall : SmallBudget R q eta s n) : landsIn R (badLabels eps R) n := by
  obtain ⟨hn, h, hLow, hbudget⟩ := hsmall
  obtain ⟨j, hj, hfirst, _, haR⟩ := first_odd_after_first_low hn hRN hLow
  let a := shortcutStep^[h+j] n
  refine ⟨a, mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, haR⟩, ?_⟩, hfirst⟩
  · exact shortcut_iterate_pos hn (h+j)
  · intro hgood
    obtain ⟨i, hi, ho, hheight⟩ :=
      small_odd_after_first_low hn hRN heps heps1 hj rfl haR hgood
    have hrec := reciprocal_ge_at_odd hn (by omega : i < s) ho hheight
    have hmul := mul_le_mul_of_nonneg_left hrec hq
    have hcontr : q / (R : ℝ)^eps ≤ eta := by
      simpa only [mul_one_div] using hmul.trans hbudget
    exact (not_lt_of_ge hcontr) hgap

noncomputable def envelope (C0 C1 : ℝ) (R : ℕ) : ℝ :=
  C0 * Real.exp (C1 * Real.sqrt (Real.log R))

/-- Finite-source consequence of Weaver102 Theorem1, on odd dyadic
octaves. The bound uses their total interval length, so it is weaker than
the published bound normalized by the number of odd sources. -/
def LandingInput (F : ℕ → ℝ) (g : ℝ) : Prop :=
  ∀ R k : ℕ, 2 ≤ R → R ≤ 2^k → ∀ B : Finset ℕ,
    (∀ a ∈ B, 1 ≤ a ∧ a ≤ R) →
    (((dyadicBlock k).filter (fun n => Odd n ∧ landsIn R B n)).card : ℝ) ≤
      F R * ((B.card : ℝ) / R + (R : ℝ)^(-g)) * (2 : ℝ)^k

/-- Complete finite ALL-source estimate. Both analytic hypotheses are
explicit. The original stopping time is arbitrary, including h<=K cohorts. -/
theorem finite_allSource_bound {R N s k : ℕ} {eps q eta C d g : ℝ}
    {F : ℕ → ℝ} (hR : 2 ≤ R) (hRN : R ≤ 2^N)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hq : 0 ≤ q)
    (hs : 10*N < s) (hgap : eta < q / (R : ℝ)^eps)
    (hF : 0 ≤ F R) (hLanding : LandingInput F g)
    (hcard : ((badLabels eps R).card : ℝ) ≤ C * (R : ℝ)^(1-d)) :
    (((dyadicBlock k).filter (SmallBudget R q eta s)).card : ℝ) ≤
      2 * F R * (C * (R : ℝ)^(1-d) / R + (R : ℝ)^(-g)) * (2 : ℝ)^k +
        ((k+1 : ℕ) : ℝ) * R := by
  let P := landsIn R (badLabels eps R)
  let b := F R * (C * (R : ℝ)^(1-d) / R + (R : ℝ)^(-g))
  have hRR : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hCnon : 0 ≤ C * (R : ℝ)^(1-d) :=
    (Nat.cast_nonneg (badLabels eps R).card).trans hcard
  have hb : 0 ≤ b := mul_nonneg hF (add_nonneg
    (div_nonneg hCnon hRR.le) (Real.rpow_nonneg hRR.le _))
  have hodd (j : ℕ) (hRj : R ≤ 2^j) :
      (((dyadicBlock j).filter (fun n => Odd n ∧ P n)).card : ℝ) ≤ b * (2 : ℝ)^j := by
    have hl := hLanding R j hR hRj (badLabels eps R) (fun a ha =>
      mem_Icc.mp (mem_filter.mp ha).1)
    have hratio := div_le_div_of_nonneg_right hcard hRR.le
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_right hratio ((R : ℝ)^(-g))) hF
    have hmul' := mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2^j)
    exact hl.trans (by simpa only [b, mul_div_assoc, add_comm] using hmul')
  have hc := allSource_dyadic_count_le P
    (landsIn_double_iff R (badLabels eps R)) hb hR hodd k
  have hsub : ((dyadicBlock k).filter (SmallBudget R q eta s)).card ≤
      ((dyadicBlock k).filter P).card := by
    apply card_le_card
    intro n hn
    obtain ⟨hnD, hnB⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnD,
      smallBudget_landsIn_bad hRN heps heps1 hq hs hgap hnB⟩
  have hsubR : (((dyadicBlock k).filter (SmallBudget R q eta s)).card : ℝ) ≤
      ((dyadicBlock k).filter P).card := by exact_mod_cast hsub
  apply hsubR.trans
  convert hc using 1
  dsimp [b]
  rw [pow_succ]
  ring

theorem finite_allSource_fraction_bound {R N s k : ℕ} {eps q eta C d g : ℝ}
    {F : ℕ → ℝ} (hR : 2 ≤ R) (hRN : R ≤ 2^N)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hq : 0 ≤ q)
    (hs : 10*N < s) (hgap : eta < q / (R : ℝ)^eps)
    (hF : 0 ≤ F R) (hLanding : LandingInput F g)
    (hcard : ((badLabels eps R).card : ℝ) ≤ C * (R : ℝ)^(1-d)) :
    (((dyadicBlock k).filter (SmallBudget R q eta s)).card : ℝ) / (2 : ℝ)^k ≤
      2 * F R * (C * (R : ℝ)^(-d) + (R : ℝ)^(-g)) +
        ((k+1 : ℕ) : ℝ) * R / (2 : ℝ)^k := by
  have hb := finite_allSource_bound (k := k) hR hRN heps heps1 hq hs hgap hF hLanding hcard
  have hRR : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hpow : (R : ℝ)^(1-d) / R = (R : ℝ)^(-d) := by
    rw [Real.rpow_sub hRR, Real.rpow_one]
    rw [Real.rpow_neg hRR.le]
    field_simp
  have heq : C * (R : ℝ)^(1-d) / R = C * (R : ℝ)^(-d) := by
    rw [mul_div_assoc, hpow]
  have hd := div_le_div_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 2^k)
  simpa only [add_div, mul_div_cancel_right₀ _ (by positivity : (2 : ℝ)^k ≠ 0), heq] using hd

noncomputable def logCorrection (n h s : ℕ) : ℝ :=
  ∑ i ∈ range s, shortcutLogCorrection (shortcutStep^[h+i] n)

theorem logCorrection_ge_reciprocal {n h s : ℕ} (hn : 0 < n) :
    oddReciprocal n h s ≤ 4 * logCorrection n h s := by
  unfold oddReciprocal logCorrection
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  let x := shortcutStep^[h+i] n
  have hx : (0 : ℝ) < x := by exact_mod_cast shortcut_iterate_pos hn (h+i)
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast shortcut_iterate_pos hn (h+i)
  by_cases ho : Odd x
  · rw [ite_eq_left ho]
    have he : ¬Even x := Nat.not_even_iff_odd.mpr ho
    have hl := Real.one_sub_inv_le_log_of_pos
      (show (0 : ℝ) < 1 + 1/(3*(x : ℝ)) by positivity)
    have hid : 1 - (1 + 1/(3*(x : ℝ)))⁻¹ = 1/(3*(x : ℝ)+1) := by
      field_simp
      ring
    rw [hid] at hl
    have hrec : 1/(4*(x : ℝ)) ≤ 1/(3*(x : ℝ)+1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hrec.trans hl) (by norm_num : (0 : ℝ) ≤ 4)
    have hEq : 4 * (1/(4*(x : ℝ))) = 1/(x : ℝ) := by field_simp
    rw [hEq] at hmul
    change 1/(x : ℝ) ≤ 4 * shortcutLogCorrection x
    simpa only [shortcutLogCorrection, ite_eq_right he] using hmul
  · rw [ite_eq_right ho]
    exact mul_nonneg (by norm_num) (shortcutLogCorrection_nonneg _)

def SmallCorrection (R : ℕ) (q eta : ℝ) (s n : ℕ) : Prop :=
  0 < n ∧ ∃ h, (shortcutStep^[h] n ≤ R ∧ ∀ i < h, R < shortcutStep^[i] n) ∧
    q * logCorrection n h s ≤ eta

theorem smallCorrection_smallBudget {R s n : ℕ} {q eta : ℝ} (hq : 0 ≤ q)
    (hc : SmallCorrection R q eta s n) : SmallBudget R q (4*eta) s n := by
  obtain ⟨hn, h, hLow, hbudget⟩ := hc
  refine ⟨hn, h, hLow, ?_⟩
  have hl := mul_le_mul_of_nonneg_left (logCorrection_ge_reciprocal hn (h := h) (s := s)) hq
  nlinarith

#print axioms finite_allSource_bound
#print axioms finite_allSource_fraction_bound
#print axioms logCorrection_ge_reciprocal

end CollatzConjecture.PostlandingHorizon


namespace CollatzConjecture.PostlandingHorizon

open Filter
open scoped Topology

/-- A square-root logarithmic exponential is dominated by every positive
power, with arbitrary fixed real coefficients. -/
theorem tendsto_subpower_mul_rpow_neg (C0 C1 d : ℝ) (hd : 0 < d) :
    Tendsto (fun x : ℝ => C0 * Real.exp (C1 * Real.sqrt (Real.log x)) * x ^ (-d))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hr : Tendsto (fun x : ℝ => Real.exp (-Real.sqrt (Real.log x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  have he : ∀ᶠ x : ℝ in atTop,
      Real.exp (C1 * Real.sqrt (Real.log x)) * x ^ (-d) ≤
        Real.exp (-Real.sqrt (Real.log x)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      ht.eventually_ge_atTop ((C1 + 1) / d)] with x hx hlarge
    have hx0 : 0 < x := by linarith
    have hlog : 0 ≤ Real.log x := Real.log_nonneg hx
    have hs := Real.sq_sqrt hlog
    have hsq0 := Real.sqrt_nonneg (Real.log x)
    have hlin : C1 + 1 ≤ d * Real.sqrt (Real.log x) := by
      exact (div_le_iff₀ hd).mp hlarge |>.trans_eq (mul_comm _ _)
    rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hquad := mul_le_mul_of_nonneg_right hlin hsq0
    rw [mul_assoc, ← pow_two, hs] at hquad
    linarith only [hquad]
  have hb : Tendsto (fun x : ℝ => Real.exp (C1 * Real.sqrt (Real.log x)) * x ^ (-d))
      atTop (𝓝 0) :=
    squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; positivity) he hr
  simpa only [mul_zero, mul_assoc] using hb.const_mul C0

theorem tendsto_floor_rpow_atTop (A : ℝ) (hA : 0 < A) :
    Tendsto (fun K : ℕ => Nat.floor ((K : ℝ) ^ A)) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop hA).comp tendsto_natCast_atTop_atTop)

private theorem tendsto_nat_rpow_div_two_pow (a : ℝ) :
    Tendsto (fun K : ℕ => (K : ℝ) ^ a / (2 : ℝ) ^ K) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a (Real.log 2)
    (Real.log_pos (by norm_num))).comp tendsto_natCast_atTop_atTop
  convert h using 1
  ext K
  change (K : ℝ) ^ a / (2 : ℝ) ^ K =
    (K : ℝ) ^ a * Real.exp (-Real.log 2 * (K : ℝ))
  rw [neg_mul, Real.exp_neg, mul_comm (Real.log 2) (K : ℝ),
    Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), div_eq_mul_inv]

theorem tendsto_floor_rpow_dyadic_remainder (A : ℝ) (_hA : 0 < A) :
    Tendsto (fun K : ℕ => ((K + 1 : ℕ) : ℝ) * (Nat.floor ((K : ℝ) ^ A) : ℝ) /
      (2 : ℝ) ^ K) atTop (𝓝 0) := by
  have hupper : Tendsto (fun K : ℕ => 2 * ((K : ℝ) ^ (A + 1) / (2 : ℝ) ^ K))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_nat_rpow_div_two_pow (A + 1)).const_mul 2
  apply squeeze_zero' (Eventually.of_forall (by intro K; positivity)) ?_ hupper
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with K hK
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hK0 : 0 < (K : ℝ) := by linarith
  have hf : (Nat.floor ((K : ℝ) ^ A) : ℝ) ≤ (K : ℝ) ^ A :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg K) A)
  have hn : ((K + 1 : ℕ) : ℝ) ≤ 2 * (K : ℝ) := by push_cast; linarith
  have hp : ((K + 1 : ℕ) : ℝ) * (Nat.floor ((K : ℝ) ^ A) : ℝ) ≤
      2 * (K : ℝ) ^ (A + 1) := by
    calc
      _ ≤ (2 * (K : ℝ)) * ((K : ℝ) ^ A) :=
        mul_le_mul hn hf (by positivity) (by positivity)
      _ = _ := by rw [Real.rpow_add_one hK0.ne']; ring
  exact (div_le_div_of_nonneg_right hp (by positivity)).trans_eq (by ring)

end CollatzConjecture.PostlandingHorizon


namespace CollatzConjecture.PostlandingHorizon

open Filter Function Finset
open scoped Topology
attribute [local instance] Classical.propDecidable

noncomputable def polyRadius (A : ℝ) (K : ℕ) : ℕ := Nat.floor ((K : ℝ)^A)

theorem q_div_polyRadius_atTop {A : ℝ} (hA : 0 < A) (q : ℕ → ℝ)
    (hq : ∀ᶠ K : ℕ in atTop, (K : ℝ) ≤ q K) :
    Tendsto (fun K : ℕ => q K / (polyRadius A K : ℝ)^(1/(2*A))) atTop atTop := by
  have heps : 0 < 1/(2*A) := by positivity
  have hR := tendsto_floor_rpow_atTop A hA
  have hlow : Tendsto (fun K : ℕ => (K : ℝ)^(1/2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [hq, eventually_ge_atTop (1 : ℕ), hR.eventually_ge_atTop 1] with K hqK hK hRK
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hR0 : (0 : ℝ) < polyRadius A K := by exact_mod_cast hRK
  have hf : (polyRadius A K : ℝ) ≤ (K : ℝ)^A :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg K) A)
  have hmul : A*(1/(2*A)) = (1/2 : ℝ) := by field_simp
  have hd : (polyRadius A K : ℝ)^(1/(2*A)) ≤ (K : ℝ)^(1/2 : ℝ) := by
    calc
      _ ≤ ((K : ℝ)^A)^(1/(2*A)) := Real.rpow_le_rpow hR0.le hf heps.le
      _ = _ := by rw [← Real.rpow_mul hK0.le, hmul]
  have hp : (0 : ℝ) < (polyRadius A K : ℝ)^(1/(2*A)) := Real.rpow_pos_of_pos hR0 _
  apply (le_div_iff₀ hp).mpr
  have hsquare : (K : ℝ)^(1/2 : ℝ)*(K : ℝ)^(1/2 : ℝ) = K := by
    rw [← Real.rpow_add hK0]
    norm_num
  have hm := mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hK0.le (1/2 : ℝ))
  exact (hm.trans_eq hsquare).trans hqK

/-- The original research question at R=floor((log2 X)^A), X=2^K.
Under the TWO named analytic inputs, every fixed bounded reciprocal-budget
cohort has density zero among ALL original integer shell sources. -/
theorem polylog_smallBudget_density_zero {A C0 C1 g : ℝ} (hA : 10 < A)
    (hC0 : 0 ≤ C0) (hg : 0 < g)
    (hLanding : LandingInput (envelope C0 C1) g)
    (hDescent : DescentInput (1/(2*A)))
    (q : ℕ → ℝ) (s : ℕ → ℕ)
    (hq : ∀ᶠ K : ℕ in atTop, (K : ℝ) ≤ q K)
    (hs : ∀ᶠ K : ℕ in atTop, 10*Nat.clog 2 (polyRadius A K) < s K)
    (eta : ℝ) :
    Tendsto (fun K : ℕ =>
      (((dyadicBlock K).filter (SmallBudget (polyRadius A K) (q K) eta (s K))).card : ℝ) /
        (2 : ℝ)^K) atTop (𝓝 0) := by
  have hApos : 0 < A := by linarith
  have heps : 0 ≤ 1/(2*A) := by positivity
  have heps1 : 1/(2*A) ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*A)).mpr
    linarith
  obtain ⟨C, d, hC, hd, hcard⟩ := hDescent
  have hR := tendsto_floor_rpow_atTop A hApos
  have hRreal : Tendsto (fun K : ℕ => (polyRadius A K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hR
  have ht1 := (tendsto_subpower_mul_rpow_neg C0 C1 d hd).comp hRreal
  have ht2 := (tendsto_subpower_mul_rpow_neg C0 C1 g hg).comp hRreal
  have ht3 := tendsto_floor_rpow_dyadic_remainder A hApos
  have hupper : Tendsto (fun K : ℕ =>
      2 * envelope C0 C1 (polyRadius A K) *
        (C * (polyRadius A K : ℝ)^(-d) + (polyRadius A K : ℝ)^(-g)) +
        ((K+1 : ℕ) : ℝ) * polyRadius A K / (2 : ℝ)^K) atTop (𝓝 0) := by
    convert ((ht1.const_mul (2*C)).add (ht2.const_mul 2)).add ht3 using 1
    · ext K
      dsimp [envelope, polyRadius, Function.comp_def]
      ring
    · norm_num
  have hratio := q_div_polyRadius_atTop hApos q hq
  apply squeeze_zero' (Eventually.of_forall (fun K => by positivity)) ?_ hupper
  filter_upwards [hR.eventually_ge_atTop 2, hq, hs,
    hratio.eventually_gt_atTop eta] with K hRK hqK hsK hgap
  have hq0 : 0 ≤ q K := (Nat.cast_nonneg K).trans hqK
  exact finite_allSource_fraction_bound hRK (Nat.le_pow_clog (by decide : 1 < 2) _)
    heps heps1 hq0 hsK hgap (by unfold envelope; positivity) hLanding
    (hcard (polyRadius A K) (by change 1 ≤ Nat.floor ((K : ℝ)^A); omega))

theorem polylog_smallCorrection_density_zero {A C0 C1 g : ℝ} (hA : 10 < A)
    (hC0 : 0 ≤ C0) (hg : 0 < g)
    (hLanding : LandingInput (envelope C0 C1) g)
    (hDescent : DescentInput (1/(2*A)))
    (q : ℕ → ℝ) (s : ℕ → ℕ)
    (hq : ∀ᶠ K : ℕ in atTop, (K : ℝ) ≤ q K)
    (hs : ∀ᶠ K : ℕ in atTop, 10*Nat.clog 2 (polyRadius A K) < s K)
    (eta : ℝ) :
    Tendsto (fun K : ℕ =>
      (((dyadicBlock K).filter (SmallCorrection (polyRadius A K) (q K) eta (s K))).card : ℝ) /
        (2 : ℝ)^K) atTop (𝓝 0) := by
  have hupper := polylog_smallBudget_density_zero hA hC0 hg hLanding hDescent q s hq hs (4*eta)
  apply squeeze_zero' (Eventually.of_forall (fun K => by positivity)) ?_ hupper
  filter_upwards [hq] with K hqK
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (s := (dyadicBlock K).filter
    (SmallCorrection (polyRadius A K) (q K) eta (s K)))
    (t := (dyadicBlock K).filter (SmallBudget (polyRadius A K) (q K) (4*eta) (s K)))
    (fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1,
      smallCorrection_smallBudget ((Nat.cast_nonneg K).trans hqK) (mem_filter.mp hn).2⟩)

theorem clog_two_le_logb_add_one {R : ℕ} (hR : 2 ≤ R) :
    (Nat.clog 2 R : ℝ) ≤ Real.logb 2 R + 1 := by
  have hN : 0 < Nat.clog 2 R := Nat.clog_pos (by decide) (by omega)
  have hp := Nat.pow_pred_clog_lt_self 2 (show 1 < R by omega)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2^((Nat.clog 2 R).pred))
    (by exact_mod_cast hp.le : (2 : ℝ)^((Nat.clog 2 R).pred) ≤ R)
  rw [Real.log_pow] at hlog
  have hpred : (((Nat.clog 2 R).pred : ℕ) : ℝ) = (Nat.clog 2 R : ℝ)-1 := by
    have heq : (Nat.clog 2 R).pred + 1 = Nat.clog 2 R := Nat.succ_pred_eq_of_pos hN
    have heqR : (((Nat.clog 2 R).pred : ℕ) : ℝ)+1 = (Nat.clog 2 R : ℝ) := by
      exact_mod_cast heq
    linarith
  rw [hpred] at hlog
  have hh := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
  dsimp only [Real.logb]
  linarith

theorem superlog_eventual_clock {A : ℝ} (hA : 0 < A) (s : ℕ → ℕ)
    (hs : Tendsto (fun K : ℕ => (s K : ℝ) / Real.log (polyRadius A K)) atTop atTop) :
    ∀ᶠ K : ℕ in atTop, 10*Nat.clog 2 (polyRadius A K) < s K := by
  have hR := tendsto_floor_rpow_atTop A hA
  have hRreal : Tendsto (fun K : ℕ => (polyRadius A K : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hR
  have hlog := Real.tendsto_log_atTop.comp hRreal
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  filter_upwards [hR.eventually_ge_atTop 2, hlog.eventually_ge_atTop 1,
    hs.eventually_gt_atTop (10 / Real.log 2 + 11)] with K hRK hlogK hsK
  have hclock := clog_two_le_logb_add_one hRK
  change (Nat.clog 2 (polyRadius A K) : ℝ) ≤ Real.logb 2 (polyRadius A K) + 1 at hclock
  change 1 ≤ Real.log (polyRadius A K : ℝ) at hlogK
  have hlog0 : 0 < Real.log (polyRadius A K : ℝ) := by linarith
  have hbig := (lt_div_iff₀ hlog0).mp hsK
  have hcl : (10*Nat.clog 2 (polyRadius A K) : ℕ) < s K := by
    have hten := mul_le_mul_of_nonneg_left hclock (by norm_num : (0 : ℝ) ≤ 10)
    dsimp only [Real.logb] at hten
    have hreal : (10 : ℝ)*Nat.clog 2 (polyRadius A K) < s K := by
      have hid : (10 / Real.log 2 + 11)*Real.log (polyRadius A K) =
          10*(Real.log (polyRadius A K)/Real.log 2) + 11*Real.log (polyRadius A K) := by ring
      rw [hid] at hbig
      nlinarith
    exact_mod_cast hreal
  exact hcl

/-- Direct answer with the requested super-logarithmic horizon. In fact the
previous theorem already excludes a sufficiently long logarithmic horizon. -/
theorem superlog_smallBudget_density_zero {A C0 C1 g : ℝ} (hA : 10 < A)
    (hC0 : 0 ≤ C0) (hg : 0 < g)
    (hLanding : LandingInput (envelope C0 C1) g)
    (hDescent : DescentInput (1/(2*A)))
    (q : ℕ → ℝ) (s : ℕ → ℕ)
    (hq : ∀ᶠ K : ℕ in atTop, (K : ℝ) ≤ q K)
    (hs : Tendsto (fun K : ℕ => (s K : ℝ) / Real.log (polyRadius A K)) atTop atTop)
    (eta : ℝ) :
    Tendsto (fun K : ℕ =>
      (((dyadicBlock K).filter (SmallBudget (polyRadius A K) (q K) eta (s K))).card : ℝ) /
        (2 : ℝ)^K) atTop (𝓝 0) :=
  polylog_smallBudget_density_zero hA hC0 hg hLanding hDescent q s hq
    (superlog_eventual_clock (by linarith) s hs) eta

#print axioms polylog_smallBudget_density_zero
#print axioms polylog_smallCorrection_density_zero
#print axioms superlog_smallBudget_density_zero

end CollatzConjecture.PostlandingHorizon
