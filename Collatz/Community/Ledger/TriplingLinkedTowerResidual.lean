import Collatz.Community.Ledger.OriginalCallbackMixedTower
import Collatz.Community.Ledger.TriplingForwardEndpointResidual
import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.TriplingSparsePivotWallet

/-! The two original arms admit a linked-cofactor tower comparison at every
physical parent. Transport to these endpoints uses only invariant-label
equalities, so the original rank hypothesis is reused at the original parent. -/
namespace CollatzConjecture.TriplingLinkedTowerResidual

open Function
open private odd_tower from Collatz.Community.Ledger.TriplingForwardEndpointResidual

theorem lower_iterate {k a u : ℕ} (up : 0 < u) (addr : 1+9*k = 2^a*u) :
    shortcutStep^[a+4] (10+144*k) = 3^(a+1)*u-1 := by
  have x₁ : shortcutStep (10+144*k) = 5+72*k := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have x₂ : shortcutStep (5+72*k) = 8+108*k := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have x₃ : shortcutStep (8+108*k) = 4+54*k := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have x₄ : shortcutStep (4+54*k) = 2+27*k := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have firstFour : shortcutStep^[4] (10+144*k) = 2+27*k := by
    rw [show (4:ℕ)=3+1 by decide, Function.iterate_succ_apply, x₁,
      show (3:ℕ)=2+1 by decide, Function.iterate_succ_apply, x₂,
      show (2:ℕ)=1+1 by decide, Function.iterate_succ_apply, x₃,
      Function.iterate_one, x₄]
  have shaped : 2+27*k = 2^a*(3*u)-1 := by
    have e : 3*(1+9*k) = 2^a*(3*u) := by rw [addr]; ring
    omega
  rw [Function.iterate_add_apply,firstFour,shaped,odd_tower _ _ (by omega),pow_succ,
    Nat.mul_assoc]

theorem upper_iterate {k h w : ℕ} (wp : 0 < w) (addr : 17+243*k = 2^h*w) :
    shortcutStep^[(h+2)+2] (9*(10+144*k)-1) = 3^(h+2)*w-1 := by
  have a : shortcutStep (9*(10+144*k)-1) = 134+1944*k := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have b : shortcutStep (134+1944*k) = 4*(17+243*k)-1 := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have firstTwo : shortcutStep^[2] (9*(10+144*k)-1) = 2^(h+2)*w-1 := by
    rw [show (2:ℕ)=1+1 by decide, Function.iterate_succ_apply, a, Function.iterate_one, b]
    -- Only rewrite the cofactor expression, leaving the exponent intact.
    have scaled : 4*(17+243*k) = 2^(h+2)*w := by
      rw [addr,pow_add]
      ring
    exact congrArg (· - 1) scaled
  rw [Function.iterate_add_apply, firstTwo, odd_tower _ _ wp]

/-- The two physical addresses have a fixed displacement. In particular both
odd-run heights cannot be at least two at the same physical parent. -/
theorem linked_addresses {k a u h w : ℕ}
    (loAddr : 1+9*k = 2^a*u) (hiAddr : 17+243*k = 2^h*w) :
    27*(2^a*u) = 2^h*w+10 ∧ (a ≤ 1 ∨ h ≤ 1) := by
  have link : 27*(2^a*u) = 2^h*w+10 := by omega
  refine ⟨link,?_⟩
  by_contra! big
  have lo : 4 ∣ 2^a*u :=
    (Nat.pow_dvd_pow 2 (show 2 ≤ a by omega)).trans (Nat.dvd_mul_right _ _)
  have hi : 4 ∣ 2^h*w :=
    (Nat.pow_dvd_pow 2 (show 2 ≤ h by omega)).trans (Nat.dvd_mul_right _ _)
  obtain ⟨l,le⟩ := lo
  obtain ⟨r,re⟩ := hi
  omega

theorem comparison_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k a u h w : ℕ} (up : 0 < u) (loAddr : 1+9*k = 2^a*u)
    (wp : 0 < w) (hiAddr : 17+243*k = 2^h*w) :
    TriplingOneFamilySparseRequests.Q P (10+144*k) ↔
      (P (3^(a+1)*u-1) ↔ P (3^(h+2)*w-1)) := by
  have lo := TriplingResidualFirstPassage.label hp (a+4) (10+144*k)
  have hi := TriplingResidualFirstPassage.label hp ((h+2)+2) (9*(10+144*k)-1)
  rw [lower_iterate up loAddr] at lo
  rw [upper_iterate wp hiAddr] at hi
  exact ⟨fun q => lo.symm.trans (q.trans hi), fun tw => lo.trans (tw.trans hi.symm)⟩

/-- The linked-cofactor tower comparisons with their original rank hypothesis. -/
def LinkedTowerAt (P : ℕ → Prop) : Prop :=
    ∀ k a u h w : ℕ, 0 < u → Odd u → 1+9*k = 2^a*u →
      0 < w → Odd w → 17+243*k = 2^h*w →
      TriplingMersenneSupport.S (10+144*k) →
      TriplingFullHorizonResidual.Residual4 (10+144*k) →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10+144*k) →
      (P (3^(a+1)*u-1) ↔ P (3^(h+2)*w-1))

def LinkedTowerStep : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) → LinkedTowerAt P

theorem stepOn_iff_linkedTowerStep :
    OneFamilyResidual.StepOn TriplingFullHorizonResidual.Residual4 ↔ LinkedTowerStep := by
  constructor
  · intro step P hp k a u h w up _ loAddr wp _ hiAddr hit residual below
    exact (comparison_iff hp up loAddr wp hiAddr).mp
      (step P hp (10+144*k) (by omega) hit residual below)
  · intro step P hp B _ hit residual below
    obtain ⟨k,rfl⟩ : ∃ k, B = 10+144*k :=
      ⟨B/144,TriplingSparsePivotWallet.sparse_index hit⟩
    obtain ⟨a,u,uo,loAddr⟩ := Nat.exists_eq_two_pow_mul_odd (show 1+9*k ≠ 0 by omega)
    obtain ⟨h,w,wo,hiAddr⟩ := Nat.exists_eq_two_pow_mul_odd (show 17+243*k ≠ 0 by omega)
    have up : 0 < u := by have := Nat.odd_iff.mp uo; omega
    have wp : 0 < w := by have := Nat.odd_iff.mp wo; omega
    exact (comparison_iff hp up loAddr wp hiAddr).mpr
      (step P hp k a u h w up uo loAddr wp wo hiAddr hit residual below)

theorem collatz_iff_linkedTowerStep :
    (∀ n, 0<n → ReachesOne n) ↔ LinkedTowerStep :=
  TriplingFullHorizonResidual.r4_iff_collatz.trans stepOn_iff_linkedTowerStep

/-- One tower family with the linked addresses of Residual4 and the existing
mixed addresses of the three unfunded physical rows. Each clause uses
its own original rank at its original physical parent. -/
def TowerFamily : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    LinkedTowerAt P ∧ OriginalCallbackMixedTower.UnfundedMixed P

theorem collatz_iff_towerFamily :
    (∀ n, 0<n → ReachesOne n) ↔ TowerFamily := by
  constructor
  · intro all P hp
    have constant (x : ℕ) (xp : 0 < x) : P x ↔ P 1 := by
      obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut x).mp (all x xp)
      have := TriplingResidualFirstPassage.label hp i x
      rwa [hi] at this
    have mixed (g w : ℕ) (wbig : 1 < 3^g*w) :
        OriginalCallbackMixedTower.Mixed P g w :=
      (constant (4*w+1) (by omega)).trans (constant (3^g*w-1) (by omega)).symm
    refine ⟨collatz_iff_linkedTowerStep.mp all P hp, ?_⟩
    exact ⟨fun k _ _ _ _ _ _ => mixed _ _ (by norm_num; omega),
      fun i _ _ _ _ _ _ => mixed _ _ (by norm_num; omega),
      fun k _ _ _ _ _ _ => mixed _ _ (by norm_num; omega)⟩
  · intro family
    exact collatz_iff_linkedTowerStep.mpr (fun P hp => (family P hp).1)

#print axioms lower_iterate
#print axioms upper_iterate
#print axioms linked_addresses
#print axioms comparison_iff
#print axioms stepOn_iff_linkedTowerStep
#print axioms collatz_iff_linkedTowerStep
#print axioms collatz_iff_towerFamily
end CollatzConjecture.TriplingLinkedTowerResidual
