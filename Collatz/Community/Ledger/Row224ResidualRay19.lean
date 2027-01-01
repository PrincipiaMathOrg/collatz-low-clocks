import Collatz.Community.Ledger.Row224SiblingResidual
import Collatz.Community.Ledger.OriginalPositiveCenterTwoBlock

/-! One upper orbit remains sufficient and necessary for the full height-19 double. -/

namespace CollatzConjecture.Row224ResidualRay19

open TriplingNineStackedThree ThreeRow314Height41

set_option exponentiation.threshold 1024

def physicalParent (u : ℕ) : ℕ := 470315507797458964+486388759756013568*u
def physicalIndex (u : ℕ) : ℕ := 1633039957630065+1688849860263936*u
def physicalCofactor (u : ℕ) : ℕ := 224263910197+231928233984*u
def lowerLabel (u : ℕ) : ℕ := 2457867074075+3^26*u
def upperLabel (u : ℕ) : ℕ := 5375355290997895+3^33*u

theorem physical_form (u : ℕ) : physicalParent u=244+288*physicalIndex u := by
  unfold physicalParent physicalIndex
  omega

theorem physical_row (u : ℕ) : physicalParent u%288=244 := by
  rw [physical_form]
  omega

theorem physical_height (u : ℕ) :
    56+72*physicalIndex u=2^19*physicalCofactor u ∧ physicalCofactor u%2=1 := by
  unfold physicalIndex physicalCofactor
  constructor <;> omega

private theorem lower_arm {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (u : ℕ) :
    P (physicalParent u) ↔ P (lowerLabel u) := by
  have seed : arm 470315507797458964 54 3 = (2457867074075,26) := by decide +kernel
  have slope : (2:ℕ)^54*3^3=486388759756013568 := by decide +kernel
  simpa only [seed, slope, physicalParent, lowerLabel] using arm_iff hp 470315507797458964 54 3 u

private theorem upper_arm {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (u : ℕ) :
    P (9*physicalParent u-1) ↔ P (upperLabel u) := by
  have seed : arm 4232839570177130675 54 5 = (5375355290997895,33) := by decide +kernel
  have slope : (2:ℕ)^54*3^5=4377498837804122112 := by decide +kernel
  have form : 9*physicalParent u-1=4232839570177130675+4377498837804122112*u := by
    unfold physicalParent
    omega
  rw [form]
  simpa only [seed, slope, upperLabel] using arm_iff hp 4232839570177130675 54 5 u

/-- The lower 54-step endpoint is in the native budget. The full callback
on this physical ray is equivalent to the remaining upper-label assertion. -/
theorem callback_iff {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (u : ℕ)
    (below : TriplingAgreementBelowWith rank P (physicalParent u)) :
    (P (physicalParent u) ↔ P (9*physicalParent u-1)) ↔ (P (upperLabel u) ↔ P 1) := by
  have lower : P (lowerLabel u) ↔ P 1 :=
    NativeBottom1024.native_interval hp below (by unfold lowerLabel; omega) (by
      rw [ThreeOriginalPrices.rank_bottom _ (.inl (physical_row u))]
      norm_num [lowerLabel, physicalParent]
      omega)
  exact (iff_congr ((lower_arm hp u).trans lower) (upper_arm hp u)).trans iff_comm

#print axioms physical_height
#print axioms callback_iff

end CollatzConjecture.Row224ResidualRay19

namespace CollatzConjecture.Row224ResidualRay19

open Function TriplingNineStackedThree Row224SiblingResidual Row224SiblingDoubling

theorem outside_of_phase {q : ℕ} (phase : q % 3072 ≠ 2970) : Outside q = true := by
  have phases : holes19Sibling.all (fun h => decide (3072 ∣ h.1 ∧ h.2 % 3072 = 2970)) = true := by
    decide +kernel
  apply List.all_eq_true.mpr
  intro h mem
  obtain ⟨divides, residue⟩ := of_decide_eq_true (List.all_eq_true.mp phases h mem)
  apply decide_eq_true
  intro hit
  apply phase
  rwa [← Nat.mod_mod_of_dvd q divides, hit]

/-- All but one phase of the parameter of the proposed doubled progression. -/
theorem paid_other_phases {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (k t : ℕ) (height : 56+72*k=2^19*(17543989+18874368*t)) (phase : t%12288 ≠ 11881)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    P (244+288*k) ↔ P (9*(244+288*k)-1) :=
  projected19 hp k _ height (by omega) (fun _ => outside_of_phase (by omega)) below

/-- The single upper progression, with its original physical caller's wallet. -/
def UpperRay : Prop :=
  ∀ {P : ℕ → Prop}, (∀ x, P x ↔ P (shortcutStep x)) →
    ∀ u : ℕ, TriplingAgreementBelowWith rank P (physicalParent u) →
      (P (upperLabel u) ↔ P 1)

/-- Paying the one upper ray is necessary and sufficient to close the entire
height-19 double. The other phases use the checked conditional cover. -/
theorem doubled19_iff_upperRay : Family 19 18874368 17543989 ↔ UpperRay := by
  constructor
  · intro allPaid P hp u below
    apply (callback_iff hp u below).mp
    rw [physical_form] at below ⊢
    exact allPaid hp (physicalIndex u) (physicalCofactor u) (physical_height u).1
      (by unfold physicalCofactor; omega) below
  · intro ray P hp k n height coarse below
    by_cases phase : n % 231928233984 = 224263910197
    · let u := n / 231928233984
      have form : n = physicalCofactor u := by unfold physicalCofactor u; omega
      have caller : 244+288*k = physicalParent u := by
        rw [form] at height
        unfold physicalCofactor at height
        unfold physicalParent
        omega
      rw [caller] at below ⊢
      exact (callback_iff hp u below).mpr (ray hp u below)
    · exact projected19 hp k n height coarse (fun _ => outside_of_phase (by omega)) below

theorem upper_price (u : ℕ) :
    87 * upperLabel u < physicalParent u ∧ physicalParent u < 88 * upperLabel u := by
  unfold upperLabel physicalParent
  constructor <;> omega

theorem upper_of_drop {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (u i : ℕ) (pos : 0 < shortcutStep^[i] (upperLabel u))
    (smaller : 12 * shortcutStep^[i] (upperLabel u) ≤ upperLabel u)
    (below : TriplingAgreementBelowWith rank P (physicalParent u)) : P (upperLabel u) ↔ P 1 := by
  have move : P (upperLabel u) ↔ P (shortcutStep^[i] (upperLabel u)) := by
    simpa [ThreeRow314Height41.arm] using ThreeRow314Height41.arm_iff hp (upperLabel u) i 0 0
  apply move.trans (NativeBottom1024.native_interval hp below pos ?_)
  rw [ThreeOriginalPrices.rank_bottom _ (.inl (physical_row u))]
  have budget := (upper_price u).1
  omega

/-- A forward drop by a factor of twelve, with a clock chosen for each input,
is one sufficient way to finish this family. -/
theorem doubled19_of_twelvefold_drop
    (drop : ∀ u : ℕ, ∃ i : ℕ, 0 < shortcutStep^[i] (upperLabel u) ∧
      12 * shortcutStep^[i] (upperLabel u) ≤ upperLabel u) : Family 19 18874368 17543989 := by
  apply doubled19_iff_upperRay.mpr
  intro P hp u below
  obtain ⟨i, pos, smaller⟩ := drop u
  exact upper_of_drop hp u i pos smaller below

#print axioms paid_other_phases
#print axioms doubled19_iff_upperRay
#print axioms doubled19_of_twelvefold_drop

end CollatzConjecture.Row224ResidualRay19

namespace CollatzConjecture.Row224ResidualRay19

open Function
open OriginalPositiveCenterTwoBlock (lower_route word_counts)
open TriplingPhysicalBitHorizonWords (itinerary)
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

def exceptionalSource (v : ℕ) : ℕ := upperLabel (48+729*v)

theorem exceptional_phase (v : ℕ) :
    2970+3072*(48+729*v)=150426+2239488*v ∧
      (2970+3072*(48+729*v))%20736=5274 := by
  constructor <;> omega

theorem exceptional_source_form (v : ℕ) :
    exceptionalSource v=upperLabel 48+3^39*v := by
  have slope : (3:ℕ)^33*729=3^39 := by decide +kernel
  simp only [exceptionalSource, upperLabel, Nat.mul_add, ← Nat.mul_assoc, slope, Nat.add_assoc]

private theorem tower_endpoint (t w : ℕ) (wp : 0<w) :
    shortcutStep^[t] (2^t*w-1)=3^t*w-1 := by
  let Y := 3^t*w-1
  have large : 0<(3:ℕ)^t*w := by positivity
  have mass : 3^t*w=2^0*Y+1 := by
    simpa only [pow_zero, one_mul, Y] using (Nat.sub_add_cancel large).symm
  have run := (itinerary (lower_route wp mass)).1
  rwa [(word_counts t 0).1, Nat.add_zero] at run

private theorem large_of_divisible {x t : ℕ} (div : (2:ℕ)^t ∣ x+1) :
    x ≤ shortcutStep^[t] x := by
  obtain ⟨w, eqn⟩ := div
  have wp : 0<w := by
    by_contra! z
    have zero : w=0 := by omega
    simp [zero] at eqn
  have form : x=2^t*w-1 := by omega
  rw [form, tower_endpoint t w wp]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by decide : 2≤3) t)) 1

/-- At every horizon, this fixed excluded cylinder contains a source whose
entire forward prefix up to the horizon stays at least at its starting value. -/
theorem no_bounded_forward_drop (H : ℕ) :
    ∃ v, (2970+3072*(48+729*v))%20736=5274 ∧
      ∀ t≤H, exceptionalSource v ≤ shortcutStep^[t] (exceptionalSource v) := by
  obtain ⟨v, _, select⟩ := linear_class (p:=2^H) (a:=3^39)
    (b:=upperLabel 48+1) (t:=0) (by positivity)
    ((by decide : Nat.Coprime 2 3).pow _ _)
  have selected := (select v).mpr (Nat.ModEq.refl v)
  have div : (2:ℕ)^H ∣ exceptionalSource v+1 := by
    rw [exceptional_source_form, Nat.add_right_comm]
    exact Nat.modEq_zero_iff_dvd.mp selected
  refine ⟨v, (exceptional_phase v).2, ?_⟩
  intro t ht
  exact large_of_divisible ((pow_dvd_pow 2 ht).trans div)

theorem no_bounded_twelvefold_drop (H : ℕ) :
    ∃ v, ∀ t≤H, ¬12*shortcutStep^[t] (exceptionalSource v) ≤ exceptionalSource v := by
  obtain ⟨v, _, all_steps⟩ := no_bounded_forward_drop H
  refine ⟨v, fun t ht => ?_⟩
  have pos : 0 < exceptionalSource v := by unfold exceptionalSource upperLabel; omega
  have growth := all_steps t ht
  omega

theorem listed_cylinder (v : ℕ) : Row224SiblingResidual.Outside (150426+2239488*v) = false := by
  have mem : (2239488,150426) ∈ Row224SiblingResidual.holes19Sibling := by decide +kernel
  apply Bool.eq_false_iff.mpr
  intro ok
  have miss := of_decide_eq_true (List.all_eq_true.mp ok (2239488,150426) mem)
  dsimp at miss
  omega

#print axioms no_bounded_forward_drop
#print axioms no_bounded_twelvefold_drop

end CollatzConjecture.Row224ResidualRay19

namespace CollatzConjecture.Row224ResidualRay19

open Function TriplingNineStackedThree

/-- A finite, executable check for a positive twelvefold drop on the upper ray. -/
def Drop (fuel u : ℕ) : Bool :=
  let x := upperLabel u
  (List.range (fuel+1)).any (fun i =>
    let y := shortcutStep^[i] x
    decide (0<y ∧ 12*y≤x))

theorem drop_iff (fuel u : ℕ) :
    Drop fuel u = true ↔ ∃ i≤fuel,
      0<shortcutStep^[i] (upperLabel u) ∧ 12*shortcutStep^[i] (upperLabel u)≤upperLabel u := by
  simp only [Drop, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  simp only [Nat.lt_succ_iff]

theorem drop_paid {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (u fuel : ℕ) (ok : Drop fuel u = true)
    (below : TriplingAgreementBelowWith rank P (physicalParent u)) :
    P (physicalParent u) ↔ P (9*physicalParent u-1) := by
  obtain ⟨i, _, pos, small⟩ := (drop_iff fuel u).mp ok
  exact (callback_iff hp u below).mpr (upper_of_drop hp u i pos small below)

/-- Accept physical ray parents whose upper orbit passes the chosen budget. -/
def Cut (budget : ℕ → ℕ) (b : ℕ) : Prop :=
  let u := (b-470315507797458964)/486388759756013568
  b=physicalParent u ∧ Drop (budget u) u=true

instance (budget : ℕ → ℕ) (b : ℕ) : Decidable (Cut budget b) := by
  unfold Cut
  infer_instance

def Remaining (budget : ℕ → ℕ) (extra : List ℕ) (b : ℕ) : Prop :=
  Row224SiblingResidual.Remaining extra b ∧ ¬Cut budget b

instance (budget : ℕ → ℕ) (extra : List ℕ) (b : ℕ) : Decidable (Remaining budget extra b) := by
  unfold Remaining
  infer_instance

theorem collatz_of_remaining (budget : ℕ → ℕ) (extra : List ℕ)
    (cb : ∀ b, Remaining budget extra b → TriplingAgreementBelowWith rank ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1))) :
    ∀ n>0, ∃ m : ℕ, collatzStep^[m] n=1 := by
  apply Row224SiblingResidual.collatz_of_remaining extra
  intro b prior below
  by_cases hit : Cut budget b
  · let u := (b-470315507797458964)/486388759756013568
    have form : b=physicalParent u := hit.1
    have ok : Drop (budget u) u = true := hit.2
    have hp (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) :=
      (reachesOne_iff_shortcut x).trans
        ((shortcutReachesOne_step_iff x).symm.trans (reachesOne_iff_shortcut (shortcutStep x)).symm)
    rw [form] at below ⊢
    exact drop_paid hp u (budget u) ok below
  · exact cb b ⟨prior, hit⟩ below

theorem first_drop48 : Drop 11 48=false ∧ Drop 12 48=true := by decide +kernel

/-- A named parent in the preceding residual is paid even at constant fuel 12. -/
theorem strict48 : Row224SiblingResidual.Remaining [] (physicalParent 48) ∧
    Cut (fun _ => 12) (physicalParent 48) := by
  have form : physicalParent 48=23816975976086110228 := by decide +kernel
  exact ⟨form.symm ▸ Row224SiblingResidual.live19.1, by decide +kernel⟩

theorem still_open12 : Remaining (fun _ => 12) [] (physicalParent 777) := by
  decide +kernel

theorem first_drop777 : Drop 28 777=false ∧ Drop 29 777=true := by decide +kernel

#print axioms drop_paid
#print axioms strict48
#print axioms still_open12
#print axioms collatz_of_remaining

end CollatzConjecture.Row224ResidualRay19
