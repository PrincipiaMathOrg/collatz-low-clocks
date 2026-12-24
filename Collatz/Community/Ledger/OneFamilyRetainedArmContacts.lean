import Collatz.Community.Ledger.OneFamilyRetainedArmSlice0
import Collatz.Community.Ledger.OneFamilyRetainedArmSlice1
import Collatz.Community.Ledger.OneFamilyRetainedArmSlice2
import Collatz.Community.Ledger.OneFamilyRetainedArmSlice3
import Collatz.Community.Ledger.OneFamilyRetainedArmSlice4
import Collatz.Community.Ledger.OneFamilyRetainedArmSlice5

/-! # Original source contacts on the five retained Sparse subprogressions (part lean-35d77164c893)

`families` lists the five progressions `a + s v`. `certified`: every original request ray
(`TriplingMersenneSupport.paperRequests`, 18822 rays) passes `rayOk` against every family.

There are 173 CRT contacts:
* 159 sources are uniformly nonlive;
* 8 have both arms paid by a fixed-word donor below the source;
* 5 need one parity split;
* 1 is the exception below.

Results:
* `live_arms_except`: the requested `live_arms` for every (request, family) pair except
  (`hard`, `(600250618, 452984832)`).
* `live_arms_off` and `not_support_off`: the requested `live_arms` and `not_support` for the four
  families other than `(600250618, 452984832)`.
* `live_arms_of_hard` and `not_support_of_hard`: the requested statements for all five families,
  under the single residual `HardPaid`.

The residual: ray `hard = ⟨659455, 497664, 600250618, 452984832⟩` has parent progression equal to
the second family. So `HardPaid` asks for both arms paid at every live source on that whole ray.
Fixed-word leaves with parity splits do not close it: the open branches grow at every 2-adic depth
tested. -/

namespace CollatzConjecture.OneFamilyRetainedArmContacts

open TriplingOneFamilySparseRequests (RequestRay source parent)
open OneFamilySourceArmPayment (ArmPaid)

set_option maxRecDepth 100000

theorem chunkOk_all {i : ℕ} (hi : i < TriplingMersenneSupport.chunks.length) : chunkOk i = true := by
  have len : TriplingMersenneSupport.chunks.length = 295 := rfl
  have get : ∀ {a n : ℕ}, (List.range' a n).all chunkOk = true → a ≤ i → i < a + n → chunkOk i = true :=
    fun h l r => List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨l, r⟩)
  rw [len] at hi
  by_cases h0 : i < 50
  · exact get slice0 (by omega) (by omega)
  by_cases h1 : i < 100
  · exact get slice1 (by omega) (by omega)
  by_cases h2 : i < 150
  · exact get slice2 (by omega) (by omega)
  by_cases h3 : i < 200
  · exact get slice3 (by omega) (by omega)
  by_cases h4 : i < 250
  · exact get slice4 (by omega) (by omega)
  exact get slice5 (by omega) (by omega)

theorem initial_ok : TriplingMersenneSupport.initialRequests.all rayOk = true := by decide +kernel

/-- Every original request ray passes the contact check. -/
theorem certified : TriplingMersenneSupport.paperRequests.all rayOk = true := by
  delta TriplingMersenneSupport.paperRequests
  rw [List.all_append, initial_ok, Bool.true_and]
  refine List.all_eq_true.mpr fun q hq => ?_
  obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp hq
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  exact List.all_eq_true.mp (chunkOk_rows (List.getElem?_eq_getElem hi) (chunkOk_all hi)) q hq

/-- `live_arms` for every original request except ray `hard` on the second family. -/
theorem live_arms_except {a s : ℕ} (tile : (a,s)∈families) (v : ℕ)
    {q : RequestRay} (member : q∈TriplingMersenneSupport.paperRequests)
    (other : ¬ (q = hard ∧ (a, s) = (600250618, 452984832))) {t : ℕ}
    (address : parent q t=a+s*v)
    (alive : OneFamilyRetainedSource.live (source q t)) :
    ArmPaid (source q t) (a+s*v) :=
  rayOk_sound (List.all_eq_true.mp certified q member) tile other address alive

/-- `live_arms` for the four families other than `(600250618, 452984832)`. -/
theorem live_arms_off {a s : ℕ} (tile : (a,s)∈families) (off : (a, s) ≠ (600250618, 452984832))
    (v : ℕ) {q : RequestRay} (member : q∈TriplingMersenneSupport.paperRequests) {t : ℕ}
    (address : parent q t=a+s*v)
    (alive : OneFamilyRetainedSource.live (source q t)) :
    ArmPaid (source q t) (a+s*v) :=
  live_arms_except tile v member (fun h => off h.2) address alive

/-- The single residual: both arms are paid at every live source of ray `hard`. -/
def HardPaid : Prop :=
  ∀ t : ℕ, OneFamilyRetainedSource.live (source hard t) → ArmPaid (source hard t) (parent hard t)

/-- The requested `live_arms`, for all five families, given `HardPaid`. -/
theorem live_arms_of_hard (hp : HardPaid) {a s : ℕ} (tile : (a,s)∈families) (v : ℕ)
    {q : RequestRay} (member : q∈TriplingMersenneSupport.paperRequests) {t : ℕ}
    (address : parent q t=a+s*v)
    (alive : OneFamilyRetainedSource.live (source q t)) :
    ArmPaid (source q t) (a+s*v) := by
  by_cases h : q = hard ∧ (a, s) = (600250618, 452984832)
  · obtain ⟨rfl, hs⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs
    rw [← address]
    exact hp t alive
  · exact live_arms_except tile v member h address alive

theorem not_support_of_arms {a s : ℕ}
    (arms : ∀ v : ℕ, ∀ q ∈ TriplingMersenneSupport.paperRequests, ∀ t : ℕ, parent q t = a+s*v →
      OneFamilyRetainedSource.live (source q t) → ArmPaid (source q t) (a+s*v)) (v : ℕ) :
    ¬OneFamilySourceArmPayment.Support (a+s*v) := by
  rintro ⟨q, mem, t, -, eq, -, alive, -, -, -, -, -, -, -, noarm⟩
  exact noarm (arms v q mem t eq alive)

/-- `not_support` for the four families other than `(600250618, 452984832)`. -/
theorem not_support_off {a s : ℕ} (tile : (a,s)∈families) (off : (a, s) ≠ (600250618, 452984832))
    (v : ℕ) : ¬OneFamilySourceArmPayment.Support (a+s*v) :=
  not_support_of_arms (fun v _ mem _ eq alive => live_arms_off tile off v mem eq alive) v

/-- The requested `not_support`, for all five families, given `HardPaid`. -/
theorem not_support_of_hard (hp : HardPaid) {a s : ℕ} (tile : (a,s)∈families) (v : ℕ) :
    ¬OneFamilySourceArmPayment.Support (a+s*v) :=
  not_support_of_arms (fun v _ mem _ eq alive => live_arms_of_hard hp tile v mem eq alive) v

#print axioms live_arms_off
#print axioms not_support_off
#print axioms live_arms_of_hard
#print axioms not_support_of_hard
end CollatzConjecture.OneFamilyRetainedArmContacts
