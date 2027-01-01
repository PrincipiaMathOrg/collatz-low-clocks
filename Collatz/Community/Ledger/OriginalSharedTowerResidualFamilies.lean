import Collatz.Community.Ledger.OriginalSharedTowerInputs
import Collatz.Community.Ledger.OriginalFourthSharedTowerReduction
import Collatz.Community.Ledger.OriginalFourthUpperCompulsoryDonor

/-! # Two ordinary tower representatives on cofinal actual fourth-residual parents

At exact height 23 both representatives are strictly smaller than the
parent. The original ordinary orbits meet if and only if the two smaller
ordinary orbits meet. On these same parents the entire original binary
observation square is strictly separated. At exact height 18 the upper
representative is the unique small start under the specified excursion cap.
-/
namespace CollatzConjecture.OriginalSharedTowerResidualFamilies

open Function
open OriginalSinglePairReduction (upper Invariant Q)
open OriginalParentReturnWords (Meet)
open OriginalSharedTowerInputs (Physical)
open OriginalFourthSharedTowerReduction (Contacts lowerStart upperStart)
open OriginalTransientShortPath (Transient SeedFree)
open OriginalSeparatedRunHeights (Bounded)
open TriplingFullHorizonResidual (Residual4)
open TriplingMersenneSupport (S)
open WidePaidDiophantine (CZRational23)
open private sym trans from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 1600

/-- Both directions allow independent clocks on every ordinary orbit. -/
theorem meeting_iff {P a u : ℕ} (h : Contacts P a u) :
    Meet P (upper P) ↔ Meet (lowerStart a u) (upperStart a u) := by
  have lo : Meet (lowerStart a u) P := ⟨_,_,h.lower⟩
  have hi : Meet (upperStart a u) (upper P) := ⟨_,_,h.upper_hit⟩
  exact ⟨fun m=>trans lo (trans m (sym hi)),fun m=>trans (sym lo) (trans m hi)⟩

/-- The exact ternary height, literal fourth residual and ordinary contacts
are certified at the same parent. -/
structure Site (P a u : ℕ) : Prop where
  physical : Physical P
  residual : Residual4 P
  power : 8192*P+25=3^a*u
  exact_height : ¬3^(a+1)∣8192*P+25
  contacts : Contacts P a u

theorem Site.sparse {P a u : ℕ} (h : Site P a u) : S P := h.physical.sparse

theorem Site.separated {P a u : ℕ} (h : Site P a u) {i j : ℕ}
    (ti : i≤P.log2+1) (tj : j≤P.log2+1) : T^[i] P<T^[j] (upper P) :=
  h.physical.separated ti tj

theorem Site.meeting {P a u : ℕ} (h : Site P a u) :
    Meet P (upper P) ↔ Meet (lowerStart a u) (upperStart a u) := meeting_iff h.contacts

theorem Site.callback {P a u : ℕ} (h : Site P a u) {I : ℕ→Prop} (inv : Invariant I) :
    Q I P ↔ (I (lowerStart a u) ↔ I (upperStart a u)) := h.contacts.gate_iff inv

private theorem site_of_address {P c a : ℕ} (physical : Physical P) (res : Residual4 P)
    (address : P ≡ c [MOD 3^(a+1)]) (deep : 8≤a)
    (yes : 3^a∣8192*c+25) (no : ¬3^(a+1)∣8192*c+25) : ∃ u, Site P a u := by
  have congr:=((address.mul_left 8192).add_right 25)
  have factor : 3^a∣8192*P+25 := Nat.modEq_zero_iff_dvd.mp
    ((congr.of_dvd (pow_dvd_pow 3 (by omega : a≤a+1))).trans (Nat.modEq_zero_iff_dvd.mpr yes))
  obtain ⟨u,power⟩:=factor
  exact ⟨u,physical,res,power,fun bigger=>no (Nat.modEq_zero_iff_dvd.mp
    (congr.symm.trans (Nat.modEq_zero_iff_dvd.mpr bigger))),
    OriginalFourthSharedTowerReduction.paired physical.binary deep power⟩

abbrev center23 : ℕ := 7849095598

theorem transient23 : Transient (9*center23-1) :=
  OriginalTransientShortPath.transient_of_reaches_one (by decide) (j:=171) (by decide +kernel)

private theorem seed_tree : OriginalSeedClearanceTree.tree 44912 60506433 140 16 0 1 0 1=true :=
  by decide +kernel

/-- A first-drop certificate and strong induction bound all later iterates
of every positive seed affordable at the height-23 center. -/
theorem seed_bound {z : ℕ} (small : z≤44912) (j : ℕ) : T^[j] z≤60506432 :=
  Nat.le_of_lt_succ (OriginalSeedClearanceTree.bounded (by decide) seed_tree small j)

theorem seed_free23 : SeedFree (9*center23-1) := by
  intro z j _ price
  change 8*196609*z≤70641860381 at price
  exact ((seed_bound (by omega : z≤44912) j).trans_lt (by decide : 60506432<9*center23-1)).ne

/-- Arbitrarily large actual sparse fourth-residual parents admit a true
strict reduction of ordinary meeting to two positive, smaller labels.
`Site.separated` covers both independently chosen clocks up to the
parent's own bit length. -/
theorem cofinal_twenty_three (cz : CZRational23) (L : ℕ) :
    ∃ P>L, ∃ u, P ≡ center23 [MOD 3^24] ∧ Site P 23 u ∧
      lowerStart 23 u<P ∧ upperStart 23 u<P ∧
      (Meet P (upper P) ↔ Meet (lowerStart 23 u) (upperStart 23 u)) := by
  obtain ⟨P,big,⟨physical,near⟩,res⟩:=
    OriginalSharedTowerInputs.residual_at cz (a:=center23) (by decide) transient23 seed_free23 24 L
  obtain ⟨u,site⟩:=site_of_address (a:=23) physical res near (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨lo,hi⟩:=OriginalFourthSharedTowerReduction.small physical.binary (by decide) site.power
  exact ⟨P,big,u,near,site,lo,hi,site.meeting⟩

private theorem named {t u : ℕ}
    (power : 8192*OriginalFourthUpperCompulsoryDonor.parent t+25=3^18*u) :
    upperStart 18 u=OriginalFourthUpperCompulsoryDonor.donor t := by
  have affiliate:=(OriginalFourthUpperCompulsoryDonor.prices t).2.2.1
  change 387420489*OriginalFourthUpperCompulsoryDonor.donor t+384143689=
    1073741824*OriginalFourthUpperCompulsoryDonor.parent t at affiliate
  change 8192*OriginalFourthUpperCompulsoryDonor.parent t+25=387420489*u at power
  have times : 387420489*(OriginalFourthUpperCompulsoryDonor.donor t+1)=387420489*(131072*u) := calc
    _ = (387420489*OriginalFourthUpperCompulsoryDonor.donor t+384143689)+3276800 := by ring
    _ = 1073741824*OriginalFourthUpperCompulsoryDonor.parent t+3276800 := congrArg (·+3276800) affiliate
    _ = 131072*(8192*OriginalFourthUpperCompulsoryDonor.parent t+25) := by ring
    _ = _ := by rw [power];ring
  have plus:=Nat.eq_of_mul_eq_mul_left (by decide : 0<387420489) times
  change 131072*u-1=OriginalFourthUpperCompulsoryDonor.donor t
  rw [←plus,Nat.add_sub_cancel]

private theorem less_parent {P x y : ℕ} (shape : y=128*x+127) (bound : y<4*P-1) : x<P := by omega

/-- On the old center's residual family, the shared upper representative
is exactly the compulsory donor. Its incoming clock is unrestricted in
the uniqueness statement; each qualifying contact uses clock 34 and
the fourth upper iterate. -/
theorem cofinal_eighteen (cz : CZRational23) (L : ℕ) :
    ∃ P>L, ∃ u, P ≡ OriginalSharedTowerInputs.center [MOD 3^80] ∧ Site P 18 u ∧
      lowerStart 18 u<P ∧ P<upperStart 18 u ∧ upperStart 18 u<4*P-1 ∧
      (∀ {z j s : ℕ}, z<4*P-1 → Bounded z j (512*upper P) → s≤4 →
        (T^[j] z=T^[s] (upper P) ↔ z=upperStart 18 u ∧ s=4 ∧ j=34)) := by
  obtain ⟨P,big,⟨physical,near⟩,res⟩:=OriginalSharedTowerInputs.residual cz 80 L
  obtain ⟨u,site⟩:=site_of_address (a:=18) physical res (near.of_dvd (pow_dvd_pow 3 (by decide : 19≤80)))
    (by decide) (by decide +kernel) (by decide +kernel)
  have binary : P%16=10 := Eq.trans
    ((show P ≡ 106 [MOD 128] from physical.binary).of_dvd (by decide : 16∣128)) (by decide)
  obtain ⟨t,repr⟩:=OriginalFourthUpperCompulsoryDonor.of_address binary near
  have name : upperStart 18 u=OriginalFourthUpperCompulsoryDonor.donor t :=
    named (by rw [←repr];exact site.power)
  have rates:=OriginalFourthUpperCompulsoryDonor.prices t
  have first : P<upperStart 18 u := by rw [repr,name];exact rates.1
  have last : upperStart 18 u<4*P-1 := by rw [name,repr];exact rates.2.1
  refine ⟨P,big,u,near,site,less_parent site.contacts.relation last,first,last,?_⟩
  intro z j s sm cap scope
  rw [repr] at sm cap ⊢
  rw [name]
  exact OriginalFourthUpperCompulsoryDonor.unique sm cap scope

#print axioms meeting_iff
#print axioms seed_bound
#print axioms cofinal_twenty_three
#print axioms cofinal_eighteen
end CollatzConjecture.OriginalSharedTowerResidualFamilies
