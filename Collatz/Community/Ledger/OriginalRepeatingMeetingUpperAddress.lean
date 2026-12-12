import Collatz.Community.Ledger.OriginalRepeatingMeetingTariff
import Collatz.Community.Ledger.DeepMersenneMixedPurchase

/-! # The upper inverse test on deep repeated original pairs

For a fixed ordinary parity word the address and the tariff eventually
depend only on the rational center of the repeating chart. A single word
at that center with sufficient growth would force the historical test to
accept every sufficiently deep parent, uniformly over all chains.
-/
namespace CollatzConjecture.OriginalRepeatingMeetingUpperAddress

open OriginalRepeatingMeetingChart (period intercept)
open OriginalRepeatingMeetingChains (Run)
open OriginalSinglePairReduction (upper)
open TriplingPhysicalBitHorizonWords (odds offset Route route_iff itinerary)
open TriplingInverseWordFirstAddress (Address address_iff_source Good)
open TriplingFullHorizonResidual (Residual4)
open private D mass run_mass from Collatz.Community.Ledger.OriginalRepeatingMeetingTariff
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 1600

abbrev fee : ℕ := 196609
abbrev denominator : ℕ := 3^200-2^312
abbrev numerator : ℕ := 9*intercept+denominator

/-- Address of the upper center, whose signed value is minus the ratio
of the displayed numerator and denominator. -/
def CenterAddress (w : List Bool) : Prop :=
  3^(odds w) ∣ 2^w.length*numerator+denominator*offset w

def Paid (w : List Bool) (P : ℕ) : Prop :=
  ∃ y, 0 < y ∧ fee*y ≤ P ∧ Route w y (upper P)

private theorem upper_mass {k P Z : ℕ} (r : Run k P Z) :
    3^(200*k+2) ∣ denominator*upper P+numerator := by
  have eqn:=run_mass r
  have total : 3^(200*k) ∣ 2^(period*k)*mass P := ⟨_,eqn.symm⟩
  have div := ((by decide : Nat.Coprime 3 2).pow (200*k) (period*k)).dvd_of_dvd_mul_left total
  obtain ⟨v,form⟩:=div
  have large:=OriginalRepeatingMeetingResidual.large r.first.1.1
  have up : upper P+1=9*P := by unfold upper;omega
  have scaled : denominator*(upper P+1)=denominator*(9*P) := congrArg _ up
  have sum : denominator*upper P+numerator=9*mass P := by
    dsimp only [numerator,mass,D,denominator] at *
    rw [Nat.mul_add,Nat.mul_one] at scaled
    linear_combination scaled
  refine ⟨v,?_⟩
  rw [sum,form,pow_add]
  ring

private theorem center_iff {P : ℕ} (w : List Bool)
    (near : 3^(odds w) ∣ denominator*upper P+numerator) :
    CenterAddress w ↔ Address w (upper P) := by
  let M:=3^(odds w)
  let A:=2^w.length
  have atX : denominator*(A*upper P)+A*numerator ≡ 0 [MOD M] := by
    have mul:=Nat.modEq_zero_iff_dvd.mpr (near.mul_left A)
    convert mul using 1; ring
  have atOffset : CenterAddress w ↔
      denominator*offset w+A*numerator ≡ 0 [MOD M] := by
    unfold CenterAddress
    rw [Nat.modEq_zero_iff_dvd,Nat.add_comm]
  have cop : M.Coprime denominator := (by decide +kernel : Nat.Coprime 3 denominator).pow_left _
  constructor
  · intro given
    exact Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' (A*numerator)
      (atX.trans ((atOffset.mp given).symm)))
  · intro addr
    have same : denominator*(A*upper P) ≡ denominator*offset w [MOD M] := addr.mul_left _
    exact atOffset.mpr ((same.add_right (A*numerator)).symm.trans atX)

/-- After exactly the available ternary digits are taken into account,
the center determines whether the word has a positive ordinary source. -/
theorem source_iff {k P Z : ℕ} (r : Run k P Z) (w : List Bool) (room : odds w ≤ 200*k+2) :
    (∃ y, 0 < y ∧ Route w y (upper P)) ↔ CenterAddress w := by
  have large:=OriginalRepeatingMeetingResidual.large r.first.1.1
  have pos : 0 < upper P := by unfold upper;omega
  exact (address_iff_source w pos).symm.trans
    (center_iff w ((pow_dvd_pow 3 room).trans (upper_mass r))).symm

private theorem pays {w : List Bool} {P y : ℕ}
    (growth : Good (9*fee) w) (path : Route w y (upper P)) : fee*y ≤ P := by
  have move:=(route_iff w y (upper P)).mp path
  have yr : 3^(odds w)*y ≤ 2^w.length*upper P := by omega
  have up : upper P ≤ 9*P := Nat.sub_le .. 
  change 9*fee*2^w.length ≤ 3^(odds w) at growth
  apply Nat.le_of_mul_le_mul_left (c:=9*2^w.length) _ (by positivity)
  calc
    _ = (9*fee*2^w.length)*y := by ring
    _ ≤ 2^w.length*upper P := (Nat.mul_le_mul_right y growth).trans yr
    _ ≤ 2^w.length*(9*P) := Nat.mul_le_mul_left _ up
    _ = _ := by ring

private theorem growth_of_paid {w : List Bool} {P : ℕ} (large : fee*(2^w.length+offset w) < P)
    (paid : Paid w P) : Good (9*fee) w := by
  obtain ⟨y,_,small,path⟩:=paid
  let A:=2^w.length
  let G:=3^(odds w)
  have pos : 0 < P := (Nat.zero_le _).trans_lt large
  have up : upper P+1=9*P := by unfold upper;omega
  have hit : A*upper P=G*y+offset w := (route_iff ..).mp path
  have bound : (9*fee*A)*P ≤ G*P+fee*(A+offset w) := calc
    _ = fee*(A*(upper P+1)) := by rw [up];ring
    _ = G*(fee*y)+fee*(A+offset w) := by rw [Nat.mul_add,Nat.mul_one,hit];ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left G small) _
  change 9*fee*A ≤ G
  by_contra! short
  have lower:=Nat.mul_le_mul_right P (show G+1 ≤ 9*fee*A from short)
  rw [Nat.add_mul,Nat.one_mul] at lower
  change fee*(A+offset w)<P at large
  omega

/-- A fixed word buys the original upper endpoint at every sufficiently
large, sufficiently deep parent precisely under these two arithmetic tests. -/
theorem paid_iff {k P Z : ℕ} (r : Run k P Z) (w : List Bool)
    (room : odds w ≤ 200*k+2) (large : fee*(2^w.length+offset w) < P) :
    Paid w P ↔ CenterAddress w ∧ Good (9*fee) w := by
  constructor
  · intro paid
    have rate:=growth_of_paid large paid
    obtain ⟨y,yp,_,path⟩:=paid
    exact ⟨(source_iff r w room).mp ⟨y,yp,path⟩,rate⟩
  · rintro ⟨addr,rate⟩
    obtain ⟨y,yp,path⟩:=(source_iff r w room).mpr addr
    exact ⟨y,yp,pays rate path,path⟩

private theorem word_bound (w : List Bool) : 2^w.length+offset w ≤ 3^w.length := by
  induction w with
  | nil => decide
  | cons b w ih =>
    have used := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ))
      (TriplingPhysicalBitHorizonWords.odds_le w)
    cases b <;> simp only [List.length_cons,pow_succ,offset] <;> omega

/-- Every word within this growing depth window is decided simultaneously,
including words selected after inspecting the individual parent. -/
theorem window {k P Z : ℕ} (r : Run k P Z) (deep : 4 ≤ k) (w : List Bool)
    (time : w.length+12 ≤ 196*k) : Paid w P ↔ CenterAddress w ∧ Good (9*fee) w := by
  have width : 2^(period*k) ≤ P := (Nat.le_log2
    (by have := OriginalRepeatingMeetingResidual.large r.first.1.1;omega)).mp
    (OriginalRepeatingMeetingTariff.inside r deep)
  have growth := Nat.pow_le_pow_left (by decide +kernel : 3^196 ≤ (2:ℕ)^period) k
  rw [←pow_mul,←pow_mul] at growth
  have bound : fee*(2^w.length+offset w) < P := calc
    _ ≤ fee*3^w.length := Nat.mul_le_mul_left _ (word_bound w)
    _ < 3^12*3^w.length := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = 3^(w.length+12) := by rw [pow_add,Nat.mul_comm]
    _ ≤ 3^(196*k) := Nat.pow_le_pow_right (by decide) time
    _ ≤ P := growth.trans width
  exact paid_iff r w ((TriplingPhysicalBitHorizonWords.odds_le w).trans (by omega)) bound

/-- Every finite list of upper inverse words stabilizes on all deep
parents. Its entries are decided by the same rational-center tests. -/
theorem registry (words : List (List Bool)) : ∃ K, ∀ {k P Z : ℕ}, K ≤ k → Run k P Z →
    ∀ w ∈ words, Paid w P ↔ CenterAddress w ∧ Good (9*fee) w := by
  induction words with
  | nil => exact ⟨0,by simp⟩
  | cons w ws ih =>
    obtain ⟨b,tail⟩:=ih
    let limit:=fee*(2^w.length+offset w)
    refine ⟨max b (4+odds w+limit),?_⟩
    intro k P Z scale run v member
    rcases List.mem_cons.mp member with rfl|later
    · have needed:=(le_max_right b (4+odds v+limit)).trans scale
      have length:=(OriginalRepeatingMeetingTariff.inside run (by omega)).trans (Nat.log2_le_self P)
      have fit : k ≤ period*k := Nat.le_mul_of_pos_left _ (by decide)
      exact paid_iff run v (by omega) (by change limit<P;omega)
    · exact tail ((le_max_left ..).trans scale) run v later

/-- A qualifying word is precisely one that pays on arbitrarily deep
realized chains. -/
theorem recurrent_iff (w : List Bool) :
    (∀ H : ℕ, ∃ k P Z, H ≤ k ∧ Run k P Z ∧ Paid w P) ↔ CenterAddress w ∧ Good (9*fee) w := by
  obtain ⟨K,rule⟩:=registry [w]
  have member : w∈[w] := by simp
  constructor
  · intro occurs
    obtain ⟨k,P,Z,deep,run,paid⟩:=occurs K
    exact (rule deep run w member).mp paid
  · intro admissible H
    let k:=max K H
    obtain ⟨P,Z,_,run,_⟩:=OriginalRepeatingMeetingChains.cofinal k 2 10 H (by decide) (by decide)
    exact ⟨k,P,Z,le_max_right ..,run,(rule (le_max_left ..) run w member).mpr admissible⟩

/-- One qualifying center word rules out the fourth residual at every
deep parent. The explicit depth bound covers both its address and clock. -/
theorem forces_acceptance {w : List Bool} (addr : CenterAddress w) (rate : Good (9*fee) w)
    {k P Z : ℕ} (r : Run k P Z) (deep : 4 ≤ k) (clock : w.length ≤ period*k)
    (room : odds w ≤ 200*k+2) : ¬Residual4 P := by
  obtain ⟨y,yp,path⟩:=(source_iff r w room).mpr addr
  intro residual
  have outside:=OriginalRepeatingMeetingTariff.residual_upper r deep residual yp
    (pays rate path) (itinerary path).1
  exact (Nat.not_lt_of_ge ((clock.trans (OriginalRepeatingMeetingTariff.inside r deep)).trans
    (Nat.le_succ _))) outside

#print axioms source_iff
#print axioms paid_iff
#print axioms window
#print axioms registry
#print axioms recurrent_iff
#print axioms forces_acceptance
end CollatzConjecture.OriginalRepeatingMeetingUpperAddress
