import Collatz.Community.Ledger.OriginalFourthUpperTowerBridge
import Collatz.Community.Ledger.OriginalTwoDonorInterval

/-! # Two original components funded by one ternary numerator

On the class 106 modulo 128, the same factorization of `8192*P+25`
provides an incoming tower on each arm. The two positive starting values
are related by `Y=128*L+127`. At height 51 the original sparse interval
pays for both components without a separate least-source comparison.
-/
namespace CollatzConjecture.OriginalFourthSharedTowerReduction

open Function
open OriginalFourthUpperTowerBridge (start top)
open OriginalSinglePairReduction (upper Q Invariant)
open OriginalParentReturnWords (Meet)
open OriginalTwoDonorInterval (Affordable)
open OriginalExpandingPairDescent (fee)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
open private signedFive_adaptive_odd_run from Collatz.Ledger.SignedFiveAdaptive
open private of_meet from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 10000
set_option exponentiation.threshold 1600

abbrev lowerStart (a u : ℕ) := start (a-8) u
abbrev upperStart (a u : ℕ) := start (a-1) u

private theorem common_line {b P z R M : ℕ} (phase : P%128=106)
    (factor : 3^b*(z+1)=8192*P+25) (atR : R%128=106) (range : R<128*3^b)
    (base : 3^b*(M+1)=8192*R+25) : ∃ t, P=R+(128*3^b)*t ∧ z=M+2^20*t := by
  have row : P ≡ R [MOD 128] := phase.trans atR.symm
  have tern : P ≡ R [MOD 3^b] := by
    apply Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 8192).pow_left b)
    apply Nat.ModEq.add_right_cancel' 25
    rw [←factor,←base]
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)).symm
  have both:=(Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 128 3).pow_right b)).mp ⟨row,tern⟩
  have rem : P%(128*3^b)=R := Eq.trans both (Nat.mod_eq_of_lt range)
  let t:=P/(128*3^b)
  have form : P=R+(128*3^b)*t := by simpa only [rem,t] using (Nat.mod_add_div P (128*3^b)).symm
  refine ⟨t,form,?_⟩
  have mass : 3^b*(z+1)=3^b*((M+2^20*t)+1) := calc
    _ = 8192*P+25 := factor
    _ = (8192*R+25)+3^b*(2^20*t) := by rw [form];ring
    _ = _ := by rw [←base];ring
  exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left (by positivity) mass)

/-- Actual 20-step itineraries from the eight-trit crest and seven-step
itineraries from the parent have the common endpoint `45260+59049*t`. -/
theorem lower_eight {P z : ℕ} (phase : P%128=106) (factor : 3^8*(z+1)=8192*P+25) :
    T^[20] z=T^[7] P := by
  obtain ⟨t,rfl,rfl⟩:=common_line (R:=643690) (M:=803704) phase factor (by decide) (by decide) (by decide +kernel)
  exact (lift_at (n:=20) (u:=1) (base:=45260) (slope:=59049) (by decide) (by decide +kernel) (by decide +kernel) t).trans
    (lift_at (n:=7) (u:=3^8) (by decide) (by decide +kernel) (by decide +kernel) t).symm

/-- A ninth available trit supplies a second, smaller lower crest. Its
actual common endpoint with the parent is `104309+177147*t`. -/
theorem lower_nine {P z : ℕ} (phase : P%128=106) (factor : 3^9*(z+1)=8192*P+25) :
    T^[20] z=T^[7] P := by
  obtain ⟨t,rfl,rfl⟩:=common_line (R:=1483498) (M:=617426) phase factor (by decide) (by decide) (by decide +kernel)
  exact (lift_at (n:=20) (u:=1) (base:=104309) (slope:=177147) (by decide) (by decide +kernel) (by decide +kernel) t).trans
    (lift_at (n:=7) (u:=3^9) (by decide) (by decide +kernel) (by decide +kernel) t).symm

private theorem cofactor {P a u : ℕ} (power : 8192*P+25=3^a*u) : 0<u := by
  by_contra! zero
  rw [show u=0 by omega,Nat.mul_zero] at power
  omega

private theorem lower_route {P a u b : ℕ} (depth : b ≤ a) (power : 8192*P+25=3^a*u)
    (tail : ∀ z : ℕ, 3^b*(z+1)=8192*P+25 → T^[20] z=T^[7] P) :
    T^[a-b+20] (start (a-b) u)=T^[7] P := by
  have pos:=cofactor power
  have topPos : 0<3^(a-b)*u := by positivity
  have fact : 3^b*(top (a-b) u+1)=8192*P+25 := by
    rw [top,Nat.sub_add_cancel (by omega : 1 ≤ 3^(a-b)*u),←Nat.mul_assoc,←pow_add,show b+(a-b)=a by omega,power]
  rw [Nat.add_comm (a-b) 20,iterate_add_apply]
  exact (congrArg (T^[20]) (signedFive_adaptive_odd_run (a-b) u pos)).trans (tail _ fact)

structure Contacts (P a u : ℕ) : Prop where
  lower_pos : 0<lowerStart a u
  upper_pos : 0<upperStart a u
  relation : upperStart a u=128*lowerStart a u+127
  lower : T^[a-8+20] (lowerStart a u)=T^[7] P
  upper_hit : T^[a-1+17] (upperStart a u)=T^[4] (upper P)

/-- The two physical tower starts and their actual ordinary meeting clocks. -/
theorem paired {P a u : ℕ} (phase : P%128=106) (depth : 8 ≤ a)
    (power : 8192*P+25=3^a*u) : Contacts P a u := by
  have big : 106 ≤ P := phase ▸ Nat.mod_le P 128
  have unit:=cofactor power
  have lower_pos : 0<lowerStart a u := by
    by_cases zero : a-8=0
    · have ah : a=8 := by omega
      rw [ah] at power
      norm_num at power
      dsimp only [lowerStart,start];rw [zero,pow_zero,Nat.one_mul];omega
    · have tall : 2 ≤ 2^(a-8) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 1 ≤ a-8)
      have room:=tall.trans (Nat.le_mul_of_pos_right (2^(a-8)) unit)
      dsimp only [lowerStart,start];omega
  have upperPower : 8192*P+25=3^((a-1)+1)*u := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)]
  obtain ⟨upper_pos,_,_,upper_hit,_⟩:=OriginalFourthUpperTowerBridge.bridge (by omega : P%16=10) upperPower
  have larger : 2^(a-1)*u=128*(2^(a-8)*u) := by
    rw [show a-1=7+(a-8) by omega,pow_add,Nat.mul_assoc];rfl
  have width : 0<2^(a-8)*u := by positivity
  have width' : 0<2^(a-1)*u := by positivity
  have relation : upperStart a u=128*lowerStart a u+127 := by dsimp only [upperStart,lowerStart,start];omega
  exact ⟨lower_pos,upper_pos,relation,lower_route depth power (fun _=>lower_eight phase),upper_hit⟩

theorem alternative {P a u : ℕ} (phase : P%128=106) (depth : 9 ≤ a)
    (power : 8192*P+25=3^a*u) : T^[a-9+20] (start (a-9) u)=T^[7] P :=
  lower_route depth power (fun _=>lower_nine phase)

/-- For every shortcut-invariant label, the original gate equals the
comparison of the two explicit starts. -/
theorem Contacts.gate_iff {P a u : ℕ} (h : Contacts P a u) {A : ℕ→Prop} (inv : Invariant A) :
    Q A P ↔ (A (lowerStart a u) ↔ A (upperStart a u)) := by
  have lo:=of_meet inv (show Meet (lowerStart a u) P from ⟨_,_,h.lower⟩)
  have hi:=of_meet inv (show Meet (upperStart a u) (upper P) from ⟨_,_,h.upper_hit⟩)
  change (A P ↔ A (upper P)) ↔ _
  constructor
  · intro gate;exact lo.trans (gate.trans hi.symm)
  · intro gate;exact lo.symm.trans (gate.trans hi)

/-- At height twenty-one both starting values are strictly below the parent. -/
theorem small {P a u : ℕ} (phase : P%128=106) (depth : 21 ≤ a)
    (power : 8192*P+25=3^a*u) : lowerStart a u<P ∧ upperStart a u<P := by
  have h:=paired phase (by omega) power
  have big : 106 ≤ P := phase ▸ Nat.mod_le P 128
  have one : 8192*P+25=3^((a-1)+1)*u := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have upper_price:=(OriginalFourthUpperTowerBridge.thresholds (by omega : 25 ≤ P) one).2.1 (by omega)
  have relation:=h.relation
  exact ⟨by change upperStart a u<P at upper_price;omega,upper_price⟩

/-- At height fifty-one each of the two explicit starts satisfies the paper price. -/
theorem prices {P a u : ℕ} (phase : P%128=106) (depth : 51 ≤ a)
    (power : 8192*P+25=3^a*u) : 196609*lowerStart a u ≤ P ∧ 196609*upperStart a u ≤ P := by
  have h:=paired phase (by omega) power
  have big : 106 ≤ P := phase ▸ Nat.mod_le P 128
  have one : 8192*P+25=3^((a-1)+1)*u := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have paid : 196609*upperStart a u ≤ P := (OriginalFourthUpperTowerBridge.thresholds (by omega : 25 ≤ P) one).2.2 (by omega)
  have relation:=h.relation
  exact ⟨by omega,paid⟩

/-- The original paper interval buys a representative in each ordinary component. -/
theorem affordable {P a u : ℕ} (phase : P%128=106) (depth : 51 ≤ a)
    (power : 8192*P+25=3^a*u) : Affordable P P ∧ Affordable P (upper P) := by
  have h:=paired phase (by omega) power
  obtain ⟨lo,hi⟩:=prices phase depth power
  exact ⟨⟨_,h.lower_pos,lo,⟨_,_,h.lower⟩⟩,⟨_,h.upper_pos,hi,⟨_,_,h.upper_hit⟩⟩⟩

/-- The actual original sparse rank discharges both components and their gate. -/
theorem callback {P a u : ℕ} (phase : P%128=106) (depth : 51 ≤ a) (power : 8192*P+25=3^a*u)
    (sparse : S P) {A : ℕ→Prop} (inv : Invariant A) (below : TriplingAgreementBelowWith V A P) :
    (A P ↔ A 1) ∧ (A (upper P) ↔ A 1) ∧ Q A P := by
  obtain ⟨l,r⟩:=affordable phase depth power
  have lower:=l.label sparse inv below
  have upperLabel:=r.label sparse inv below
  exact ⟨lower,upperLabel,lower.trans upperLabel.symm⟩

#print axioms paired
#print axioms alternative
#print axioms small
#print axioms prices
#print axioms affordable
#print axioms callback
end CollatzConjecture.OriginalFourthSharedTowerReduction
