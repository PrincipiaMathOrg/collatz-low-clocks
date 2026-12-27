import Collatz.Community.Ledger.MixedPhaseSixDirect
import Collatz.Community.Ledger.PhaseSixAdaptiveCertificate

namespace CollatzConjecture.MixedPhaseSixJoint

open Function Finset TriplingNineStackedThree
open MixedThreeHelperRank (R Discount Bundle)
open MixedPhaseSixOrbit (v)
open MixedPhaseSixContacts (exponent sourceParameter cell)
open MixedPhaseSixWide (source donor Wide)
open MixedPhaseSixDirect (mersenne_contact)
open ExactGateIndependentCriterion (frontier Obligation)
open ExactEvenGateCriterion (accepts)
open PhaseSixDirectReplay (mersenneTest terminalTest replay)
open private shape from Collatz.Community.Ledger.MixedPhaseSixWide
open private run_eq odd_power from Collatz.Community.Ledger.MixedPhaseSixDirect
open private label transport from Collatz.Community.Ledger.MixedPhaseSixOrbit
open private Paid314 from Collatz.Community.Ledger.MixedHeightThreeRank

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

def terminalTestAt (r width b : ℕ) : Prop :=
  let v := 2^r*(b+2^width)
  replay (r+width+4) (16*v-17) 1 = replay (r+width) (27*v-17) 27

theorem terminal_contact {r width zFull : ℕ} (wpos : 1 ≤ width) (large : 2^width ≤ zFull)
    (hit : terminalTestAt r width (zFull % 2^width)) :
    shortcutStep^[r+width+4] (16*(2^r*zFull)-17) =
      shortcutStep^[r+width] (27*(2^r*zFull)-17) := by
  let z := zFull % 2^width
  let q := zFull / 2^width - 1
  let base := 2^r*(z+2^width)
  have positive : 1 ≤ zFull / 2^width :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using large)
  have split : zFull = (2^width+z) + 2^width*q := by
    have eq := Nat.mod_add_div zFull (2^width)
    have tail : zFull / 2^width = 1+q := by dsimp [q]; omega
    rw [tail, Nat.mul_add, Nat.mul_one] at eq
    change z + (2^width + 2^width*q) = zFull at eq
    omega
  have bs : 2 ≤ base := calc
    (2:ℕ) = 2^1 := by decide
    _ ≤ 2^width := Nat.pow_le_pow_right (by decide) wpos
    _ ≤ z+2^width := by omega
    _ ≤ base := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have lo : 16*(2^r*zFull)-17 = (16*base-17) + 2^(r+width+4)*(1*q) := by
    have e : 16*(2^r*zFull) = 16*base+2^(r+width+4)*q := by
      rw [show r+width+4=r+(width+4) by omega, pow_add, pow_add (2:ℕ) width 4]
      unfold base
      calc
        _ = 16*(2^r*((2^width+z)+2^width*q)) := congrArg (fun x : ℕ => 16*(2^r*x)) split
        _ = _ := by norm_num; ring
    rw [e, Nat.one_mul]
    omega
  have hi : 27*(2^r*zFull)-17 = (27*base-17) + 2^(r+width)*(27*q) := by
    have e : 27*(2^r*zFull) = 27*base+2^(r+width)*(27*q) := by
      rw [pow_add]
      unfold base
      calc
        _ = 27*(2^r*((2^width+z)+2^width*q)) := congrArg (fun x : ℕ => 27*(2^r*x)) split
        _ = _ := by ring
    rw [e]
    omega
  rw [lo, hi]
  exact (by
    simpa only [run_eq] using
      PhaseSixDirectReplay.contact_from_replay (show terminalTestAt r width z from hit) q)

def Contact (k width s u : ℕ) : Prop :=
  let a := exponent s
  let g := (a-9)/11
  let r := (a-9)%11
  u%2=1 ∧ mersenneTest k ((3^(a-9)*u)%2^k) ∧
    terminalTestAt r width ((3^(7*g+3)*u)%2^width)

/-- The only comparison used is the physical donor at the same phase. -/
theorem of_donor {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k width : ℕ} (kpos : 1 ≤ k) (wpos : 1 ≤ width) (limit : width ≤ 23)
    (s u : ℕ) (pu : 0 < u) (test : Contact k width s u)
    (paid : P (donor (exponent s) u) ↔ P (9*donor (exponent s) u-1)) :
    P (source (exponent s) u) ↔ P (9*source (exponent s) u-1) := by
  let a := exponent s
  let g := (a-9)/11
  let r := (a-9)%11
  let w := 3^(a-9)*u
  let z := 3^(7*g+3)*u
  have big : 806 ≤ a := by unfold a exponent; omega
  have clock : a=11*g+9+r := by dsimp [g,r]; omega
  obtain ⟨odd,gap,tail⟩ := test
  have wo : w%2=1 := by rw [show w=3^(a-9)*u from rfl, Nat.mul_mod, odd_power, odd]
  have wp : 0 < w % 2^k := by
    have factor : (2:ℕ)^k=2*2^(k-1) := calc
      _ = 2^(1+(k-1)) := congrArg (fun n : ℕ => (2:ℕ)^n) (by omega)
      _ = _ := by rw [pow_add]; rfl
    have h := Nat.mod_add_div w (2^k)
    by_contra! zero
    have hzero : w%(2^k)=0 := by omega
    rw [hzero, Nat.zero_add, factor, Nat.mul_assoc] at h
    omega
  have zp : 2^width ≤ z := calc
    _ ≤ (3:ℕ)^width := Nat.pow_le_pow_left (by decide) _
    _ ≤ 3^(7*g+3) := Nat.pow_le_pow_right (by decide) (by dsimp [g]; omega)
    _ ≤ _ := Nat.le_mul_of_pos_right _ pu
  have sou : shortcutStep^[a] (source a u)=243*w-1 := by
    rw [MixedPhaseSixWide.source_lower (by omega) pu, show a-4=(a-9)+5 by omega, pow_add]
    apply congrArg (fun n : ℕ => n-1)
    unfold w
    norm_num
    ring
  have don := MixedPhaseSixWide.donor_upper (a:=a) (by omega) pu
  obtain ⟨dLower,bUpper⟩ := MixedPhaseSixWide.terminal clock pu
  have vz : v g r*u=2^r*z := by
    unfold v z
    rw [pow_add (3:ℕ) (7*g) 3, pow_mul (3:ℕ) 7 g]
    ring
  rw [vz] at dLower bUpper
  have l := label inv a (source a u)
  have h := label inv a (9*donor a u-1)
  rw [sou] at l
  rw [don] at h
  have d := label inv (11*g+5) (donor a u)
  have b := label inv (11*g+9) (9*source a u-1)
  rw [dLower] at d
  rw [bUpper] at b
  exact l.trans ((transport inv (mersenne_contact wp gap)).trans
    (h.symm.trans (paid.symm.trans (d.trans
      ((transport inv (terminal_contact wpos zp tail)).trans b.symm)))))

theorem family {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {k width : ℕ} (kpos : 1 ≤ k) (wpos : 1 ≤ width) (limit : width ≤ 23)
    (s u : ℕ) (pu : 0 < u) (unit : u%9=1) (test : Contact k width s u)
    (below : TriplingAgreementBelowWith R P (source (exponent s) u)) :
    P (source (exponent s) u) ↔ P (9*source (exponent s) u-1) := by
  obtain ⟨pos,res,dom,cheaper,rank⟩ := MixedPhaseSixDirect.rank_receipt s u pu unit
  exact of_donor inv kpos wpos limit s u pu test
    (below _ pos res (by rw [rank]; exact dom.trans_lt cheaper))

def Covered (B : ℕ) : Prop :=
  MixedPhaseSixDirect.Covered B ∨
    ∃ s u : ℕ, 0 < u ∧ u%9=1 ∧ Contact 21 21 s u ∧ source (exponent s) u=B

def freshCofactor : ℕ := 2^286+167169
def freshSource : ℕ := source (exponent 0) freshCofactor

private theorem fresh_unit : freshCofactor%9=1 := by decide +kernel
private theorem fresh_odd : freshCofactor%2=1 := by decide +kernel

theorem fresh_contact : Contact 21 21 0 freshCofactor := by
  change freshCofactor%2=1 ∧ mersenneTest 21 ((3^797*freshCofactor)%2^21) ∧
    terminalTestAt 5 21 ((3^507*freshCofactor)%2^21)
  rw [show ((3:ℕ)^797*freshCofactor)%2^21=510099 by decide +kernel,
    show ((3:ℕ)^507*freshCofactor)%2^21=1707835 by decide +kernel]
  exact ⟨fresh_odd,PhaseSixAdaptiveCertificate.joint_witness_checks.1,
    PhaseSixAdaptiveCertificate.joint_witness_checks.2.1⟩

theorem fresh_old_rejected : ¬MixedPhaseSixDirect.Direct 0 freshCofactor := by
  intro test
  obtain ⟨_,_,hold⟩ := test
  change terminalTest 5 ((3^507*freshCofactor)%2^17) at hold
  rw [show ((3:ℕ)^507*freshCofactor)%2^17=1707835%2^17 by decide +kernel] at hold
  exact PhaseSixAdaptiveCertificate.joint_witness_checks.2.2 hold

private theorem no_larger_exponent : ¬(2:ℕ)^807 ∣ freshSource+12 := by
  have eq : freshSource+12=2^806*freshCofactor := by
    unfold freshSource
    exact shape (by decide +kernel) (by decide +kernel)
  rw [eq, show (2:ℕ)^807=2^806*2 by rfl]
  rintro ⟨m,hm⟩
  rw [Nat.mul_assoc] at hm
  have even := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 806) hm
  have := fresh_odd
  omega

private theorem only_exponent {s u : ℕ} (pos : 0 < u)
    (matchSource : source (exponent s) u=freshSource) : s=0 := by
  by_contra nz
  have big : 807 ≤ exponent s := by unfold exponent; omega
  apply no_larger_exponent
  rw [←matchSource, shape (a:=exponent s) (by omega) pos]
  exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 big) u

theorem fresh_outside_direct : ¬MixedPhaseSixDirect.Covered freshSource := by
  rintro (wide | ⟨s,u,pos,_,contact,matchSource⟩)
  · obtain ⟨i,t,u,pos,_,eq⟩ := wide
    have seed : 1 ≤ (cell i).seed := by fin_cases i <;> decide +kernel
    have zero := only_exponent pos eq
    unfold sourceParameter at zero
    omega
  · obtain rfl := only_exponent pos matchSource
    have sh := shape (a:=exponent 0) (u:=u) (by decide +kernel) pos
    have canonical := shape (a:=exponent 0) (u:=freshCofactor)
      (by decide +kernel) (by decide +kernel)
    rw [matchSource] at sh
    change freshSource+12=2^(exponent 0)*freshCofactor at canonical
    obtain rfl := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos (exponent 0)) (sh.symm.trans canonical)
    exact fresh_old_rejected contact

theorem fresh_witness :
    Covered freshSource ∧ ¬MixedPhaseSixDirect.Covered freshSource ∧
      (∀ k, freshSource=244+288*k → ¬2^19 ∣ 56+72*k) ∧ ¬Bundle freshSource ∧
      accepts freshSource=false ∧ ¬HeightThreeTernaryTrade.Bought freshSource ∧
      (frontier freshSource).Nonempty := by
  exact ⟨Or.inr ⟨0,freshCofactor,by decide +kernel,fresh_unit,fresh_contact,rfl⟩,
    fresh_outside_direct,
    MixedPhaseSixDirect.range_open 0 freshCofactor fresh_unit fresh_odd
      (by decide +kernel) (by decide +kernel)⟩

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Bundle (244+288*k) →
    ¬Covered (244+288*k) → TriplingAgreementBelowWith R P (244+288*k) →
    Obligation P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) → Obligation P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) → Obligation P (82+288*h))

theorem strengthens {P : ℕ→Prop} (old : MixedPhaseSixDirect.Remaining P) : Remaining P :=
  ⟨fun k high no ternary bundle missing => old.1 k high no ternary bundle
      (fun existed => missing (Or.inl existed)),old.2.1,old.2.2⟩

private theorem covered_payment {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B : ℕ} (covered : Covered B) (below : TriplingAgreementBelowWith R P B) :
    P B ↔ P (9*B-1) := by
  rcases covered with old | ⟨s,u,pos,unit,c,eq⟩
  · rcases old with wide | ⟨s,u,pos,unit,c,eq⟩
    · obtain ⟨i,t,u,pos,unit,eq⟩ := wide
      rw [←eq] at below ⊢
      exact MixedPhaseSixWide.family inv i t u pos unit below
    · rw [←eq] at below ⊢
      exact MixedPhaseSixDirect.family inv s u pos unit c below
  · rw [←eq] at below ⊢
    exact family inv (by decide) (by decide) (by decide) s u pos unit c below

theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  constructor
  · exact fun all => strengthens ((MixedPhaseSixDirect.criterion inv).mp all)
  intro ⟨p224,p303,p314⟩
  apply (MixedThreeHelperRank.criterion inv).mpr
  have discharge {B : ℕ} (bot : Bottom B)
      (next : ¬accepts B → TriplingAgreementBelowWith R P B → Obligation P B)
      (below : TriplingAgreementBelowWith R P B) : P B ↔ P (9*B-1) := by
    by_cases yes : accepts B=true
    · exact ExactGateTypedCriterion.paid inv bot yes below
    have rest := next yes below
    by_cases disc : Discount B
    · exact rest.1 disc
    exact IndependentParentFrontier.bottom ExactGateIndependentCriterion.refines inv bot
      (MixedThreeHelperRank.below_at_unchanged disc below) (rest.2 disc)
  refine ⟨?_,fun i h _ => discharge (Or.inr (Or.inl (by omega))) (p303 i h),
    fun h g _ => discharge (Or.inr (Or.inr (by omega))) (p314 h g)⟩
  intro k high _ tb mix below
  by_cases covered : Covered (244+288*k)
  · exact covered_payment inv covered below
  exact discharge (Or.inl (by omega)) (fun no => p224 k high no tb mix covered) below

#print axioms terminal_contact
#print axioms family
#print axioms fresh_contact
#print axioms fresh_old_rejected
#print axioms fresh_witness
#print axioms criterion

end CollatzConjecture.MixedPhaseSixJoint
