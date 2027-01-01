import Collatz.Community.Ledger.OriginalEarlyPairMeetingWord

/-! # The lower forward floor before every prescribed ordinary meeting

The first four shortcut steps attain the minimum homogeneous factor 3/16.
Both return laps and both starting words preserve this floor. After the
meeting the live row-zero source supplies the upper arm's stronger floor.
-/
namespace CollatzConjecture.OriginalEarlyPairForwardFloor
open Function FullHorizonOccupancy
open OriginalRowZeroInheritedCallback (rowSource)
open OriginalRowZeroPrimitiveChains (RowLive)
open OriginalSinglePairReduction (upper)
open OriginalSeparatedCycleBlocks (Parameters Certified)
open OriginalPrescribedMeetingClock (Physical)
open private inverse_class move coins oddSeed evenSeed from Collatz.Community.Ledger.OriginalPrescribedMeetingClock
open private line guard guard_sound source_checked from Collatz.Community.Ledger.OriginalRepeatingMeetingChart
open private bit from Collatz.Community.Ledger.OriginalRepeatingMeetingExact
open private raw_return dyadic_ten from Collatz.Community.Ledger.OriginalSeparatedCycleBlocks
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 900000
set_option exponentiation.threshold 1800

/-- A literal floor on the lower arm. It applies at every prefix clock. -/
def Floor (h Z : ℕ) := ∀ i≤h, 3*Z ≤ 16*T^[i] Z

def Word (h b : ℕ) := ∀ {Z : ℕ}, Z≡b [MOD 2^h] → Physical h Z ∧ Floor h Z

def Cylinder (h : ℕ) := ∃ b>0, b<2^h ∧ b%16=10 ∧ Word h b

private theorem guarded {h b Z : ℕ} (test : guard h b 3 16=true) (near : Z≡b [MOD 2^h]) : Floor h Z := by
  intro i early
  have rate:=guard_sound test i early
  rw [←slope_eq_of_modEq (near.of_dvd (pow_dvd_pow 2 early))] at rate
  apply Nat.le_of_mul_le_mul_left (c:=2^i) _ (by positivity)
  calc
    _ = (2^i*3)*Z := by ring
    _ ≤ (shortcutSlope i Z*16)*Z := Nat.mul_le_mul_right _ rate
    _ = 16*(shortcutSlope i Z*Z) := by ring
    _ ≤ 16*(2^i*T^[i] Z) := Nat.mul_le_mul_left 16 (shortcutSlope_mul_le_shortcutIterate i Z)
    _ = _ := by ring

private theorem initial {j b : ℕ} (pos : 0<b) (small : b<2^(j+1)) (phase : b%16=10)
    (test : guard (j+1+2) (rowSource b) 1 1=true) (lower : guard (j+1) b 3 16=true)
    (base : T^[j+1] b=T^[j+1] (upper b)) (slope : shortcutSlope (j+1) b=9*shortcutSlope (j+1) (upper b))
    (off : ¬T^[j] b≡T^[j] (upper b) [MOD 2]) : Cylinder (j+1) := by
  refine ⟨b,pos,small,phase,fun {Z} near=>⟨?_,guarded lower near⟩⟩
  let t:=Z/2^(j+1)
  have start : Z=b+2^(j+1)*t := line small near
  have companion : upper Z=upper b+2^(j+1)*(9*t) := by
    unfold upper
    rw [start,Nat.mul_add,show 9*(2^(j+1)*t)=2^(j+1)*(9*t) by ring]
    omega
  refine ⟨source_checked pos small near test,?_,?_⟩
  · rw [companion,start,shortcutIterate_add_pow,shortcutIterate_add_pow,base,slope];ring
  · change T^[j] Z≠T^[j] (upper Z)
    rw [companion,start]
    intro eqn
    exact off ((bit j b t).symm.trans (eqn ▸ bit j (upper b) (9*t)))

private theorem first_odd : Cylinder 275 := by apply initial (j:=274) (b:=oddSeed) <;> decide +kernel
private theorem first_even : Cylinder 276 := by apply initial (j:=275) (b:=evenSeed) <;> decide +kernel

private theorem from_center {f : Parameters} {lo up n b : ℕ} (cert : Certified f lo up)
    (base : f.Near n b) (test : guard n b 3 16=true) {Z : ℕ} (phase : f.Near n Z) : Floor n Z := by
  apply guarded test
  have cong : f.den*Z+f.intercept≡f.den*b+f.intercept [MOD 2^n] :=
    (Nat.modEq_zero_iff_dvd.mpr phase).trans (Nat.modEq_zero_iff_dvd.mpr base).symm
  exact Nat.ModEq.cancel_left_of_coprime (cert.binary_unit.pow_left n) (Nat.ModEq.add_right_cancel' f.intercept cong)

private theorem small_290 {Z : ℕ} (near : OriginalDisjointCycleTerminal.data.Near (290+4) Z) : Floor (290+4) Z := by
  exact from_center OriginalDisjointCycleTerminal.certified
    (b:=7486526941724109881468123067128937451951822707998538731371366223892147374099820873739066)
    (by unfold Parameters.Near Parameters.mass;decide +kernel) (by decide +kernel) near

private theorem small_328 {Z : ℕ} (near : OriginalTransientUpperCycleTerminal.data.Near (328+4) Z) : Floor (328+4) Z := by
  exact from_center OriginalTransientUpperCycleTerminal.certified
    (b:=2529214004320908253250269916177173442515435884029827353572183915310878585978432183784350498997627706)
    (by unfold Parameters.Near Parameters.mass;decide +kernel) (by decide +kernel) near

private theorem lift {f : Parameters} {lo up : ℕ} (cert : Certified f lo up)
    (lo4 : lo≤4) (up4 : up≤4)
    (deeper : ∀ {P Z : ℕ}, f.Edge P Z → f.Near 4 P → f.Near (f.period+4) Z)
    (fund : ∀ {Z : ℕ}, f.Near (f.period+4) Z → Floor (f.period+4) Z)
    {j b : ℕ} (room : 5≤j) (ten : b%16=10) (old : Word j b) :
    ∃ c>0,c<2^(f.period+j) ∧ c%16=10 ∧ ∀ {Z : ℕ}, Z≡c [MOD 2^(f.period+j)] →
      ∃ P, f.Edge P Z ∧ f.Near 4 P ∧ P≡b [MOD 2^j] ∧ Physical (f.period+j) Z ∧ Floor (f.period+j) Z := by
  obtain ⟨c,small,select⟩:=inverse_class f j b
  have select' {Z : ℕ} (zphase : Z≡c [MOD 2^(f.period+j)]) :
      Z%16=10 ∧ ∃ P, f.Edge P Z ∧ f.Near 4 P ∧ P≡b [MOD 2^j] ∧ Physical (f.period+j) Z ∧ Floor (f.period+j) Z := by
    obtain ⟨P,edge,pbase⟩:=select zphase
    obtain ⟨prior,floor⟩:=old pbase
    have pten : P≡10 [MOD 16] := (pbase.of_dvd (pow_dvd_pow 2 (by omega : 4≤j))).trans ten
    have phase : f.Near 4 P := Nat.modEq_zero_iff_dvd.mp
      (((pten.mul_left f.den).add_right f.intercept).trans (Nat.modEq_zero_iff_dvd.mpr cert.binary_ten))
    have close:=deeper edge phase
    have zten:=dyadic_ten cert ((pow_dvd_pow 2 (Nat.le_add_left 4 f.period)).trans close)
    have price : Z≤P := by
      have smaller:=Nat.mul_le_mul_right Z cert.expands.le
      exact Nat.le_of_mul_le_mul_left (smaller.trans ((Nat.le_add_right ..).trans_eq edge)) (by positivity)
    have raw:=raw_return cert edge phase 4 up4
    have leading {s : ℕ} (enough : 4 ≤ s) :
        T^[f.period+s] Z=T^[s] P ∧ T^[f.period+s] (upper Z)=T^[s] (upper P) :=
      ⟨move (a:=id) (cert.lower edge phase) (lo4.trans enough),move (cert.upper_return edge phase) (up4.trans enough)⟩
    refine ⟨zten,P,edge,phase,pbase,⟨?_,?_,?_⟩,?_⟩
    · intro i hi
      by_cases before : i≤f.period+4+2
      · exact cert.raw_prefix close i before
      · rw [show i=(i-(f.period+4+2))+(f.period+4+2) by omega,iterate_add_apply,raw,←iterate_add_apply]
        exact (show rowSource Z≤rowSource P by unfold rowSource;omega).trans (prior.head _ (by omega))
    · rw [(leading (s:=j) (by omega)).1,(leading (s:=j) (by omega)).2,prior.meeting]
    · rw [show f.period+j-1=f.period+(j-1) by omega,(leading (s:=j-1) (by omega)).1,(leading (s:=j-1) (by omega)).2]
      exact prior.apart
    · intro i time
      by_cases before : i≤f.period+4
      · exact fund close i before
      · obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (by omega : f.period ≤ i)
        rw [(leading (s:=s) (by omega)).1]
        exact (Nat.mul_le_mul_left 3 price).trans (floor _ (by omega))
  have digits:=(select' (Z:=c) .rfl).1
  exact ⟨c,by omega,small,digits,fun near=>(select' near).2⟩

private theorem prepend (f : Parameters) {lo up : ℕ} (cert : Certified f lo up) (lo4 : lo≤4) (up4 : up≤4)
    (deeper : ∀ {P Z : ℕ}, f.Edge P Z → f.Near 4 P → f.Near (f.period+4) Z)
    (fund : ∀ {Z : ℕ}, f.Near (f.period+4) Z → Floor (f.period+4) Z)
    {j : ℕ} (room : 5≤j) (old : Cylinder j) : Cylinder (f.period+j) := by
  obtain ⟨b,_,_,ten,word⟩:=old
  obtain ⟨c,cp,small,dig,all⟩:=lift cert lo4 up4 deeper fund room ten word
  refine ⟨c,cp,small,dig,fun near=>?_⟩
  obtain ⟨_,_,_,_,ok,safe⟩:=all near
  exact ⟨ok,safe⟩

private theorem pump (d : ℕ) (step : ∀ {j}, 5≤j → Cylinder j → Cylinder (d+j)) {j : ℕ}
    (room : 5≤j) (old : Cylinder j) (k : ℕ) : Cylinder (d*k+j) := by
  induction k with
  | zero => simpa using old
  | succ k ih => rw [Nat.mul_succ,show d*k+d+j=d+(d*k+j) by omega];exact step (by omega) ih

/-- Every sufficiently large prescribed first clock has a live meeting
word whose lower forward iterates satisfy the literal floor. -/
theorem prescribed (r : ℕ) (late : 47219≤r) : Cylinder r := by
  let z:=275+(r-275)%2
  have start : Cylinder z := by
    rcases Nat.mod_two_eq_zero_or_one (r-275) with h|h
    · simpa [z,h] using first_odd
    · simpa [z,h] using first_even
  have low : 5≤z := by dsimp [z];omega
  obtain ⟨a,b,coins⟩:=coins (n:=(r-z)/2) (by dsimp [z];omega)
  have shape : 290*a+(328*b+z)=r := by dsimp only [z] at *;omega
  rw [←shape]
  apply pump 290 (fun hr => prepend _ OriginalDisjointCycleTerminal.certified (by decide) (by decide)
    (fun e p=>OriginalDisjointCycleChart.Edge.deeper e p) (fun ph=>small_290 ph) hr) (by omega)
  exact pump 328 (fun hr=>prepend _ OriginalTransientUpperCycleTerminal.certified (by decide) (by decide)
    (fun e p=>OriginalTransientUpperCycleChart.Edge.deeper e p) (fun ph=>small_328 ph) hr) low start b

/-- The same lower floor is available on the smaller end of the edge. -/
theorem word_pair {r : ℕ} (late : 47219≤r) :
    ∃ c>0,c<2^(328+r) ∧ ∀ {C : ℕ}, C≡c [MOD 2^(328+r)] →
      ∃ B, OriginalTransientUpperCycleTerminal.data.Edge B C ∧ OriginalTransientUpperCycleTerminal.data.Near 4 B ∧
        B%16=10 ∧ C%16=10 ∧ OriginalRelativeMeetingWindow.Prefix r B ∧
        OriginalRelativeMeetingWindow.Prefix (328+r) C ∧ Floor r B ∧ Floor (328+r) C := by
  obtain ⟨b,_,_,bt,word⟩:=prescribed r late
  obtain ⟨c,cp,small,ct,lifted⟩:=lift OriginalTransientUpperCycleTerminal.certified (by decide) (by decide)
    (fun e p=>OriginalTransientUpperCycleChart.Edge.deeper e p) (fun ph=>small_328 ph) (by omega : 5≤r) bt word
  refine ⟨c,cp,small,fun {C} near=>?_⟩
  obtain ⟨B,edge,phase,mem,pC,sc⟩:=lifted near
  have bten : B%16=10 := (mem.of_dvd (pow_dvd_pow 2 (by omega : 4≤r))).trans (show b≡10 [MOD 2^4] from bt)
  obtain ⟨pB,sb⟩:=word mem
  exact ⟨B,edge,phase,bten,(near.of_dvd (pow_dvd_pow 2 (by omega : 4≤328+r))).trans (show c≡10 [MOD 2^4] from ct),
    ⟨pB.head,pB.meeting,pB.apart⟩,⟨pC.head,pC.meeting,pC.apart⟩,sb,sc⟩

theorem forward_miss {r B : ℕ} (low : 154≤B) (phase : B%144=10) (live : RowLive B)
    (meeting : T^[r] B=T^[r] (upper B)) (before : Floor r B) :
    ResistantTwoBlockNative.forwardCheck B B=false := by
  rw [Bool.eq_false_iff]
  intro yes
  simp only [ResistantTwoBlockNative.forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq] at yes
  obtain ⟨i,time,pos,paid⟩:=yes
  by_cases e : i≤r
  · have := before i e;omega
  · obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le (by omega : r ≤ i)
    have later : T^[r+s] B=T^[r+s] (upper B) := by
      rw [Nat.add_comm r s,iterate_add_apply,iterate_add_apply,meeting]
    have high:=OriginalRowZeroInheritedCallback.upper_floor low phase live (by omega : r+s≤B.log2+1)
    rw [later] at paid
    unfold rowSource at high
    omega

#print axioms prescribed
#print axioms word_pair
#print axioms forward_miss
end CollatzConjecture.OriginalEarlyPairForwardFloor
