import Collatz.Community.Ledger.MixedPhaseSixWide
import Collatz.Community.Ledger.PhaseSixDirectReplay

namespace CollatzConjecture.MixedPhaseSixDirect

open Function Finset TriplingNineStackedThree
open EvenCoverActualParent (W)
open MixedThreeHelperRank (R Discount Bundle)
open MixedPhaseSixOrbit (v)
open MixedPhaseSixContacts (exponent sourceParameter cell)
open MixedPhaseSixWide (source donor Wide)
open ExactGateIndependentCriterion (frontier Obligation)
open ExactEvenGateCriterion (accepts)
open PhaseSixDirectReplay (mersenneTest terminalTest)
open private unmodified_of_row shape size16 horizon floor apart no_exact_of no_ternary_of
  frontier_of from Collatz.Community.Ledger.MixedPhaseSixWide
open private label transport from Collatz.Community.Ledger.MixedPhaseSixOrbit
open private Paid314 from Collatz.Community.Ledger.MixedHeightThreeRank

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

private theorem step_eq (n : ℕ) :
    PhaseSixDirectReplay.step n = shortcutStep n := by
  simp [PhaseSixDirectReplay.step, shortcutStep, Nat.even_iff]

private theorem run_eq (k n : ℕ) :
    PhaseSixDirectReplay.run k n = shortcutStep^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [PhaseSixDirectReplay.run, ih, step_eq, Function.iterate_succ_apply]

theorem mersenne_contact {k w : ℕ} (pos : 0 < w % 2^k)
    (hit : mersenneTest k (w % 2^k)) :
    shortcutStep^[k] (243*w-1) = shortcutStep^[k] (w-1) := by
  let b := w % 2^k
  let t := w / 2^k
  have split : w = b + 2^k*t := (Nat.mod_add_div _ _).symm
  have bp : 0 < b := pos
  have lo : 243*w-1 = (243*b-1) + 2^k*(243*t) := by
    calc
      _ = 243*(b + 2^k*t)-1 := congrArg (fun x : ℕ => 243*x-1) split
      _ = 243*b + 2^k*(243*t)-1 := by congr 1; ring
      _ = _ := by omega
  have hi : w-1 = (b-1) + 2^k*(1*t) := by
    simp only [Nat.one_mul]
    omega
  rw [lo, hi]
  exact (by
    simpa only [run_eq] using
      PhaseSixDirectReplay.contact_from_replay (show mersenneTest k b from hit) t)

theorem terminal_contact {r zFull : ℕ} (large : 2^17 ≤ zFull)
    (hit : terminalTest r (zFull % 2^17)) :
    shortcutStep^[r+21] (16*(2^r*zFull)-17) =
      shortcutStep^[r+17] (27*(2^r*zFull)-17) := by
  let z := zFull % 2^17
  let q := zFull / 2^17 - 1
  let base := 2^r*(2^17+z)
  have positive : 1 ≤ zFull / 2^17 :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using large)
  have split : zFull = (2^17+z) + 2^17*q := by
    have eq := Nat.mod_add_div zFull (2^17)
    have tail : zFull / 2^17 = 1+q := by dsimp [q]; omega
    rw [tail, Nat.mul_add, Nat.mul_one] at eq
    change z + (2^17 + 2^17*q) = zFull at eq
    omega
  have bs : 2^17 ≤ base := calc
    _ ≤ 2^17+z := by omega
    _ ≤ base := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have lo : 16*(2^r*zFull)-17 = (16*base-17) + 2^(r+21)*(1*q) := by
    have e : 16*(2^r*zFull) = 16*base+2^(r+21)*q := by
      rw [pow_add]
      unfold base
      calc
        _ = 16*(2^r*((2^17+z)+2^17*q)) := congrArg (fun x : ℕ => 16*(2^r*x)) split
        _ = _ := by norm_num; ring
    rw [e, Nat.one_mul]
    omega
  have hi : 27*(2^r*zFull)-17 = (27*base-17) + 2^(r+17)*(27*q) := by
    have e : 27*(2^r*zFull) = 27*base+2^(r+17)*(27*q) := by
      rw [pow_add]
      unfold base
      calc
        _ = 27*(2^r*((2^17+z)+2^17*q)) := congrArg (fun x : ℕ => 27*(2^r*x)) split
        _ = _ := by ring
    rw [e]
    omega
  rw [lo, hi]
  exact (by
    simpa only [run_eq] using
      PhaseSixDirectReplay.contact_from_replay (show terminalTest r z from hit) q)

def Direct (s u : ℕ) : Prop :=
  let a := exponent s
  let g := (a-9)/11
  let r := (a-9)%11
  u%2=1 ∧ mersenneTest 23 ((3^(a-9)*u) % 2^23) ∧
    terminalTest r ((3^(7*g+3)*u) % 2^17)

private theorem odd_power (k : ℕ) : (3:ℕ)^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

/-- The only comparison used is the physical donor at the same phase. -/
theorem of_donor {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (s u : ℕ) (pu : 0 < u) (test : Direct s u)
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
  have wp : 0 < w % 2^23 := by
    have h := Nat.mod_add_div w (2^23)
    change w%8388608 + 8388608*(w/8388608)=w at h
    change 0 < w%8388608
    omega
  have zp : 2^17 ≤ z := calc
    _ ≤ (3:ℕ)^17 := by decide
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
      ((transport inv (terminal_contact zp tail)).trans b.symm)))))

theorem rank_receipt (s u : ℕ) (pu : 0 < u) (unit : u%9=1) :
    0 < donor (exponent s) u ∧ donor (exponent s) u%9=1 ∧
      R (donor (exponent s) u) ≤ 81000*donor (exponent s) u ∧
      81000*donor (exponent s) u < 81000*source (exponent s) u ∧
      R (source (exponent s) u) = 81000*source (exponent s) u := by
  obtain ⟨sourceRow,donorRow⟩ := MixedPhaseSixWide.phase s u unit
  obtain ⟨pos,res,cheaper⟩ := MixedPhaseSixWide.donor_receipt s u pu unit
  have src := MixedPhaseSixWide.price_of_row sourceRow
  have don := MixedPhaseSixWide.donor_price_of_row donorRow
  have dom := MixedThreeHelperRank.domination (donor (exponent s) u)
  rw [don] at dom cheaper
  rw [src] at cheaper
  exact ⟨pos,res,dom,cheaper,
    (MixedThreeHelperRank.unchanged (unmodified_of_row sourceRow)).trans src⟩

theorem family {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (s u : ℕ) (pu : 0 < u) (unit : u%9=1) (test : Direct s u)
    (below : TriplingAgreementBelowWith R P (source (exponent s) u)) :
    P (source (exponent s) u) ↔ P (9*source (exponent s) u-1) := by
  obtain ⟨pos,res,dom,cheaper,rank⟩ := rank_receipt s u pu unit
  exact of_donor inv s u pu test (below _ pos res (by rw [rank]; exact dom.trans_lt cheaper))

def Covered (B : ℕ) : Prop :=
  Wide B ∨ ∃ s u : ℕ, 0 < u ∧ u%9=1 ∧ Direct s u ∧ source (exponent s) u=B

private theorem range_core {a g r u : ℕ} (clock : a=11*g+9+r) (rlt : r < 11) (large : 806 ≤ a)
    (row : source a u%576=244) (lo : 2^(4*g-2) < u) (hi : u < 2^(4*g-1)) (odd : u%2=1) :
    (∀ k, source a u=244+288*k → ¬2^19 ∣ 56+72*k) ∧ ¬Bundle (source a u) ∧
      accepts (source a u)=false ∧ ¬HeightThreeTernaryTrade.Bought (source a u) ∧
      (frontier (source a u)).Nonempty := by
  have pu : 0 < u := by omega
  have gpos : 1 ≤ g := by omega
  have sh := shape (a:=a) (u:=u) (by omega) pu
  have b16 := size16 (a:=a) (u:=u) (by omega) pu
  have hor := horizon clock rlt pu (by omega) hi
  have fl : ∀ j ≤ a+(4*g-2), source a u ≤ 12*shortcutStep^[j] (source a u) :=
    fun j hj => floor clock pu gpos hj
  refine ⟨?_,?_,no_exact_of row hor fl (fun j hj => apart clock pu gpos hj),
    no_ternary_of (by rw [sh];exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) u),?_⟩
  · intro k hk hdiv
    obtain ⟨m,hm⟩ := hdiv
    rw [show (2:ℕ)^19=524288 by norm_num] at hm
    have e : 2^a*u=2097152*(2^(a-21)*u) := by
      rw [show (2097152:ℕ)=2^21 by norm_num,←Nat.mul_assoc,←pow_add,show 21+(a-21)=a by omega]
    omega
  · rintro ⟨t',i',lim,eq⟩
    unfold MixedBundleHeight.parent MixedBundleTrajectory.B MixedBundleTrajectory.a at eq
    unfold MixedBundleHeight.limitV at lim
    generalize MixedBundleHeight.grade t'=k at eq lim
    have pV : 0 < 1+9*i' := by omega
    have b1 : 512 ≤ 2^(11*k+9)*(1+9*i') := calc
      (512:ℕ) = 2^9 := by norm_num
      _ ≤ 2^(11*k+9) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_right _ pV
    have prod : 2^(11*k+9)*(1+9*i')=2^a*u := by omega
    by_cases le : 11*k+9 ≤ a
    · have split : 2^a*u=2^(11*k+9)*(2^(a-(11*k+9))*u) := by
        rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le]
      rw [split] at prod
      have hv := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) prod
      have ge : u ≤ 1+9*i' := by
        rw [hv]
        exact Nat.le_mul_of_pos_left u (Nat.two_pow_pos _)
      have mono : (2:ℕ)^(4*k-2) ≤ 2^(4*g-2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    · have e : (2:ℕ)^(11*k+9)=2^a*(2*2^(11*k+9-(a+1))) := by
        rw [←Nat.mul_assoc,←pow_succ,←pow_add]
        congr 1
        omega
      rw [e] at prod
      have hv : 2*(2^(11*k+9-(a+1))*(1+9*i'))=u :=
        Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) (by rw [←prod];ring)
      omega
  · apply frontier_of row _ hor fl
    have raised : (2:ℕ)^11 ≤ u :=
      (Nat.pow_le_pow_right (by decide) (by omega : 11 ≤ 4*g-2)).trans lo.le
    have p : (2:ℕ)^817 ≤ 2^a*u := calc
      _ ≤ 2^(a+11) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_left _ raised
    rw [show (817:ℕ)=816+1 by decide,pow_succ] at p
    have z : (2:ℕ)^8 ≤ 2^816 := Nat.pow_le_pow_right (by decide) (by decide)
    omega

theorem range_open (s u : ℕ) (unit : u%9=1) (odd : u%2=1)
    (lo : 2^(4*((exponent s-9)/11)-2) < u)
    (hi : u < 2^(4*((exponent s-9)/11)-1)) :
    (∀ k, source (exponent s) u=244+288*k → ¬2^19 ∣ 56+72*k) ∧
    ¬Bundle (source (exponent s) u) ∧ accepts (source (exponent s) u)=false ∧
    ¬HeightThreeTernaryTrade.Bought (source (exponent s) u) ∧
    (frontier (source (exponent s) u)).Nonempty := by
  have big : 806 ≤ exponent s := by unfold exponent; omega
  exact range_core (g:=(exponent s-9)/11) (r:=(exponent s-9)%11)
    (by omega) (Nat.mod_lt _ (by decide)) big
    (MixedPhaseSixWide.phase s u unit).1 lo hi odd

def freshCofactor : ℕ := 2^286+302925
def freshSource : ℕ := source (exponent 0) freshCofactor

private theorem fresh_unit : freshCofactor%9=1 := by decide +kernel

theorem fresh_direct : Direct 0 freshCofactor := by
  unfold Direct mersenneTest terminalTest
  decide +kernel

private theorem fresh_outside_wide : ¬Wide freshSource := by
  rintro ⟨i,t,u,pos,_,eq⟩
  have seed : 1 ≤ (cell i).seed := by fin_cases i <;> decide +kernel
  have large : 807 ≤ exponent (sourceParameter i t) := by
    unfold exponent sourceParameter
    omega
  have div : (2:ℕ)^807 ∣ freshSource+12 := by
    rw [←eq, shape (a:=exponent (sourceParameter i t)) (by omega) pos]
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 large) u
  have sh : freshSource+12=2^806*freshCofactor := by
    unfold freshSource
    exact shape (by decide +kernel) (by decide +kernel)
  rw [sh, show (2:ℕ)^807=2^806*2 by rfl] at div
  obtain ⟨m,hm⟩ := div
  rw [Nat.mul_assoc] at hm
  have parity : freshCofactor%2=1 := by decide +kernel
  have eq' := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos 806) hm
  omega

theorem fresh_witness :
    Covered freshSource ∧ ¬Wide freshSource ∧
      (∀ k, freshSource=244+288*k → ¬2^19 ∣ 56+72*k) ∧ ¬Bundle freshSource ∧
      accepts freshSource=false ∧ ¬HeightThreeTernaryTrade.Bought freshSource ∧
      (frontier freshSource).Nonempty := by
  refine ⟨Or.inr ⟨0,freshCofactor,by decide +kernel,fresh_unit,fresh_direct,rfl⟩,
    fresh_outside_wide,range_open 0 freshCofactor fresh_unit
      (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩

def Remaining (P : ℕ→Prop) : Prop :=
  (∀ k, ¬2^19 ∣ 56+72*k → ¬accepts (244+288*k) →
    ¬HeightThreeTernaryTrade.Bought (244+288*k) → ¬Bundle (244+288*k) →
    ¬Covered (244+288*k) → TriplingAgreementBelowWith R P (244+288*k) →
    Obligation P (244+288*k)) ∧
  (∀ i, ¬2^23 ∣ 272+432*i → ¬accepts (91+144*i) →
    TriplingAgreementBelowWith R P (91+144*i) → Obligation P (91+144*i)) ∧
  (∀ h, ¬Paid314 h → ¬accepts (82+288*h) →
    TriplingAgreementBelowWith R P (82+288*h) → Obligation P (82+288*h))

theorem strengthens {P : ℕ→Prop} (old : ExactGateIndependentCriterion.Remaining P) : Remaining P :=
  ⟨fun k high no ternary bundle _ => old.1 k high no ternary bundle,old.2.1,old.2.2⟩

theorem criterion {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    (∀ n : ℕ, 0 < n → n%9=1 → (P n ↔ P (9*n-1))) ↔ Remaining P := by
  constructor
  · exact fun all => strengthens ((ExactGateIndependentCriterion.criterion inv).mp all)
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
  by_cases cover : Covered (244+288*k)
  · rcases cover with wide | ⟨s,u,pos,unit,test,eq⟩
    · obtain ⟨i,t,u,pos,unit,eq⟩ := wide
      rw [←eq] at below ⊢
      exact MixedPhaseSixWide.family inv i t u pos unit below
    · rw [←eq] at below ⊢
      exact family inv s u pos unit test below
  exact discharge (Or.inl (by omega)) (fun no => p224 k high no tb mix cover) below

#print axioms mersenne_contact
#print axioms terminal_contact
#print axioms rank_receipt
#print axioms family
#print axioms range_open
#print axioms fresh_witness
#print axioms criterion

end CollatzConjecture.MixedPhaseSixDirect
