import Collatz.Community.Ledger.TriplingJointClock26Width150
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture.TriplingFourHalvingAdjacent

set_option maxHeartbeats 1600000

private def pairBudget : EarlySignedAffine := ⟨1526078327743497244838,5252111478312593242032⟩

/-- The three helper seeds and contact clocks are the depth-39, phase-42
four-halving certificate from `TriplingClockTwentyFivePhaseFortyTwoR4`.
Their strides are expressed in the `EarlySignedStep` convention. -/
private theorem r4_right_path : earlySignedCheck pairBudget
    ⟨158787197846805992860,546477889934674132992⟩ 0 (12,11)
    ⟨3052156655486994489677,10504222956625186484064⟩
    [⟨1205790283649183008267,10,33,0,true,5,10,false⟩,
     ⟨1270297582774447942864,18,28,0,true,10,18,false⟩,
     ⟨105858131897870661907,16,27,0,true,18,16,false⟩] = true := by decide +kernel

/-- Ordinary contacts give the left label. The earlier helper chain gives the right label. -/
theorem phase42_r4_cofactor_labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {b v t : ℕ}
    (digits : v % 31512668869875559452192 = 9156469966460983469029)
    (ht : 3*v+1=16*t) (funds : v≤6*b)
    (below : TriplingAgreementBelowWith W P b) : (P v ↔ P t) ∧ (P ((104444+1024*v)/59049) ↔ P (t+1)) := by
  let j := v / 31512668869875559452192
  have hv : v = 9156469966460983469029 + 31512668869875559452192*j :=
    digits ▸ (Nat.mod_add_div v 31512668869875559452192).symm
  let x := 3052156655486994489677+10504222956625186484064*j
  have scale : pairBudget.value j ≤ b := by
    change 1526078327743497244838+5252111478312593242032*j≤b
    apply Nat.le_of_mul_le_mul_left (c:=6) _ (by decide)
    apply le_trans _ funds
    rw [hv,Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add (by decide) (Nat.mul_le_mul_right _ (by decide))
  have transfer := earlySignedCheck_sound hp hw r4_right_path j scale below
  change P x ↔ P (158787197846805992860+546477889934674132992*j) at transfer
  have free (a n k : ℕ) (out grade : ℕ) (step : shortcutStep^[4] a=out) (slope : shortcutSlope 4 a=grade)
      (index : n=a+16*k) : shortcutStep^[4] n=out+grade*k := by
    rw [index,show 16=2^4 by decide,shortcutIterate_add_pow,step,slope]
  have left := free 37 v (572279372903811466812+1969541804367222465762*j) 7 3
      (by decide) (by decide) (by rw [hv]; ring)
  have right := free 13 x (190759790967937155604+656513934789074155254*j) 8 9
      (by decide) (by decide) (by dsimp [x]; ring)
  have move (a : ℕ) : P a ↔ P (shortcutStep^[4] a) :=
    (hp a).trans ((hp _).trans ((hp _).trans (hp _)))
  have l : shortcutStep^[4] v=t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<16 by decide)
    rw [left,←ht,hv]; ring
  have r : shortcutStep^[4] x=t+1 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<16 by decide)
    rw [right,Nat.mul_add 16 t 1,←ht,hv]; ring
  have scaled : 104444+1024*v=59049*(158787197846805992860+546477889934674132992*j) := by rw [hv]; ring
  have denom := (congrArg (· / 59049) scaled).trans (Nat.mul_div_cancel_left _ (by decide))
  have leftLabel := move v
  have rightLabel := move x
  rw [l] at leftLabel
  rw [r] at rightLabel
  rw [denom]
  exact ⟨leftLabel,transfer.symm.trans rightLabel⟩


private theorem label_at {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x y k : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

/-- At the deepest profile the standard rational landing is funded by the plain
869-interval. Its ordinary predecessor is `9 * 2^21 * u - 1`. -/
theorem phase42_landing_paid {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v : ℕ}
    (shape : 3^42*u=1+2^25*v) (below : TriplingAgreementBelowWith W P (2^39*u)) :
    (P (2^39*u) ↔ P 1) ∧ (P ((104444+1024*v)/59049) ↔ P 1) ∧
      (P (9*(2^39*u)-1) ↔ P v) := by
  have hu : 0<u := by
    cases u with
    | zero => rw [Nat.mul_zero,Nat.add_comm 1] at shape; exact Nat.noConfusion shape
    | succ u => exact Nat.zero_lt_succ u
  have paid (y : ℕ) (hy : 0<y) (low : 869*y<2^39*u) : P y ↔ P 1 :=
    TriplingDescentWords.initial_interval hp hw below hy
      (low.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have hm : Nat.ModEq (2^25) (3^42*u) (3^42*22905625) := by
    rw [shape,Nat.add_comm 1]; exact (Nat.ModEq.modulus_mul_add (m:=2^25) (a:=v) (b:=1)).trans (by decide)
  have residue : u%33554432=22905625 := hm.cancel_left_of_coprime (by decide : Nat.Coprime (2^25) (3^42))
  let j := u/33554432
  have hU : u=22905625+33554432*j := by
    rw [← residue]; exact (Nat.mod_add_div _ _).symm
  have hV : v=74693868545457654682+3^42*j := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<2^25 by decide)
    apply Nat.add_left_cancel (n:=1)
    rw [←shape,hU]; ring
  let a := 2156408350519201874
  let k := 1024*3^23*j
  have ex : 3^23*u=(a+2^15*k)+1 := by rw [hU]; dsimp [a,k]; ring
  have orbit := shortcutIterate_add_pow 15 a k
  rw [show shortcutStep^[15] a=1295305955910322588 by decide,
    show shortcutSlope 15 a=19683 by decide] at orbit
  have scaled : 104444+1024*v=59049*(1295305955910322588+19683*k) := by rw [hV]; dsimp [k]; ring
  have land : shortcutStep^[15] (3^23*u-1)=(104444+1024*v)/59049 := by
    rw [ex,Nat.add_sub_cancel,orbit,scaled,Nat.mul_div_cancel_left _ (by decide)]
  have long := adaptive_odd_shift 21 (9*u) (by positivity)
  rw [show 3^21*(9*u)=3^23*u by ring] at long
  have middle := (label_at hp long).trans (label_at hp land)
  have smallU : 869*u<2^39*u := Nat.mul_lt_mul_of_pos_right (by decide) hu
  have smallY : 869*(2^21*(9*u)-1)<2^39*u := by
    calc
      _ ≤ 869*(2^21*(9*u)) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = (869*(2^21*9))*u := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right (by decide) hu
  have ypos : 0<2^21*(9*u)-1 := Nat.sub_pos_of_lt
    ((show 1<2^21 by decide).trans_le (Nat.le_mul_of_pos_right _ (by positivity : 0<9*u)))
  refine ⟨(label_at hp (shortcutFork_halvings 39 u)).trans (paid u hu smallU),
    middle.symm.trans (paid _ ypos smallY), ?_⟩
  exact triplingUpperHalving_upperLabel hp hu (by decide : 2≤25) (Or.inr rfl) shape


private theorem phase42_residue {u v bmod tmod seed : ℕ}
    (shape : 3^42*u=1+2^25*v) (adm : (2^39*u)%9=1) (divides : tmod ∣ 3^44)
    (oddMod : Nat.Coprime tmod (2^25)) (cop : Nat.Coprime bmod tmod)
    (binary : Nat.ModEq bmod v seed)
    (atSeed : Nat.ModEq tmod (1+2^25*seed) (3^42*8)) (lt : seed<bmod*tmod) :
    v%(bmod*tmod)=seed := by
  have a : Nat.ModEq 9 (2^39*u) (2^39*8) := adm.trans (by decide)
  have hu : Nat.ModEq 9 u 8 := a.cancel_left_of_coprime (by decide)
  have ht : Nat.ModEq (3^44) (1+2^25*v) (3^42*8) := by
    rw [←shape]; exact hu.mul_left' (3^42)
  have tri := (Nat.ModEq.add_left_cancel' 1 ((ht.of_dvd divides).trans atSeed.symm)).cancel_left_of_coprime oddMod
  have same := (Nat.modEq_and_modEq_iff_modEq_mul cop).mp ⟨binary,tri⟩
  change v%(bmod*tmod)=seed%(bmod*tmod) at same
  exact same.trans (Nat.mod_eq_of_lt lt)

private theorem phase42_budget {u v : ℕ} (shape : 3^42*u=1+2^25*v) : v≤6*(2^39*u) := by
  apply Nat.le_of_mul_le_mul_left (c:=2^25) _ (by decide)
  calc
    2^25*v ≤ 3^42*u := by rw [shape]; exact Nat.le_add_left _ _
    _ ≤ (2^25*(6*2^39))*u := Nat.mul_le_mul_right _ (by decide)
    _ = 2^25*(6*(2^39*u)) := by ring

/-- The next integer after the upper cofactor landing has the label of 1 on the whole class. -/
theorem phase42_r4_labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v t : ℕ}
    (shape : 3^42*u=1+2^25*v) (adm : (2^39*u)%9=1) (binary : v%32=5)
    (ht : 3*v+1=16*t) (below : TriplingAgreementBelowWith W P (2^39*u)) :
    (P (2^39*u) ↔ P 1) ∧ (P (9*(2^39*u)-1) ↔ P t) ∧ (P (t+1) ↔ P 1) := by
  have digits : v%31512668869875559452192=9156469966460983469029 :=
    phase42_residue (bmod:=32) (tmod:=3^44) shape adm dvd_rfl (by decide) (by decide)
      (binary.trans (by decide)) (by decide) (by decide)
  have budget := phase42_budget shape
  obtain ⟨lower,landing,upper⟩ := phase42_landing_paid hp hw shape below
  obtain ⟨left,right⟩ := phase42_r4_cofactor_labels hp hw digits ht budget below
  exact ⟨lower,upper.trans left,right.symm.trans landing⟩

/-- In the entire four-halving class the parent comparison is equivalent to
adjacency at `t`, with no congruence or price assumption on any future proof of adjacency. -/
theorem phase42_r4_iff_adjacent {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v t : ℕ}
    (shape : 3^42*u=1+2^25*v) (adm : (2^39*u)%9=1) (binary : v%32=5)
    (ht : 3*v+1=16*t) (below : TriplingAgreementBelowWith W P (2^39*u)) :
    (P (2^39*u) ↔ P (9*(2^39*u)-1)) ↔ (P t ↔ P (t+1)) := by
  obtain ⟨lower,upper,paid⟩ := phase42_r4_labels hp hw shape adm binary ht below
  exact ⟨fun conn => upper.symm.trans (conn.symm.trans (lower.trans paid.symm)),
    fun pair => lower.trans (paid.symm.trans (pair.symm.trans upper.symm))⟩


/-- The two adjacent orbits meet in six shortcuts on this class. -/
theorem adjacent45 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {t : ℕ}
    (digits : t % 64 = 45) : P t ↔ P (t+1) := by
  let k := t/64
  have ht : t=45+2^6*k := digits ▸ (Nat.mod_add_div t 64).symm
  have h6 : shortcutStep^[6] t = shortcutStep^[6] (t+1) := by
    rw [ht,show 45+2^6*k+1=46+2^6*k by ring,shortcutIterate_add_pow,shortcutIterate_add_pow,
      show shortcutStep^[6] 45=shortcutStep^[6] 46 by decide,
      show shortcutSlope 6 45=shortcutSlope 6 46 by decide]
  exact (label_at hp h6).trans (label_at hp (rfl : shortcutStep^[6] (t+1)=_)).symm

/-- An entire physical cofactor residue at the deepest clock-25 row. -/
theorem parent_of_four_halvings_581 {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v : ℕ}
    (shape : 3^42*u=1+2^25*v) (adm : (2^39*u)%9=1) (digits : v%1024=581)
    (below : TriplingAgreementBelowWith W P (2^39*u)) : P (2^39*u) ↔ P (9*(2^39*u)-1) := by
  let k := v/1024
  have hv : v=581+1024*k := digits ▸ (Nat.mod_add_div v 1024).symm
  let t := 109+192*k
  have ht : 3*v+1=16*t := by rw [hv]; dsimp only [t]; ring
  have h32 : v%32=5 := by
    rw [←Nat.mod_mod_of_dvd v (by decide : 32∣1024),digits]
  have h64 : t%64=45 := by
    have zero : (192*k)%64=0 :=
      Nat.mod_eq_zero_of_dvd ((by decide : 64∣192).trans (dvd_mul_right _ _))
    change (109+192*k)%64=45
    rw [Nat.add_mod,zero]
  exact (phase42_r4_iff_adjacent hp hw shape adm h32 ht below).mpr (adjacent45 hp h64)

#print axioms phase42_r4_iff_adjacent
#print axioms parent_of_four_halvings_581
end CollatzConjecture.TriplingFourHalvingAdjacent
