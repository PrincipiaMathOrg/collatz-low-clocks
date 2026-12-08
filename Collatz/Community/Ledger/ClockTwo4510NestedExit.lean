import Collatz.Community.Ledger.ClockTwo4510LastExit
import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.SignedFiveAdaptive

namespace CollatzConjecture.ClockTwo4510NestedExit
open Function
open ClockTwo4510LastExit
set_option maxHeartbeats 400000

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem word (a h p b s t : ℕ)
    (v : shortcutStep^[h] a=b) (m : shortcutSlope h a=p) :
    shortcutStep^[h] (a+2^h*(s*t))=b+(p*s)*t := by
  rw [shortcutIterate_add_pow,v,m,Nat.mul_assoc]

private theorem reject {n m k a : ℕ} (dv : k ∣ m) (bad : n%k≠a%k) : n%m≠a := by
  intro eq
  exact bad ((Nat.mod_mod_of_dvd n dv).symm.trans (congrArg (fun x => x%k) eq))

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {n : ℕ} (d : n%8=6) (a : n%81≠1) (b : n%81≠64) : W n ≤ n := by
  have ext : extendedTriplingWeight n=n := by
    unfold extendedTriplingWeight
    rw [ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%8192≠2031),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%16≠1),
        ite_eq_right (reject (k:=81) (by decide) a : n%4782969≠1),
        ite_eq_right (reject (k:=81) (by decide) b : n%4782969≠4782952),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627759),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627768),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627775),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠0),one_mul]
  exact hw.2.2 n ext (Or.inl (by omega)) (by omega)


private theorem nestedWords (j : ℕ) :
    shortcutStep^[14] (166011533+169869312*j)=7386623+7558272*j ∧
    shortcutStep^[7] (11672686+11943936*j)=7386623+7558272*j ∧
    shortcutStep^[7] (105054173+107495424*j)=22159865+22674816*j ∧
    shortcutStep^[4] (13131771+13436928*j)=22159865+22674816*j := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 166011533 14 729 7386623 10368 j (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 11672686 7 81 7386623 93312 j (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 105054173 7 27 22159865 839808 j (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 13131771 4 27 22159865 839808 j (by decide) (by decide)

/-- The admitted site (128A−34)/9 links an already funded parent arm
to the second signed donor 16A−5 under the original strict rank. -/
theorem lowLadderSecondSignedDonor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j : ℕ) (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    W (11672686+11943936*j)<W (18445726+18874368*j) ∧
    (P (9*(18445726+18874368*j)-1) ↔ P (16*(820736+839808*j)-5)) := by
  obtain ⟨a,b,c,d⟩ := nestedWords j
  have lb := (extendedTriplingWeight_ge (18445726+18874368*j)).trans (hw.1 _)
  have lc := light hw (n:=11672686+11943936*j) (by clear * -;omega) (by clear * -;omega) (by clear * -;omega)
  have fee := lc.trans_lt ((show 11672686+11943936*j<18445726+18874368*j by clear * -;omega).trans_le lb)
  have g := below _ (by clear * -;omega : 0<11672686+11943936*j) (by clear * -;omega) fee
  rw [show 9*(11672686+11943936*j)-1=105054173+107495424*j by clear * -;omega] at g
  have l := label hp 14 (166011533+169869312*j)
  have lb' := label hp 7 (11672686+11943936*j)
  have lc' := label hp 7 (105054173+107495424*j)
  have ld := label hp 4 (13131771+13436928*j)
  rw [a] at l
  rw [b] at lb'
  rw [c] at lc'
  rw [d] at ld
  rw [show 9*(18445726+18874368*j)-1=166011533+169869312*j by clear * -;omega,
      show 16*(820736+839808*j)-5=13131771+13436928*j by clear * -;omega]
  exact ⟨fee,l.trans (lb'.symm.trans (g.trans (lc'.trans ld.symm)))⟩

#print axioms lowLadderSecondSignedDonor

private theorem quarter (n : ℕ) : shortcutStep^[2] (4*n)=n := by
  simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul,zero_add,one_mul] using
    word 0 2 1 0 1 n (by decide) (by decide)

private theorem twoLast (R : ℕ) (hr : 3≤R) :
    shortcutStep^[2] (4*R-10)=3*R-7 := by
  have ent : 4*R-10=2+4*(R-3) := by omega
  have out : 3*R-7=2+3*(R-3) := by omega
  rw [ent,out]
  simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
    word 2 2 3 2 1 (R-3) (by decide) (by decide)

/-- The signed donor and the unpaid original arm reach adjacent ternary
grades after two independent clocks. Here k+2 is the second binary depth. -/
theorem lowLadderNestedClocks (A R i k u v : ℕ) (hu : 0<u) (hv : 0<v)
    (shape : A=2^(3*i+2)*v) (outer : R=3^(2*i+4)*v) (inner : R=1+2^(k+2)*u) :
    shortcutStep^[k+2+3*(i+2)] (16*A-5)=3^k*u-1 ∧
    shortcutStep^[k+4+3*i] (81*A-10)=3*(3^k*u)-1 := by
  have aa : 16*A=2^(3*(i+2))*v := by rw [shape,pow_add,Nat.mul_add,pow_add];ring
  have dd := shortcut_signedFive_periods_of_positive (n:=i+2) (by omega) hv
  rw [←aa,show 2*(i+2)=2*i+4 by omega,←outer] at dd
  have bb : 81*A=8^i*(324*v) := by rw [shape,pow_add,pow_mul];ring
  have plus : 2≤324*v := by omega
  have uu := lowLadderThreeStepIterate i (324*v) plus
  have ro : 4*R=9^i*(324*v) := by rw [outer,pow_add,pow_mul];ring
  rw [←bb,←ro] at uu
  have sr : R=1+4*(2^k*u) := by rw [inner,pow_add];ring
  have p : 0<2^k*u := Nat.mul_pos (pow_pos (by decide) _) hu
  have w := twoLast R (by omega)
  have su : R-5=4*(2^k*u-1) := by clear * - sr p;omega
  have sv : 3*R-7=4*(2^k*(3*u)-1) := by
    rw [show 2^k*(3*u)=3*(2^k*u) by ring]
    clear * - sr p;omega
  refine ⟨?_,?_⟩
  · rw [iterate_add_apply,dd,su,iterate_add_apply,quarter,adaptive_odd_shift k u hu]
  · rw [iterate_add_apply,uu,show k+4=k+2+2 by omega,iterate_add_apply,w,sv,
      iterate_add_apply,quarter,adaptive_odd_shift k (3*u) (by omega)]
    rw [show 3^k*(3*u)=3*(3^k*u) by ring]

private theorem unusualPhase {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {x : ℕ} (ph : x%4=1) :
    (P (x-1) ↔ P (3*x-1)) ↔ (P (x/4) ↔ P (9*(x/4)+2)) := by
  let z := x/4
  have eq : x=4*z+1 := by dsimp [z];omega
  have left := label hp 2 (4*z)
  rw [quarter] at left
  have right := label hp 2 (2+4*(3*z))
  have r := word 2 2 3 2 3 z (by decide) (by decide)
  have hz : shortcutStep^[2] (2+4*(3*z))=9*z+2 := by simpa [Nat.add_comm] using r
  rw [hz] at right
  rw [show x-1=4*z by omega,show 3*x-1=2+4*(3*z) by omega]
  exact iff_congr left right

/-- On the whole second last-exit shell, the parent and the physical low
gap-six comparison are equivalent to one adjacent-grade comparison. One
residue of the terminal odd part pays it freely. The other reduces exactly
to the stated quarter-centre gap-two comparison. -/
theorem lowLadderNestedOriginalComparison {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i k u v j : ℕ) (hu : Odd u) (hv : 0<v)
    (shape : 820736+839808*j=2^(3*i+2)*v) (inner : 3^(2*i+4)*v=1+2^(k+2)*u)
    (below : TriplingAgreementBelowWith W P (4510+9216*(2001+2048*j))) :
    let B := 4510+9216*(2001+2048*j)
    let y := 9632+19683*(2001+2048*j)
    let x := 3^k*u
    (P (x-1) ↔ P 1) ∧
    ((P B ↔ P (9*B-1)) ↔ (P (x-1) ↔ P (3*x-1))) ∧
    ((P y ↔ P (y+6)) ↔ (P (x-1) ↔ P (3*x-1))) ∧
    (x%4=3 → (P B ↔ P (9*B-1)) ∧ (P y ↔ P (y+6))) ∧
    (x%4=1 → 4*(x/4)+1=x ∧
      ((P B ↔ P (9*B-1)) ↔ (P (x/4) ↔ P (9*(x/4)+2))) ∧
      ((P y ↔ P (y+6)) ↔ (P (x/4) ↔ P (9*(x/4)+2)))) := by
  dsimp only
  have bform : 4510+9216*(2001+2048*j)=18445726+18874368*j := by ring
  obtain ⟨_,_,physical⟩ := GapSixPhysicalReturn.gapSixParentGeometry hp hw
    (GapSixPhysicalReturn.GapSixParent.low (2001+2048*j)) below
  rw [bform] at below physical ⊢
  obtain ⟨_,_,paid,base⟩ := lowLadderPaidLower hp hw j below
  obtain ⟨_,other⟩ := lowLadderSecondSignedDonor hp hw j below
  have hpos : 0<u := by obtain ⟨a,ha⟩ := hu;omega
  obtain ⟨a,b⟩ := lowLadderNestedClocks _ _ i k u v hpos hv shape rfl inner
  have la := label hp (k+2+3*(i+2)) (16*(820736+839808*j)-5)
  have lb := label hp (k+4+3*i) (81*(820736+839808*j)-10)
  rw [a] at la
  rw [b] at lb
  have top := other.trans la
  have bot := base.trans lb
  have pair := (iff_congr bot top).trans (Iff.intro Iff.symm Iff.symm)
  have gap := physical.symm.trans pair
  refine ⟨top.symm.trans paid,pair,gap,?_,?_⟩
  · intro phase
    have f := adaptive_free_phase hp phase
    exact ⟨pair.mpr f,gap.mpr f⟩
  · intro phase
    have f := unusualPhase hp phase
    exact ⟨by clear * - phase;omega,pair.trans f,gap.trans f⟩

#print axioms lowLadderNestedClocks
#print axioms lowLadderNestedOriginalComparison

end CollatzConjecture.ClockTwo4510NestedExit
