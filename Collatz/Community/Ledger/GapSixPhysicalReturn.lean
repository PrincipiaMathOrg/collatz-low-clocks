import Collatz.Community.Ledger.TriplingClockThirteenDeepFundedSix
import Collatz.Ledger.GapTwoRationalRestart

namespace CollatzConjecture.GapSixPhysicalReturn
open Function
set_option maxHeartbeats 240000

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem word (a h p b s t : ℕ)
    (v : shortcutStep^[h] a=b) (m : shortcutSlope h a=p) :
    shortcutStep^[h] (a+2^h*(s*t))=b+(p*s)*t := by
  rw [shortcutIterate_add_pow,v,m,Nat.mul_assoc]

private theorem physical (t : ℕ) :
    shortcutStep^[17] (64131+131072*t)=9638+19683*t ∧
    shortcutStep^[17] (64137+131072*t)=9632+19683*t ∧
    shortcutStep^[10] (4510+9216*t)=9638+19683*t ∧
    shortcutStep^[7] (40589+82944*t)=2854+5832*t ∧
    shortcutStep^[3] (25685+52488*t)=9632+19683*t := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 64131 17 19683 9638 1 t (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 64137 17 19683 9632 1 t (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 4510 10 2187 9638 9 t (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 40589 7 9 2854 648 t (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 25685 3 3 9632 6561 t (by decide) (by decide)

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

/-- The synchronized pair reaches an actual smaller width-one parent. Both gates
have their unraised prices at every terminal site congruent to two modulo nine. -/
theorem gapSixSmallerPhysicalParent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B t : ℕ} (trit : (64131+131072*t)%9=2) (budget : 64131+131072*t < 8*B)
    (below : TriplingAgreementBelowWith W P B) :
    W (4510+9216*t)<W B ∧ W (2854+5832*t)<W B ∧
      (P (64131+131072*t) ↔ P (64137+131072*t)) := by
  have ht : t%9=1 := by
    clear * - trit
    rw [Nat.add_mod,Nat.mul_mod] at trit
    norm_num1 at trit
    omega
  have tt : t=1+9*(t/9) := by clear * - ht; omega
  have pb := light hw (n:=4510+9216*t) (by clear * -; omega) (by rw [tt]; clear * -; omega) (by rw [tt]; clear * -; omega)
  have pc := light hw (n:=2854+5832*t) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
  have base := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have bcheap := pb.trans_lt ((show 4510+9216*t<B by clear * - budget; omega).trans_le base)
  have ccheap := pc.trans_lt ((show 2854+5832*t<B by clear * - budget; omega).trans_le base)
  have bg := below _ (by clear * -; omega : 0<4510+9216*t) (by clear * -; omega) bcheap
  have cg := below _ (by clear * -; omega : 0<2854+5832*t) (by clear * -; omega) ccheap
  rw [show 9*(4510+9216*t)-1=40589+82944*t by clear * -; omega] at bg
  rw [show 9*(2854+5832*t)-1=25685+52488*t by clear * -; omega] at cg
  obtain ⟨a,b,c,d,e⟩ := physical t
  have xa := label hp 17 (64131+131072*t)
  have xb := label hp 17 (64137+131072*t)
  have lc := label hp 10 (4510+9216*t)
  have ld := label hp 7 (40589+82944*t)
  have le := label hp 3 (25685+52488*t)
  rw [a] at xa
  rw [b] at xb
  rw [c] at lc
  rw [d] at ld
  rw [e] at le
  exact ⟨bcheap,ccheap,xa.trans (lc.symm.trans (bg.trans (ld.trans
    (cg.trans (le.trans xb.symm)))))⟩

private theorem ten (s : ℕ) :
    shortcutStep^[10] (595+1024*s)=425+729*s ∧ shortcutStep^[10] (601+1024*s)=431+729*s := by
  constructor
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 595 10 729 425 1 s (by decide) (by decide)
  · simpa only [← Nat.mul_assoc,Nat.reducePow,Nat.reduceMul] using
      word 601 10 729 431 1 s (by decide) (by decide)

/-- The signed distance from 289/59 loses ten dyadic factors per return.
Both endpoints retain their gap with the same cofactor and exact clock. -/
theorem gapSixTenStepDescent (k y l : ℕ) (shell : 59*y=289+1024^k*l)
    (trit : y%9=2) :
    ∃ x ≤ y, 59*x=289+729^k*l ∧ x%9=2 ∧
      shortcutStep^[10*k] y=x ∧ shortcutStep^[10*k] (y+6)=x+6 := by
  induction k generalizing y l with
  | zero => exact ⟨y,le_rfl,by simpa using shell,trit,rfl,rfl⟩
  | succ k ih =>
    rw [pow_succ] at shell
    let s := y/1024
    have eq0 : 59*y=289+1024*(1024^k*l) := by rw [shell]; ring
    have yr : y=595+1024*s := by
      have dz : y+1024*(14*y)=595+1024*(68+243*(1024^k*l)) := by omega
      have md := congrArg (fun n : ℕ => n%1024) dz
      simp only [Nat.add_mul_mod_self_left,Nat.reduceMod] at md
      dsimp [s]; omega
    let u := 425+729*s
    have us : 59*u=289+1024^k*(729*l) := by
      calc
        _ = 289+729*(1024^k*l) := by dsimp [u]; rw [yr] at eq0; omega
        _ = _ := by ring
    obtain ⟨x,le,eq,tr,aa,bb⟩ := ih u (729*l) us (by dsimp [u]; omega)
    obtain ⟨fy,fz⟩ := ten s
    have yz : y+6=601+1024*s := by clear * - yr; omega
    refine ⟨x,le.trans (by clear * - yr; dsimp [u]; omega),?_,tr,?_,?_⟩
    · rw [eq,pow_succ]; ring
    · rw [Nat.mul_succ,iterate_add_apply,yr,fy]; exact aa
    · rw [Nat.mul_succ,iterate_add_apply,yz,fz]
      rw [show 431+729*s=u+6 by clear * -; dsimp [u]; omega]; exact bb

/-- A decreasing ten-step return reaches a smaller physical width-one comparison
at clock 10k+17. Both comparison weights are below the original parent's. -/
theorem gapSixPhysicalTransferAcrossReturns {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B y k l t : ℕ} (shell : 59*y=289+1024^k*l)
    (terminal : 59*(64131+131072*t)=289+729^k*l)
    (trit : y%9=2) (budget : y<8*B) (below : TriplingAgreementBelowWith W P B) :
    shortcutStep^[17+10*k] y=9638+19683*t ∧
    shortcutStep^[17+10*k] (y+6)=9632+19683*t ∧
    W (4510+9216*t)<W B ∧ W (2854+5832*t)<W B ∧ (P y ↔ P (y+6)) := by
  obtain ⟨x,le,eq,tr,aa,bb⟩ := gapSixTenStepDescent k y l shell trit
  have ex : x=64131+131072*t := by clear * - eq terminal; omega
  rw [ex] at le tr aa bb
  have zz : 64131+131072*t+6=64137+131072*t := by clear * -; omega
  rw [zz] at bb
  obtain ⟨a,b,_⟩ := physical t
  obtain ⟨bc,cc,g⟩ := gapSixSmallerPhysicalParent hp hw tr (le.trans_lt budget) below
  have al := label hp (10*k) y
  have bl := label hp (10*k) (y+6)
  rw [aa] at al
  rw [bb] at bl
  exact ⟨by rw [iterate_add_apply,aa,a],by rw [iterate_add_apply,bb,b],bc,cc,al.trans (g.trans bl.symm)⟩

private theorem tailPrice (B y x l : ℕ)
    (shell : 59*y=289+1024^17*l) (exitSite : 59*x=289+729^17*l) (budget : y<8*B) :
    0<x ∧ 38*(x+6)<B := by
  have hx : x≠0 := by
    intro h
    have pos : 0<289+729^17*l := Nat.add_pos_left (by decide) _
    rw [← exitSite,h,Nat.mul_zero] at pos
    exact (Nat.lt_irrefl 0) pos
  have hl : l≠0 := by
    intro h
    rw [h,Nat.mul_zero,Nat.add_zero] at shell
    omega
  have lp : 1≤l := Nat.pos_of_ne_zero hl
  refine ⟨Nat.pos_of_ne_zero hx,?_⟩
  norm_num1 at shell exitSite
  linarith only [shell,exitSite,budget,lp]

/-- At 17 returns the common strict budget funds both terminal sites for every
cofactor. No congruence on the odd part of the signed distance is needed. -/
theorem gapSixWholeSignedTail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B y l : ℕ} (shell : 59*y=289+1024^17*l)
    (trit : y%9=2) (budget : y<8*B) (below : TriplingAgreementBelowWith W P B) :
    P y ↔ P (y+6) := by
  obtain ⟨x,_,eq,_,aa,bb⟩ := gapSixTenStepDescent 17 y l shell trit
  obtain ⟨lo,bound⟩ := tailPrice B y x l shell eq budget
  have br := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have a := TriplingInitialInterval38.initial_interval hp hw below lo
    ((show 38*x<B by clear * - bound; omega).trans_le br)
  have b := TriplingInitialInterval38.initial_interval hp hw below (by clear * -; omega : 0<x+6)
    (bound.trans_le br)
  have al := label hp (10*17) y
  have bl := label hp (10*17) (y+6)
  rw [aa] at al
  rw [bb] at bl
  exact al.trans (a.trans (b.symm.trans bl.symm))

#print axioms gapSixSmallerPhysicalParent
#print axioms gapSixTenStepDescent
#print axioms gapSixPhysicalTransferAcrossReturns
#print axioms gapSixWholeSignedTail
/-- The three original parents and their actual paired endpoints. -/
inductive GapSixParent : ℕ → ℕ → Prop where
  | low (j : ℕ) : GapSixParent (4510+9216*j) (9632+19683*j)
  | deep {d u v y : ℕ} (row : (d=24 ∧ v=9*y+4) ∨ (d=38 ∧ v=729*y+670))
      (trit : (2^d*u)%14348907=10) (oddv : Odd v) (shape : 3^(d+2)*u=1+8192*v) :
      GapSixParent (2^d*u) y

theorem gapSixParentGeometry {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B y : ℕ} (family : GapSixParent B y) (below : TriplingAgreementBelowWith W P B) :
    y%9=2 ∧ y<8*B ∧ ((P B ↔ P (9*B-1)) ↔ (P y ↔ P (y+6))) := by
  cases family with
  | low j =>
    have cheap := light hw (n:=2854+5832*j) (by clear * -; omega) (by clear * -; omega) (by clear * -; omega)
    have bp := (extendedTriplingWeight_ge (4510+9216*j)).trans (hw.1 _)
    have g := below _ (by omega : 0<2854+5832*j) (by omega)
      (cheap.trans_lt ((show 2854+5832*j<4510+9216*j by omega).trans_le bp))
    rw [show 9*(2854+5832*j)-1=25685+52488*j by omega] at g
    obtain ⟨unused1,unused2,a,b,c⟩ := physical j
    clear unused1 unused2
    have bl := label hp 10 (4510+9216*j)
    have bu := label hp 7 (40589+82944*j)
    have cu := label hp 3 (25685+52488*j)
    rw [a] at bl
    rw [b] at bu
    rw [c] at cu
    have right := bu.trans (g.trans cu)
    rw [show 9*(4510+9216*j)-1=40589+82944*j by clear * -; omega,
      show 9632+19683*j+6=9638+19683*j by clear * -; omega]
    exact ⟨by clear * -; omega,by clear * -; omega,⟨fun v => right.symm.trans (v.symm.trans bl),
      fun z => bl.trans (z.symm.trans right.symm)⟩⟩
  | @deep d u v y row trit oddv shape =>
    have depths : d=24 ∨ d=38 := row.imp And.left And.left
    obtain ⟨z,rowz,res,_,_,_,equiv⟩ :=
      TriplingClockThirteenDeepFundedSix.triplingClockThirteenDeepSquareFundedShiftSix
        hp hw depths trit oddv shape below
    have ident : z=y := by
      clear * - row rowz
      rcases row with ⟨df,ve⟩|⟨df,ve⟩ <;>
        rcases rowz with ⟨df',ve'⟩|⟨df',ve'⟩ <;> omega
    subst z
    refine ⟨by clear * - res; omega,?_,equiv⟩
    clear * - row shape
    rcases row with ⟨rfl,ve⟩|⟨rfl,ve⟩ <;> norm_num1 at shape ⊢ <;> linarith only [shape,ve,Nat.zero_le u]

/-- On the held low-clock family and the two deep square families, either an
arbitrary-depth physical landing or 17 returns yields the original comparison. -/
theorem gapSixThreePhysicalFamilies {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B y : ℕ} (family : GapSixParent B y)
    (phase : (∃ k l t, 59*y=289+1024^k*l ∧ 59*(64131+131072*t)=289+729^k*l) ∨
       ∃ l, 59*y=289+1024^17*l)
    (below : TriplingAgreementBelowWith W P B) : (P B ↔ P (9*B-1)) ∧ (P y ↔ P (y+6)) := by
  obtain ⟨tr,bd,eq⟩ := gapSixParentGeometry hp hw family below
  suffices g : P y ↔ P (y+6) from ⟨eq.mpr g,g⟩
  rcases phase with ⟨k,l,t,sh,te⟩|⟨l,sh⟩
  · exact (gapSixPhysicalTransferAcrossReturns hp hw sh te tr bd below).2.2.2.2
  · exact gapSixWholeSignedTail hp hw sh tr bd below

#print axioms gapSixThreePhysicalFamilies

/-- At the centre of the contracting return, the two rational shortcut
orbits lie on disjoint cycles for every pair of clocks. -/
theorem gapSixRationalCentreSeparated (i j : ℕ) :
    (shortcutRationalNumeratorStep 59)^[i] 289 ≠ (shortcutRationalNumeratorStep 59)^[j] 643 := by
  let F := shortcutRationalNumeratorStep 59
  have a : IsPeriodicPt F 10 289 := by decide
  have b : IsPeriodicPt F 10 643 := by decide
  have dis : ∀ h k : Fin 10, F^[h.val] 289 ≠ F^[k.val] 643 := by decide
  exact fun h => dis ⟨i%10,Nat.mod_lt _ (by decide)⟩ ⟨j%10,Nat.mod_lt _ (by decide)⟩
    ((a.iterate_mod_apply i).trans (h.trans (b.iterate_mod_apply j).symm))

#print axioms gapSixRationalCentreSeparated

end CollatzConjecture.GapSixPhysicalReturn
