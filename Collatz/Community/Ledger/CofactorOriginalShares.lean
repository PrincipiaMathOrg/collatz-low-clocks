import Collatz.Community.Ledger.CofactorShareRegistry
import Collatz.Community.Ledger.TriplingProfile214UniformCofactor
import Collatz.Community.Ledger.MixedCylinderShare
namespace CollatzConjecture.CofactorShareMerger
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy
def y (s : ℕ) := 5190165831+21743271936*s
def n (z : ℕ) := 745471+53747712*z
def row22 : RequestRay := ⟨69447,41472,703162,419904⟩

private theorem pass (i : Fin 16) : 2^i.val  ≤  shortcutSlope i.val 5190165831 := by
  fin_cases i <;> decide

theorem merger (s : ℕ) : shortcutStep^[15] (y s)=n (174+729*s) ∧
    ∀ i ≤ 15, y s ≤ shortcutStep^[i] (y s) := by
  constructor
  · have e : y s=5190165831+2^15*(663552*s) := by unfold y;ring
    rw [e,shortcutIterate_add_pow]
    have a : shortcutStep^[15] 5190165831=9352847359 := by decide
    have b : shortcutSlope 15 5190165831=59049 := by decide
    rw [a,b];unfold n;ring
  · intro i hi
    apply prefix_no_drop (N:=5190165831) _ (pass ⟨i,by omega⟩)
    have eq : Nat.ModEq (2^15) (y s) 5190165831 := by
      change (5190165831+21743271936*s)%32768=5190165831%32768
      omega
    exact eq.of_dvd (pow_dvd_pow 2 hi)

theorem live_y (s : ℕ) (live : Live (n (174+729*s))) : Live (y s) := by
  obtain ⟨meet,pre⟩ := merger s
  have le : y s  ≤  n (174+729*s) := meet ▸ pre 15 le_rfl
  refine ⟨by unfold y;omega,?_⟩
  intro i hi
  by_cases h : i ≤ 15
  · exact pre i h
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 15 ≤ i by omega)
  have lg := (Nat.le_log2 live.1.ne').2 ((Nat.log2_self_le (show y s ≠ 0 by unfold y;omega)).trans le)
  rw [hj,add_comm 15 j,iterate_add_apply,meet]
  exact le.trans (live.2 j (by omega))
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem row_mem : row22 ∈ paperRequests :=
  List.mem_of_getElem? (show paperRequests[22]?=some row22 by decide +kernel)

theorem helper_sparse (s : ℕ) (live : Live (n (174+729*s))) :
    S (4188538+301989888*(174+729*s)) := by
  let k := 125147+524288*s
  have p : parent row22 k=4188538+301989888*(174+729*s) := by
    dsimp [parent,row22,k];ring
  have src : source row22 k=y s := by dsimp [source,row22,k,y];ring
  unfold S
  rw [← p]
  apply sparse_of_request row_mem (by decide)
  · rw [p];omega
  · rw [src]
    have ly := live_y s live
    have size : (y s).size=(y s).log2+1 :=
      Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le ly.1.ne'))
    rw [size]
    exact (live_iff_drops ly.1).1 ly
#print axioms helper_sparse
#print axioms live_y
end CollatzConjecture.CofactorShareMerger

namespace CollatzConjecture.CofactorShareDrops
open Function TriplingOneFamilySparseRequests FullHorizonOccupancy
private theorem drop_at {x i r a b : ℕ} (h : Nat.ModEq (2^i) x r)
    (slope : shortcutSlope i r=a) (off : offset i r=b) (large : 2^i ≤ x)
    (strict : a*x+b < 2^i*x) : ¬Live x := by
  intro live
  have hi := (Nat.le_log2 live.1.ne').2 large
  have orbit := live.2 i (by omega)
  have eq := affine_identity_of_modEq h
  have le := Nat.mul_le_mul_left (2^i) orbit
  rw [slope,off] at eq
  omega

theorem helper0 (k t : ℕ) (addr : 154+144*k=24767359354+32614907904*t) :
    ¬Live (615+576*k) := by
  let x := 615+576*k
  have lin : 1*x=99069437415+130459631616*t := by dsimp [x];omega
  have congr : Nat.ModEq 65536 (1*x) (1*42471) := by
    rw [lin];change (99069437415+130459631616*t)%65536=(1*42471)%65536;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 65536 1=1) congr
  apply drop_at (i:=16) (r:=42471) (a:=59049) (b:=127105) same (by decide) (by decide)
  · change 65536 ≤ x;omega
  · change 59049*x+127105 < 65536*x;omega

theorem helper297 (k t : ℕ) (addr : 207226+147456*k=24767359354+32614907904*t) :
    ¬Live (699387+497664*k) := by
  let x := 699387+497664*k
  have lin : 1*x=83589837819+110075314176*t := by dsimp [x];omega
  have congr : Nat.ModEq 4096 (1*x) (1*1019) := by
    rw [lin];change (83589837819+110075314176*t)%4096=(1*1019)%4096;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 4096 1=1) congr
  apply drop_at (i:=12) (r:=1019) (a:=2187) (b:=3767) same (by decide) (by decide)
  · change 4096 ≤ x;omega
  · change 2187*x+3767 < 4096*x;omega

theorem helper369 (k t : ℕ) (addr : 1452538+839808*k=24767359354+32614907904*t) :
    ¬Live (860763+497664*k) := by
  let x := 860763+497664*k
  have lin : 1*x=14676953691+19327352832*t := by dsimp [x];omega
  have congr : Nat.ModEq 65536 (1*x) (1*35419) := by
    rw [lin];change (14676953691+19327352832*t)%65536=(1*35419)%65536;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 65536 1=1) congr
  apply drop_at (i:=16) (r:=35419) (a:=59049) (b:=124909) same (by decide) (by decide)
  · change 65536 ≤ x;omega
  · change 59049*x+124909 < 65536*x;omega

theorem helper1504 (k t : ℕ) (addr : 1359226+839808*k=24767359354+32614907904*t) :
    ¬Live (805467+497664*k) := by
  let x := 805467+497664*k
  have lin : 1*x=14676953691+19327352832*t := by dsimp [x];omega
  have congr : Nat.ModEq 65536 (1*x) (1*35419) := by
    rw [lin];change (14676953691+19327352832*t)%65536=(1*35419)%65536;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 65536 1=1) congr
  apply drop_at (i:=16) (r:=35419) (a:=59049) (b:=124909) same (by decide) (by decide)
  · change 65536 ≤ x;omega
  · change 59049*x+124909 < 65536*x;omega

theorem helper1632 (k t : ℕ) (addr : 1141498+839808*k=24767359354+32614907904*t) :
    ¬Live (676443+497664*k) := by
  let x := 676443+497664*k
  have lin : 1*x=14676953691+19327352832*t := by dsimp [x];omega
  have congr : Nat.ModEq 65536 (1*x) (1*35419) := by
    rw [lin];change (14676953691+19327352832*t)%65536=(1*35419)%65536;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 65536 1=1) congr
  apply drop_at (i:=16) (r:=35419) (a:=59049) (b:=124909) same (by decide) (by decide)
  · change 65536 ≤ x;omega
  · change 59049*x+124909 < 65536*x;omega

theorem helper1640 (k t : ℕ) (addr : 1234810+839808*k=24767359354+32614907904*t) :
    ¬Live (731739+497664*k) := by
  let x := 731739+497664*k
  have lin : 1*x=14676953691+19327352832*t := by dsimp [x];omega
  have congr : Nat.ModEq 65536 (1*x) (1*35419) := by
    rw [lin];change (14676953691+19327352832*t)%65536=(1*35419)%65536;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 65536 1=1) congr
  apply drop_at (i:=16) (r:=35419) (a:=59049) (b:=124909) same (by decide) (by decide)
  · change 65536 ≤ x;omega
  · change 59049*x+124909 < 65536*x;omega

theorem helper8777 (k t : ℕ) (addr : 861562+839808*k=24767359354+32614907904*t) :
    ¬Live (510555+497664*k) := by
  let x := 510555+497664*k
  have lin : 1*x=14676953691+19327352832*t := by dsimp [x];omega
  have congr : Nat.ModEq 65536 (1*x) (1*35419) := by
    rw [lin];change (14676953691+19327352832*t)%65536=(1*35419)%65536;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 65536 1=1) congr
  apply drop_at (i:=16) (r:=35419) (a:=59049) (b:=124909) same (by decide) (by decide)
  · change 65536 ≤ x;omega
  · change 59049*x+124909 < 65536*x;omega

theorem helper8810 (k t : ℕ) (addr : 1514746+839808*k=24767359354+32614907904*t) :
    ¬Live (897627+497664*k) := by
  let x := 897627+497664*k
  have lin : 1*x=14676953691+19327352832*t := by dsimp [x];omega
  have congr : Nat.ModEq 65536 (1*x) (1*35419) := by
    rw [lin];change (14676953691+19327352832*t)%65536=(1*35419)%65536;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 65536 1=1) congr
  apply drop_at (i:=16) (r:=35419) (a:=59049) (b:=124909) same (by decide) (by decide)
  · change 65536 ≤ x;omega
  · change 59049*x+124909 < 65536*x;omega

theorem helper8813 (k t : ℕ) (addr : 1048186+839808*k=24767359354+32614907904*t) :
    ¬Live (621147+497664*k) := by
  let x := 621147+497664*k
  have lin : 1*x=14676953691+19327352832*t := by dsimp [x];omega
  have congr : Nat.ModEq 65536 (1*x) (1*35419) := by
    rw [lin];change (14676953691+19327352832*t)%65536=(1*35419)%65536;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 65536 1=1) congr
  apply drop_at (i:=16) (r:=35419) (a:=59049) (b:=124909) same (by decide) (by decide)
  · change 65536 ≤ x;omega
  · change 59049*x+124909 < 65536*x;omega

theorem helper8816 (k t : ℕ) (addr : 1328122+839808*k=24767359354+32614907904*t) :
    ¬Live (787035+497664*k) := by
  let x := 787035+497664*k
  have lin : 1*x=14676953691+19327352832*t := by dsimp [x];omega
  have congr : Nat.ModEq 65536 (1*x) (1*35419) := by
    rw [lin];change (14676953691+19327352832*t)%65536=(1*35419)%65536;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 65536 1=1) congr
  apply drop_at (i:=16) (r:=35419) (a:=59049) (b:=124909) same (by decide) (by decide)
  · change 65536 ≤ x;omega
  · change 59049*x+124909 < 65536*x;omega

theorem parent0 (k t : ℕ) (addr : 154+144*k=7951690+573308928*t) :
    ¬Live (615+576*k) := by
  let x := 615+576*k
  have lin : 1*x=31806759+2293235712*t := by dsimp [x];omega
  have congr : Nat.ModEq 256 (1*x) (1*39) := by
    rw [lin];change (31806759+2293235712*t)%256=(1*39)%256;omega
  have same := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 256 1=1) congr
  apply drop_at (i:=8) (r:=39) (a:=243) (b:=251) same (by decide) (by decide)
  · change 256 ≤ x;omega
  · change 243*x+251 < 256*x;omega
#print axioms helper8816
#print axioms parent0
end CollatzConjecture.CofactorShareDrops

namespace CollatzConjecture.CofactorShareSites
open TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy
attribute [local irreducible] paperRequests

def paidCell : List (ℕ × ℕ) := [(1671768834048,99763705162)]
theorem paid_test : cofinalTest paperRequests paidCell=true := by
  unfold cofinalTest
  apply List.any_eq_true.mpr
  refine ⟨mersenneRay,List.mem_of_getElem? request_at_one,?_⟩
  have d : cylinderPeriod ((144,10)::paidCell) mersenneRay.parentStride=22674816 := by decide +kernel
  simp only [d]
  apply List.any_eq_true.mpr
  refine ⟨1353130,List.mem_range.mpr (by decide),?_⟩
  decide +kernel
#print axioms paid_test

def failedCell : List (ℕ × ℕ) := [(61917364224,47019283786)]
theorem failed_test : cofinalTest paperRequests failedCell=true := by
  unfold cofinalTest
  apply List.any_eq_true.mpr
  refine ⟨mersenneRay,List.mem_of_getElem? request_at_one,?_⟩
  have d : cylinderPeriod ((144,10)::failedCell) mersenneRay.parentStride=839808 := by decide +kernel
  simp only [d]
  apply List.any_eq_true.mpr
  refine ⟨637738,List.mem_range.mpr (by decide),?_⟩
  decide +kernel
#print axioms failed_test
end CollatzConjecture.CofactorShareSites

namespace CollatzConjecture.CofactorShareComparison
open TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy CofactorShareRegistry
attribute [local irreducible] paperRequests
def B (z : ℕ) := 7951690+573308928*z
def C (z : ℕ) := 4188538+301989888*z
def V := rank Nat.size paperRequests 196609
def Screened := ∀ r ∈ paperRequests, check r=true

private theorem matches_of_eq {r : RequestRay} {a d k t : ℕ} (eq : parent r k=a+d*t) :
    addrMatch a d r=true := by
  let g := Nat.gcd r.parentStride d
  have e1 : r.parentStride%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have e2 : d%g=0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have e := congrArg (fun x => x%g) eq
  change (r.parentBase+r.parentStride*k)%g=(a+d*t)%g at e
  simp only [Nat.add_mod,Nat.mul_mod,e1,e2,zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod] at e
  exact beq_iff_eq.mpr e

private theorem source_live {r : RequestRay} {k : ℕ} (pos : 0 < source r k)
    (ok : drops (source r k) (source r k).size (source r k)=false) : Live (source r k) := by
  have size : (source r k).size=(source r k).log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le pos.ne'))
  exact (live_iff_drops pos).2 (size ▸ ok)

theorem parent_live (valid : Screened) (z : ℕ) (hs : S (B z)) : Live (CofactorShareMerger.n z) := by
  obtain ⟨r,hr,k,_,eq,_,ok⟩ := sparse_iff.mp hs
  have hit := matches_of_eq (a:=7951690) (d:=573308928) (t:=z) eq
  have guard := (Bool.and_eq_true_iff.mp (valid r hr)).1
  simp only [hit,Bool.not_true,Bool.false_or,List.contains_iff_mem] at guard
  simp only [parentRows,List.mem_cons,List.not_mem_nil,or_false] at guard
  rcases guard with h|h
  · subst r
    exact False.elim (CofactorShareDrops.parent0 k z eq (source_live (by change 0 < 615+576*k;omega) ok))
  · subst r
    have hn := source_live (by change 0 < 12799+6912*k;omega) ok
    change 136522+73728*k=7951690+573308928*z at eq
    have src : 12799+6912*k=CofactorShareMerger.n z := by unfold CofactorShareMerger.n;omega
    change Live (12799+6912*k) at hn
    rwa [← src]

theorem helper_never (valid : Screened) (t : ℕ) : ¬ S (C (82+108*t)) := by
  intro hs
  obtain ⟨r,hr,k,_,e,_,ok⟩ := sparse_iff.mp hs
  have eq : parent r k=24767359354+32614907904*t := by rw [e];unfold C;ring
  have hit := matches_of_eq eq
  have guard := (Bool.and_eq_true_iff.mp (valid r hr)).2
  simp only [hit,Bool.not_true,Bool.false_or,List.contains_iff_mem] at guard
  simp only [failedRows,List.mem_cons,List.not_mem_nil,or_false] at guard
  rcases guard with h | h | h | h | h | h | h | h | h | h
  · subst r;exact CofactorShareDrops.helper0 k t eq (source_live (by change 0 < 615+576*k;omega) ok)
  · subst r;exact CofactorShareDrops.helper297 k t eq (source_live (by change 0 < 699387+497664*k;omega) ok)
  · subst r;exact CofactorShareDrops.helper369 k t eq (source_live (by change 0 < 860763+497664*k;omega) ok)
  · subst r;exact CofactorShareDrops.helper1504 k t eq (source_live (by change 0 < 805467+497664*k;omega) ok)
  · subst r;exact CofactorShareDrops.helper1632 k t eq (source_live (by change 0 < 676443+497664*k;omega) ok)
  · subst r;exact CofactorShareDrops.helper1640 k t eq (source_live (by change 0 < 731739+497664*k;omega) ok)
  · subst r;exact CofactorShareDrops.helper8777 k t eq (source_live (by change 0 < 510555+497664*k;omega) ok)
  · subst r;exact CofactorShareDrops.helper8810 k t eq (source_live (by change 0 < 897627+497664*k;omega) ok)
  · subst r;exact CofactorShareDrops.helper8813 k t eq (source_live (by change 0 < 621147+497664*k;omega) ok)
  · subst r;exact CofactorShareDrops.helper8816 k t eq (source_live (by change 0 < 787035+497664*k;omega) ok)

theorem paid (valid : Screened) (t : ℕ) (hs : S (B (174+2916*t))) :
    V (C (174+2916*t)) < V (B (174+2916*t)) := by
  have hw := CofactorShareMerger.helper_sparse (4*t)
  have eq : 174+729*(4*t)=174+2916*t := by ring
  rw [eq] at hw
  have hc : S (C (174+2916*t)) := hw (parent_live valid _ hs)
  unfold V
  rw [rank_at_sparse hc,rank_at_sparse hs]
  unfold B C;omega

theorem rejected (valid : Screened) (t : ℕ) (hs : S (B (82+108*t))) :
    V (B (82+108*t)) < V (C (82+108*t)) := by
  have miss := helper_never valid t
  change ¬ sparse Nat.size paperRequests _=true at miss
  unfold V
  rw [rank_at_sparse hs,rank,if_neg miss]
  unfold B C;omega
#print axioms paid
#print axioms rejected
end CollatzConjecture.CofactorShareComparison

namespace CollatzConjecture.CofactorOriginalShares
open TriplingMersenneSupport TriplingOneFamilySparseRequests FullHorizonOccupancy
open CofactorShareComparison CofactorShareSites MixedCylinderWindow RegistryParentCover OriginalSourceShareTransfer Classical

private theorem valid : Screened := fun _ hr => CofactorShareRegistry.registry hr

/-- Every original sparse parent in the paid progression buys the actual comparison. -/
theorem paid_step {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (t : ℕ) (live : S (B (174+2916*t)))
    (below : TriplingAgreementBelowWith V P (B (174+2916*t))) :
    P (B (174+2916*t)) ↔ P (9*B (174+2916*t)-1) := by
  let z := 174+2916*t
  apply TriplingProfile214UniformCofactor.at_original_price inv V 13 (91+6561*z) z
    (by decide) (by omega)
  · dsimp [z];omega
  · change 19683*(91+6561*(174+2916*t))%4=3
    omega
  · exact below
  · exact paid valid t live

theorem failed_price (t : ℕ) (live : S (B (82+108*t))) :
    V (B (82+108*t)) < V (C (82+108*t)) := rejected valid t live

private theorem cells (m a b : ℕ) (lt : a < m) :
    ParentCylinder [(m,a)] b ↔ ∃ t, b=a+m*t := by
  simp only [ParentCylinder,List.mem_singleton,forall_eq,Nat.ModEq,Nat.mod_eq_of_lt lt]
  constructor
  · intro h
    exact ⟨b/m,by have e := Nat.mod_add_div b m;rw [h] at e;exact e.symm⟩
  · rintro ⟨t,rfl⟩
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

theorem paid_on_cell {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (b : ℕ) (hs : S b) (cell : ParentCylinder paidCell b)
    (below : TriplingAgreementBelowWith V P b) : P b ↔ P (9*b-1) := by
  obtain ⟨t,ht⟩ := (cells 1671768834048 99763705162 b (by decide)).1 cell
  have eq : b=B (174+2916*t) := by rw [ht];unfold B;ring
  rw [eq] at hs below ⊢
  exact paid_step inv t hs below

theorem failed_on_cell (b : ℕ) (hs : S b) (cell : ParentCylinder failedCell b) :
    ∃ t, b=B (82+108*t) ∧ V b < V (C (82+108*t)) := by
  obtain ⟨t,ht⟩ := (cells 61917364224 47019283786 b (by decide)).1 cell
  have eq : b=B (82+108*t) := by rw [ht];unfold B;ring
  exact ⟨t,eq,by rw [eq] at hs ⊢;exact failed_price t hs⟩

def OccupiesShare (cs : List (ℕ × ℕ)) : Prop :=
    (∃ K>0, ∃ L₀, ∀ L≥L₀, (actual L).card ≤ K*((actual L).filter (ParentCylinder cs)).card) ∧
    (∃ K>0, ∃ X₀, ∀ X≥X₀, (sites X).card ≤ K*((sites X).filter (ParentCylinder cs)).card)

private theorem share (cs : List (ℕ × ℕ)) (mods : ∀ c ∈ cs, 0 < c.1)
    (test : cofinalTest paperRequests cs=true) : OccupiesShare cs :=
  ⟨(cofinalTest_iff_band_share cs mods).1 test,cofinalTest_cutoff_share cs mods test⟩

theorem both_positive : OccupiesShare paidCell ∧ OccupiesShare failedCell :=
  ⟨share _ (by simp [paidCell]) paid_test,share _ (by simp [failedCell]) failed_test⟩
#print axioms paid_on_cell
#print axioms failed_on_cell
#print axioms both_positive
end CollatzConjecture.CofactorOriginalShares
