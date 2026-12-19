import Collatz.Community.Ledger.Row314OwnerFloorDiscount
import Collatz.Community.Ledger.Row314FloorTable
import Collatz.Community.Ledger.Row314CycleBlock

namespace CollatzConjecture.Row314RelayPermit
open ThreeHeightSixGateCertificates (Form value upper)
open Row314CommonRank (Below parent)
open Row314CriticalTransfer (Inv)
open Row314NestedSiblingRule (Mark price Owner)
open Row314RecursiveTerminalRays (Ray used)
open Row314CycleBlock (Match labels)
open Row314FloorTable (sub subst_value)
open Row314OwnerFloorDiscount (Floor floor_mark)
open Row314EnvelopePaths (Claim)
open ThreeLowPairRank (Q)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 120000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192

abbrev focus : Form := ⟨549639192458386,1352605460594688⟩
def Permit (f : Form) : Prop :=
  Ray 2359 f ∧ 0 < f.constant ∧ f.constant < focus.constant ∧ f.slope ≤ focus.slope
def Access (P : ℕ → Prop) (k : ℕ) : Prop :=
  ∀ {f : Form}, Permit f → (P (value f k) ↔ P (value (upper f) k))

variable {P extra : ℕ → Prop} {h k : ℕ} {d : Claim}

theorem admitted (owner : Owner extra 2359 d h k) (fl : Floor (parent h))
    (cash : price extra (value focus k)=value focus k)
    (l : Below (price extra) P (value focus k)) : Access P k := by
  classical
  obtain ⟨gd,res,five,chosen⟩ := owner
  rintro f ⟨ray,p,a,s⟩
  have m : Mark extra (value f k) := floor_mark gd res five fl chosen (used ray k)
  have one := m.1.1
  have fee : price extra (value f k)=value f k := Row314CostlyTerminalLift.at_discount m
  have small : value f k < value focus k :=
    Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right k s)
  rw [upper_value f k p]
  exact l _ (by omega) (by omega) (fee.trans_lt (small.trans_eq cash.symm))

theorem move (i : Inv P) (p : Form) (t : ℕ) (x y : Form) (a b : ℕ)
    (ok : Match (sub x p) (sub y p) a b) :
    P (value x (value p t)) ↔ P (value y (value p t)) := by
  have m := labels i ok t
  rw [subst_value,subst_value] at m
  exact m

/-- Each helper is reached through its own exact rebase from node 2359. -/
abbrev g2 : Form := ⟨736292242,1811939328⟩
theorem gate2 : Permit g2 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.leaf (i:=2359) (f:=⟨736292242,1811939328⟩) (by decide +kernel))

abbrev g3 : Form := ⟨1863739666,4586471424⟩
theorem gate3 : Permit g3 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.leaf (i:=2130) (f:=⟨16410898,63700992⟩) (by decide +kernel)))

abbrev g6 : Form := ⟨8386828498,20639121408⟩
theorem gate6 : Permit g6 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.via (i:=2130) (j:=1978) (a:=74) (s:=288) (by decide +kernel)
    (Ray.leaf (i:=1978) (f:=⟨194770,995328⟩) (by decide +kernel))))

abbrev g7 : Form := ⟨8835506578,21743271936⟩
theorem gate7 : Permit g7 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.leaf (i:=2130) (f:=⟨77799826,301989888⟩) (by decide +kernel)))

abbrev g9 : Form := ⟨14909917330,36691771392⟩
theorem gate9 : Permit g9 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.via (i:=2130) (j:=1978) (a:=74) (s:=288) (by decide +kernel)
    (Ray.leaf (i:=1978) (f:=⟨346258,1769472⟩) (by decide +kernel))))

abbrev g10 : Form := ⟨106026079186,260919263232⟩
theorem gate10 : Permit g10 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.leaf (i:=2130) (f:=⟨933598162,3623878656⟩) (by decide +kernel)))

abbrev g15 : Form := ⟨2862704139346,7044820107264⟩
theorem gate15 : Permit g15 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.leaf (i:=2130) (f:=⟨25207151698,97844723712⟩) (by decide +kernel)))

abbrev g16 : Form := ⟨3392834527378,8349416423424⟩
theorem gate16 : Permit g16 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.leaf (i:=2130) (f:=⟨29875134610,115964116992⟩) (by decide +kernel)))

abbrev g19 : Form := ⟨13571338142098,33397665693696⟩
theorem gate19 : Permit g19 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.leaf (i:=2130) (f:=⟨119500571026,463856467968⟩) (by decide +kernel)))

abbrev g21 : Form := ⟨61071021639442,150289495621632⟩
theorem gate21 : Permit g21 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.leaf (i:=2130) (f:=⟨537752569618,2087354105856⟩) (by decide +kernel)))

abbrev g22 : Form := ⟨68704899057298,169075682574336⟩
theorem gate22 : Permit g22 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.via (i:=2130) (j:=1978) (a:=74) (s:=288) (by decide +kernel)
    (Ray.leaf (i:=1978) (f:=⟨1595557522,8153726976⟩) (by decide +kernel))))

abbrev g25 : Form := ⟨309172045757842,760840571584512⟩
theorem gate25 : Permit g25 := by
  refine ⟨?_,by decide +kernel⟩
  exact (Ray.via (i:=2359) (j:=2130) (a:=29) (s:=72) (by decide +kernel)
    (Ray.via (i:=2130) (j:=1978) (a:=74) (s:=288) (by decide +kernel)
    (Ray.leaf (i:=1978) (f:=⟨7180008850,36691771392⟩) (by decide +kernel))))

inductive Schedule : ℕ → Prop where
  | phase0 (t : ℕ) : Schedule (value ⟨803756,1048576⟩ t)
  | phase1 (t : ℕ) : Schedule (value ⟨325464,1048576⟩ t)
  | phase2 (t : ℕ) : Schedule (value ⟨1003288,2097152⟩ t)
  | phase3 (t : ℕ) : Schedule (value ⟨5930115,8388608⟩ t)
  | phase4 (t : ℕ) : Schedule (value ⟨8185608,8388608⟩ t)
  | phase5 (t : ℕ) : Schedule (value ⟨4596511,8388608⟩ t)

theorem case0 (i : Inv P) (t : ℕ) (a : Access P (value ⟨803756,1048576⟩ t)) :
    P (value focus (value ⟨803756,1048576⟩ t)) ↔ P (value (upper focus) (value ⟨803756,1048576⟩ t)) := by
  exact (move i ⟨803756,1048576⟩ t focus g25 56 52 (by decide +kernel)).trans (
    (a gate25).trans (
    (move i ⟨803756,1048576⟩ t (upper g25) (upper g6) 52 40 (by decide +kernel)).trans (
    (a gate6).symm.trans (
    (move i ⟨803756,1048576⟩ t g6 g22 40 53 (by decide +kernel)).trans (
    (a gate22).trans (
    (move i ⟨803756,1048576⟩ t (upper g22) (upper focus) 53 56 (by decide +kernel))))))))

theorem case1 (i : Inv P) (t : ℕ) (a : Access P (value ⟨325464,1048576⟩ t)) :
    P (value focus (value ⟨325464,1048576⟩ t)) ↔ P (value (upper focus) (value ⟨325464,1048576⟩ t)) := by
  exact (move i ⟨325464,1048576⟩ t focus g25 56 52 (by decide +kernel)).trans (
    (a gate25).trans (
    (move i ⟨325464,1048576⟩ t (upper g25) (upper g6) 52 40 (by decide +kernel)).trans (
    (a gate6).symm.trans (
    (move i ⟨325464,1048576⟩ t g6 g22 40 53 (by decide +kernel)).trans (
    (a gate22).trans (
    (move i ⟨325464,1048576⟩ t (upper g22) (upper focus) 53 56 (by decide +kernel))))))))

theorem case2 (i : Inv P) (t : ℕ) (a : Access P (value ⟨1003288,2097152⟩ t)) :
    P (value focus (value ⟨1003288,2097152⟩ t)) ↔ P (value (upper focus) (value ⟨1003288,2097152⟩ t)) := by
  exact (move i ⟨1003288,2097152⟩ t focus g25 57 53 (by decide +kernel)).trans (
    (a gate25).trans (
    (move i ⟨1003288,2097152⟩ t (upper g25) g9 53 45 (by decide +kernel)).trans (
    (a gate9).trans (
    (move i ⟨1003288,2097152⟩ t (upper g9) (upper g10) 45 51 (by decide +kernel)).trans (
    (a gate10).symm.trans (
    (move i ⟨1003288,2097152⟩ t g10 g22 51 54 (by decide +kernel)).trans (
    (a gate22).trans (
    (move i ⟨1003288,2097152⟩ t (upper g22) (upper focus) 54 57 (by decide +kernel))))))))))

theorem case3 (i : Inv P) (t : ℕ) (a : Access P (value ⟨5930115,8388608⟩ t)) :
    P (value focus (value ⟨5930115,8388608⟩ t)) ↔ P (value (upper focus) (value ⟨5930115,8388608⟩ t)) := by
  exact (move i ⟨5930115,8388608⟩ t focus g25 59 55 (by decide +kernel)).trans (
    (a gate25).trans (
    (move i ⟨5930115,8388608⟩ t (upper g25) (upper g10) 55 53 (by decide +kernel)).trans (
    (a gate10).symm.trans (
    (move i ⟨5930115,8388608⟩ t g10 (upper g15) 53 53 (by decide +kernel)).trans (
    (a gate15).symm.trans (
    (move i ⟨5930115,8388608⟩ t g15 g21 53 59 (by decide +kernel)).trans (
    (a gate21).trans (
    (move i ⟨5930115,8388608⟩ t (upper g21) (upper g19) 59 60 (by decide +kernel)).trans (
    (a gate19).symm.trans (
    (move i ⟨5930115,8388608⟩ t g19 g7 60 51 (by decide +kernel)).trans (
    (a gate7).trans (
    (move i ⟨5930115,8388608⟩ t (upper g7) g22 51 56 (by decide +kernel)).trans (
    (a gate22).trans (
    (move i ⟨5930115,8388608⟩ t (upper g22) (upper focus) 56 59 (by decide +kernel))))))))))))))))

theorem case4 (i : Inv P) (t : ℕ) (a : Access P (value ⟨8185608,8388608⟩ t)) :
    P (value focus (value ⟨8185608,8388608⟩ t)) ↔ P (value (upper focus) (value ⟨8185608,8388608⟩ t)) := by
  exact (move i ⟨8185608,8388608⟩ t focus g25 59 55 (by decide +kernel)).trans (
    (a gate25).trans (
    (move i ⟨8185608,8388608⟩ t (upper g25) (upper g2) 55 49 (by decide +kernel)).trans (
    (a gate2).symm.trans (
    (move i ⟨8185608,8388608⟩ t g2 g19 49 60 (by decide +kernel)).trans (
    (a gate19).trans (
    (move i ⟨8185608,8388608⟩ t (upper g19) (upper g21) 60 59 (by decide +kernel)).trans (
    (a gate21).symm.trans (
    (move i ⟨8185608,8388608⟩ t g21 g15 59 53 (by decide +kernel)).trans (
    (a gate15).trans (
    (move i ⟨8185608,8388608⟩ t (upper g15) g22 53 56 (by decide +kernel)).trans (
    (a gate22).trans (
    (move i ⟨8185608,8388608⟩ t (upper g22) (upper focus) 56 59 (by decide +kernel))))))))))))))

theorem case5 (i : Inv P) (t : ℕ) (a : Access P (value ⟨4596511,8388608⟩ t)) :
    P (value focus (value ⟨4596511,8388608⟩ t)) ↔ P (value (upper focus) (value ⟨4596511,8388608⟩ t)) := by
  exact (move i ⟨4596511,8388608⟩ t focus g25 59 55 (by decide +kernel)).trans (
    (a gate25).trans (
    (move i ⟨4596511,8388608⟩ t (upper g25) g16 55 58 (by decide +kernel)).trans (
    (a gate16).trans (
    (move i ⟨4596511,8388608⟩ t (upper g16) g3 58 44 (by decide +kernel)).trans (
    (a gate3).trans (
    (move i ⟨4596511,8388608⟩ t (upper g3) g22 44 56 (by decide +kernel)).trans (
    (a gate22).trans (
    (move i ⟨4596511,8388608⟩ t (upper g22) (upper focus) 56 59 (by decide +kernel))))))))))

theorem pay (i : Inv P) (s : Schedule k) (a : Access P k) :
    P (value focus k) ↔ P (value (upper focus) k) := by
  cases s with
  | phase0 t => exact case0 i t a
  | phase1 t => exact case1 i t a
  | phase2 t => exact case2 i t a
  | phase3 t => exact case3 i t a
  | phase4 t => exact case4 i t a
  | phase5 t => exact case5 i t a

theorem paid39 (i : Inv P) (owner : Owner extra 2359 d h k)
    (fl : Floor (parent h)) (permit : Schedule k)
    (cash : price extra (value focus k)=value focus k)
    (l : Below (price extra) P (value focus k)) : Q P (value focus k) := by
  have a : Access P k := admitted owner fl cash l
  have result := pay i permit a
  rw [upper_value focus k (by decide +kernel)] at result
  exact result

#print axioms admitted
#print axioms move
#print axioms pay
#print axioms paid39
end CollatzConjecture.Row314RelayPermit
