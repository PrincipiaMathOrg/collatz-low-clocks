import Collatz.Community.Ledger.OneFamilySparse14310Adjacent

namespace CollatzConjecture.OneFamilySparse14310SecondForms
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private replay result from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

structure Phase where
  g : ℕ
  e : ℕ
  start : ℕ
  period : ℕ
  v : ℕ
  dv : ℕ

def b (p : Phase) := 534757258+1528823808*p.start
def d (p : Phase) := 1528823808*p.period
def quotient (p : Phase) (j : ℕ) := p.v+p.dv*j
def pow3 (e : ℕ) := 3^(e/2+1+e%2)
def other (e v : ℕ) := pow3 e*v+1+e%2
def qbuyer (p : Phase) (j : ℕ) := OneFamilySparse14310Adjacent.buyer (3*(p.start+p.period*j))
def clock (p : Phase) := 22+p.g+p.e
def Valid (p : Phase) : Prop :=
  0<p.v ∧ p.v<b p ∧ p.dv≤d p ∧ other p.e p.v<b p ∧ pow3 p.e*p.dv≤d p ∧
  p.v%2=1 ∧ p.dv%2=0 ∧
  replay (clock p) (b p) (d p) = some (other p.e p.v,pow3 p.e*p.dv) ∧
  replay (clock p) (9*b p-1) (9*d p) = some (p.v,p.dv)
instance (p : Phase) : Decidable (Valid p) := by unfold Valid; infer_instance
def Ready (p : Phase) : Prop := 196609*p.v≤b p ∧ 196609*p.dv≤d p
instance (p : Phase) : Decidable (Ready p) := by unfold Ready; infer_instance

private theorem afford (p : Phase) (j : ℕ) : b p+d p*j=qbuyer p j := by
  unfold b d qbuyer OneFamilySparse14310Adjacent.buyer; ring
private theorem right (p : Phase) (j : ℕ) :
    other p.e p.v+pow3 p.e*p.dv*j=other p.e (quotient p j) := by
  unfold other quotient; ring

theorem original_iff (p : Phase) (ok : Valid p) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a)) :
    Q P (qbuyer p j) ↔ (P (quotient p j) ↔ P (other p.e (quotient p j))) := by
  rcases ok with ⟨_,_,_,_,_,_,_,first,second⟩
  have l := (label_iterate inv (clock p) (b p+d p*j)).trans
    (Iff.of_eq (congrArg P (result _ _ _ _ _ j first)))
  have r := (label_iterate inv (clock p) (9*b p-1+9*d p*j)).trans
    (Iff.of_eq (congrArg P (result _ _ _ _ _ j second)))
  have pos : 0<b p := by unfold b; omega
  have hu : 9*b p-1+9*d p*j=9*(b p+d p*j)-1 := by rw [Nat.mul_add,Nat.mul_assoc]; omega
  rw [afford, right] at l
  rw [hu,afford] at r
  change P (9*qbuyer p j-1) ↔ P (quotient p j) at r
  change (P (qbuyer p j) ↔ P (9*qbuyer p j-1)) ↔ _
  exact ⟨fun h => r.symm.trans (h.symm.trans l), fun h => l.trans (h.symm.trans r.symm)⟩

theorem genuine_cost (p : Phase) (ok : Valid p) (j : ℕ) :
    0<quotient p j ∧ quotient p j<qbuyer p j ∧ other p.e (quotient p j)<qbuyer p j := by
  rcases ok with ⟨pos,lt,le,lt2,le2,_,_,_,_⟩
  rw [←afford,←right]
  exact ⟨Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _),
    Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right j le),
    Nat.add_lt_add_of_lt_of_le lt2 (Nat.mul_le_mul_right j le2)⟩

theorem one_label (p : Phase) (ok : Valid p) (cash : Ready p) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a))
    (below : TriplingAgreementBelowWith V P (qbuyer p j)) :
    Q P (qbuyer p j) ↔ (P (other p.e (quotient p j)) ↔ P 1) := by
  have floor : qbuyer p j≤V (qbuyer p j) := by unfold V rank; split <;> omega
  have fee : 196609*quotient p j≤qbuyer p j := by
    rw [←afford]; unfold quotient
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_le_add cash.1 (Nat.mul_le_mul_right j cash.2)
  have paid := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below (genuine_cost p ok j).1 (fee.trans floor)
  rw [original_iff p ok j inv]
  exact ⟨fun h => h.symm.trans paid, fun h => paid.trans h.symm⟩

def phases : List Phase := [
  ⟨1,2,6,32,17083585,86093442⟩,
  ⟨2,1,16,32,131963357,258280326⟩,
  ⟨2,2,0,64,1411597,258280326⟩,
  ⟨2,3,96,128,194416043,258280326⟩,
  ⟨3,1,28,64,343227719,774840978⟩,
  ⟨3,2,124,128,752744593,774840978⟩,
  ⟨3,3,188,256,570082541,774840978⟩,
  ⟨3,4,316,512,478751515,774840978⟩,
  ⟨3,5,60,1024,45665513,774840978⟩,
  ⟨3,6,572,2048,216543001,774840978⟩,
  ⟨3,7,1596,4096,301981745,774840978⟩,
  ⟨3,8,3644,8192,344701117,774840978⟩,
  ⟨3,9,7740,16384,366060803,774840978⟩,
  ⟨3,10,32316,32768,764161135,774840978⟩,
  ⟨3,12,114236,131072,675315895,774840978⟩,
  ⟨3,13,48700,262144,143947703,774840978⟩,
  ⟨4,1,100,128,1822385729,2324522934⟩,
  ⟨5,1,20,256,554338343,6973568802⟩,
  ⟨5,2,404,512,5507345773,6973568802⟩,
  ⟨5,3,660,1024,4497065087,6973568802⟩,
  ⟨5,4,148,2048,505140343,6973568802⟩,
  ⟨5,5,3220,4096,5482746773,6973568802⟩,
  ⟨5,6,5268,8192,4484765587,6973568802⟩,
  ⟨5,7,1172,16384,498990593,6973568802⟩,
  ⟨5,8,9364,32768,1992887497,6973568802⟩,
  ⟨5,10,58516,131072,3113310175,6973568802⟩,
  ⟨5,11,255124,262144,6786831689,6973568802⟩,
  ⟨6,1,52,512,2139051665,20920706406⟩,
  ⟨6,2,820,1024,16760055637,20920706406⟩,
  ⟨6,3,308,2048,3149851217,20920706406⟩,
  ⟨6,4,3380,4096,17265455413,20920706406⟩,
  ⟨6,5,1332,8192,3402551105,20920706406⟩,
  ⟨6,6,13620,16384,17391805357,20920706406⟩,
  ⟨6,7,5428,32768,3465726077,20920706406⟩,
  ⟨6,8,54580,65536,17423392843,20920706406⟩,
  ⟨6,9,87348,131072,13941873023,20920706406⟩,
  ⟨6,10,152884,262144,12201113113,20920706406⟩,
  ⟨6,11,21812,524288,870379955,20920706406⟩,
  ⟨6,12,283956,1048576,5665366579,20920706406⟩,
  ⟨6,14,1856820,4194304,9261606547,20920706406⟩,
  ⟨6,15,3953972,8388608,9860979875,20920706406⟩,
  ⟨8,1,1396,2048,128375788457,188286357654⟩,
  ⟨8,2,372,4096,17116304815,188286357654⟩,
  ⟨8,3,2420,8192,55629741821,188286357654⟩,
  ⟨9,1,116,4096,16045222385,564859072962⟩]

def oneLabelPhases : List Phase := [
  ⟨3,12,114236,131072,675315895,774840978⟩,
  ⟨3,13,48700,262144,143947703,774840978⟩,
  ⟨6,14,1856820,4194304,9261606547,20920706406⟩,
  ⟨6,15,3953972,8388608,9860979875,20920706406⟩]

theorem all_valid : phases.all (fun p => decide (Valid p))=true := by decide +kernel
theorem four_checked : oneLabelPhases.all (fun p => decide (Valid p ∧ Ready p))=true := by decide +kernel

theorem original (p : Phase) (mem : p∈phases) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a)) :
    Q P (qbuyer p j) ↔ (P (quotient p j) ↔ P (other p.e (quotient p j))) :=
  original_iff p (of_decide_eq_true (List.all_eq_true.mp all_valid p mem)) j inv

theorem four_original (p : Phase) (mem : p∈oneLabelPhases) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a))
    (below : TriplingAgreementBelowWith V P (qbuyer p j)) :
    Q P (qbuyer p j) ↔ (P (other p.e (quotient p j)) ↔ P 1) := by
  have h : Valid p ∧ Ready p := of_decide_eq_true (List.all_eq_true.mp four_checked p mem)
  exact one_label p h.1 h.2 j inv below
#print axioms original
#print axioms genuine_cost
#print axioms four_original
end CollatzConjecture.OneFamilySparse14310SecondForms
