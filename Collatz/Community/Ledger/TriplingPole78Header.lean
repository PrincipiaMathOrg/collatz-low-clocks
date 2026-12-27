import Collatz.Community.Ledger.TriplingPaperPackedTable

/-! Full paper-table certificate at the binary pole 243k+17=0 mod 2^78.
The short search computes a representative; the guard independently checks
its affine congruence, the price bound and the contracting source prefix. -/
namespace CollatzConjecture.TriplingPole78ThreeRows
open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus

def poleIndex : ℕ := 133081340225067203388437
def poleParent : ℕ := 10+144*poleIndex
def ray0 : RequestRay := ⟨615,576,154,144⟩
def ray12172 : RequestRay := ⟨507903,497664,150490,147456⟩
def ray13203 : RequestRay := ⟨561151,497664,1330138,1179648⟩
def special (r : RequestRay) : Prop := r=ray0 ∨ r=ray12172 ∨ r=ray13203
instance (r : RequestRay) : Decidable (special r) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def possible (r : RequestRay) : Bool :=
  let m := Nat.gcd r.parentStride (2^82)
  decide (r.parentBase % m = poleParent % m)

def binaryPart (r : RequestRay) : ℕ := (Nat.gcd r.parentStride (2^82)).log2

/-- For odd a and even x=1-a modulo 2^35, the telescoping product
(1+x)(1+x^2)...(1+x^32) is an inverse modulo 2^35. The Boolean guard
independently verifies the resulting cofactor against the original parent. -/
private def cofInverse (a : ℕ) : ℕ :=
  let x := 2^35+1-a%2^35
  (1+x)*(1+x^2)*(1+x^4)*(1+x^8)*(1+x^16)*(1+x^32)

def checkedParameter (r : RequestRay) : ℕ :=
  let g := 2^(binaryPart r)
  (((poleParent-r.parentBase)/g) * cofInverse (r.parentStride/g))%2^35

def Guards (r : RequestRay) : Prop :=
  let h := binaryPart r
  let oddPart := r.parentStride/2^h
  r.parentStride=2^h*oddPart ∧ Odd oddPart ∧ h+35≤82 ∧
  r.parentBase≤196609*r.sourceBase ∧ r.parentStride≤196609*r.sourceStride ∧
  parent r (checkedParameter r) % 2^(h+35) = poleParent % 2^(h+35)

instance (r : RequestRay) : Decidable (Guards r) := by unfold Guards; infer_instance

def allowed (r : RequestRay) : Bool :=
  !possible r || decide (special r) ||
    (decide (Guards r) && !scanPrefixes 35 (source r (checkedParameter r)) 1 1)

/-- One pass records the number of compatible rays and the validity of
all the guards on the rows outside the three named rays. -/
def score (rs : List RequestRay) : ℕ × Bool := (rs.countP possible, rs.all allowed)
def merge (x y : ℕ × Bool) : ℕ × Bool := (x.1+y.1,x.2 && y.2)
def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def groupScore (ps : List PackedChunk) := score (ps.flatMap readChunk)

theorem score_append (xs ys : List RequestRay) :
    score (xs++ys)=merge (score xs) (score ys) := by
  simp [score,merge]

theorem group_split (gg : List (List PackedChunk)) :
    score (gg.flatten.flatMap readChunk)=gg.foldr (fun g v => merge (groupScore g) v) (0,true) := by
  induction gg with
  | nil => rfl
  | cons g gg ih => simp only [List.flatten_cons,List.flatMap_append,List.foldr_cons,score_append,ih,groupScore]

set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

private def chunk12172 : PackedChunk := numericGroup11[14]'(by decide)
private def chunk13203 : PackedChunk := numericGroup12[14]'(by decide)

private theorem original_row_mem {grp : List PackedChunk} {p : PackedChunk} {r : RequestRay}
    (hg : grp ∈ verifiedPackedGroups) (hc : p ∈ grp)
    (hr : r∈certifiedReader p.count p.start p.bits) : r∈paperRequests := by
  rw [original_numeric_rows]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,List.mem_flatten.mpr ⟨grp,hg,hc⟩,hr⟩)

set_option maxRecDepth 200000 in
theorem three_original_rows : ray0∈paperRequests ∧ ray12172∈paperRequests ∧ ray13203∈paperRequests := by
  refine ⟨List.mem_of_getElem? (show paperRequests[0]?=some ray0 from rfl),?_,?_⟩
  · exact original_row_mem
      (List.mem_of_getElem? (show verifiedPackedGroups[11]?=some numericGroup11 from rfl))
      (List.mem_of_getElem? (show numericGroup11[14]?=some chunk12172 from rfl))
      (List.mem_of_getElem? (show (certifiedReader chunk12172.count chunk12172.start chunk12172.bits)[10]?=some ray12172 from rfl))
  · exact original_row_mem
      (List.mem_of_getElem? (show verifiedPackedGroups[12]?=some numericGroup12 from rfl))
      (List.mem_of_getElem? (show numericGroup12[14]?=some chunk13203 from rfl))
      (List.mem_of_getElem? (show (certifiedReader chunk13203.count chunk13203.start chunk13203.bits)[17]?=some ray13203 from rfl))

#print axioms three_original_rows
end CollatzConjecture.TriplingPole78ThreeRows
