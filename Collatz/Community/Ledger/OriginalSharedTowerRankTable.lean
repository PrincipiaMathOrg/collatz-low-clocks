import Collatz.Community.Ledger.TriplingPaperPackedTable

/-! # Pricing the two tower partners against every incident request

A dyadic neighbourhood of −166/729 determines which of the published
requests can supply the parent. On each compatible affine request we
check the constant and linear coefficients needed to put the larger
partner below its source. The calculation includes all 18,822 rows.
-/
namespace CollatzConjecture.OriginalSharedTowerRankTable

open TriplingOneFamilySparseRequests TriplingMersenneSupport TriplingPaperOccupancyCensus
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 10000000

structure Bound where
  bits : ℕ
  residue : ℕ
  height : ℕ
  deriving DecidableEq

def bounds : List Bound :=
  [⟨7,643690,48⟩,⟨8,1483498,46⟩,⟨9,3163114,44⟩,⟨10,6522346,40⟩,
   ⟨11,6522346,33⟩,⟨12,19959274,20⟩,⟨14,73706986,18⟩]

def Bound.modulus (b : Bound) := 2^b.bits*6561

def Bound.Check (b : Bound) (r : RequestRay) : Prop :=
  let g:=r.parentStride.gcd b.modulus
  r.parentBase%g≠b.residue%g ∨
    (2^(b.height-1)*(8192*r.parentBase+25) ≤ 3^b.height*r.sourceBase ∧
     2^(b.height-1)*(8192*r.parentStride) ≤ 3^b.height*r.sourceStride)

instance (b : Bound) (r : RequestRay) : Decidable (b.Check r) := by unfold Bound.Check;infer_instance

private def checkedRay (r : RequestRay) := bounds.all (fun b=>decide (b.Check r))
private instance : Inhabited PackedChunk := ⟨⟨0,0,0,0⟩⟩
private def rows (c : PackedChunk) := certifiedReader c.count c.start c.bits
private def chunk (c : PackedChunk) := (rows c).all checkedRay
private def group (cs : List PackedChunk) := cs.all chunk

private theorem entries (cs : List PackedChunk) (n : ℕ) (size : cs.length=n)
    (cert : ∀ i : Fin n,chunk (cs[i.val]!)=true) : group cs=true := by
  apply List.all_eq_true.mpr
  intro c member
  obtain ⟨i,hi,eqn⟩:=List.mem_iff_getElem.mp member
  have yes:=cert ⟨i,size ▸ hi⟩
  change chunk (cs[i]!)=true at yes
  rwa [getElem!_pos cs i hi,eqn] at yes

private theorem group00 : group numericGroup00=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group01 : group numericGroup01=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group02 : group numericGroup02=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group03 : group numericGroup03=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group04 : group numericGroup04=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group05 : group numericGroup05=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group06 : group numericGroup06=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group07 : group numericGroup07=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group08 : group numericGroup08=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group09 : group numericGroup09=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group10 : group numericGroup10=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group11 : group numericGroup11=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group12 : group numericGroup12=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group13 : group numericGroup13=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group14 : group numericGroup14=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group15 : group numericGroup15=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group16 : group numericGroup16=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group17 : group numericGroup17=true := by
  apply entries _ 16 rfl;intro i;fin_cases i <;> decide +kernel

private theorem group18 : group numericGroup18=true := by
  apply entries _ 7 rfl;intro i;fin_cases i <;> decide +kernel

theorem check_ray {r : RequestRay} (mem : r∈paperRequests) {b : Bound} (used : b∈bounds) : b.Check r := by
  have packed : verifiedPackedGroups.all group=true := by
    change [numericGroup00,numericGroup01,numericGroup02,numericGroup03,numericGroup04,
      numericGroup05,numericGroup06,numericGroup07,numericGroup08,numericGroup09,
      numericGroup10,numericGroup11,numericGroup12,numericGroup13,numericGroup14,
      numericGroup15,numericGroup16,numericGroup17,numericGroup18].all group=true
    simp only [List.all_cons,List.all_nil,group00,group01,group02,group03,group04,group05,
      group06,group07,group08,group09,group10,group11,group12,group13,group14,group15,
      group16,group17,group18,Bool.true_and]
  have check : checkedRay r=true := by
    rw [original_numeric_rows] at mem
    rcases List.mem_append.mp mem with init|tail
    · exact List.all_eq_true.mp (by decide +kernel : initialRequests.all checkedRay=true) r init
    · obtain ⟨c,hc,hr⟩:=List.mem_flatMap.mp tail
      obtain ⟨g,hg,hc⟩:=List.mem_flatten.mp hc
      exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp packed g hg) c hc) r hr
  exact of_decide_eq_true (List.all_eq_true.mp check b used)

theorem phase_data {b : Bound} (m : b∈bounds) :
    7 ≤ b.bits ∧ 18 ≤ b.height ∧ 2^b.bits∣729*b.residue+166 ∧ 6561∣8192*b.residue+25 := by
  have all : bounds.all (fun q=>decide (7 ≤ q.bits ∧ 18 ≤ q.height ∧
    2^q.bits∣729*q.residue+166 ∧ 6561∣8192*q.residue+25))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all b m)

#print axioms check_ray
end CollatzConjecture.OriginalSharedTowerRankTable
