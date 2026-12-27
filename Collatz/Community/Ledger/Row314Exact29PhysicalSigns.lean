import Collatz.Community.Ledger.Row314Exact29PhysicalData

namespace CollatzConjecture.Row314Exact29PhysicalSigns

open Row314CrestSignatureModel (Slot minus)
set_option maxRecDepth 6500
set_option maxHeartbeats 1400000

/-- The finite ordinal range has exactly the published table length. -/
theorem case_count : caseRows.size=104 := by unfold caseRows; decide +kernel

/-- The imported meeting is definitionally an equality of two finite ordinary iterates. -/
theorem ordinary_meets (x y : ℕ) : Row314SmallerTransfers.Meets x y ↔
    ∃ a b : ℕ, shortcutStep^[a] x=shortcutStep^[b] y := Iff.rfl

private theorem case_of_leaf (t : ℕ) (l : Leaf) (good : Valid l) (eqr : t%l.m=l.r) :
    ∃ j : Fin 104, (caseAt j).1=t%16 ∧
    ∀ i : Fin 12, (caseAt j).2.testBit i.val=minus (head t i+1) := by
  obtain ⟨hu,hd,_,hib,slots⟩ := good
  let n := t/l.m
  have ht : l.r+l.m*n=t := by simpa only [n,←eqr] using Nat.mod_add_div t l.m
  let b := minus (l.u+l.v*n)
  refine ⟨⟨l.index b,(hib b).1⟩,?_,?_⟩
  · change (caseRows[l.index b]?.getD (0,0)).1=t%16
    rw [(hib b).2,←eqr,Nat.mod_mod_of_dvd t hd]
  · intro i
    let s := l.slot i
    obtain ⟨hs,ha,hRun,hmasks⟩ := slots i
    change (caseRows[l.index b]?.getD (0,0)).2.testBit i.val=minus (head t i+1)
    rw [hmasks b]
    have e := Row314AffineWordReplay.sound _ _ _ _ _ hRun n
    have hhead : head t i + 1 = s.a l.u + s.b l.v*n := by
      unfold head
      rw [start_eq,←ht,show startA i+startB i*(l.r+l.m*n) =
        (startA i+startB i*l.r)+(startB i*l.m)*n by ring,e]
      change s.a l.u-1+s.b l.v*n+1=s.a l.u+s.b l.v*n
      calc
        _ = (s.a l.u-1+1) + s.b l.v*n := by ac_rfl
        _ = _ := by rw [Nat.sub_add_cancel (show 1 ≤ s.a l.u from ha)]
    rw [hhead]
    exact (Slot.sound s l.u l.v n hu hs).symm

/-- Every natural cofactor has one of the 104 frozen twelve-reading records, including
the true phase. Each bit is a character of the actual ordinary iterate. -/
theorem physical_case (t : ℕ) : ∃ j : Fin 104, (caseAt j).1=t%16 ∧
    ∀ i : Fin 12, (caseAt j).2.testBit i.val=minus (head t i+1) := by
  let r : Fin 256 := ⟨t%256,Nat.mod_lt _ (by decide)⟩
  let j := indexOfResidue[r.val]?.getD 80
  have disp := valid_dispatch r
  change j < 80 ∧ (leafAt j).m ∣ 256 ∧ r.val%(leafAt j).m=(leafAt j).r at disp
  obtain ⟨hj,hm,hr⟩ := disp
  apply case_of_leaf t (leafAt j) (valid_leaves (⟨j,hj⟩ : Fin 80))
  change t%256%(leafAt j).m=(leafAt j).r at hr
  rwa [Nat.mod_mod_of_dvd t hm] at hr

/-- The selected row grants ordinary meetings with the expanded or contracted
neighbour under the corresponding bit of the actual rail. -/
theorem physical_contacts (t : ℕ) : ∃ j : Fin 104, (caseAt j).1=t%16 ∧ ∀ i : Fin 12,
    let x := head t i
    ((caseAt j).2.testBit i.val=true → Row314SmallerTransfers.Meets x (3*x+2)) ∧
    ((caseAt j).2.testBit i.val=false → ∀ y : ℕ, x=3*y+2 → Row314SmallerTransfers.Meets x y) := by
  obtain ⟨j,hphase,hbits⟩ := physical_case t
  refine ⟨j,hphase,?_⟩
  intro i
  dsimp only
  rw [hbits i]
  exact ⟨Row314CrestSignatureModel.expanded _,fun h y hy =>
    Row314CrestSignatureModel.contracted _ _ hy h⟩

#print axioms physical_case
#print axioms physical_contacts
end CollatzConjecture.Row314Exact29PhysicalSigns
