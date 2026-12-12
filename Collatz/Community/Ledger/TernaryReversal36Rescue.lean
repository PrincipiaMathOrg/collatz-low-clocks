import Collatz.Community.Ledger.TernaryReversal33Price
namespace CollatzConjecture.TernaryReversal36Rescue
open PositiveReversalCells
open TriplingNineStackedThree EvenCoverActualParent
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
def rows : List Cell := [
  ⟨(22104404695,282429536481), (12101273371,154618822656), 34⟩,
  ⟨(125239064419,282429536481), (68563355419,154618822656), 34⟩,
  ⟨(87986966131,847288609443), (64225771291,618475290624), 36⟩,
  ⟨(114414523228,847288609443), (83516472091,618475290624), 36⟩,
  ⟨(141958434475,847288609443), (103622051611,618475290624), 36⟩,
  ⟨(170987480560,847288609443), (124811699995,618475290624), 36⟩,
  ⟨(180243207919,847288609443), (131567885083,618475290624), 36⟩,
  ⟨(236816165251,847288609443), (172863112987,618475290624), 36⟩,
  ⟨(256701119392,847288609443), (187378064155,618475290624), 36⟩,
  ⟨(313274076724,847288609443), (228673292059,618475290624), 36⟩,
  ⟨(461545098769,847288609443), (336903194395,618475290624), 36⟩,
  ⟨(502989538276,847288609443), (367155414811,618475290624), 36⟩,
  ⟨(541274311720,847288609443), (395101248283,618475290624), 36⟩,
  ⟨(704673851590,847288609443), (514374158107,618475290624), 36⟩,
  ⟨(708365774404,847288609443), (517069063963,618475290624), 36⟩,
  ⟨(716084526277,847288609443), (522703339291,618475290624), 36⟩,
  ⟨(746118291097,847288609443), (544626378523,618475290624), 36⟩,
  ⟨(784403064541,847288609443), (572572211995,618475290624), 36⟩,
  ⟨(840976021873,847288609443), (613867439899,618475290624), 36⟩,
  ⟨(844667944687,847288609443), (616562345755,618475290624), 36⟩]
theorem checked : rows.all good=true := by decide +kernel
def covers (b : ℕ) := rows.any (fun w => b % w.parent.2 == w.parent.1)
def peak : Cell := ⟨(170987480560,847288609443),(124811699995,618475290624),36⟩
theorem peak_mem : peak∈rows := by simp [rows,peak]
theorem prior_misses {b : ℕ} (phase : b%2187=2035) : TernaryReversal33Price.covers b=false := by
  apply Bool.eq_false_iff.mpr
  intro old
  have no (w : Cell) (h : decide (2187∣w.parent.2 ∧ w.parent.1%2187≠2035)=true)
      (hit : b%w.parent.2=w.parent.1) : False := by
    obtain ⟨dvd,off⟩:=of_decide_eq_true h
    apply off;rw [←hit,Nat.mod_mod_of_dvd _ dvd,phase]
  rcases Bool.or_eq_true_iff.mp old with small|large
  · obtain ⟨w,mem,hit⟩:=List.any_eq_true.mp small
    have oldCheck : TernaryReversal30Book.rows.all (fun w=>decide (2187∣w.parent.2 ∧ w.parent.1%2187≠2035))=true := by decide +kernel
    exact no w (List.all_eq_true.mp oldCheck w mem) (beq_iff_eq.mp hit)
  obtain ⟨w,mem,hit⟩:=List.any_eq_true.mp large
  have extraCheck : TernaryReversal33Book.rows.all (fun w=>decide (2187∣w.parent.2 ∧ w.parent.1%2187≠2035))=true := by decide +kernel
  exact no w (List.all_eq_true.mp extraCheck w mem) (beq_iff_eq.mp hit)

theorem phase {b : ℕ} (h : covers b=true) : b%2187=2035 := by
  obtain ⟨w,mem,hit⟩:=List.any_eq_true.mp h
  have checks : rows.all (fun w=>decide (2187∣w.parent.2 ∧ w.parent.1%2187=2035))=true := by decide +kernel
  obtain ⟨dvd,eq⟩:=of_decide_eq_true (List.all_eq_true.mp checks w mem)
  rw [←(beq_iff_eq.mp hit),Nat.mod_mod_of_dvd _ dvd] at eq;exact eq

theorem pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n)) (b : ℕ) (bot : Bottom b)
    (below : TriplingAgreementBelowWith W P b) (hit : covers b=true) : P b ↔ P (9*b-1) := by
  obtain ⟨w,mem,h⟩:=List.any_eq_true.mp hit
  have addr:=decompose (beq_iff_eq.mp h)
  rw [←addr]
  apply discharge (List.all_eq_true.mp checked w mem) _ inv
  intro c pos row unit cash
  apply below _ pos unit
  rw [MersenneAdjacentPrice.exact_fee row]
  rw [addr] at cash
  exact cash.trans_le (ScaledOuterWallet.floor bot)

def separate (x y : Cell) : Bool :=
  decide (x.parent.2 ∣ y.parent.2 ∧ y.parent.1%x.parent.2≠x.parent.1)
theorem disjoint : rows.Pairwise (fun x y=>separate x y=true) := by decide +kernel
theorem level : rows.all (fun w=>decide (w.parent.2∣7625597484987))=true := by decide +kernel
theorem count : rows.length=20 ∧ (rows.map (fun w=>7625597484987/w.parent.2)).sum=216 := by decide +kernel
#print axioms prior_misses
#print axioms pay
end CollatzConjecture.TernaryReversal36Rescue
