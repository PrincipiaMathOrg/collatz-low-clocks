import Collatz.Community.Ledger.Row314Raw53Original6696
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314Raw53Negative57585
open Function
open Row314Raw53NativePhases (Row rows raw)
open Row314Raw53Original6696 (Guard guards signedBuyer same_buyer)
open Row314DirectAffineCoupons (Form val cut valid val_cut)
open Row314RegisteredCarryCharts (Chart FootEntry UsedEntry source buyer donor)
open Row314SignedCarryBuyer (Crest)
open Row314RunOneSourceOriginal (stock)
open Row314RunOneSourceOriginalClient (Witness)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
private def foot_b243_223_19 : FootEntry :=
  ⟨⟨2148274,1119744⟩, Row314FootRank.b243_223[19]'(by decide +kernel),
    ⟨Row314FootRank.b243_223, .b243_223, .of243_223, by decide +kernel, List.getElem_mem (by decide +kernel)⟩⟩

private def unit_replace729_21_5 : UsedEntry :=
  ⟨Row314IndependentOwnOne.replace729_21[5]'(by decide +kernel), ⟨Row314IndependentOwnOne.replace729_21, .breplace729_21, List.getElem_mem (by decide +kernel)⟩⟩

private def earlyChart : Chart := ⟨foot_b243_223_19,unit_replace729_21_5,(274497693598457,281474976710656),(1809433038855,1855425871872),57585,59049,67,true⟩

/-- The valuation of the actual run-14 upper head is unrestricted. -/
def Licensed (i : ℕ) : Prop := i%2=0 ∧ ∃ e u : ℕ,
  1928694729744+3389154437772*i=2^e*u ∧ u%2=1 ∧ (3^e*u)%4=1

theorem eighth (i : ℕ) (h : i%8=6) : Licensed i := by
  have hi : i=6+8*(i/8) := by omega
  refine ⟨by omega,3,(1928694729744+3389154437772*i)/8,?_,?_,?_⟩ <;> norm_num <;> omega

theorem chart : Row314SignedCarryBuyer.check earlyChart .zero .minus=true := by decide +kernel

private theorem early (s : ℕ) (trit : s%177147=57585)
    (crest : Crest (234117510857+847288609443*s) 1)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer s)) : ThreeLowPairRank.Q P (buyer s) := by
  have sa : 9*val source s-1=2463641338049+8916100448256*s := by unfold val source; omega
  have true_crest : Crest (shortcutStep^[24] (9*val source s-1)) 1 := by
    rw [sa,Row314AffineWordReplay.sound 24 2463641338049 8916100448256 234117510857 847288609443 (by decide +kernel)]
    exact crest
  have addr : s=57585+59049*(3*(s/177147)) := by omega
  have js := Row314SignedCarryBuyer.original earlyChart .zero .minus chart (3*(s/177147))
  rw [addr] at prior true_crest ⊢
  exact js trivial true_crest inv prior

private def lateDonor : Form := (29664531319376251854086293810,44565841414273689896368472064)

theorem late_wallet (k : ℕ) : stock (val lateDonor k)=val lateDonor k := by
  apply stock_floor (by dsimp [val,lateDonor]; omega)
    (by unfold Row314OwnThreeFourFive.Raised; dsimp [val,lateDonor]; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b13824_12978,.b13824_12978Path,
    Row314JointInterior.b13824_12978[5]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (29664531319376251854086293810+44565841414273689896368472064*k)%309237645312=908794612018%309237645312
  omega

theorem late_both : valid (cut source 943320 1417176) lateDonor 27 92 1 true = true := by decide +kernel

private theorem late (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (943320+1417176*k))) :
    ThreeLowPairRank.Q P (buyer (943320+1417176*k)) := by
  have w : Witness (val source (943320+1417176*k)) := by
    rw [← val_cut]
    exact Row314DirectAffineCoupons.grant (fun j => by rw [one_mul]; exact le_of_eq (late_wallet j)) late_both k
  apply Row314RunOneSourceOriginalClient.consume (321148848+1162261467*(943320+1417176*k)) _ inv prior
  intro a t ha ht
  have eq : t=943320+1417176*k := by omega
  subst t
  exact Row314RunOneSourceOriginalClient.funded_of_witness ha (Row314RunOneSourceOriginalClient.selected_stock _) w

private theorem classes : rows.all (fun q =>
    decide (q=(13,1,2) ∨ q=(14,2,4) ∨ q=(15,4,8) ∨ (q.2.1%8=0 ∧ q.2.2%8=0)))=true := by decide +kernel

/-- All 53 signed rows, including every natural lift of the unbounded valuation sector. -/
theorem original_at (q : Row) (hq : q∈rows) (i : ℕ) (licensed : Licensed i)
    (trit : raw q i%177147=57585) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (raw q i))) :
    ThreeLowPairRank.Q P (buyer (raw q i)) := by
  obtain ⟨even,e,u,fac,odd,unit⟩ := licensed
  have cases' := of_decide_eq_true (List.all_eq_true.mp classes q hq)
  rcases cases' with h|h|h|⟨ha,hb⟩
  · subst q
    apply early _ trit _ inv prior
    let X := 234117510857+847288609443*(1+2*i)
    change Crest X 1
    refine ⟨0,X+1,by simp,?_,?_⟩ <;> dsimp [X] <;> norm_num <;> omega
  · subst q
    apply early _ trit _ inv prior
    have y : 234117510857+847288609443*raw (14,2,4) i+1 = 1928694729744+3389154437772*i := by dsimp [raw,val];omega
    exact ⟨e,u,y.trans fac,odd,unit⟩
  · subst q
    apply early _ trit _ inv prior
    let X := 234117510857+847288609443*(4+8*i)
    change Crest X 1
    refine ⟨1,(X+1)/2,?_,?_,?_⟩ <;> dsimp [X] <;> norm_num <;> omega
  · have dy : raw q i%8=0 := by simp [raw,val,Nat.add_mod,Nat.mul_mod,ha,hb]
    have eq : 8*(raw q i/8)=raw q i := by omega
    have hm : Nat.ModEq 177147 (8*(raw q i/8)) (8*117915) := by
      change (8*(raw q i/8))%177147=(8*117915)%177147
      rw [eq]; exact trit
    have unit8 := hm.cancel_left_of_coprime (by decide : Nat.Coprime 177147 8)
    change (raw q i/8)%177147=117915 at unit8
    have a : raw q i=943320+1417176*((raw q i/8)/177147) := by omega
    rw [a] at prior ⊢
    exact late _ inv prior

theorem original (g : Guard) (hg : g ∈ guards) (i : ℕ) (licensed : Licensed i)
    (trit : raw g.nativeRow i%177147=57585) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := by
  have row : g.nativeRow ∈ rows := by
    have map : guards.map Guard.nativeRow = rows := rfl
    rw [←map]
    exact List.mem_map_of_mem hg
  rw [same_buyer g hg i] at prior ⊢
  exact original_at _ row i licensed trit inv prior

theorem original_eighth (g : Guard) (hg : g ∈ guards) (i : ℕ) (binary : i%8=6)
    (trit : raw g.nativeRow i%177147=57585) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (signedBuyer g i)) :
    ThreeLowPairRank.Q P (signedBuyer g i) := original g hg i (eighth i binary) trit inv prior

#print axioms chart
#print axioms late_wallet
#print axioms late_both
#print axioms original
#print axioms original_eighth
end CollatzConjecture.Row314Raw53Negative57585
