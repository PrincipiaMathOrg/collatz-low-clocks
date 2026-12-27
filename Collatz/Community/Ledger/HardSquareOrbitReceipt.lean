import Collatz.Community.Ledger.TriplingOrbitComponentResidual
import Collatz.Community.Ledger.MarkedBandSources

/-! The previously recorded escaping square at B=72154 is a genuine physical orbit residual.
    Both arms nevertheless have ordinary representatives below its unique live row-zero source
    inside that same square. -/
namespace CollatzConjecture.HardSquareOrbitReceipt
open Function TriplingOrbitComponentResidual TriplingMersenneSupport TriplingOneFamilySparseRequests
open OneFamilyComponentMinimum (HasSmaller)
open TiedPaperSourceResidue (rowZero row_zero_paper)

abbrev B : ℕ := 72154
abbrev M : ℕ := B^2
abbrev N : ℕ := 288615

private def Stays (x : ℕ) : Prop := ∀ i, shortcutStep^[i] x≤ M

private theorem stays_step {x y : ℕ} (cap : x≤ M) (step : shortcutStep x=y) : Stays x ↔ Stays y := by
  constructor
  · intro h i
    simpa only [iterate_succ_apply,step] using h (i+1)
  · intro h i
    cases i with
    | zero => exact cap
    | succ i => simpa only [iterate_succ_apply,step] using h i

private theorem one_stays : Stays 1 := by
  have loop (i : ℕ) : shortcutStep^[i] 1=1 ∨ shortcutStep^[i] 1=2 := by
    induction i with
    | zero => exact Or.inl rfl
    | succ i ih =>
      rw [iterate_succ_apply']
      rcases ih with h|h
      · exact Or.inr (by rw [h]; decide)
      · exact Or.inl (by rw [h]; decide)
  intro i
  rcases loop i with h|h <;> rw [h] <;> decide

/-- Finite ordinary replay to one with the original cap monitored at every step. -/
private def safe : ℕ → ℕ → Bool
  | 0,x => x==1
  | k+1,x => x==1 || (decide (x≤ M) && safe k (shortcutStep x))

private theorem safe_sound {k x : ℕ} (cert : safe k x=true) : Stays x := by
  induction k generalizing x with
  | zero =>
    have eq : x=1 := by simpa only [safe,beq_iff_eq] using cert
    exact eq ▸ one_stays
  | succ k ih =>
    rw [safe,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cert
    rcases cert with eq|⟨bound,tail⟩
    · exact eq ▸ one_stays
    · exact (stays_step bound rfl).mpr (ih tail)

private def priorTest (j : ℕ) : Bool :=
  let d := 10+144*j
  safe 201 d && safe 201 (upper d)

set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
private theorem past_00 : ∀ z : Fin 24, priorTest (0+z.val)=true := by decide +kernel
private theorem past_01 : ∀ z : Fin 24, priorTest (24+z.val)=true := by decide +kernel
private theorem past_02 : ∀ z : Fin 24, priorTest (48+z.val)=true := by decide +kernel
private theorem past_03 : ∀ z : Fin 24, priorTest (72+z.val)=true := by decide +kernel
private theorem past_04 : ∀ z : Fin 24, priorTest (96+z.val)=true := by decide +kernel
private theorem past_05 : ∀ z : Fin 24, priorTest (120+z.val)=true := by decide +kernel
private theorem past_06 : ∀ z : Fin 24, priorTest (144+z.val)=true := by decide +kernel
private theorem past_07 : ∀ z : Fin 24, priorTest (168+z.val)=true := by decide +kernel
private theorem past_08 : ∀ z : Fin 24, priorTest (192+z.val)=true := by decide +kernel
private theorem past_09 : ∀ z : Fin 24, priorTest (216+z.val)=true := by decide +kernel
private theorem past_10 : ∀ z : Fin 24, priorTest (240+z.val)=true := by decide +kernel
private theorem past_11 : ∀ z : Fin 24, priorTest (264+z.val)=true := by decide +kernel
private theorem past_12 : ∀ z : Fin 24, priorTest (288+z.val)=true := by decide +kernel
private theorem past_13 : ∀ z : Fin 24, priorTest (312+z.val)=true := by decide +kernel
private theorem past_14 : ∀ z : Fin 24, priorTest (336+z.val)=true := by decide +kernel
private theorem past_15 : ∀ z : Fin 24, priorTest (360+z.val)=true := by decide +kernel
private theorem past_16 : ∀ z : Fin 24, priorTest (384+z.val)=true := by decide +kernel
private theorem past_17 : ∀ z : Fin 24, priorTest (408+z.val)=true := by decide +kernel
private theorem past_18 : ∀ z : Fin 24, priorTest (432+z.val)=true := by decide +kernel
private theorem past_19 : ∀ z : Fin 24, priorTest (456+z.val)=true := by decide +kernel
private theorem past_20 : ∀ z : Fin 21, priorTest (480+z.val)=true := by decide +kernel

private theorem all_prior (j : ℕ) (small : j<501) : priorTest j=true := by
  by_cases h0 : j<24
  · simpa only [show 0+(j-0)=j by omega] using past_00 ⟨j-0,by omega⟩
  by_cases h1 : j<48
  · simpa only [show 24+(j-24)=j by omega] using past_01 ⟨j-24,by omega⟩
  by_cases h2 : j<72
  · simpa only [show 48+(j-48)=j by omega] using past_02 ⟨j-48,by omega⟩
  by_cases h3 : j<96
  · simpa only [show 72+(j-72)=j by omega] using past_03 ⟨j-72,by omega⟩
  by_cases h4 : j<120
  · simpa only [show 96+(j-96)=j by omega] using past_04 ⟨j-96,by omega⟩
  by_cases h5 : j<144
  · simpa only [show 120+(j-120)=j by omega] using past_05 ⟨j-120,by omega⟩
  by_cases h6 : j<168
  · simpa only [show 144+(j-144)=j by omega] using past_06 ⟨j-144,by omega⟩
  by_cases h7 : j<192
  · simpa only [show 168+(j-168)=j by omega] using past_07 ⟨j-168,by omega⟩
  by_cases h8 : j<216
  · simpa only [show 192+(j-192)=j by omega] using past_08 ⟨j-192,by omega⟩
  by_cases h9 : j<240
  · simpa only [show 216+(j-216)=j by omega] using past_09 ⟨j-216,by omega⟩
  by_cases h10 : j<264
  · simpa only [show 240+(j-240)=j by omega] using past_10 ⟨j-240,by omega⟩
  by_cases h11 : j<288
  · simpa only [show 264+(j-264)=j by omega] using past_11 ⟨j-264,by omega⟩
  by_cases h12 : j<312
  · simpa only [show 288+(j-288)=j by omega] using past_12 ⟨j-288,by omega⟩
  by_cases h13 : j<336
  · simpa only [show 312+(j-312)=j by omega] using past_13 ⟨j-312,by omega⟩
  by_cases h14 : j<360
  · simpa only [show 336+(j-336)=j by omega] using past_14 ⟨j-336,by omega⟩
  by_cases h15 : j<384
  · simpa only [show 360+(j-360)=j by omega] using past_15 ⟨j-360,by omega⟩
  by_cases h16 : j<408
  · simpa only [show 384+(j-384)=j by omega] using past_16 ⟨j-384,by omega⟩
  by_cases h17 : j<432
  · simpa only [show 408+(j-408)=j by omega] using past_17 ⟨j-408,by omega⟩
  by_cases h18 : j<456
  · simpa only [show 432+(j-432)=j by omega] using past_18 ⟨j-432,by omega⟩
  by_cases h19 : j<480
  · simpa only [show 456+(j-456)=j by omega] using past_19 ⟨j-456,by omega⟩
  simpa only [show 480+(j-480)=j by omega] using past_20 ⟨j-480,by omega⟩

private theorem earlier_stays {d : ℕ} (physical : S d) (earlier : d<B) : Stays d ∧ Stays (upper d) := by
  have phase := sparse_profile physical
  have id : 10+144*(d/144)=d := by omega
  have bound : d/144<501 := by change d<72154 at earlier; omega
  have both := all_prior (d/144) bound
  rw [priorTest,id,Bool.and_eq_true] at both
  exact ⟨safe_sound both.1,safe_sound both.2⟩

private theorem preserves {a b : Fin M} (edge : Ordinary a b ∨ Special B a b) :
    Stays (value a) ↔ Stays (value b) := by
  rcases edge with ordinary|⟨phys,lt,endpoint⟩|⟨_,wallet⟩
  · exact stays_step (value_le a) ordinary
  · obtain ⟨lo,hi⟩ := earlier_stays phys lt
    rw [endpoint]
    exact ⟨fun _ => hi,fun _ => lo⟩
  · have positive := value_pos b
    change 196609*value b≤72154 at wallet
    omega

/-- At the recorded square height even earlier sparse purchases cannot connect the physical arms. -/
theorem square_rejects : ¬Join B M := by
  rintro ⟨a,b,lo,hi,⟨w⟩⟩
  have invariant : Stays (value a) ↔ Stays (value b) := by
    clear lo hi
    induction w with
    | nil => exact Iff.rfl
    | cons e _ tail =>
      rcases e.2 with f | bwd
      · exact (preserves f).trans tail
      · exact (preserves bwd).symm.trans tail
  rw [lo,hi] at invariant
  have retained : Stays B := safe_sound (k:=32) (by decide +kernel)
  have capped := (invariant.mp retained) 109
  have outside : shortcutStep^[109] (upper B)=5477350643 := by decide +kernel
  rw [outside] at capped
  exact (by decide : ¬(5477350643≤ M)) capped

theorem live : drops N N.size N=false := by decide +kernel

theorem physical_residual : S B ∧ ResidualOrbitComponents B := by
  have occurs : MarkedBandSources.LiveAt paperRequests N B := ⟨rowZero,row_zero_paper,500,rfl,rfl,live⟩
  have phys : S B := (MarkedBandSources.sparse_iff_live_source _).mpr ⟨_,occurs⟩
  have band : TriplingForwardBandResidual.ResidualBand B := by
    by_contra off
    obtain ⟨⟨y,pos,paid,_⟩,_⟩ := SameSourceBandReduction.outside_wallet_labels
      (P:=fun _ => True) (fun _ => Iff.rfl) (B:=B) (by decide) off
    change 196609*y≤72154 at paid
    omega
  exact ⟨phys,band.1,square_rejects⟩

/-- The upper arm meets a smaller ordinary representative on short paths inside B². -/
theorem upper_mate : shortcutStep^[3] (upper B)=730559 ∧ shortcutStep^[16] 270271=730559 ∧
    shortcutStep^[5] N=730559 := by decide +kernel

theorem both_arms_paid : ∃ a b : Fin M, value a=B ∧ value b=upper B ∧
    (∃ y : Fin M, value y<N ∧ (ordinaryGraph M).Reachable a y) ∧
    (∃ z : Fin M, value z<N ∧ (ordinaryGraph M).Reachable b z) := by
  let a := vertex (M:=M) B (by decide) (by decide)
  let b := vertex (M:=M) (upper B) (by decide) (by decide)
  let y := vertex (M:=M) 270271 (by decide) (by decide)
  have hc : ∀ i : Fin 4, shortcutStep^[i.val] (upper B)≤974078 := by decide +kernel
  have yc : ∀ i : Fin 17, shortcutStep^[i.val] 270271≤3463388 := by decide +kernel
  have hb : value (stopped^[3] b)=730559 := by
    rw [value_iterate_stopped b 3 (fun i lt => by
      simpa only [b,value_vertex] using (hc ⟨i,by omega⟩).trans (by decide : 974078≤ M))]
    simpa only [b,value_vertex] using upper_mate.1
  have hy : value (stopped^[16] y)=730559 := by
    rw [value_iterate_stopped y 16 (fun i lt => by
      simpa only [y,value_vertex] using (yc ⟨i,by omega⟩).trans (by decide : 3463388≤ M))]
    simpa only [y,value_vertex] using upper_mate.2.1
  have same := value_injective (hb.trans hy.symm)
  refine ⟨a,b,by simp [a],by simp [b],⟨a,by simp only [a,value_vertex]; decide,SimpleGraph.Reachable.refl _⟩,
    y,by simp only [y,value_vertex]; decide,?_⟩
  exact (reaches_iterate_stopped b 3).trans (same.symm ▸ (reaches_iterate_stopped y 16).symm)

/-- The two actual physical arms are purchased strictly below this original, live paper source. -/
theorem at_source : AdaptiveMixedSourceRule.AtSource rowZero 500 := by
  exact ⟨B,270271,by decide,by decide,by decide,by decide,⟨0,0,rfl⟩,3,16,upper_mate.1.trans upper_mate.2.1.symm⟩

theorem smaller_source : HasSmaller N :=
  ⟨270271,by decide,by decide,5,16,upper_mate.2.2.trans upper_mate.2.1.symm⟩

/-- The hard physical square and ordinary source-price receipts refer to the same paper occurrence. -/
theorem paid_at_original_residual :
    MarkedBandSources.LiveAt paperRequests N B ∧ S B ∧ ResidualOrbitComponents B ∧
    AdaptiveMixedSourceRule.AtSource rowZero 500 ∧ HasSmaller N :=
  ⟨⟨rowZero,row_zero_paper,500,rfl,rfl,live⟩,physical_residual.1,physical_residual.2,at_source,smaller_source⟩

#print axioms square_rejects
#print axioms physical_residual
#print axioms both_arms_paid
#print axioms paid_at_original_residual
end CollatzConjecture.HardSquareOrbitReceipt
