import Collatz.Community.Ledger.TriplingClockThirteenDiscountPullback
import Collatz.Community.Ledger.TriplingClockThirteenGateDiscount

/-!
# The discounted step on the two charged clock-13 rays

On the rays B = parent deep j of rows (24,26) and (38,40), with C = gate deep j
= B/2 − 4, the original parent step (every compatible W, Below(W,P,B) ⊢ G(B))
is equivalent to the gate step at the test rank (every compatible W,
Below(testRank W,P,C) ⊢ G(C)). Under the original Below at B both are
equivalent to P(C) ↔ P(1). This instantiates
`TriplingDiscountPullback.localStep_iff` with the landed charged-gate bridge.
The declarations extend the namespace of `TriplingClockThirteenGateDiscount`,
whose `parent`, `gate`, `discounted` and `testRank` they use.
-/
namespace CollatzConjecture.TriplingClockThirteenGateDiscount
open TriplingClockThirteenChargedGate

private theorem site {t : ℕ} (h : discounted t = true) : ∃ deep j, t = gate deep j := by
  simp only [discounted, decide_eq_true_eq] at h
  rcases h.2 with h1 | h1
  · refine ⟨false, t/657366253849018368, ?_⟩
    show t = 230951267109699580+657366253849018368*(t/657366253849018368)
    omega
  · refine ⟨true, t/10770288703062316941312, ?_⟩
    show t = 2866390147235707879420+10770288703062316941312*(t/10770288703062316941312)
    omega

private theorem gateDisc (deep : Bool) (j : ℕ) : discounted (gate deep j) = true := by
  cases deep
  · apply decide_eq_true
    show (230951267109699580+657366253849018368*j)%8=4 ∧
      ((230951267109699580+657366253849018368*j)%657366253849018368=230951267109699580 ∨
       (230951267109699580+657366253849018368*j)%10770288703062316941312=2866390147235707879420)
    exact ⟨by omega, Or.inl (by omega)⟩
  · apply decide_eq_true
    show (2866390147235707879420+10770288703062316941312*j)%8=4 ∧
      ((2866390147235707879420+10770288703062316941312*j)%657366253849018368=230951267109699580 ∨
       (2866390147235707879420+10770288703062316941312*j)%10770288703062316941312=2866390147235707879420)
    exact ⟨by omega, Or.inr (by omega)⟩

/-- The pullback parent of a gate site is the physical parent. -/
theorem parent_gate (deep : Bool) (j : ℕ) :
    TriplingDiscountPullback.parent (gate deep j) = parent deep j := by
  cases deep
  · show 2*(230951267109699580+657366253849018368*j)+8 =
      461902534219399168+1314732507698036736*j
    omega
  · show 2*(2866390147235707879420+10770288703062316941312*j)+8 =
      5732780294471415758848+21540577406124633882624*j
    omega

private theorem rankOn {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {t : ℕ}
    (h : discounted t = true) : testRank W t + 1 = TriplingDiscountPullback.parent t := by
  obtain ⟨deep, j, e⟩ := site h
  have pr := (originalPrices hw deep j).2.1
  rw [← e] at pr
  have pos : 4 ≤ t := by
    have h' := h
    simp only [discounted, decide_eq_true_eq] at h'
    omega
  rw [testRank, if_pos h, pr]
  show min (1048576*t) (2*t+7) + 1 = 2*t+8
  omega

private theorem rankOff {W : ℕ → ℕ} {t : ℕ} (h : ¬ discounted t = true) :
    testRank W t = W t := by
  rw [testRank, if_neg h]

private theorem parentLight {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {t : ℕ}
    (h : discounted t = true) :
    W (TriplingDiscountPullback.parent t) = TriplingDiscountPullback.parent t := by
  obtain ⟨deep, j, rfl⟩ := site h
  rw [parent_gate]
  exact (originalPrices hw deep j).1

private theorem parentAdm {t : ℕ} (h : discounted t = true) :
    TriplingDiscountPullback.parent t % 9 = 1 := by
  obtain ⟨deep, j, rfl⟩ := site h
  rw [parent_gate]
  cases deep
  · show (461902534219399168+1314732507698036736*j)%9=1
    omega
  · show (5732780294471415758848+21540577406124633882624*j)%9=1
    omega

/-- The landed charged-gate bridge, for either ray. -/
theorem bridge {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) (deep : Bool) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (parent deep j)) :
    (P (9*gate deep j-1) ↔ P 1) ∧
    ((P (parent deep j) ↔ P (9*parent deep j-1)) ↔ (P (gate deep j) ↔ P (9*gate deep j-1))) := by
  cases deep
  · exact triplingClockThirteenChargedGateTwentyFour hp hw j (parent false j) (gate false j)
      below rfl rfl
  · exact triplingClockThirteenChargedGateThirtyEight hp hw j (parent true j) (gate true j)
      below rfl rfl

/-- Under the original induction hypothesis at B, the parent comparison is the
single statement P(C) ↔ P(1). -/
theorem parent_iff_gate_reaches {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (deep : Bool) (j : ℕ) (below : TriplingAgreementBelowWith W P (parent deep j)) :
    (P (parent deep j) ↔ P (9*parent deep j-1)) ↔ (P (gate deep j) ↔ P 1) := by
  obtain ⟨funded, step⟩ := bridge hp hw deep j below
  exact step.trans ⟨fun h => h.trans funded, fun h => h.trans funded.symm⟩

/-- The original parent step on a ray point is equivalent to the gate step at
the test rank. -/
theorem parentStep_iff_gateStep {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (deep : Bool) (j : ℕ) :
    (∀ W, TriplingRaisedWeightCompatible W →
      TriplingAgreementBelowWith W P (parent deep j) →
      (P (parent deep j) ↔ P (9*parent deep j-1))) ↔
    (∀ W, TriplingRaisedWeightCompatible W →
      TriplingAgreementBelowWith (testRank W) P (gate deep j) →
      (P (gate deep j) ↔ P (9*gate deep j-1))) := by
  have key := TriplingDiscountPullback.localStep_iff (P := P)
    (fun t => discounted t = true) testRank
    (fun W hw t h => rankOn hw h)
    (fun W _ t h => rankOff h)
    (fun W _ t => rank_le W t)
    (fun W hw t h => parentLight hw h)
    (fun t h => parentAdm h)
    (fun W hw t h below => by
      obtain ⟨deep', j', rfl⟩ := site h
      rw [parent_gate] at below ⊢
      exact (bridge hp hw deep' j' below).2)
    (gate deep j) (gateDisc deep j)
  rw [parent_gate] at key
  exact key

#print axioms parent_iff_gate_reaches
#print axioms parentStep_iff_gateStep
end CollatzConjecture.TriplingClockThirteenGateDiscount
