import Collatz.Community.Ledger.OneFamilySparse15063Direct

namespace CollatzConjecture.OneFamilySparse17680Price
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open private row top move cost_le from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
abbrev B (j : ℕ) := 527261473061290+570630428688384*j
abbrev D (j : ℕ) := 28996041718+31381059609*j

theorem swapped (j : ℕ) : shortcutStep^[30] (B j)=9*D j-1 ∧
    shortcutStep^[30] (9*B j-1)=D j := by
  unfold B D
  rw [top _ _ (by decide : 0<28996041718),top _ _ (by decide : 0<527261473061290)]
  exact ⟨row _ _ 30 _ _ j (by decide) (by decide +kernel),
    row _ _ 30 _ _ j (by decide) (by decide +kernel)⟩

theorem equivalent {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    Q P (B j) ↔ Q P (D j) := by
  have lo := move inv (h:=30) (j:=0) (x:=B j) (y:=9*D j-1) (swapped j).1
  have hi := move inv (h:=30) (j:=0) (x:=9*B j-1) (y:=D j) (swapped j).2
  exact ⟨fun pay => hi.symm.trans (pay.symm.trans lo),fun pay => lo.trans (pay.symm.trans hi.symm)⟩

theorem price_iff (j : ℕ) : V (D j) < V (B j) ↔ ¬ S (B j) ∨ S (D j) := by
  have lower : D j < B j := by unfold D B; omega
  have upper : B j < 9*196609*D j := by unfold D B; omega
  have floor : B j ≤ V (B j) := by unfold V rank; split <;> omega
  by_cases hb : S (B j)
  · by_cases hd : S (D j)
    · have deq : V (D j)=D j := rank_at_sparse (K:=196609) hd
      exact iff_of_true (by rw [deq]; exact lower.trans_le floor) (Or.inr hd)
    · have bb : V (B j)=B j := rank_at_sparse (K:=196609) hb
      have hn : ¬ sparse Nat.size paperRequests (D j)=true := hd
      have dd : V (D j)=9*196609*D j := by simp [V,rank,Bool.eq_false_iff.mpr hn]
      exact iff_of_false (by rw [bb,dd]; omega) (fun h => h.elim (fun n => n hb) hd)
  · have hn : ¬ sparse Nat.size paperRequests (B j)=true := hb
    have bb : V (B j)=9*196609*B j := by simp [V,rank,Bool.eq_false_iff.mpr hn]
    exact iff_of_true (by rw [bb]; exact (cost_le _).trans_lt (by omega)) (Or.inl hb)

theorem cheaper {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ)
    (below : TriplingAgreementBelowWith V P (B j)) (pay : ¬ S (B j) ∨ S (D j)) : Q P (B j) :=
  (equivalent inv j).mpr (below _ (by unfold D; omega) (by unfold D; omega) ((price_iff j).mpr pay))

private theorem funded {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (j x y lo hi : ℕ)
    (below : TriplingAgreementBelowWith V P (B j)) (px : 0<x) (py : 0<y)
    (cashx : 196609*x≤B j) (cashy : 196609*y≤B j)
    (lower : shortcutStep^[lo] x=D j) (upper : shortcutStep^[hi] y=9*D j-1) : Q P (B j) := by
  apply (equivalent inv j).mpr
  have floor : B j ≤ V (B j) := by unfold V rank; split <;> omega
  have pay (a : ℕ) (p : 0<a) (c : 196609*a≤B j) : P a ↔ P 1 :=
    interval (fuel:=Nat.size) OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below p (c.trans floor)
  have l := move inv (h:=lo) (j:=0) (x:=x) (y:=D j) lower
  have u := move inv (h:=hi) (j:=0) (x:=y) (y:=9*D j-1) upper
  exact (l.symm.trans (pay x px cashx)).trans ((pay y py cashy).symm.trans u)

theorem cell34 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (w : ℕ)
    (below : TriplingAgreementBelowWith V P (B (14381875104088378+3^34*w))) : Q P (B (14381875104088378+3^34*w)) := by
  apply funded inv _ (33361262996906272224837631+38685626227668133590597632*w) (38043471983683060635795455+44115102527743250191613952*w) 85 63 below (by omega) (by omega)
  · unfold B; omega
  · unfold B; omega
  · have eq := row 33361262996906272224837631 38685626227668133590597632 85 451318479930590498618165920 523347633027360537213511521 w (by decide) (by decide +kernel)
    rw [eq]; unfold D; omega
  · have eq := row 38043471983683060635795455 44115102527743250191613952 63 4061866319375314487563493279 4710128697246244834921603689 w (by decide) (by decide +kernel)
    rw [eq]; unfold D; omega

theorem cell39 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (w : ℕ)
    (below : TriplingAgreementBelowWith V P (B (656632724084493482+3^39*w))) : Q P (B (656632724084493482+3^39*w)) := by
  apply funded inv _ (1648744892698070209207074815+10175596442034028049080516608*w) (1604660584853326624947437567+9903520314283042199192993792*w) 55 93 below (by omega) (by omega)
  · unfold B; omega
  · unfold B; omega
  · have eq := row 1648744892698070209207074815 10175596442034028049080516608 55 20605830655715539940210010256 127173474825648610542883299603 w (by decide) (by decide +kernel)
    rw [eq]; unfold D; omega
  · have eq := row 1604660584853326624947437567 9903520314283042199192993792 93 185452475901439859461890092303 1144561273430837494885949696427 w (by decide) (by decide +kernel)
    rw [eq]; unfold D; omega

theorem selected34 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 8206735555988748926880031062442 (2^30*3^46))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨v,hv⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 30 46).mp hit
  have eq : b=B (14381875104088378+3^34*v) := by unfold B; omega
  rw [eq] at below ⊢
  exact cell34 inv v below

#print axioms selected34
theorem selected39 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (hit : HeightOneSparseJacobiOriginal.Accepts b 374694612835155885460311730174378 (2^30*3^51))
    (below : TriplingAgreementBelowWith V P b) : Q P b := by
  obtain ⟨v,hv⟩ := (HeightOneSparseJacobiOriginal.actual_membership _ _ 30 51).mp hit
  have eq : b=B (656632724084493482+3^39*v) := by unfold B; omega
  rw [eq] at below ⊢
  exact cell39 inv v below

#print axioms selected39
#print axioms swapped
#print axioms equivalent
#print axioms price_iff
#print axioms cheaper
#print axioms cell34
#print axioms cell39
end CollatzConjecture.OneFamilySparse17680Price
