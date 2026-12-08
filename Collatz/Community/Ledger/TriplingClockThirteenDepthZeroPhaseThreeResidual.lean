import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingUpperHalvingReturn
namespace CollatzConjecture.TriplingClockThirteenDepthZeroPhaseThreeResidual
set_option maxHeartbeats 1000000
def residualParent13 (j : ℕ) := 444678841622456290934438419+705841640443892003065823232*j
def residualGate13 (j : ℕ) := 427856282068604155418640376+679139081382092875468111872*j

theorem triplingClockThirteenResidualLastGateOverBudget {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (j : ℕ) :
    W (residualParent13 j)=residualParent13 j ∧
    W (residualGate13 j)=1048576*residualGate13 j ∧
    W (residualParent13 j)<W (residualGate13 j) := by
  have h : W (residualParent13 j) = residualParent13 j := by
    apply Nat.le_antisymm _ ((extendedTriplingWeight_ge _).trans (hw.1 _))
    unfold residualParent13
    apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  have g : W (residualGate13 j)=1048576*residualGate13 j := by
    apply Nat.le_antisymm (hw.2.1 _) (le_trans _ (hw.1 _))
    unfold residualGate13
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  refine ⟨h,g,?_⟩
  rw [h,g]
  unfold residualParent13 residualGate13
  omega

theorem triplingClockThirteenDepthZeroPhaseThreeSingleLabel {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (k : ℕ) (below : TriplingAgreementBelowWith W P (96787+147456*k)) :
    (P (96787+147456*k) ↔ P (9*(96787+147456*k)-1)) ↔
    (P (27*(319+486*k)) ↔ P 1) := by
  have s0 := hp (96787+147456*k)
  rw [show shortcutStep (96787+147456*k)=145181+221184*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s0
  have s1 := hp (145181+221184*k)
  rw [show shortcutStep (145181+221184*k)=217772+331776*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s1
  have s2 := hp (217772+331776*k)
  rw [show shortcutStep (217772+331776*k)=108886+165888*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s2
  have s3 := hp (108886+165888*k)
  rw [show shortcutStep (108886+165888*k)=54443+82944*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s3
  have s4 := hp (54443+82944*k)
  rw [show shortcutStep (54443+82944*k)=81665+124416*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s4
  have s5 := hp (81665+124416*k)
  rw [show shortcutStep (81665+124416*k)=122498+186624*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s5
  have s6 := hp (122498+186624*k)
  rw [show shortcutStep (122498+186624*k)=61249+93312*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s6
  have s7 := hp (61249+93312*k)
  rw [show shortcutStep (61249+93312*k)=91874+139968*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s7
  have s8 := hp (91874+139968*k)
  rw [show shortcutStep (91874+139968*k)=45937+69984*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s8
  have s9 := hp (45937+69984*k)
  rw [show shortcutStep (45937+69984*k)=68906+104976*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s9
  have s10 := hp (68906+104976*k)
  rw [show shortcutStep (68906+104976*k)=34453+52488*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s10
  have s11 := hp (34453+52488*k)
  rw [show shortcutStep (34453+52488*k)=51680+78732*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s11
  have s12 := hp (51680+78732*k)
  rw [show shortcutStep (51680+78732*k)=25840+39366*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s12
  have s13 := hp (25840+39366*k)
  rw [show shortcutStep (25840+39366*k)=12920+19683*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s13
  have s := hp (27*(319+486*k))
  rw [show shortcutStep (27*(319+486*k))=12920+19683*k by unfold shortcutStep; split <;> rename_i h <;> simp only [even_iff_two_dvd, Nat.dvd_iff_mod_eq_zero] at h <;> omega] at s
  have low := s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans (s10.trans (s11.trans (s12.trans (s13.trans (s.symm))))))))))))))
  have rank := (extendedTriplingWeight_ge (96787+147456*k)).trans (hw.1 _)
  have small := TriplingInitialInterval38.initial_interval hp hw below (n:=319+486*k)
    (by omega) ((show 38*(319+486*k)<96787+147456*k by omega).trans_le rank)
  have joined : P (9*(96787+147456*k)-1) ↔ P (319+486*k) := by
    simpa using (triplingUpperHalving_upperLabel hp (h:=0) (v:=319+486*k)
      (u:=96787+147456*k) (by omega) (by decide : 2≤13)
      (by decide : 3=0+2 ∨ 3=0+3) (by norm_num; omega))
  exact ⟨fun e => low.symm.trans (e.trans (joined.trans small)),
    fun e => low.trans (e.trans (small.symm.trans joined.symm))⟩
#print axioms triplingClockThirteenResidualLastGateOverBudget
#print axioms triplingClockThirteenDepthZeroPhaseThreeSingleLabel
end CollatzConjecture.TriplingClockThirteenDepthZeroPhaseThreeResidual
