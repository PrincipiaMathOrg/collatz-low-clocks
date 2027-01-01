import Collatz.Ledger.HLImpulseTransfer

/-!
# Eliminating the actual 213 train from the 23 phase model

The replacement 1111213 to 2111122 preserves seven odd marks and
ten shortcut ticks. Centered masses 1056 and 2354 give 107/48.
-/

namespace CollatzConjecture.HLImpulse

open HLScopeTwoRoot (F two minus norm_left)
open HLScopeFilter HLPriority HLGridBound HLBlockRestart HLRestartAffine
open HLPrimePacket IsUltrametricDist Polynomial

/-- The near-one factor argument also used in HLScopeTwoRoot. -/
private theorem near_factor (r : Multiset F)
    (h : ‖(r.map fun x => 1-x).prod‖ < 1) : ∃ x ∈ r, ‖1-x‖ < 1 := by
  induction r using Multiset.induction_on with
  | empty => simp at h
  | cons x r ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul] at h
    rcases lt_or_ge ‖1-x‖ 1 with t|t
    · exact ⟨x,Multiset.mem_cons_self _ _,t⟩
    obtain ⟨w,m,b⟩ := ih ((le_mul_of_one_le_left (norm_nonneg _) t).trans_lt h)
    exact ⟨w,Multiset.mem_cons.mpr (Or.inr m),b⟩

theorem near_one {P : F[X]} (mp : P.Monic) (sm : ‖P.eval 1‖ < 1) :
    ∃ t : F, ‖t‖=1 ∧ P.eval t=0 := by
  rw [(IsAlgClosed.splits _).eval_eq_prod_roots_of_monic mp] at sm
  obtain ⟨t,m,p⟩ := near_factor _ sm
  have norm := norm_left (show ‖1-t‖ < ‖(1:F)‖ by rwa [norm_one])
  exact ⟨t,norm.trans norm_one,(mem_roots mp.ne_zero).mp m⟩

def half (z : F) := ‖z‖=1/2

theorem half.zone {z : F} (h : half z) : Zone z := by
  unfold half at h
  exact ⟨norm_pos_iff.mp (by rw [h]; norm_num),by rw [h]; norm_num,by rw [h]; norm_num⟩

theorem pair_root : ∃ z, half z ∧ z^6+2*z+4=0 := by
  let P : F[X] := X^6+(X^5-C (-(2:F)^4))
  have mp : P.Monic := by
    apply monic_X_pow_add
    apply lt_of_le_of_lt (degree_sub_le _ _)
    apply max_lt
    · rw [degree_X_pow]
      norm_num
    apply lt_of_le_of_lt degree_C_le
    norm_num
  have sm : ‖P.eval 1‖ < 1 := by
    have eq : P.eval 1=(2:F)-(-(2:F)^4) := by simp [P]; ring
    rw [eq]
    apply (minus _ _).trans_lt
    rw [norm_neg,norm_pow,two]
    norm_num
  obtain ⟨t,u,q⟩ := near_one mp sm
  simp only [P,eval_add,eval_sub,eval_pow,eval_X,eval_C] at q
  have nz : t ≠ 0 := norm_pos_iff.mp (by rw [u]; norm_num)
  refine ⟨2/t,by unfold half; rw [norm_div,two,u,div_one],?_⟩
  field_simp
  linear_combination 4*q

def source (i : ℕ) := if i=4 then 2 else if i=6 then 3 else 1
def image (i : ℕ) := if i=0 ∨ i=5 ∨ i=6 then 2 else 1

theorem pair_cut : Cut (center 107 (2^4*3^1)) source image 7 := by
  rw [center_cut]
  constructor <;> decide

theorem pair_input (z : F) (h : half z) :
    mass z source 0 7 ≠ 0 ∧ 1 < ‖scale z source 0 7‖ := by
  have nz := h.zone.nz
  have q : mass z source 0 7= 2/z^4*(1+6/z^2) := by
    norm_num [mass,slope,source]
    field_simp
    ring
  have r : scale z source 0 7=2^3/z^7 := by
    norm_num [scale,slope,source]
    field_simp
    ring
  unfold half at h
  constructor
  · rw [q]
    apply mul_ne_zero (by exact div_ne_zero two_ne_zero (pow_ne_zero _ nz))
    intro wrong
    field_simp at wrong
    have ne : ‖(2:F)^2‖ ≠ ‖(2:F)‖ := by rw [norm_pow,two]; norm_num
    have six : ‖(6:F)‖ = 1/2 := by
      rw [show (6:F)=2+2^2 by norm_num,norm_add_eq_max_of_norm_ne_norm ne.symm,
        norm_pow,two]
      norm_num
    have a : z^2 = -(6:F) := by linear_combination wrong
    have t := congrArg norm a
    rw [norm_pow,h,norm_neg,six] at t
    norm_num at t
  rw [r,norm_div,norm_pow,norm_pow,h,two]
  norm_num

theorem pair_swap : Swap half source 7 := by
  obtain ⟨z,h,q⟩ := pair_root
  refine ⟨fun z l _ => pair_input z l, image,107,4,1,z,h,h.zone,?_,?_,by decide,pair_cut⟩
  · have nz := h.zone.nz
    norm_num [mass,slope,image]
    field_simp
    linear_combination 4*q
  intro i _
  unfold image
  split <;> decide

#print axioms near_one
#print axioms half.zone
#print axioms pair_root
#print axioms pair_cut
#print axioms pair_input
#print axioms pair_swap

end CollatzConjecture.HLImpulse
