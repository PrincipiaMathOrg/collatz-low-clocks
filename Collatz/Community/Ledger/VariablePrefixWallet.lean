import Collatz.Community.Ledger.TernaryMeetWallet
import Mathlib.Data.Nat.PadicValNat

/-! Starting from either actual arm, bounded forward and inverse moves supply an ordinary mate.
At that mate one ternary valuation gives the least positive donor on its entire odd inverse run. -/
namespace CollatzConjecture.VariablePrefixWallet
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum (Joined joined_label)
open OneFamilyChainEndToEnd (StepOnS V)

def depth (z : ℕ) := padicValNat 3 (z+1)
def cofactor (z : ℕ) := (z+1).divMaxPow 3
def donor (z : ℕ) := 2^(depth z)*cofactor z-1

private theorem decomposition (z : ℕ) : 3^depth z*cofactor z=z+1 := by
  rw [depth,cofactor,Nat.mul_comm,Nat.divMaxPow_mul_pow_padicValNat]

private theorem positive_cofactor (z : ℕ) : 0<cofactor z := by
  have d := decomposition z
  by_contra! no
  rw [show cofactor z=0 by omega,Nat.mul_zero] at d
  omega

theorem donor_positive {z : ℕ} (hz : 0<z) : 0<donor z := by
  have d := decomposition z
  have p := positive_cofactor z
  unfold donor
  cases h : depth z with
  | zero => simp only [h,pow_zero,one_mul] at d; omega
  | succ k =>
    have twice : 0<2^k*cofactor z := Nat.mul_pos (Nat.pow_pos (by decide)) p
    rw [pow_succ,show 2^k*2*cofactor z=2*(2^k*cofactor z) by ring]
    omega

theorem donor_reaches (z : ℕ) : shortcutStep^[depth z] (donor z)=z := by
  rw [donor,(ResistantTwoBlockNative.Price.odd_run_exact (depth z) (cofactor z) (positive_cofactor z)).2,
    decomposition]
  omega

/-- Among all admissible lengths of a pure odd inverse run from z, the valuation minimizes the price. -/
theorem donor_le {z e w : ℕ} (shape : z+1=3^e*w) : donor z≤2^e*w-1 := by
  have de : e≤ depth z := by
    rw [depth,Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide : (3:ℕ)≠1) (by omega : z+1≠0)).mp ⟨w,shape⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le de
  have d := decomposition z
  rw [shape,hk,pow_add,Nat.mul_assoc] at d
  have wshape := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<(3:ℕ))) d
  unfold donor
  rw [hk,pow_add,←wshape,Nat.mul_assoc]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) k))) 1

/-- The two inverse proposals are tested at their endpoint, including positivity. -/
def previous (x : ℕ) : List ℕ :=
  [2*x,(2*x-1)/3].filter (fun z => decide (0<z ∧ shortcutStep z=x))

theorem mem_previous {z x : ℕ} : z∈previous x ↔ 0<z ∧ shortcutStep z=x := by
  constructor
  · intro m
    exact of_decide_eq_true (List.mem_filter.mp m).2
  · rintro ⟨pos,rfl⟩
    apply List.mem_filter.mpr
    refine ⟨?_,by simpa⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold shortcutStep
    split
    · rename_i even
      obtain ⟨t,e⟩ := even
      exact Or.inl (by omega)
    · rename_i odd
      have m := Nat.not_even_iff_odd.mp odd
      obtain ⟨t,e⟩ := m
      exact Or.inr (by omega)

private theorem iter_pos {z : ℕ} (pos : 0<z) (k : ℕ) : 0<shortcutStep^[k] z := by
  induction k with
  | zero => exact pos
  | succ k ih =>
    rw [iterate_succ_apply']
    have once (a : ℕ) (pa : 0<a) : 0<shortcutStep a := by
      unfold shortcutStep
      split
      · rename_i even
        obtain ⟨t,e⟩ := even
        omega
      · omega
    exact once _ ih

def back (C : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (0<x ∧ 196609*donor x≤ C)
  | k+1, x => decide (0<x ∧ 196609*donor x≤ C) ||
    (previous x).any (fun z => back C k z)

theorem back_iff (C k x : ℕ) : back C k x=true ↔
    ∃ z r, 0<z ∧ r≤ k ∧ shortcutStep^[r] z=x ∧ 196609*donor z≤ C := by
  induction k generalizing x with
  | zero =>
    simp only [back,decide_eq_true_eq]
    constructor
    · rintro ⟨pos,fee⟩
      exact ⟨x,0,pos,le_rfl,rfl,fee⟩
    · rintro ⟨z,r,pos,b,eq,fee⟩
      obtain rfl : r=0 := by omega
      change z=x at eq
      exact eq ▸ ⟨pos,fee⟩
  | succ k ih =>
    simp only [back,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
    constructor
    · rintro (⟨pos,fee⟩|⟨a,mem,rec⟩)
      · exact ⟨x,0,pos,by omega,rfl,fee⟩
      · obtain ⟨z,r,pos,le,eq,fee⟩ := (ih a).mp rec
        exact ⟨z,r+1,pos,by omega,by rw [iterate_succ_apply',eq,(mem_previous.mp mem).2],fee⟩
    · rintro ⟨z,r,pos,le,eq,fee⟩
      cases r with
      | zero =>
        change z=x at eq
        exact Or.inl (eq ▸ ⟨pos,fee⟩)
      | succ j =>
        rw [iterate_succ_apply'] at eq
        exact Or.inr ⟨shortcutStep^[j] z,mem_previous.mpr ⟨iter_pos pos j,eq⟩,
          (ih _).mpr ⟨z,j,pos,by omega,rfl,fee⟩⟩

def arm (C J x : ℕ) : Bool :=
  (List.range (J+1)).any (fun j => back C J (shortcutStep^[j] x))

/-- A given parent needs no prescribed ternary center. Each arm may use its own mate and clocks. -/
def accepts (C J : ℕ) : Bool := arm C J C && arm C J (9*C-1)

theorem arm_iff (C J x : ℕ) : arm C J x=true ↔
    ∃ j ≤ J, ∃ z r, 0<z ∧ r≤ J ∧ shortcutStep^[r] z=shortcutStep^[j] x ∧ 196609*donor z≤ C := by
  simp [arm,List.any_eq_true,back_iff]

theorem arm_of_prefix {C J x z j r e w : ℕ} (pj : j≤ J) (pr : r≤ J) (pos : 0<z)
    (same : shortcutStep^[j] x=shortcutStep^[r] z) (shape : z+1=3^e*w)
    (price : 196609*(2^e*w-1)≤ C) : arm C J x=true :=
  (arm_iff C J x).mpr ⟨j,pj,z,r,pos,pr,same.symm,(Nat.mul_le_mul_left _ (donor_le shape)).trans price⟩

theorem arm_paid {C J x : ℕ} (hit : arm C J x=true) :
    ∃ y, 0<y ∧ 196609*y≤ C ∧ OneFamilyComponentMinimum.Joined x y := by
  obtain ⟨j,_,z,r,pos,_,same,fee⟩ := (arm_iff C J x).mp hit
  exact ⟨donor z,donor_positive pos,fee,j,r+depth z,by rw [iterate_add_apply,donor_reaches,same]⟩

theorem original_callback {C J : ℕ} (active : S C) (hit : accepts C J=true) {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (below : TriplingAgreementBelowWith V P C) : Q P C := by
  have labels {x : ℕ} (yes : arm C J x=true) : P x ↔ P 1 := by
    obtain ⟨y,pos,fee,tie⟩ := arm_paid yes
    have cash : 196609*y≤ V C := by rw [show V C=C from rank_at_sparse active]; exact fee
    exact (joined_label hp tie).trans (interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below pos cash)
  have both : arm C J C=true ∧ arm C J (9*C-1)=true := by simpa only [accepts,Bool.and_eq_true] using hit
  obtain ⟨lo,hi⟩ := both
  exact (labels lo).trans (labels hi).symm

def Remaining (C : ℕ) : Prop := TernaryMeetWallet.Remaining C ∧ accepts C C.size=false

theorem old_step_iff_remaining : StepOnS ↔ DirectedClock24.OriginalCallbacks Remaining := by
  rw [TernaryMeetWallet.old_step_iff_remaining]
  constructor
  · exact fun h P hp C pos mem => h P hp C pos mem.1
  · intro h P hp C pos prev below
    cases hit : accepts C C.size with
    | false => exact h P hp C pos ⟨prev,hit⟩ below
    | true => exact original_callback prev.1.1 hit hp below

#print axioms donor_le
#print axioms back_iff
#print axioms original_callback
#print axioms old_step_iff_remaining
end CollatzConjecture.VariablePrefixWallet
