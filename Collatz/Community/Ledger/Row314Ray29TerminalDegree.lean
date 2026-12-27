import Collatz.Community.Ledger.Row314Ray29OddClockFactor
import Collatz.Ledger.MixedResiduesMore
import Mathlib.Algebra.Polynomial.Reverse

namespace CollatzConjecture.Row314Ray29TerminalDegree

open Polynomial Function
open CollatzSequentialRay (ray29 state event)
open CollatzCompletionExponent (Model ones)
open Row314Ray29OddClockFactor (normalized coeff_normalized physical_coefficients odd_factor_degree)
open CoefficientForms (shortcut)

/-- A parity change within deg R of the leading term. No squarefreeness premise. -/
theorem terminal_opposite {E : ℕ} (model : Model ray29 E) (R S : Polynomial (ZMod 2))
    (factor : normalized E = R*S^2) :
    ∃ i < (normalized E).natDegree, (normalized E).coeff i ≠ 0 ∧
      ((normalized E).natDegree-i)%2=1 ∧ (normalized E).natDegree-i ≤ R.natDegree := by
  let D := normalized E
  change ∃ i < D.natDegree, D.coeff i ≠ 0 ∧
    (D.natDegree-i)%2=1 ∧ D.natDegree-i ≤ R.natDegree
  obtain ⟨zero,far,_⟩ := physical_coefficients model
  change D.coeff 0=1 at zero
  change D.coeff 1443=1 at far
  have dn : D≠0 := by intro no; simp [no] at zero
  have dtop : 1443 ≤ D.natDegree := le_natDegree_of_ne_zero (by rw [far]; decide)
  have rc : D.reverse.coeff 0 ≠ 0 := by simpa only [coeff_zero_reverse,leadingCoeff_ne_zero] using dn
  have exists_odd : ∃ k, D.reverse.coeff (2*k+1) ≠ 0 := by
    by_cases par : D.natDegree%2=1
    · refine ⟨D.natDegree/2,?_⟩
      rw [show 2*(D.natDegree/2)+1=D.natDegree by omega,coeff_reverse,revAt_le (le_refl _)]
      simp [zero]
    · refine ⟨(D.natDegree-1443)/2,?_⟩
      have e : 2*((D.natDegree-1443)/2)+1=D.natDegree-1443 := by omega
      rw [e,coeff_reverse,revAt_le (by omega),show D.natDegree-(D.natDegree-1443)=1443 by omega,far]
      decide
  classical
  let k := Nat.find exists_odd
  have pos : D.reverse.coeff (2*k+1) ≠ 0 := Nat.find_spec exists_odd
  have early : ∀ j<2*k+1, j%2=1 → D.reverse.coeff j=0 := by
    intro j lt odd
    by_contra no
    have s : D.reverse.coeff (2*(j/2)+1) ≠ 0 := by rwa [show 2*(j/2)+1=j by omega]
    exact Nat.find_min exists_odd (show j/2<k by omega) s
  have rf : D.reverse = R.reverse * S.reverse^2 := by
    change (normalized E).reverse=_
    rw [factor,pow_two,reverse_mul_of_domain,reverse_mul_of_domain,pow_two]
  have bound := (odd_factor_degree rc pos early rf).trans R.reverse_natDegree_le
  have le := (le_natDegree_of_ne_zero pos).trans D.reverse_natDegree_le
  rw [coeff_reverse,revAt_le le] at pos
  exact ⟨_,by omega,pos,by omega,by omega⟩

private theorem top_clock {E : ℕ} (model : Model ray29 E) :
    E.log2=(normalized E).natDegree+258 := by
  obtain ⟨c,_,_⟩ := physical_coefficients model
  have nz : normalized E ≠ 0 := by intro no; simp [no] at c
  have bit {j : ℕ} (yes : (normalized E).coeff j ≠ 0) : E.testBit (j+258)=true := by
    rw [coeff_normalized] at yes
    split at yes <;> simp_all
  have top := bit (coeff_natDegree (p:=normalized E) ▸ (leadingCoeff_ne_zero.mpr nz))
  have en : E ≠ 0 := by intro eqn; simp [eqn] at top
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have small := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=E))
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show E.log2+1≤(normalized E).natDegree+258 by omega))
    rw [Nat.testBit_lt_two_pow small] at top
    contradiction
  · have no := coeff_eq_zero_of_natDegree_lt (p:=normalized E)
      (show (normalized E).natDegree < E.log2-258 by omega)
    rw [coeff_normalized,show E.log2-258+258=E.log2 by omega,Nat.testBit_log2 en] at no
    simp at no

/-- A literal earlier occupied clock lies a positive odd distance within deg R
of the last clock. In particular the immediate preceding gap also fits. -/
theorem earlier_event {E : ℕ} (model : Model ray29 E) (R S : Polynomial (ZMod 2))
    (factor : normalized E=R*S^2) :
    ∃ p, 258 ≤ p ∧ p < E.log2 ∧ event ray29 (p-1) ∧
      (E.log2-p)%2=1 ∧ E.log2-p ≤ R.natDegree := by
  obtain ⟨i,lt,yes,odd,le⟩ := terminal_opposite model R S factor
  rw [coeff_normalized] at yes
  have bit : E.testBit (i+258)=true := by split at yes <;> simp_all
  have ev := (model.2 (i+257)).mp bit
  rw [top_clock model]
  exact ⟨i+258, by omega,by omega,by simpa only [show i+258-1=i+257 by omega] using ev,
      by simpa only [Nat.add_sub_add_right] using odd,by omega⟩

theorem last_gap {E : ℕ} (model : Model ray29 E) (R S : Polynomial (ZMod 2))
    (factor : normalized E=R*S^2) (p : ℕ)
    (last : ∀ j, p<j → j<E.log2 → ¬event ray29 (j-1)) : E.log2-p ≤ R.natDegree := by
  obtain ⟨j,_,hi,ev,_,le⟩ := earlier_event model R S factor
  by_cases h : j≤p
  · omega
  · exact False.elim (last j (by omega) hi ev)

private theorem count_state {E : ℕ} (model : Model ray29 E) (h : ℕ) :
    (List.range (h+1)).countP E.testBit = (state ray29 h).1 := by
  induction h with
  | zero => simp [state,model.1]
  | succ h ih =>
    by_cases ev : event ray29 h
    · have e : shortcut (state ray29 h).2=1 := ev
      rw [List.range_succ,List.countP_append,ih]
      simp [state,e,(model.2 h).mpr ev]
    · have e : shortcut (state ray29 h).2≠1 := ev
      have bit := Bool.eq_false_iff.mpr (fun y => ev ((model.2 h).mp y))
      rw [List.range_succ,List.countP_append,ih]
      simp [state,e,bit]

private theorem step_eq (x : ℕ) : shortcut x = shortcutStep x := by
  change (if x%2=0 then x/2 else (3*x+1)/2) = (if Even x then x/2 else (3*x+1)/2)
  simp only [Nat.even_iff]

private theorem window (a j : ℕ) (fresh : (state ray29 a).2=ray29 (state ray29 a).1) :
    ∃ k≤j, shortcutStep^[k] (ray29 (state ray29 (a+j)).1)=(state ray29 (a+j)).2 := by
  induction j with
  | zero => exact ⟨0,by omega,fresh.symm⟩
  | succ j ih =>
    obtain ⟨k,le,reach⟩ := ih
    by_cases ev : shortcut (state ray29 (a+j)).2=1
    · have u : state ray29 (a+(j+1)) =
          ((state ray29 (a+j)).1+1, ray29 ((state ray29 (a+j)).1+1)) := by
        change state ray29 ((a+j)+1)=_
        rw [state,ite_eq_left ev]
      exact ⟨0,by omega,by rw [u]; rfl⟩
    · refine ⟨k+1,by omega,?_⟩
      have u : state ray29 (a+(j+1)) =
          ((state ray29 (a+j)).1,shortcut (state ray29 (a+j)).2) := by
        change state ray29 ((a+j)+1)=_
        rw [state,ite_eq_right ev]
      rw [u,iterate_succ_apply']
      change shortcutStep (shortcutStep^[k] (ray29 (state ray29 (a+j)).1))=_
      rw [reach,step_eq]

/-- The final completed buyer actually hits one within deg R ordinary steps. -/
theorem final_hit {E : ℕ} (model : Model ray29 E) (R S : Polynomial (ZMod 2))
    (factor : normalized E=R*S^2) :
    ∃ k ≤ R.natDegree, shortcutStep^[k] (ray29 (ones E-1))=1 := by
  obtain ⟨p,pos,lt,ev,_,bound⟩ := earlier_event model R S factor
  have hp : p-1+1=p := by omega
  have ht : E.log2-1+1=E.log2 := by omega
  have ev1 : shortcut (state ray29 (p-1)).2=1 := ev
  have fresh : (state ray29 p).2 = ray29 (state ray29 p).1 := by
    conv => congr <;> rw [←hp]
    simp only [state,ite_eq_left ev1]
  have en : E≠0 := by intro z; simp [z] at lt
  have et : shortcut (state ray29 (E.log2-1)).2=1 := (model.2 _).mp (ht ▸ Nat.testBit_log2 en)
  have count : ones E = (state ray29 (E.log2-1)).1+1 := by
    have c : ones E=(state ray29 E.log2).1 := count_state model _
    conv_rhs at c => rw [←ht]
    simpa only [state,ite_eq_left et] using c
  obtain ⟨k,le,reach⟩ := window p (E.log2-1-p) fresh
  rw [show p+(E.log2-1-p)=E.log2-1 by omega] at reach
  refine ⟨k+1,by omega,?_⟩
  rw [show ones E-1=(state ray29 (E.log2-1)).1 by omega,iterate_succ_apply',reach,←step_eq,et]

private theorem size_floor (x h : ℕ) : x ≤ 2^h*shortcutStep^[h] x := by
  induction h with
  | zero => simp
  | succ h ih =>
    have step (y : ℕ) : y ≤ 2 * shortcutStep y := by
      simp only [shortcutStep,Nat.even_iff]
      split <;> omega
    exact ih.trans (by simpa only [pow_succ,iterate_succ_apply',Nat.mul_assoc]
      using Nat.mul_le_mul_left (2^h) (step (shortcutStep^[h] x)))

private theorem chart (i : ℕ) : shortcutStep^[24] (ray29 i) = 1426592066453+3^25*i := by
  have addr : ray29 i=5004055690642+2^24*(177147*i) := by unfold ray29; norm_num; omega
  have a : shortcutStep^[24] 5004055690642=1426592066453 := by decide +kernel
  have b : shortcutSlope 24 5004055690642*177147=3^25 := by decide +kernel
  rw [addr,shortcutIterate_add_pow,a,←Nat.mul_assoc,b]

/-- The degree of the nonsquare factor bounds the actual first failure index,
irrespective of root multiplicities or total horizontal degree. -/
theorem physical_cut {E : ℕ} (model : Model ray29 E) (R S : Polynomial (ZMod 2))
    (factor : normalized E=R*S^2) :
    ray29 (ones E-1) ≤ 2^R.natDegree ∧
    1426592066453+3^25*(ones E-1) ≤ 2^(R.natDegree-24) := by
  obtain ⟨k,hk,hit⟩ := final_hit model R S factor
  have basic := size_floor (ray29 (ones E-1)) k
  rw [hit,Nat.mul_one] at basic
  have deep : 24≤k := by
    by_contra! no
    have lim := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show k≤23 by omega)
    unfold ray29 at basic
    norm_num at lim
    omega
  have tail : shortcutStep^[k-24] (1426592066453+3^25*(ones E-1))=1 := by
    rw [←chart,←iterate_add_apply,show k-24+24=k by omega]
    exact hit
  have last := size_floor (1426592066453+3^25*(ones E-1)) (k-24)
  rw [tail,Nat.mul_one] at last
  exact ⟨basic.trans (Nat.pow_le_pow_right (by decide) hk),
      last.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

def indexCut (r : ℕ) := (2^(r-24)-1426592066453)/(3^25)+1

/-- Finite index bound under an explicit bound on the degree of the first factor. -/
theorem index_bound {E : ℕ} (model : Model ray29 E) (R S : Polynomial (ZMod 2))
    (factor : normalized E=R*S^2) {r : ℕ} (small : R.natDegree ≤ r) :
    ones E ≤ indexCut r := by
  have bound := (physical_cut model R S factor).2.trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show R.natDegree-24 ≤ r-24 by omega))
  unfold indexCut
  norm_num at bound ⊢
  omega

/-- Verifying every buyer through the bound excludes the proposed failure type. -/
theorem no_small_factor {r : ℕ} (checked : ∀ i ≤ indexCut r, CoefficientForms.Hits (ray29 i))
    {E : ℕ} (model : Model ray29 E) (R S : Polynomial (ZMod 2)) (factor : normalized E=R*S^2) :
    r < R.natDegree := by
  by_contra! small
  have first := (CollatzCompletionExponent.first ray29 (fun i => by unfold ray29; omega) model).2
  exact first (checked _ (index_bound model R S factor small))

#print axioms terminal_opposite
#print axioms earlier_event
#print axioms last_gap
#print axioms final_hit
#print axioms physical_cut
#print axioms index_bound
#print axioms no_small_factor

end CollatzConjecture.Row314Ray29TerminalDegree
