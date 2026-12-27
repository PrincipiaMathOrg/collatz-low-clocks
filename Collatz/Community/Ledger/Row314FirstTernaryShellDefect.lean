import Collatz.Community.Ledger.Row314JacobiPriceWindow
import Collatz.Community.Ledger.Row314RayFirstFailureCriteria

namespace CollatzConjecture.Row314FirstTernaryShellDefect
open Row314JacobiEisensteinPencil (baseCoeff E4 E4_coeff)

/-- Least failure in the positive integers, in their ordinary natural order. -/
def FirstBad (N : ℕ) : Prop := 0 < N ∧ ¬ ReachesOne N ∧
  ∀ n : ℕ, 0 < n → n < N → ReachesOne n

/-- Mark the nonreaching positive shells of E4, with zero constant term. -/
noncomputable def marked (n : ℕ) : ℤ := by
  classical
  exact if n=0 ∨ ReachesOne n then 0 else baseCoeff n

/-- The weight-four T_3 residual on the marked coefficients, at every degree. -/
noncomputable def defect (k : ℕ) : ℤ :=
  marked (3*k) + (if 3 ∣ k then 27*marked (k/3) else 0) - 28*marked k

private theorem step_invariant (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut,reachesOne_iff_shortcut]
  constructor
  · rintro ⟨k,hit⟩
    cases k with
    | zero =>
      have eqn : x=1 := hit
      subst x
      exact ⟨1,by decide⟩
    | succ k => exact ⟨k,by simpa only [Function.iterate_succ_apply] using hit⟩
  · rintro ⟨k,hit⟩
    exact ⟨k+1,by simpa only [Function.iterate_succ_apply] using hit⟩

private theorem half (x y : ℕ) (eqn : x=2*y) : ReachesOne x ↔ ReachesOne y := by
  have e : shortcutStep x=y := by
    change (if Even x then x/2 else (3*x+1)/2)=y
    rw [ite_eq_left (Nat.even_iff.mpr (by omega))]
    omega
  rw [←e]
  exact step_invariant x

private theorem oddStep (x y : ℕ) (odd : x%2=1) (eqn : 3*x+1=2*y) :
    ReachesOne x ↔ ReachesOne y := by
  have e : shortcutStep x=y := by
    change (if Even x then x/2 else (3*x+1)/2)=y
    rw [ite_eq_right (fun ev => by have := Nat.even_iff.mp ev; omega)]
    omega
  rw [←e]
  exact step_invariant x

/-- Quantitative readout of the physical cases used in
EvenTriplingReduction.shortcutInvariant_for_pos_of_tripling. -/
theorem earlier_triple {N : ℕ} (first : FirstBad N) :
    ∃ q : ℕ, 0 < q ∧ q < N ∧ N ≤ 3*q ∧ 9*q ≤ 8*N+1 ∧ ¬ ReachesOne (3*q) := by
  obtain ⟨pos,bad,prior⟩ := first
  have notOne : N ≠ 1 := by
    rintro rfl
    exact bad ((reachesOne_iff_shortcut 1).mpr ⟨0,rfl⟩)
  by_cases even : N%2=0
  · exact False.elim (bad ((half N (N/2) (by omega)).mpr (prior _ (by omega) (by omega))))
  by_cases easy : N%4=1
  · let y := (3*N+1)/4
    have e : 3*N+1=4*y := by dsimp [y]; omega
    have same := (oddStep N (2*y) (by omega) (by omega)).trans (half (2*y) y rfl)
    exact False.elim (bad (same.mpr (prior _ (by omega) (by dsimp [y]; omega))))
  by_cases divisible : N%3=0
  · have e : 3*(N/3)=N := by omega
    exact ⟨N/3,by omega,by omega,by omega,by omega,by simpa only [e] using bad⟩
  by_cases two : N%3=2
  · let y := (2*N-1)/3
    have eqn : 3*y+1=2*N := by dsimp [y]; omega
    have same := oddStep y N (by omega) eqn
    exact False.elim (bad (same.mp (prior _ (by omega) (by omega))))
  let t := N/18
  have faces : N=18*t+13 ∨ N=18*t+7 ∨ N=18*t+1 := by dsimp [t]; omega
  rcases faces with f13|f7|f1
  · have same := ((oddStep (16*t+11) (24*t+17) (by omega) (by omega)).trans
      (oddStep (24*t+17) (36*t+26) (by omega) (by omega))).trans (half (36*t+26) N (by omega))
    exact False.elim (bad (same.mp (prior _ (by omega) (by omega))))
  · let q := 8*t+3
    have same := (oddStep (3*q) (36*t+14) (by dsimp [q]; omega) (by dsimp [q]; omega)).trans
      (half (36*t+14) N (by omega))
    refine ⟨q,by dsimp [q]; omega,by dsimp [q]; omega,by dsimp [q]; omega,by dsimp [q]; omega,?_⟩
    exact fun yes => bad (same.mp yes)
  · let q := 16*t+1
    have a := (oddStep (3*q) (72*t+5) (by dsimp [q]; omega) (by dsimp [q]; omega)).trans
      (oddStep (72*t+5) (108*t+8) (by omega) (by omega))
    have b := (half (108*t+8) (54*t+4) (by omega)).trans (half (54*t+4) (27*t+2) (by omega))
    have c := oddStep N (27*t+2) (by omega) (by omega)
    refine ⟨q,by dsimp [q]; omega,by dsimp [q]; omega,by dsimp [q]; omega,by dsimp [q]; omega,?_⟩
    exact fun yes => bad (c.mpr (b.mp (a.mp yes)))

private theorem zero_below {N : ℕ} (first : FirstBad N) {j : ℕ} (small : j < N) : marked j=0 := by
  classical
  apply ite_eq_left
  by_cases z : j=0
  · exact Or.inl z
  · exact Or.inr (first.2.2 j (by omega) small)

/-- Below N the inverse term vanishes even when k has positive 3-adic valuation. -/
theorem below {N k : ℕ} (first : FirstBad N) (hk : k < N) : defect k=marked (3*k) := by
  have tiny : k/3 < N := by omega
  have z1 := zero_below first hk
  have z2 := zero_below first tiny
  unfold defect
  rw [z1,z2]
  split <;> ring

/-- Exact first nonzero coefficient, including the zero constant term. The
integer interval is ceil(N/3) through floor((8N+1)/9). -/
theorem first_defect {N : ℕ} (first : FirstBad N) :
    ∃ k : ℕ, 0 < k ∧ k < N ∧ (N+2)/3 ≤ k ∧ k ≤ (8*N+1)/9 ∧
      (¬ ReachesOne (3*k)) ∧ (∀ j < k, defect j=0) ∧
      defect k=240*(ArithmeticFunction.sigma 3 (3*k) : ℤ) ∧ 0 < defect k := by
  classical
  obtain ⟨q,qpos,qlt,_,qupper,qbad⟩ := earlier_triple first
  have ex : ∃ j : ℕ, 0 < j ∧ ¬ ReachesOne (3*j) := ⟨q,qpos,qbad⟩
  let k := Nat.find ex
  obtain ⟨kpos,kbad⟩ := Nat.find_spec ex
  have kq : k ≤ q := Nat.find_min' ex ⟨qpos,qbad⟩
  have kp : 0<k := kpos
  have badAt : ¬ ReachesOne (3*k) := kbad
  have kb : N ≤ 3*k := Nat.le_of_not_gt (fun h => badAt (first.2.2 _ (by omega) h))
  have ke : defect k=240*(ArithmeticFunction.sigma 3 (3*k) : ℤ) := by
    rw [below first (by omega)]
    change (if 3*k=0 ∨ ReachesOne (3*k) then 0 else baseCoeff (3*k)) = _
    rw [ite_eq_right (fun e => e.elim (by omega) kbad)]
    change (if 3*k=0 then 1 else _) = _
    rw [ite_eq_right (by omega)]
  refine ⟨k,kp,by omega,by omega,by omega,kbad,?_,ke,?_⟩
  · intro j hj
    rw [below first (by omega)]
    change (if 3*j=0 ∨ ReachesOne (3*j) then 0 else _) = 0
    apply ite_eq_left
    by_cases z : j=0
    · exact Or.inl (by omega)
    · exact Or.inr (Classical.byContradiction (fun bad => Nat.find_min ex hj ⟨by omega,bad⟩))
  · have sig : 0 < (ArithmeticFunction.sigma 3 (3*k) : ℤ) := by
      exact_mod_cast ArithmeticFunction.sigma_pos 3 (3*k) (by omega)
    rw [ke]
    omega

/-- Actual Fourier coefficient of E4 (the E8 shell series), marked by the
physical nonreaching set. This is a formal series with zero constant term. -/
noncomputable def shell : PowerSeries ℂ := by
  classical
  exact PowerSeries.mk (fun n => if n=0 ∨ ReachesOne n then 0 else PowerSeries.coeff n E4)

noncomputable def heckeResidual : PowerSeries ℂ :=
  PowerSeries.mk (fun n => PowerSeries.coeff (3*n) shell +
    (if 3 ∣ n then 27*PowerSeries.coeff (n/3) shell else 0) - 28*PowerSeries.coeff n shell)

theorem shell_coefficient (n : ℕ) : PowerSeries.coeff n shell = (marked n : ℂ) := by
  classical
  rw [shell,PowerSeries.coeff_mk,E4_coeff]
  by_cases yes : n=0 ∨ ReachesOne n <;> simp [marked,yes]

theorem residual_coefficient (n : ℕ) : PowerSeries.coeff n heckeResidual = (defect n : ℂ) := by
  rw [heckeResidual,PowerSeries.coeff_mk,shell_coefficient,shell_coefficient,shell_coefficient]
  change _ = ((marked (3*n) + (if 3 ∣ n then 27*marked (n/3) else 0) - 28*marked n : ℤ) : ℂ)
  split <;> push_cast <;> ring

theorem first_fourier {N : ℕ} (first : FirstBad N) :
    ∃ k : ℕ, 0 < k ∧ k < N ∧ (N+2)/3 ≤ k ∧ k ≤ (8*N+1)/9 ∧
      (¬ ReachesOne (3*k)) ∧ (∀ j < k, PowerSeries.coeff j heckeResidual=0) ∧
      PowerSeries.coeff k heckeResidual=240*(ArithmeticFunction.sigma 3 (3*k) : ℂ) ∧
      PowerSeries.coeff k heckeResidual ≠ 0 := by
  obtain ⟨k,p,lt,lo,hi,bad,lower,atK,positive⟩ := first_defect first
  refine ⟨k,p,lt,lo,hi,bad,?_,?_,?_⟩
  · intro j hj
    rw [residual_coefficient,lower j hj,Int.cast_zero]
  · rw [residual_coefficient,atK]
    push_cast
    rfl
  · rw [residual_coefficient]
    exact_mod_cast ne_of_gt positive

private theorem first_le {n : ℕ} (pos : 0 < n) (bad : ¬ ReachesOne n) :
    ∃ N, FirstBad N ∧ N ≤ n := by
  classical
  have ex : ∃ j : ℕ, 0 < j ∧ ¬ ReachesOne j := ⟨n,pos,bad⟩
  obtain ⟨nz,miss⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex,⟨nz,miss,?_⟩,Nat.find_min' ex ⟨pos,bad⟩⟩
  intro j jp jl
  exact Classical.byContradiction (fun fail => Nat.find_min ex jl ⟨jp,fail⟩)

/-- A finite zero block verifies a positive physical interval in the ordinary
natural order. Fourier zeros are exact statements about the marked E4 series. -/
theorem zero_prefix (H : ℕ)
    (zeros : ∀ k, 0 < k → k ≤ (8*H+1)/9 → PowerSeries.coeff k heckeResidual=0) :
    ∀ n, 0 < n → n ≤ H → ReachesOne n := by
  intro n pos le
  by_contra bad
  obtain ⟨N,first,small⟩ := first_le pos bad
  obtain ⟨k,kp,_,_,upper,_,_,_,nonzero⟩ := first_fourier first
  exact nonzero (zeros k kp (by omega))

theorem goals_iff_zero : Row314RayFirstFailureCriteria.Goals ↔
    ∀ k, 0 < k → PowerSeries.coeff k heckeResidual=0 := by
  rw [Row314RayFirstFailureCriteria.goals_iff]
  constructor
  · intro all k _
    have empty (j : ℕ) : marked j=0 := by
      classical
      apply ite_eq_left
      by_cases z : j=0
      · exact Or.inl z
      · exact Or.inr (all _ (by omega))
    rw [residual_coefficient]
    have eqn : defect k=0 := by
      unfold defect
      rw [empty,empty,empty]
      split <;> ring
    rw [eqn,Int.cast_zero]
  · intro zeros n pos
    exact zero_prefix n (fun k kp _ => zeros k kp) n pos (Nat.le_refl _)

#print axioms zero_prefix
#print axioms goals_iff_zero
#print axioms earlier_triple
#print axioms below
#print axioms first_defect
#print axioms first_fourier
end CollatzConjecture.Row314FirstTernaryShellDefect
