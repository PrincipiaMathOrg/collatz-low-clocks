import Collatz.Community.Ledger.SymbolicWaitCorrector

namespace CollatzConjecture.HybridLowerTiltClockNow
open Finset SymbolicAffineFairBits SymbolicMergerValuation
open SymbolicWaitCorrector SymbolicWalkCost
noncomputable section
set_option maxHeartbeats 8000000

/-- Ratio of upward to downward probabilities is r. -/
def up (r : ℝ) : ℝ := r/(1+r)
def down (r : ℝ) : ℝ := 1/(1+r)
def drift (r : ℝ) : ℝ := (1-r)/(1+r)

theorem weights (r : ℝ) (hr : 0≤r) :
    0≤up r ∧ 0≤down r ∧ up r+down r=1 := by
  have h : 0<1+r := by linarith
  refine ⟨div_nonneg hr h.le,div_nonneg (by norm_num) h.le,?_⟩
  unfold up down
  field_simp
  <;> ring

theorem drift_pos (r : ℝ) (hr : 0≤r) (hr' : r<1) : 0<drift r :=
  div_pos (by linarith) (by linarith)

private theorem pow_antitone (r : ℝ) (hr : 0≤r) (hr' : r≤1)
    {m n : ℕ} (h : m≤n) : r^n≤r^m := by
  rw [show n=m+(n-m) by omega,pow_add]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (show r^(n-m)≤1 from pow_le_one₀ hr hr') (pow_nonneg hr m)

/-- The exact Green entry on the positive half-line, killed at
zero, expressed as a finite algebraic function. -/
def tiltedGreen (r : ℝ) (j q : ℕ) : ℝ :=
  (r^(j-q)-r^j)/drift r

theorem tiltedGreen_zero (r : ℝ) (j : ℕ) : tiltedGreen r j 0=0 := by
  simp [tiltedGreen]

theorem tiltedGreen_nonneg (r : ℝ) (hr : 0≤r) (hr' : r<1)
    (j q : ℕ) : 0≤tiltedGreen r j q := by
  have h : r^j≤r^(j-q) :=
    pow_antitone r hr hr'.le (Nat.sub_le j q)
  exact div_nonneg (sub_nonneg.mpr h) (drift_pos r hr hr').le

theorem tiltedGreen_diag (r : ℝ) (hr : 0≤r) (hr' : r<1)
    (j : ℕ) (hj : 0<j) : 1≤tiltedGreen r j j := by
  have hp : r^j≤r := by
    obtain ⟨k,rfl⟩ : ∃ k : ℕ,j=k+1 := ⟨j-1,by omega⟩
    rw [pow_succ]
    simpa using mul_le_mul_of_nonneg_right (show r^k≤1 from pow_le_one₀ hr hr'.le) hr
  unfold tiltedGreen
  rw [Nat.sub_self,pow_zero]
  apply (le_div_iff₀ (drift_pos r hr hr')).2
  rw [one_mul]
  unfold drift
  have h : 0<1+r := by linarith
  apply (div_le_iff₀ h).2
  have hmul := mul_le_mul_of_nonneg_right (sub_nonneg.mpr hp) hr
  nlinarith

/-- One exact biased-jump Green identity, with the delta source. -/
theorem tiltedGreen_drift (r : ℝ) (hr : 0≤r) (hr' : r<1) (j q : ℕ) :
    tiltedGreen r j (q+1) -
      (down r*tiltedGreen r j q+up r*tiltedGreen r j (q+2)) =
        if j=q+1 then 1 else 0 := by
  have hden : 1+r≠0 := by linarith
  have hden' : 1-r≠0 := by linarith
  rcases lt_trichotomy j (q+1) with h|h|h
  · have h0 : j-q=0 := by omega
    have h1 : j-(q+1)=0 := by omega
    have h2 : j-(q+2)=0 := by omega
    simp only [tiltedGreen,down,up,drift,h0,h1,h2,pow_zero,ne_of_lt h,ite_false]
    field_simp
    <;> ring
  · subst j
    have h0 : q+1-q=1 := by omega
    have h1 : q+1-(q+1)=0 := by omega
    have h2 : q+1-(q+2)=0 := by omega
    simp only [tiltedGreen,down,up,drift,h0,h1,h2,pow_zero,pow_one,ite_true]
    field_simp
    <;> ring
  · have h0 : j-q=(j-(q+2))+2 := by omega
    have h1 : j-(q+1)=(j-(q+2))+1 := by omega
    simp only [tiltedGreen,down,up,drift,h0,h1,pow_add,pow_one,ne_of_gt h,ite_false]
    field_simp
    <;> ring

/-- Finite Green cost; only levels 1 through A are needed for a
finite physical horizon whose active gap never exceeds A. -/
def G (r : ℝ) (A q : ℕ) : ℝ :=
  ∑ j ∈ range A, tiltedGreen r (j+1) q*clockCost (j+1)

theorem G_zero (r : ℝ) (A : ℕ) : G r A 0=0 := by
  simp [G,tiltedGreen_zero]

theorem G_nonneg (r : ℝ) (hr : 0≤r) (hr' : r<1) (A q : ℕ) :
    0≤G r A q := by
  apply sum_nonneg
  intro j hj
  exact mul_nonneg (tiltedGreen_nonneg r hr hr' _ _) (clockCost_nonneg _)

theorem G_diag (r : ℝ) (hr : 0≤r) (hr' : r<1) (A q : ℕ)
    (hq : 0<q) (hA : q≤A) : clockCost q≤G r A q := by
  have hm : q-1 ∈ range A := mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f:=fun j => tiltedGreen r (j+1) q*clockCost (j+1))
    (fun j _ => mul_nonneg (tiltedGreen_nonneg r hr hr' _ _) (clockCost_nonneg _)) hm
  rw [show q-1+1=q by omega] at h
  have hh : clockCost q≤tiltedGreen r q q*clockCost q := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (tiltedGreen_diag r hr hr' q hq) (clockCost_nonneg q)
  exact hh.trans h

theorem G_drift (r : ℝ) (hr : 0≤r) (hr' : r<1) (A q : ℕ) (hA : q+1≤A) :
    G r A (q+1)-(down r*G r A q+up r*G r A (q+2))=clockCost (q+1) := by
  calc
    _ = ∑ j ∈ range A, (tiltedGreen r (j+1) (q+1)-
          (down r*tiltedGreen r (j+1) q+up r*tiltedGreen r (j+1) (q+2)))*
          clockCost (j+1) := by
      unfold G
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro j hj
      ring
    _ = ∑ j ∈ range A, if j=q then clockCost (j+1) else 0 := by
      apply sum_congr rfl
      intro j hj
      rw [tiltedGreen_drift r hr hr']
      by_cases h : j=q
      · simp [h]
      · simp [h,show j+1≠q+1 by omega]
    _ = _ := by simp [show q ∈ range A from mem_range.mpr (by omega)]

private theorem prefix_cost (A : ℕ) :
    (∑ j ∈ range A, clockCost (j+1))≤(9/2:ℝ)*(A:ℝ) := by
  have hs := wait_sum A
  have h0 : (∑ j ∈ range A, clockCost (j+1)) =
      ((∑ j ∈ range A, (tau (j+1)+2) : ℕ) : ℝ) := by
    push_cast <;> rfl
  rw [h0]
  have h1 : 2*(∑ j ∈ range A, (tau (j+1)+2))≤9*A := by omega
  have h2 : (2:ℝ)*((∑ j ∈ range A, (tau (j+1)+2) : ℕ) : ℝ)≤9*(A:ℝ) :=
    by exact_mod_cast h1
  linarith

/-- Finite Abel majorization by a constant prefix mean. -/
private theorem weighted_prefix (w f : ℕ → ℝ) (c : ℝ)
    (hw : ∀ j, 0≤w j) (hm : ∀ j, w (j+1)≤w j)
    (hf : ∀ A, (∑ j ∈ range A, f j)≤(A:ℝ)*c) (A : ℕ) :
    (∑ j ∈ range A, w j*f j)≤c*(∑ j ∈ range A, w j) := by
  have hprefix (k : ℕ) : 0≤∑ j ∈ range k, (c-f j) := by
    rw [Finset.sum_sub_distrib]
    simpa [nsmul_eq_mul] using sub_nonneg.mpr (hf k)
  have aux (k : ℕ) : w k*(∑ j ∈ range k, (c-f j))≤
      ∑ j ∈ range k, w j*(c-f j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,sum_range_succ]
      have h1 := mul_le_mul_of_nonneg_right (hm k) (hprefix (k+1))
      rw [sum_range_succ] at h1
      nlinarith only [ih,h1]
  have h := (mul_nonneg (hw A) (hprefix A)).trans (aux A)
  simp only [mul_sub,Finset.sum_sub_distrib] at h
  rw [show (∑ j ∈ range A, w j*c)=c*(∑ j ∈ range A, w j) by
    rw [Finset.mul_sum];apply sum_congr rfl;intro j hj;ring] at h
  linarith

private theorem weight_sum (r : ℝ) (hr : 0≤r) (hr' : r<1)
    (q k : ℕ) :
    (∑ j ∈ range (q+k), r^(j+1-q)) =
      (q:ℝ)+r*(1-r^k)/(1-r) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero,pow_zero,sub_self,mul_zero,zero_div,add_zero]
    calc
      _ = ∑ j ∈ range q, (1:ℝ) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_range.mp hj
        rw [show j+1-q=0 by omega,pow_zero]
      _ = _ := by simp
  | succ k ih =>
    rw [show q+(k+1)=q+k+1 by omega,sum_range_succ,ih,
      show q+k+1-q=k+1 by omega,pow_succ]
    have hn : 1-r≠0 := by linarith
    field_simp
    <;> ring

theorem G_bound (r : ℝ) (hr : 0≤r) (hr' : r<1) (A q : ℕ) (hA : q≤A) :
    G r A q ≤ (9/2:ℝ)*((q:ℝ)+r/(1-r))/drift r := by
  have hd := drift_pos r hr hr'
  have hw (j : ℕ) : 0≤r^(j+1-q) := pow_nonneg hr _
  have hm (j : ℕ) : r^(j+1+1-q)≤r^(j+1-q) :=
    pow_antitone r hr hr'.le (by omega)
  have hmean (A : ℕ) : (∑ j ∈ range A, clockCost (j+1))≤(A:ℝ)*(9/2:ℝ) := by
    linarith [prefix_cost A]
  have hweighted := weighted_prefix (fun j => r^(j+1-q)) (fun j => clockCost (j+1))
    (9/2) hw hm hmean A
  have hsum : (∑ j ∈ range A, r^(j+1-q))≤(q:ℝ)+r/(1-r) := by
    obtain ⟨k,rfl⟩ : ∃ k : ℕ,A=q+k := ⟨A-q,by omega⟩
    rw [weight_sum r hr hr']
    have h0 := div_le_div_of_nonneg_right
      (show r*(1-r^k)≤r by nlinarith [mul_nonneg hr (pow_nonneg hr k)])
      (show 0≤1-r by linarith)
    linarith
  calc
    _ ≤ ∑ j ∈ range A, (r^(j+1-q)/drift r)*clockCost (j+1) := by
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (clockCost_nonneg _)
      unfold tiltedGreen
      exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr _)) hd.le
    _ = (∑ j ∈ range A, r^(j+1-q)*clockCost (j+1))/drift r := by
      rw [Finset.sum_div]
      apply sum_congr rfl
      intro j hj
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (hweighted.trans
      (mul_le_mul_of_nonneg_left hsum (by norm_num))) hd.le

/-- Finite physical waiting correction of the tilted Green cost. -/
def tiltedF (r : ℝ) (A : ℕ) (s : State) : ℝ :=
  if 0<s.1 ∧ s.1≤A then G r A s.1-((tau s.1:ℝ)+1)+(waitCost (tau s.1) s.2:ℝ) else 0

theorem tiltedF_bounds (r : ℝ) (hr : 0≤r) (hr' : r<1) (A : ℕ) (s : State) :
    0≤tiltedF r A s ∧ tiltedF r A s≤G r A s.1 := by
  unfold tiltedF
  split
  · rename_i h
    have hg := G_diag r hr hr' A s.1 h.1 h.2
    change (tau s.1:ℝ)+2≤G r A s.1 at hg
    have hw : (waitCost (tau s.1) s.2:ℝ)≤(tau s.1:ℝ)+1 := by
      exact_mod_cast waitCost_le (tau s.1) s.2
    constructor <;> linarith [show 0≤(waitCost (tau s.1) s.2:ℝ) by positivity]
  · exact ⟨le_rfl,G_nonneg r hr hr' A s.1⟩

def bitUp (r : ℝ) (s : State) : ℝ := if s.2%2=0 then 1/2 else up r

theorem bitUp_bounds (r : ℝ) (hr : 0≤r) (s : State) :
    0≤bitUp r s ∧ bitUp r s≤1 := by
  obtain ⟨hu,hd,hs⟩ := weights r hr
  unfold bitUp
  split
  · norm_num
  · exact ⟨hu,by linarith⟩

theorem tiltedF_drift (r : ℝ) (hr : 0≤r) (hr' : r<1) (A : ℕ)
    (s : State) (hq : 0<s.1) (hA : s.1≤A) :
    1+bitUp r s*tiltedF r A (next s false)+(1-bitUp r s)*tiltedF r A (next s true)
      ≤tiltedF r A s := by
  rcases s with ⟨q,e⟩
  change 0<q at hq
  change q≤A at hA
  have hi : 0<q ∧ q≤A := ⟨hq,hA⟩
  by_cases he : e%2=0
  · have h0 : (next (q,e) false).1=q := by simp [next,he]
    have h1 : (next (q,e) true).1=q := by simp [next,he]
    have hw := actual_wait_cost q e hq he
    have hwR : 2*(waitCost (tau q) e:ℝ)=
      2+(waitCost (tau q) (next (q,e) false).2:ℝ)+
        (waitCost (tau q) (next (q,e) true).2:ℝ) := by exact_mod_cast hw
    unfold tiltedF bitUp
    rw [h0,h1]
    simp only [Prod.fst,Prod.snd,he,hq,hA,true_and,ite_true]
    linarith
  · have ho : e%2=1 := by omega
    obtain ⟨j,rfl⟩ : ∃ j : ℕ,q=j+1 := ⟨q-1,by omega⟩
    have h0 : (next (j+1,e) false).1=j+2 := by simp [next,he]
    have h1 : (next (j+1,e) true).1=j := by simp [next,he]
    have hs0 := (tiltedF_bounds r hr hr' A (next (j+1,e) false)).2
    have hs1 := (tiltedF_bounds r hr hr' A (next (j+1,e) true)).2
    rw [h0] at hs0
    rw [h1] at hs1
    obtain ⟨hu,hd,hs⟩ := weights r hr
    have H0 := mul_le_mul_of_nonneg_left hs0 hu
    have H1 := mul_le_mul_of_nonneg_left hs1 hd
    have hg := G_drift r hr hr' A j hA
    have ht : 0<tau (j+1) := by unfold tau; split <;> omega
    have hz := waitCost_odd (tau (j+1)) e ht ho
    rw [show tiltedF r A (j+1,e)=G r A (j+1)-((tau (j+1):ℝ)+1) by
      simp [tiltedF,hi,hz]]
    simp only [bitUp,Prod.snd,he,ite_false]
    rw [show 1-up r=down r by linarith]
    change G r A (j+1)-(down r*G r A j+up r*G r A (j+2))=
      (tau (j+1):ℝ)+2 at hg
    linarith

/-- The finite physical cost counts every active tick before first
zero, even on paths that have not reached zero by the cap. -/
def capCost (r : ℝ) : ℕ → State → ℝ
  | 0,_ => 0
  | n+1,s => if s.1=0 then 0 else
      1+bitUp r s*capCost r n (next s false)+(1-bitUp r s)*capCost r n (next s true)

private theorem next_gap (s : State) (b : Bool) : (next s b).1 ≤ s.1+1 := by
  rcases s with ⟨q,e⟩
  by_cases he : e%2=0
  · cases b <;> simp [next,he]
  · cases b
    · simp [next,he]
    · by_cases hq : q=0 <;> simp [next,he,hq] <;> omega

theorem capCost_le (r : ℝ) (hr : 0≤r) (hr' : r<1) (A n : ℕ)
    (s : State) (hA : s.1+n≤A+1) : capCost r n s≤tiltedF r A s := by
  induction n generalizing s with
  | zero => simpa [capCost] using (tiltedF_bounds r hr hr' A s).1
  | succ n ih =>
    by_cases hq : s.1=0
    · simpa [capCost,hq] using (tiltedF_bounds r hr hr' A s).1
    · have hp : 0<s.1 := by omega
      have hA' : s.1≤A := by omega
      have h0 := ih (next s false) (by have := next_gap s false; omega)
      have h1 := ih (next s true) (by have := next_gap s true; omega)
      have hw := bitUp_bounds r hr s
      simp only [capCost,hq,ite_false]
      have hm0 := mul_le_mul_of_nonneg_left h0 hw.1
      have hm1 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hw.2)
      have hd := tiltedF_drift r hr hr' A s hp hA'
      linarith

/-- Finite no-first-zero mass for the very same biased word tree. -/
def noHit (r : ℝ) : ℕ → State → ℝ
  | 0,s => if s.1=0 then 0 else 1
  | n+1,s => if s.1=0 then 0 else
      bitUp r s*noHit r n (next s false)+(1-bitUp r s)*noHit r n (next s true)

theorem noHit_bounds (r : ℝ) (hr : 0≤r) (n : ℕ) (s : State) :
    0≤noHit r n s ∧ noHit r n s≤1 := by
  induction n generalizing s with
  | zero => unfold noHit;split <;> norm_num
  | succ n ih =>
    by_cases hq : s.1=0
    · simp [noHit,hq]
    · have h0 := ih (next s false)
      have h1 := ih (next s true)
      have hw := bitUp_bounds r hr s
      simp only [noHit,hq,ite_false]
      constructor
      · exact add_nonneg (mul_nonneg hw.1 h0.1) (mul_nonneg (sub_nonneg.mpr hw.2) h1.1)
      · have h2 := mul_le_mul_of_nonneg_left h0.2 hw.1
        have h3 := mul_le_mul_of_nonneg_left h1.2 (sub_nonneg.mpr hw.2)
        linarith

theorem noHit_cost (r : ℝ) (hr : 0≤r) (n : ℕ) (s : State) :
    (n:ℝ)*noHit r n s≤capCost r n s := by
  induction n generalizing s with
  | zero => simp [capCost]
  | succ n ih =>
    by_cases hq : s.1=0
    · simp [noHit,capCost,hq]
    · have hw := bitUp_bounds r hr s
      have h0 := mul_le_mul_of_nonneg_left (ih (next s false)) hw.1
      have h1 := mul_le_mul_of_nonneg_left (ih (next s true)) (sub_nonneg.mpr hw.2)
      have h2 := (noHit_bounds r hr (n+1) s).2
      simp only [noHit,capCost,hq,ite_false,Nat.cast_succ] at h2 ⊢
      nlinarith only [h0,h1,h2]

/-- Fully finite physical no-hit estimate. No limit of stopped
random walks or independence of holding times is needed. -/
theorem noHit_clock (r : ℝ) (hr : 0≤r) (hr' : r<1)
    (n : ℕ) (s : State) :
    (n:ℝ)*noHit r n s ≤ (9/2:ℝ)*((s.1:ℝ)+r/(1-r))/drift r := by
  let A := s.1+n
  exact (noHit_cost r hr n s).trans ((capCost_le r hr hr' A n s (by dsimp [A];omega)).trans
    ((tiltedF_bounds r hr hr' A s).2.trans (G_bound r hr hr' A s.1 (by dsimp [A];omega))))

/-- In the directional-bias parameter z, the finite clock bound is
the same quadratic expression used for moderate deviations. -/
theorem noHit_clock_z (z : ℝ) (hz : 0<z) (hz' : z≤1)
    (n : ℕ) (s : State) :
    let r := (1-z)/(1+z)
    (n:ℝ)*noHit r n s ≤ (9/2:ℝ)*((s.1:ℝ)/z+1/(2*z^2)) := by
  let r : ℝ := (1-z)/(1+z)
  have hden : 0<1+z := by linarith
  have hr : 0≤r := div_nonneg (by linarith) hden.le
  have hr' : r<1 := (div_lt_iff₀ hden).2 (by linarith)
  have hd : drift r=z := by
    unfold drift r
    field_simp
    <;> ring
  have hratio : r/(1-r)=(1-z)/(2*z) := by
    unfold r
    field_simp [ne_of_gt hz,ne_of_gt hden]
    <;> ring
  have h := noHit_clock r hr hr' n s
  rw [hd,hratio] at h
  change (n:ℝ)*noHit r n s≤_
  refine h.trans ?_
  have hu : (1-z)/(2*z)≤1/(2*z) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsum : (s.1:ℝ)+(1-z)/(2*z)≤(s.1:ℝ)+1/(2*z) := by linarith
  calc
    _ ≤ (9/2:ℝ)*((s.1:ℝ)+1/(2*z))/z :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum (by norm_num)) hz.le
    _ = _ := by field_simp <;> ring

theorem ratio_up (z : ℝ) (hz : 0<z) :
    up ((1-z)/(1+z))=(1-z)/2 := by
  unfold up
  have h : 1+z≠0 := by linarith
  field_simp
  <;> ring

#print axioms tiltedGreen_drift
#print axioms G_bound
#print axioms tiltedF_drift
#print axioms capCost_le
#print axioms noHit_clock
#print axioms noHit_clock_z
#print axioms ratio_up
end
end CollatzConjecture.HybridLowerTiltClockNow
