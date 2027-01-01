import Collatz.Community.Ledger.SymbolicWaitCorrector
import Collatz.Community.Ledger.SymbolicJumpSupermartingale

namespace CollatzConjecture.SymbolicPhysicalPotentialNow
open SymbolicAffineFairBits SymbolicAffinePotential SymbolicAffineWait
open SymbolicWaitCorrector SymbolicMergerValuation SymbolicJumpSupermartingale
noncomputable section
set_option maxHeartbeats 5000000

/-- The potential at the odd-offset exit, exact at low valuation
and a uniform envelope at high valuation (including zero). -/
def waitV (m : ℕ) (s : State) : ℝ :=
  if truncVal m s.2 = m then V s + 34 else moment (truncVal m s.2) s

private theorem moment_nonneg (n : ℕ) (s : State) : 0 ≤ moment n s := by
  induction n generalizing s with
  | zero => exact V_nonneg s
  | succ n ih =>
    simp only [moment]
    linarith [ih (next s false),ih (next s true)]

private theorem waitV_bounds (m : ℕ) (s : State) :
    0 ≤ waitV m s ∧ waitV m s ≤ V s + 34 := by
  unfold waitV
  split
  · exact ⟨by linarith [V_nonneg s],le_rfl⟩
  · exact ⟨moment_nonneg _ _,by linarith [moment_le_add (truncVal m s.2) s]⟩

private theorem waitV_exact (m k q : ℕ) (e : ℤ) (hk : k < m)
    (he : Exact k e) : waitV m (q,e) = moment k (q,e) := by
  have hn : k ≠ m := by omega
  simp [waitV,exact_value m k e hk he,hn]

private theorem waitV_high (m q : ℕ) (e : ℤ) (he : High m e) :
    waitV m (q,e) = V (q,e)+34 := by simp [waitV,high_value m e he]

/-- The exact low-wait expectation and high-wait envelope are
superharmonic for a physical even-offset tick. -/
private theorem waitV_even (q k : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1)*u) (he : e%2=0) :
    (waitV (k+1) (next (q,e) false)+waitV (k+1) (next (q,e) true))/2
      ≤ waitV (k+1) (q,e) := by
  rcases classify (k+1) e with ⟨hl,hx⟩|⟨hh,hx⟩
  · generalize hv : truncVal (k+1) e=l at hl hx
    cases l with
    | zero =>
      rcases hx with ⟨v,hv',hh⟩
      have ho : e%2=1 := by simpa [hh] using hv'
      omega
    | succ l =>
      have hf' : (3:ℤ)^q-1=2^(l+1+(k-l-1)+1)*u := by
        rw [show l+1+(k-l-1)+1=k+1 by omega]
        exact hf
      obtain ⟨x,y,h0,h1,hex,hey⟩ := low_split q l (k-l-1) u e hu hf' hx
      rw [h0,h1,waitV_exact (k+1) l q x (by omega) hex,
        waitV_exact (k+1) l q y (by omega) hey,
        waitV_exact (k+1) (l+1) q e hl hx]
      simp only [moment,h0,h1,le_refl]
  · obtain ⟨x,y,h0,h1,hxy⟩ := high_split q k u e hu hf hx
    have hd := fair_drift (q,e)
    rw [h0,h1] at hd
    have hv := mul_le_mul_of_nonneg_right (show rho ≤ 1 by norm_num [rho]) (V_nonneg (q,e))
    rw [h0,h1,waitV_high (k+1) q e hx]
    rcases hxy with ⟨hx',hy'⟩|⟨hx',hy'⟩
    · rw [waitV_high (k+1) q x hx',waitV_exact (k+1) k q y (by omega) hy']
      linarith [moment_le_add k (q,y)]
    · rw [waitV_exact (k+1) k q x (by omega) hx',waitV_high (k+1) q y hy']
      linarith [moment_le_add k (q,x)]

def U (s : State) : ℝ := if s.1=0 then V s else waitV (tau s.1) s

theorem U_bounds (s : State) : 0≤U s ∧ U s≤V s+34 := by
  unfold U
  split
  · exact ⟨V_nonneg _,by linarith⟩
  · exact waitV_bounds _ _

theorem U_odd (q : ℕ) (e : ℤ) (he : e%2=1) : U (q,e)=V (q,e) := by
  by_cases hq : q=0
  · simp [U,hq]
  · have ht : 0<tau q := by unfold tau; split <;> omega
    have h := waitV_exact (tau q) 0 q e ht ⟨e,he,by simp⟩
    simpa [U,hq,moment] using h

private theorem U_even_pos (q : ℕ) (e : ℤ) (hq : 0<q) (he : e%2=0) :
    (U (next (q,e) false)+U (next (q,e) true))/2≤U (q,e) := by
  have h0 : (next (q,e) false).1=q := by simp [next,he]
  have h1 : (next (q,e) true).1=q := by simp [next,he]
  have ht : 0<tau q := by unfold tau; split <;> omega
  obtain ⟨u,hu,hf⟩ := ternary_valuation q hq
  have hτ : tau q=tau q-1+1 := by omega
  have hf' : (3:ℤ)^q-1=2^(tau q-1+1)*u := by rw [←hτ]; exact hf
  have hw := waitV_even q (tau q-1) u e hu hf' he
  rw [←hτ] at hw
  unfold U
  rw [h0,h1]
  simpa [show q≠0 by omega] using hw

/-- Corrected physical potential. No returned kernel is used. -/
def S (s : State) : ℝ := phi s.1 (U s)

theorem S_bounds (s : State) : 0≤S s ∧ S s≤V s+9186 := by
  have hu := U_bounds s
  refine ⟨phi_nonneg _ hu.1,?_⟩
  have hp : r^s.1≤1 := pow_le_one₀ r_nonneg r_le_one
  have hn := pow_nonneg r_nonneg s.1
  have h1 := mul_le_mul_of_nonneg_right hp hu.1
  have h2 : D*K*(1-r^s.1)≤9152 := by norm_num [D,K]; linarith
  unfold S phi
  linarith [hu.2]

theorem S_zero (e : ℤ) : S (0,e)=V (0,e) := by simp [S,U,phi_zero]

/-- At a positive exponent the corrected physical potential is
superharmonic through both same-parity waits and actual jumps. -/
theorem S_pos_drift (s : State) (hq : 0<s.1) :
    (S (next s false)+S (next s true))/2 ≤ S s := by
  rcases s with ⟨q,e⟩
  change 0<q at hq
  by_cases he : e%2=0
  · have h0 : (next (q,e) false).1=q := by simp [next,he]
    have h1 : (next (q,e) true).1=q := by simp [next,he]
    have hu := U_even_pos q e hq he
    have hp := mul_le_mul_of_nonneg_left hu (pow_nonneg r_nonneg q)
    unfold S phi
    rw [h0,h1]
    change (r^q*U (next (q,e) false)+D*K*(1-r^q)+
      (r^q*U (next (q,e) true)+D*K*(1-r^q)))/2≤
      r^q*U (q,e)+D*K*(1-r^q)
    linarith
  · have ho : e%2=1 := by omega
    obtain ⟨j,rfl⟩ : ∃ j : ℕ,q=j+1 := ⟨q-1,by omega⟩
    have h0 : (next (j+1,e) false).1=j+2 := by simp [next,he]
    have h1 : (next (j+1,e) true).1=j := by simp [next,he]
    have hu := (U_bounds (next (j+1,e) false)).2
    have hd := (U_bounds (next (j+1,e) true)).2
    have hV0 := even_bit (j+1,e)
    have hV1 := odd_bit (j+1,e)
    have hh0 : U (next (j+1,e) false)≤a*V (j+1,e)+D := by
      norm_num [a,D,alpha] at *; linarith
    have hh1 : U (next (j+1,e) true)≤b*V (j+1,e)+D := by
      norm_num [b,D,beta] at *; linarith
    have h := conditional_drift j (V (j+1,e)) _ _ (V_nonneg _) hh0 hh1
    unfold S
    rw [h0,h1,U_odd (j+1) e ho]
    exact h

theorem S_zero_even (e : ℤ) (he : e%2=0) :
    (S (next (0,e) false)+S (next (0,e) true))/2 ≤ rho*S (0,e) := by
  have h0 : (next (0,e) false).1=0 := by simp [next,he]
  have h1 : (next (0,e) true).1=0 := by simp [next,he]
  have p0 : (0,(next (0,e) false).2)=next (0,e) false := Prod.ext h0.symm rfl
  have p1 : (0,(next (0,e) true).2)=next (0,e) true := Prod.ext h1.symm rfl
  rw [←p0,←p1,S_zero,S_zero,S_zero,p0,p1]
  exact zero_even_drift e he

theorem S_zero_odd (e : ℤ) (he : e%2=1) :
    (S (next (0,e) false)+S (next (0,e) true))/2 ≤ (2/3:ℝ)*S (0,e)+890 := by
  have hn : e%2≠0 := by omega
  have h0 : (next (0,e) false).1=1 := by simp [next,hn]
  have h1 : (next (0,e) true).1=1 := by simp [next,hn]
  have hv0 := even_bit (0,e)
  have hv1 := swap_bit e he
  have hu := (U_bounds (next (0,e) false)).2
  have hd := (U_bounds (next (0,e) true)).2
  have hh0 : U (next (0,e) false)≤alpha*V (0,e)+35 := by linarith
  have hh1 : U (next (0,e) true)≤alpha*V (0,e)+35 := by linarith
  have p0 := phi_mono 1 hh0
  have p1 := phi_mono 1 hh1
  rw [S_zero]
  unfold S
  rw [h0,h1]
  norm_num [phi,r,D,K,alpha] at p0 p1 ⊢
  linarith [V_nonneg (0,e)]

/-- Uniform contraction at zero outside the compact return set.
At positive exponent the preceding theorem has no additive drift. -/
theorem S_zero_outside (e : ℤ) (h : 5340<V (0,e)) :
    (S (next (0,e) false)+S (next (0,e) true))/2≤rho*S (0,e) := by
  by_cases he : e%2=0
  · exact S_zero_even e he
  · have ho : e%2=1 := by omega
    have hh := S_zero_odd e ho
    rw [S_zero] at hh ⊢
    norm_num [rho]
    linarith

#print axioms U_even_pos
#print axioms S_pos_drift
#print axioms S_zero_outside
#print axioms S_bounds
end
end CollatzConjecture.SymbolicPhysicalPotentialNow
