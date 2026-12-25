import Collatz.Community.Ledger.PreparedActualTailNow
import Collatz.Community.Ledger.SymbolicWarmTailNow

namespace CollatzConjecture.PreparedActualWarmTailNow
open Function SymbolicAffineFairBits SymbolicAffinePotential
open SymbolicSurvivalDirectNow SymbolicFiniteFailureNow
open SymbolicCompactTrialNow PreparedActualTailNow
open private prefix_bounded from Collatz.Community.Ledger.PreparedAffineLinear
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def warmBudget (m J : ℕ) : ℝ :=
  19*((9*(m+3)+J:ℕ):ℝ)+(17/128:ℝ)*(37+9186)+(127+K)/p

private theorem oriented (A z m p₀ q J v N H X : ℕ) (hA : A=1+8*z) (hz : z%2=1)
    (hN : N%2=1) (hpq : p₀ ≤ q) (hgap : q-p₀ ≤ m+3+J)
    (f g : ℕ → ℕ) (C D : ℤ)
    (hClo : -17*(3:ℤ)^(m+3) ≤ C) (hChi : C ≤ 3^(m+3))
    (hDlo : -17*(3:ℤ)^(m+3) ≤ D) (hDhi : D ≤ 3^(m+3))
    (hf : ∀ i : ℕ, (2:ℤ)^(m+3)*(f i:ℤ)=3^p₀*(A:ℤ)^(2^m*i)+C)
    (hg : ∀ i : ℕ, (2:ℤ)^(m+3)*(g i:ℤ)=3^q*(A:ℤ)^(2^m*i)+D)
    (hH : 0 < H) (hX : 0 < X) :
    ((physicalFailures (fun i => f (v+N*i)) (fun i => g (v+N*i)) (8*(m+3)+H) X).card:ℝ)/(X:ℝ)
      ≤ warmBudget m J / Real.sqrt (H:ℝ) + (2:ℝ)^(8*(m+3)+H)/(X:ℝ) := by
  let k := q-p₀
  let e : ℤ := (g 0:ℤ)-3^k*(f 0:ℤ)
  have hpow : (3:ℤ)^q=3^p₀*3^k := by
    rw [←pow_add,show p₀+k=q by dsimp [k];omega]
  have hconstant : (2:ℤ)^(m+3)*e=D-3^k*C := by
    have h0 := hf 0
    have h1 := hg 0
    rw [hpow] at h1
    dsimp [e]
    linear_combination h1-3^k*h0
  have hrel : ∀ i : ℕ, (g i:ℤ)=3^k*(f i:ℤ)+e := by
    intro i
    have h0 := hf i
    have h1 := hg i
    rw [hpow] at h1
    have hh : (2:ℤ)^(m+3)*(g i:ℤ)=(2:ℤ)^(m+3)*(3^k*(f i:ℤ)+e) := by
      linear_combination h1-3^k*h0-hconstant
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^(m+3)≠0) hh
  let L := m+3
  let Q : ℝ := (3:ℝ)^k
  let S : ℝ := (3:ℝ)^L
  let P : ℝ := (2:ℝ)^L
  have qp : 0 < Q := by dsimp [Q]; positivity
  have sp : 0 < S := by dsimp [S]; positivity
  have pp : 0 < P := by dsimp [P]; positivity
  have q1 : 1 ≤ Q := by dsimp [Q]; exact one_le_pow₀ (by norm_num)
  have qs : S ≤ Q*S := by
    have h := mul_le_mul_of_nonneg_right q1 sp.le
    simpa only [one_mul] using h
  have cLower : -17*S ≤ (C:ℝ) := by dsimp [S,L];exact_mod_cast hClo
  have cUpper : (C:ℝ) ≤ S := by dsimp [S,L];exact_mod_cast hChi
  have dLower : -17*S ≤ (D:ℝ) := by dsimp [S,L];exact_mod_cast hDlo
  have dUpper : (D:ℝ) ≤ S := by dsimp [S,L];exact_mod_cast hDhi
  have prod1 := mul_le_mul_of_nonneg_left cUpper qp.le
  have prod2 := mul_le_mul_of_nonneg_left cLower qp.le
  have prod2' : -17*(Q*S) ≤ Q*(C:ℝ) := by
    calc
      _ = Q*(-17*S) := by ring
      _ ≤ _ := prod2
  have dlo : -18*(Q*S) ≤ (D:ℝ)-Q*(C:ℝ) := by linarith
  have dhi : (D:ℝ)-Q*(C:ℝ) ≤ 18*(Q*S) := by linarith
  have hconst : P*(e:ℝ)=(D:ℝ)-Q*(C:ℝ) := by
    dsimp [P,Q,L]
    exact_mod_cast hconstant
  have ha : |P*(e:ℝ)| ≤ 18*(Q*S) := abs_le.mpr ⟨by rw [hconst];linarith [dlo],by rw [hconst];exact dhi⟩
  rw [abs_mul,abs_of_pos pp] at ha
  have hscaled : |(e:ℝ)| ≤ (18*(Q*S))/P := by
    apply (le_div_iff₀ pp).2
    linarith
  let s : State := (k,e)
  have hV : V s ≤ Real.sqrt (18*(3/2:ℝ)^L) := by
    unfold V carry
    change Real.sqrt |(e:ℝ)/Q| ≤ Real.sqrt _
    apply Real.sqrt_le_sqrt
    rw [abs_div,abs_of_pos qp]
    calc
      _ ≤ ((18*(Q*S))/P)/Q := div_le_div_of_nonneg_right hscaled qp.le
      _ = 18*(S/P) := by field_simp [pp.ne',qp.ne'] <;> ring
      _ = _ := by dsimp [S,P]; rw [div_pow]
  have ho : (3:ℕ)^p₀%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have hcast : ∀ i : ℕ, (2:ℤ)^(m+3)*(f i:ℤ)=((3:ℕ)^p₀:ℤ)*(A:ℤ)^(2^m*i)+C := by
    intro i
    push_cast
    exact hf i
  let F : ℕ → ℤ := fun i => f (v+N*i)
  have delta : Delta F :=
    odd_stride (fun i => (f i:ℤ)) (PreparedQuotientPhase.quotient_delta A z (3^p₀) m C
      (fun i => (f i:ℤ)) hA hz ho hcast) v N hN
  have hstep : ∀ n : ℕ, SymbolicAffineMerger.step n=(shortcutStep n:ℤ) :=
    natCast_shortcutStep_of_mod_two (g := SymbolicAffineMerger.step) (fun _ => rfl)
  have hset : physicalFailures (fun i => f (v+N*i)) (fun i => g (v+N*i)) (8*(m+3)+H) X =
      SymbolicPreparedFailureMassNow.failures F s (8*(m+3)+H) X := by
    ext i
    have hr : other s (F i)=(g (v+N*i):ℤ) := by
      change 3^k*(f (v+N*i):ℤ)+e=(g (v+N*i):ℤ)
      exact (hrel _).symm
    simp only [physicalFailures,SymbolicPreparedFailureMassNow.failures,Finset.mem_filter]
    change _ ∧ _ ↔ _ ∧ SymbolicAffineMerger.step^[8*(m+3)+H] (f (v+N*i):ℤ) ≠ SymbolicAffineMerger.step^[8*(m+3)+H] (other s (F i))
    rw [hr,natCast_shortcutIterate hstep,natCast_shortcutIterate hstep] <;> simp
  rw [hset]
  have hmass := SymbolicPreparedFailureMassNow.actual_mass_upper F delta s (8*(m+3)+H) X hX
  have ht := SymbolicWarmTailNow.upper_prepared_warm (m+3) H J s hgap (by simpa [L] using hV) hH
  change _ ≤ warmBudget m J / Real.sqrt (H:ℝ) at ht
  linarith

/-- Uniform count bound for the two prepared Mersenne families on an arbitrary odd stride.
After a warm prefix of eight times the conditioning depth (including the fixed three bits), the budget is linear in both conditioning and exponent gap. -/
theorem prepared_warm_tail (A z b c D E m J v N H X : ℕ)
    (hA : A=1+8*z) (hz : z%2=1) (hD : D ≤ 3^b) (hE : E ≤ 3^c)
    (hd : D ≤ 17) (he : E ≤ 17) (hbc : b ≤ c+J) (hcb : c ≤ b+J)
    (hN : N%2=1) (hH : 0 < H) (hX : 0 < X) :
    ((physicalFailures (fun i => 3^b*A^(2^m*(v+N*i))-D)
        (fun i => 3^c*A^(2^m*(v+N*i))-E) (m+3+(8*(m+3)+H)) X).card:ℝ)/(X:ℝ)
      ≤ warmBudget m J / Real.sqrt (H:ℝ) + (2:ℝ)^(8*(m+3)+H)/(X:ℝ) := by
  obtain ⟨p₀,C,hp1,hp2,hcl,hcu,hf⟩ := prefix_bounded A z b D m hA hz hD hd
  obtain ⟨q,F,hq1,hq2,hfl,hfu,hg⟩ := prefix_bounded A z c E m hA hz hE he
  let f := fun i : ℕ => shortcutStep^[m+3] (3^b*A^(2^m*i)-D)
  let g := fun i : ℕ => shortcutStep^[m+3] (3^c*A^(2^m*i)-E)
  have hset : physicalFailures (fun i => 3^b*A^(2^m*(v+N*i))-D)
        (fun i => 3^c*A^(2^m*(v+N*i))-E) (m+3+(8*(m+3)+H)) X =
      physicalFailures (fun i => f (v+N*i)) (fun i => g (v+N*i)) (8*(m+3)+H) X := by
    ext i
    simp only [physicalFailures,Finset.mem_filter]
    rw [show m+3+(8*(m+3)+H)=(8*(m+3)+H)+(m+3) by omega]
    simp [iterate_add_apply,f,g]
  rw [hset]
  rcases le_total p₀ q with h|h
  · exact oriented A z m p₀ q J v N H X hA hz hN h (by omega)
      f g C F hcl hcu hfl hfu hf hg hH hX
  · rw [physicalFailures_comm]
    exact oriented A z m q p₀ J v N H X hA hz hN h (by omega)
      g f F C hfl hfu hcl hcu hg hf hH hX

theorem warmBudget_linear (m J : ℕ) : warmBudget m J=warmBudget m 0+19*(J:ℝ) := by
  unfold warmBudget
  push_cast
  ring

#print axioms prepared_warm_tail
#print axioms warmBudget_linear
end
end CollatzConjecture.PreparedActualWarmTailNow
