import Collatz.Community.Ledger.CommonPositivePredecessors

namespace CollatzConjecture.PredecessorMixedPhase
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private def evaluate (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1,n => ((evaluate m f (n/2))^2 * 2^(n%2))%m

private theorem sound (m f n : ℕ) (bound : n<2^f) : evaluate m f n ≡ 2^n [MOD m] := by
  induction f generalizing n with
  | zero => have z : n=0 := by simpa using bound
            subst n;rfl
  | succ f ih =>
    have small : n/2<2^f := by rw [pow_succ] at bound;omega
    have h := ((ih (n/2) small).pow 2).mul_right (2^(n%2))
    have eq : 2^n=((2:ℕ)^(n/2))^2 * 2^(n%2) := by
      rw [←pow_mul,←pow_add];congr 1;omega
    rw [eq]
    exact (Nat.mod_modEq _ _).trans h

/-- This phase also has t=7 modulo 11, where the original independent
forward rectangle is certified to keep the two endpoints apart. -/
def first : ℕ := 1486177643871152464606708054169445617200617325375564828855665031694618287300499468
def step : ℕ := 11*3^169
def index (i : ℕ) := first+step*i

theorem phase (i : ℕ) : index i%11=7 := by
  unfold index step
  have h : first%11=7 := by decide +kernel
  omega

private theorem base : (2:ℕ)^(775+6*first) ≡ 389 [MOD 3^171] := by
  have h:=sound (3^171) 277 (775+6*first) (by decide +kernel)
  have eq : evaluate (3^171) 277 (775+6*first)=389 := by decide_cbv
  rw [eq] at h;exact h.symm

private theorem period : (2:ℕ)^(6*step) ≡ 1 [MOD 3^171] := by
  have h:=sound (3^171) 277 (6*step) (by decide +kernel)
  have eq : evaluate (3^171) 277 (6*step)=1 := by decide_cbv
  rw [eq] at h;exact h.symm

theorem residue (i : ℕ) : (2:ℕ)^(775+6*index i) ≡ 389 [MOD 3^171] := by
  rw [show 775+6*index i=(775+6*first)+(6*step)*i by unfold index;ring,pow_add,pow_mul]
  simpa using base.mul (period.pow i)

theorem divides (i : ℕ) : 3^171 ∣ 32*(2^(770+6*index i)-12)-5 := by
  have big:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 9≤770+6*index i by omega)
  have eq : 2^(775+6*index i)=32*2^(770+6*index i) := by
    rw [show 775+6*index i=5+(770+6*index i) by omega,pow_add];rfl
  have div:=(Nat.modEq_iff_dvd' (show 389≤2^(775+6*index i) by rw [eq];omega)).mp (residue i).symm
  rwa [eq,show 32*2^(770+6*index i)-389=32*(2^(770+6*index i)-12)-5 by omega] at div

#print axioms phase
#print axioms divides
end CollatzConjecture.PredecessorMixedPhase
