import Collatz.Ledger.HLImpulseIndex

/-!
# Keeping the old packet exclusions at a finite response

A (2,1)/(1,2) packet sampled in pairs is a two-letter
strict contraction when the index exceeds two.
-/

namespace CollatzConjecture.HLImpulse

open HLScopeTwoRoot (F)
open HLPriority HLScopeFilter HLPrimePacket HLGridBound HLBlockRestart
open HLRestartDyadic (Good)
open HLScopeField (Light)
open HLScopeLift (Packet)
open HLScopeTerminal HLRestartMachine HLResidue
open HLFlatPrimitive (Twos)
open HLScopeRange (Bounded)

variable {e x f s m g : Seq} {k K H a b q r t C : ℕ} {z : F} {L : List Test}
variable {D : ℕ → ℤ}

theorem no_pair (hx : Marks x e) (esc : HasUnboundedOrbit (x 0))
    (u : HLScopeTwoRoot.Unit k z) (lk : 2 < k) (lt : Light (2*z) e) :
    ¬ Packet e := by
  intro h
  obtain ⟨V,fin,v⟩ := flow u.nz lt
  have nz := u.nz
  have small : ‖(2:F)/z^2‖ < 1 := by
    have lt := u.inverse lk
    rw [u.eq] at lt
    rw [norm_div,norm_pow,HLScopeTwoRoot.two]
    exact (div_lt_one (by positivity)).mpr lt
  have non : (2:F)/z^2 ≠ 0 := by exact div_ne_zero two_ne_zero (pow_ne_zero _ nz)
  have dif : (2:F)*(1-2/z^2) ≠ (2/z)*(1-2/z^2) := by
    have ne : (1:F)-2/z^2 ≠ 0 := by
      intro eq
      rw [← sub_eq_zero.mp eq,norm_one] at small
      exact small.false
    intro eq
    have eq' := mul_right_cancel₀ ne eq
    have one : z=1 := by
      field_simp at eq'
      linear_combination eq'
    have sm := u.sm
    rw [one,norm_one] at sm
    exact sm.false
  let A i := V (2*i)
  have fA : (Set.range A).Finite := by
    apply fin.subset
    rintro _ ⟨i,rfl⟩
    exact ⟨2*i,rfl⟩
  have ab (i : ℕ) : e (2*i)=2 ∧ e (2*i+1)=1 ∨ e (2*i)=1 ∧ e (2*i+1)=2 := by
    have := h i
    have := hx.pos (2*i)
    have := hx.pos (2*i+1)
    omega
  obtain ⟨i,j,l,w⟩ := HLScopeTile.binary (tag:=fun i => e (2*i)=2)
      non non small small dif fA (by
    intro i
    unfold A
    rw [v (2*i),v (2*i+1),Nat.mul_succ]
    rcases ab i with ⟨a,b⟩|⟨a,b⟩
    · left
      refine ⟨a,?_⟩
      rw [a,b,slope,slope]
      field_simp
      ring
    right
    refine ⟨by omega,?_⟩
    rw [a,b,slope,slope]
    field_simp
    ring)
  have eq : 2*i=2*j := HLScopeLift.distinct hx esc (by
    intro n
    rcases Nat.even_or_odd n with ⟨t,r⟩|⟨t,r⟩
    · rw [show 2*i+n=2*(i+t) by omega,show 2*j+n=2*(j+t) by omega]
      have := w t
      have := ab (i+t)
      have := ab (j+t)
      omega
    rw [show 2*i+n=2*(i+t)+1 by omega,show 2*j+n=2*(j+t)+1 by omega]
    have := w t
    have := ab (i+t)
    have := ab (j+t)
    omega)
  omega

theorem no_mix (h : Good 0 e) : ¬ Concatenation HLRestartMixed.Block e := by
  intro p
  obtain ⟨q,f,r⟩ := HLRestartMixed.path p
  have t : Good 0 (drop e 3) := Free.tail h 3
  have a (i : ℕ) : drop e 3 i=1 ∨ drop e 3 i=5 := HLRestartMixed.inputs _ _ (r i)
  apply Nat.zero_ne_one (t 0 1 ?_)
  intro n
  dsimp only
  rcases a (0+n) with z|z <;> rcases a (1+n) with v|v <;> rw [z,v] <;> decide

#print axioms no_pair
#print axioms no_mix

theorem no_twos (no : ¬ Available HLTwosPriority.preferred.holds)
    (hx : Marks x e) (esc : HasUnboundedOrbit (x 0)) (bd : Bounded e)
    (p : HLForcedReset.Path e f s D a b r C)
    (bq : b=q*3^t) (start : (q:ℤ) ∣ (a:ℤ)*2^r*x 0+D 0) (tw : Twos f) : False := by
  obtain ⟨_,y,hy,v,w,b,_⟩ := HLRestartModuli.image hx esc bd p bq start tw
  exact no ⟨y,_,hy,v,w,b⟩

theorem keep_response (lo : 3 ≤ H) (no : ¬ Available HLTwosPriority.preferred.holds)
    (hx : Marks x e) (esc : HasUnboundedOrbit (x 0)) (sel : (test H).holds e) :
    HLLevelEscape.Kept K x e := by
  obtain ⟨z,⟨k,u,l,_⟩,_,lt,gd⟩ := sel
  have bd := lt.1
  refine ⟨⟨no_pair hx esc u (by omega) lt,no_mix gd,fun v => (v bd).elim,
    fun _ _ => ⟨bd,HLRestartDyadic.mono gd (Nat.zero_le _)⟩,fun v => (v bd).elim,
    fun v => (v bd).elim⟩,?_,fun _ {_ _ _ _ _ _ _ _ _} p bq start tw =>
    (no_twos no hx esc bd p bq start tw).elim⟩
  intro flag c
  obtain ⟨f,s,D,t,_,_,z,l⟩ := HLFlatLevels.path (a:=11) (b:=1) c (by decide) (by decide)
    (fun _ => HLLevelEleven.read)
  exact no_twos no hx esc bd t (q:=1) (t:=0) (by decide) (by simp)
    (l.emit (flag.resolve_left (not_not.mpr bd)))

#print axioms no_twos
#print axioms keep_response

end CollatzConjecture.HLImpulse
