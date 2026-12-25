import Collatz.Community.Ledger.OriginalInverseWeightedPhaseNow
import Collatz.Community.Ledger.PureOriginalInversePhysicalNow

namespace CollatzConjecture.OriginalInverseTargetPhaseNow
open OriginalInverseWeightedPhaseNow
open PureIntegerRelayTail (a B)
set_option maxHeartbeats 4000000

private theorem add_mul_mod (X M z : ℕ) : (X+M*z) ≡ X [MOD M] := by
  change (X+M*z)%M=X%M
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (show M ∣ M*z from ⟨_,rfl⟩),Nat.add_zero,Nat.mod_mod]

private theorem pow2_ge (k : ℕ) : k+1≤(2:ℕ)^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ];omega

private theorem extract (w X M : ℕ) (le : X≤w) (hit : w ≡ X [MOD M]) :
    ∃ z : ℕ, w=X+M*z := by
  have h : w%M=X%M := hit
  have h1 := Nat.mod_add_div w M
  have h2 := Nat.mod_add_div X M
  have hq : X/M≤w/M := Nat.div_le_div_right le
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hq
  rw [h,hz,Nat.mul_add] at h1
  exact ⟨z,by omega⟩

/-- Weighted lift for an arbitrary fixed target suffix A modulo 3^(ell+2).
This subsumes both smooth-height27 and the new direct six-prefix target. -/
theorem target_phase (g D q r m n K R ell A : ℕ)
    (hn : q+g+2≤n)
    (hK : 3^g*K+1=2^m*D)
    (hR : (2:ℕ)^(m+a r)=K+3^(q+2)*R)
    (hD : D≤3^g*2^812) (hA : A<3^(ell+2)) :
    ∃ r' : ℕ, r≤r' ∧ 3^(n+ell-g)≤r' ∧ r'<r+2*3^(n+ell-g) ∧
      (r' ≡ r [MOD 3^q]) ∧
      ∀ v : ℕ, ∃ z : ℕ,
        let t := r'+3^(n+ell-g)*v
        3^n*(A+3^(ell+2)*z)=2^(n+1)*(2^m*(3^g*2^a t-D)+1) := by
  let Q := n+ell-g
  let X := 2^(n+1)*K+A*3^(n-g)
  let w := (2:ℕ)^(n+1+m+a r)
  have hq : q≤Q := by dsimp [Q];omega
  have hQ : q+(Q-q)=Q := by omega
  have xshape : X=2^(n+1)*K+3^(q+2)*(A*3^(n-g-(q+2))) := by
    change 2^(n+1)*K+A*3^(n-g)=_
    have e1 : (3:ℕ)^(n-g)=3^(q+2)*3^(n-g-(q+2)) := by
      rw [←pow_add];congr 1;omega
    rw [e1];ring
  have wshape : w=2^(n+1)*K+3^(q+2)*(2^(n+1)*R) := by
    dsimp [w];rw [show n+1+m+a r=n+1+(m+a r) by omega,pow_add,hR];ring
  have coarse : w ≡ X [MOD 3^(q+2)] := by
    rw [wshape,xshape]
    exact (add_mul_mod _ _ _).trans (add_mul_mod _ _ _).symm
  have hu : w%3≠0 := by
    dsimp [w]
    have h : Nat.Coprime ((2:ℕ)^(n+1+m+a r)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
    intro z
    have hdiv : 3 ∣ (2:ℕ)^(n+1+m+a r) := Nat.dvd_of_mod_eq_zero z
    have hc := h.symm.dvd_of_dvd_mul_left (show 3 ∣ (2:ℕ)^(n+1+m+a r)*1 by simpa using hdiv)
    norm_num at hc
  obtain ⟨j,jlt,hj⟩ := weighted_lift q (Q-q) w X hu coarse
  rw [hQ] at hj
  let r' := r+3^q*j+3^Q
  have phase : r' ≡ r [MOD 3^q] := by
    have e : r'=r+3^q*(j+3^(Q-q)) := by
      change r+3^q*j+3^Q=_
      have e : (3:ℕ)^Q=3^q*3^(Q-q) := by rw [←pow_add,hQ]
      rw [e];ring
    rw [e]
    exact add_mul_mod _ _ _
  have pp : (3:ℕ)^q*3^(Q-q)=3^Q := by rw [←pow_add,hQ]
  have small : (3:ℕ)^q*j<3^Q := by
    rw [←pp]
    exact Nat.mul_lt_mul_of_pos_left jlt (by positivity)
  have bound : r'<r+2*3^Q := by dsimp [r'];omega
  refine ⟨r',by dsimp [r'];omega,by dsimp [r',Q];omega,bound,phase,?_⟩
  intro v
  let t := r'+3^Q*v
  have ht : t=r+3^q*j+3^Q*(1+v) := by dsimp [t,r'];ring
  have hp : w*2^(66*(3^q*j+3^Q*(1+v))) ≡ X [MOD 3^(Q+2)] :=
    weighted_progression Q w X (3^q*j) (1+v) (by simpa only [Nat.mul_assoc] using hj)
  have he : (2:ℕ)^(n+1+m+a t)=w*2^(66*(3^q*j+3^Q*(1+v))) := by
    dsimp [w];rw [←pow_add]
    congr 1
    rw [ht]
    unfold a
    ring
  rw [←he] at hp
  have eqQ : g+Q=n+ell := by dsimp [Q];omega
  have Xle : X≤w+3^(Q+2) := by
    have h1 : 2^(n+1)*K≤w := by rw [wshape];exact Nat.le_add_right _ _
    have h2 : A*3^(n-g)≤3^(Q+2) := calc
      _ ≤ 3^(ell+2)*3^(n-g) := Nat.mul_le_mul_right _ hA.le
      _ = _ := by rw [←pow_add,show ell+2+(n-g)=Q+2 by omega]
    dsimp [X]
    omega
  let inc := 66*(3^q*j+3^Q*(1+v))
  have inc_ge : 9*3^Q≤ inc := by
    dsimp [inc]
    rw [Nat.mul_add (3^Q) 1 v, mul_one]
    omega
  have hpow : 1+9*3^Q≤(2:ℕ)^inc := by
    have h := pow2_ge inc
    omega
  have wpos : 1≤w := by
    dsimp [w]
    have h : 0<(2:ℕ)^(n+1+m+a r) := by positivity
    omega
  have h3 : 9*3^Q≤w*(9*3^Q) := by
    simpa only [one_mul] using Nat.mul_le_mul_right (9*3^Q) wpos
  have h4 := Nat.mul_le_mul_left w hpow
  rw [Nat.mul_add,mul_one] at h4
  have eM : (3:ℕ)^(Q+2)=9*3^Q := by rw [pow_add];norm_num [mul_comm]
  have xbound : X≤(2:ℕ)^(n+1+m+a t) := by
    rw [he]
    change X≤w*2^inc
    rw [eM] at Xle
    omega
  obtain ⟨z,hz⟩ := extract _ X (3^(Q+2)) xbound hp
  refine ⟨z,?_⟩
  have eqn : g+(n-g)=n := by omega
  have explicit : 3^g*2^(n+1+m+a t)=2^(n+1)*(3^g*K)+3^n*(A+3^(ell+2)*z) := by
    rw [hz]
    dsimp [X]
    calc
      _ = 2^(n+1)*(3^g*K)+A*(3^g*3^(n-g))+(3^g*3^(Q+2))*z := by ring
      _ = 2^(n+1)*(3^g*K)+A*3^n+3^(n+ell+2)*z := by
        rw [←pow_add,eqn,←pow_add,show g+(Q+2)=n+ell+2 by omega]
      _ = _ := by rw [show n+ell+2=n+(ell+2) by omega,pow_add (3:ℕ) n (ell+2)];ring
  have hd : D≤3^g*2^a t := by
    have h : (2:ℕ)^812≤2^a t := Nat.pow_le_pow_right (by decide) (by unfold a;omega)
    exact hD.trans (Nat.mul_le_mul_left _ h)
  have bal : (3^g*2^a t-D)+D=3^g*2^a t := Nat.sub_add_cancel hd
  have id : 3^g*2^(n+1+m+a t)=2^(n+1)*(2^m*(3^g*2^a t-D)+2^m*D) := by
    rw [←Nat.mul_add,bal,pow_add (2:ℕ) (n+1+m) (a t),pow_add (2:ℕ) (n+1) m];ring
  rw [id] at explicit
  have hk : 2^m*D=3^g*K+1 := hK.symm
  rw [hk] at explicit
  change 3^n*(A+3^(ell+2)*z)=2^(n+1)*(2^m*(3^g*2^a t-D)+1)
  have eq : 2^(n+1)*(2^m*(3^g*2^a t-D)+1)+2^(n+1)*(3^g*K)=
      3^n*(A+3^(ell+2)*z)+2^(n+1)*(3^g*K) := calc
    _ = 2^(n+1)*(2^m*(3^g*2^a t-D)+(3^g*K+1)) := by ring
    _ = 2^(n+1)*(3^g*K)+3^n*(A+3^(ell+2)*z) := explicit
    _ = _ := by ring
  omega

#print axioms target_phase
end CollatzConjecture.OriginalInverseTargetPhaseNow
