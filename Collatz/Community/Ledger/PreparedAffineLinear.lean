import Collatz.Community.Ledger.PreparedAffineMerger
import Collatz.Community.Ledger.SymbolicMergerValuation

namespace CollatzConjecture.PreparedAffineLinear
open Function
open private periodic_power from Collatz.Community.Ledger.PreparedDyadicPhases
open private exp_le from Collatz.Community.Ledger.PreparedMersenneClockSync
open private quotient_window from Collatz.Community.Ledger.SymbolicMergerReset
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

/-- The affine prefix with the actual exponent and carry window. -/
private theorem prefix_bounded (A z b D m : ℕ) (hA : A=1+8*z) (hz : z%2=1)
    (hD : D≤3^b) (hd : D≤17) :
    ∃ p : ℕ, ∃ C : ℤ, b≤p ∧ p≤b+m+3 ∧
      -17*(3:ℤ)^(m+3)≤C ∧ C≤3^(m+3) ∧ ∀ v : ℕ,
      (2:ℤ)^(m+3)*(shortcutStep^[m+3] (3^b*A^(2^m*v)-D) : ℤ)
        =3^p*(A:ℤ)^(2^m*v)+C := by
  let L := m+3
  let x := (3:ℕ)^b-D
  let o := shortcutOddCount L x
  let C := (2:ℤ)^L*(shortcutStep^[L] x:ℤ)-3^(b+o)
  have ho : o≤L := shortcutOddCount_le L x
  obtain ⟨ll,lu⟩ := PreparedMersenneClockSync.scaled_bounds b D L L
    (shortcutStep^[L] x) hD le_rfl rfl
  simp only [Nat.sub_self,pow_zero,one_mul] at ll lu
  change 2^L*shortcutStep^[L] x≤(3:ℕ)^(b+o)+3^L at ll
  change (3:ℕ)^(b+o)≤2^L*shortcutStep^[L] x+D*3^L at lu
  have hdu := Nat.mul_le_mul_right ((3:ℕ)^L) hd
  have hlow : (3:ℕ)^(b+o)≤2^L*shortcutStep^[L] x+17*3^L := by omega
  have hlow' : (3:ℤ)^(b+o)≤2^L*(shortcutStep^[L] x:ℤ)+17*3^L := by exact_mod_cast hlow
  have hhi' : (2:ℤ)^L*(shortcutStep^[L] x:ℤ)≤3^(b+o)+3^L := by exact_mod_cast ll
  refine ⟨b+o,C,by omega,by dsimp [L] at ho;omega,?_,?_,?_⟩
  · change -17*(3:ℤ)^L≤C
    dsimp only [C];omega
  · change C≤(3:ℤ)^L
    dsimp only [C];omega
  intro v
  obtain ⟨u,_,hu⟩ := PreparedDyadicPhases.dyadic_power A z hA hz m
  obtain ⟨w,hw⟩ := periodic_power A (2^m) (2^L) u hu v
  have hstart : (3:ℕ)^b*A^(2^m*v)-D=x+2^L*(3^b*w) := by
    rw [hw,Nat.mul_add,Nat.mul_one,show 3^b*(2^L*w)=2^L*(3^b*w) by ring]
    dsimp [x]
    omega
  change (2:ℤ)^L*(shortcutStep^[L] (3^b*A^(2^m*v)-D):ℤ)
    =3^(b+o)*(A:ℤ)^(2^m*v)+C
  rw [hstart,shortcutIterate_add_two_pow_mul]
  have hw' : (A:ℤ)^(2^m*v)=1+2^L*(w:ℤ) := by exact_mod_cast hw
  push_cast
  change (2:ℤ)^L*((shortcutStep^[L] x:ℤ)+3^o*(3^b*(w:ℤ)))=_
  rw [hw',pow_add (3:ℤ) b o]
  dsimp only [C]
  rw [pow_add (3:ℤ) b o]
  ring

/-- A scaled signed interval yields the corresponding bound on
the natural absolute value, without a sign assumption. -/
private theorem scaled_abs (p x T : ℤ) (lo : -T≤p*x) (hi : p*x≤T) :
    p*(x.natAbs:ℤ)≤T := by
  cases x with
  | ofNat n => exact hi
  | negSucc n =>
    have h : Int.negSucc n=-((n+1:ℕ):ℤ) := by rfl
    rw [h] at lo
    change p*((n+1:ℕ):ℤ)≤T
    linarith only [lo]

/-- Bounded affine merger on the oriented quotient family. -/
private theorem oriented_bounded (A z m p q J : ℕ) (hA : A=1+8*z) (hz : z%2=1)
    (hpq : p≤q) (hgap : q - p ≤ m + 3 + J) (f g : ℕ → ℕ) (C D : ℤ)
    (hClo : -17*(3:ℤ)^(m+3)≤C) (hChi : C≤3^(m+3))
    (hDlo : -17*(3:ℤ)^(m+3)≤D) (hDhi : D≤3^(m+3))
    (hf : ∀ v : ℕ, (2:ℤ)^(m+3)*(f v:ℤ)=3^p*(A:ℤ)^(2^m*v)+C)
    (hg : ∀ v : ℕ, (2:ℤ)^(m+3)*(g v:ℤ)=3^q*(A:ℤ)^(2^m*v)+D) :
    ∃ H s : ℕ, H≤14*(m+3)+11*J+(m+3+J)/2+32 ∧ s<2^H ∧ ∀ v : ℕ,
      shortcutStep^[H] (f (s+2^H*v))=shortcutStep^[H] (g (s+2^H*v)) := by
  let k := q-p
  let e : ℤ := (g 0:ℤ)-3^k*(f 0:ℤ)
  have hpow : (3:ℤ)^q=3^p*3^k := by
    rw [←pow_add,show p+k=q by dsimp [k];omega]
  have hconstant : (2:ℤ)^(m+3)*e=D-3^k*C := by
    have h0 := hf 0
    have h1 := hg 0
    rw [hpow] at h1
    dsimp [e]
    linear_combination h1-3^k*h0
  have hrel : ∀ v : ℕ, (g v:ℤ)=3^k*(f v:ℤ)+e := by
    intro v
    have h0 := hf v
    have h1 := hg v
    rw [hpow] at h1
    have hh : (2:ℤ)^(m+3)*(g v:ℤ)=(2:ℤ)^(m+3)*(3^k*(f v:ℤ)+e) := by
      linear_combination h1-3^k*h0-hconstant
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^(m+3)≠0) hh
  let L := m+3
  let V := 8*k+3*L+21
  let K := (V+4)/5
  let Q : ℤ := 3^k
  let S : ℤ := 3^L
  have qp : 0<Q := by dsimp [Q];positivity
  have sp : 0<S := by dsimp [S];positivity
  have q1 : 1≤Q := by omega
  have qs : S≤Q*S := by
    have h := mul_le_mul_of_nonneg_right q1 (le_of_lt sp)
    simpa only [one_mul] using h
  have cLower : -17*S≤C := hClo
  have cUpper : C≤S := hChi
  have dLower : -17*S≤D := hDlo
  have dUpper : D≤S := hDhi
  have prod1 := mul_le_mul_of_nonneg_left cUpper (le_of_lt qp)
  have prod2 := mul_le_mul_of_nonneg_left cLower (le_of_lt qp)
  have prod2' : -17*(Q*S)≤Q*C := by calc
    _ = Q*(-17*S) := by ring
    _ ≤ _ := prod2
  have dlo : -18*(Q*S)≤D-Q*C := by linarith
  have dhi : D-Q*C≤18*(Q*S) := by linarith
  have lead : Q*S=(3:ℤ)^(k+L) := by change (3:ℤ)^k * 3^L = 3^(k+L); rw [pow_add (3:ℤ) k L]
  rw [lead] at dlo dhi
  change (2:ℤ)^L*e=D-Q*C at hconstant
  have alo : -18*(3:ℤ)^(k+L)≤(2:ℤ)^L*e := by rw [hconstant];exact dlo
  have ahi : (2:ℤ)^L*e≤18*(3:ℤ)^(k+L) := by rw [hconstant];exact dhi
  have absi := scaled_abs ((2:ℤ)^L) e (18*(3:ℤ)^(k+L)) (by linarith only [alo]) ahi
  have absn : (2:ℕ)^L*e.natAbs≤18*3^(k+L) := by exact_mod_cast absi
  have h5 : (2:ℕ)^(5*L)*e.natAbs^5≤18^5*3^(5*(k+L)) := by
    calc
      _ = (2^L*e.natAbs)^5 := by
        rw [show 5*L=L*5 by omega,pow_mul,mul_pow]
      _ ≤ (18*3^(k+L))^5 := Nat.pow_le_pow_left absn _
      _ = _ := by rw [mul_pow,show 5*(k+L)=(k+L)*5 by omega,pow_mul]
  have three_five (r : ℕ) : (3:ℕ)^(5*r)≤2^(8*r) := by
    rw [pow_mul (3:ℕ) 5 r,pow_mul (2:ℕ) 8 r]
    exact Nat.pow_le_pow_left (by decide) _
  have hlt : (2:ℕ)^(5*L)*e.natAbs^5<2^(5*L)*2^V := by
    calc
      _ ≤ 18^5*3^(5*(k+L)) := h5
      _ ≤ 18^5*2^(8*(k+L)) := Nat.mul_le_mul_left _ (three_five _)
      _ < 2^21*2^(8*(k+L)) :=
        Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = _ := by rw [←pow_add,←pow_add]; dsimp [V]; congr 1;omega
  have hlt' : e.natAbs^5<(2:ℕ)^V := by
    by_contra! h
    have hh := Nat.mul_le_mul_left ((2:ℕ)^(5*L)) h
    omega
  have vK : V≤5*K := by dsimp [K];omega
  have Kv : 5*K≤V+4 := by dsimp [K];omega
  have he : e.natAbs<2^K := by
    have hh : e.natAbs^5<((2:ℕ)^K)^5 := by
      rw [←pow_mul]
      exact hlt'.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    by_contra! h
    have h5' := Nat.pow_le_pow_left h 5
    omega
  have hp : (3:ℕ)^k<2^K := by
    have hgap : 8*k+1≤K*5 := by dsimp [V] at vK;omega
    have hg : (2:ℕ)^(8*k)<2^(8*k+1) := by
      rw [pow_succ]
      have hh : 0<(2:ℕ)^(8*k) := by positivity
      omega
    have hbound : (3:ℕ)^(5*k)<2^(K*5) :=
      (lt_of_le_of_lt (three_five k) hg).trans_le
        (Nat.pow_le_pow_right (by decide) hgap)
    rw [show 5*k=k*5 by omega,pow_mul,pow_mul] at hbound
    by_contra! h
    have hh := Nat.pow_le_pow_left h 5
    omega
  obtain ⟨H,atH,cost⟩ := SymbolicMergerValuation.linear_merger k K e he hp
  obtain ⟨r,hr⟩ := atH
  have hcost : H≤14*(m+3)+11*J+(m+3+J)/2+32 := by
    dsimp [V,L,k] at Kv
    dsimp [L,k] at cost
    omega
  have ho : (3:ℕ)^p%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have hcast : ∀ v : ℕ, (2:ℤ)^(m+3)*(f v:ℤ)=((3:ℕ)^p:ℤ)*(A:ℤ)^(2^m*v)+C := by
    intro v
    push_cast
    exact hf v
  obtain ⟨s,hs,hall⟩ := PreparedQuotientPhase.quotient_progression A z (3^p) m C
    (fun v => (f v:ℤ)) hA hz ho hcast r H
  refine ⟨H,s,hcost,hs,?_⟩
  intro v
  obtain ⟨w,hw⟩ := hall v
  have hh := hr w
  change (f (s+2^H*v):ℤ)=r+2^H*w at hw
  rw [←hw,←hrel] at hh
  have hstep : ∀ n : ℕ, SymbolicAffineMerger.step n=(shortcutStep n:ℤ) :=
    natCast_shortcutStep_of_mod_two (g := SymbolicAffineMerger.step) (fun _ => rfl)
  rw [natCast_shortcutIterate hstep,natCast_shortcutIterate hstep] at hh
  exact_mod_cast hh

/-- The all-depth progression theorem with a linear residual bound.
J bounds the difference of the leading starting exponents. -/
theorem prepared_progression_linear (A z b c D E m J : ℕ)
    (hA : A=1+8*z) (hz : z%2=1) (hD : D≤3^b) (hE : E≤3^c)
    (hd : D≤17) (he : E≤17) (hbc : b≤c+J) (hcb : c≤b+J) :
    ∃ H s : ℕ, H≤14*(m+3)+11*J+(m+3+J)/2+32 ∧ s<2^H ∧ ∀ v : ℕ,
      let w := s+2^H*v
      shortcutStep^[m+3+H] (3^b*A^(2^m*w)-D)=
        shortcutStep^[m+3+H] (3^c*A^(2^m*w)-E) := by
  obtain ⟨p,C,hp1,hp2,hcl,hcu,hf⟩ := prefix_bounded A z b D m hA hz hD hd
  obtain ⟨q,F,hq1,hq2,hfl,hfu,hg⟩ := prefix_bounded A z c E m hA hz hE he
  let f := fun v : ℕ => shortcutStep^[m+3] (3^b*A^(2^m*v)-D)
  let g := fun v : ℕ => shortcutStep^[m+3] (3^c*A^(2^m*v)-E)
  have merger : ∃ H s : ℕ, H≤14*(m+3)+11*J+(m+3+J)/2+32 ∧ s<2^H ∧ ∀ v : ℕ,
      shortcutStep^[H] (f (s+2^H*v))=shortcutStep^[H] (g (s+2^H*v)) := by
    rcases le_total p q with h|h
    · exact oriented_bounded A z m p q J hA hz h (by omega) f g C F hcl hcu hfl hfu hf hg
    · obtain ⟨H,s,hcost,hs,hm⟩ := oriented_bounded A z m q p J hA hz h (by omega) g f F C hfl hfu hcl hcu hg hf
      exact ⟨H,s,hcost,hs,fun v => (hm v).symm⟩
  obtain ⟨H,s,hcost,hs,hm⟩ := merger
  refine ⟨H,s,hcost,hs,?_⟩
  intro v
  change shortcutStep^[m+3+H] (3^b*A^(2^m*(s+2^H*v))-D)=
    shortcutStep^[m+3+H] (3^c*A^(2^m*(s+2^H*v))-E)
  rw [show m+3+H=H+(m+3) by omega]
  simp only [iterate_add_apply]
  exact hm v

#print axioms prepared_progression_linear
end CollatzConjecture.PreparedAffineLinear
