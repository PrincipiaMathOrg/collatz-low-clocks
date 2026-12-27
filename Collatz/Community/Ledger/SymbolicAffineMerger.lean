import Collatz.Community.Ledger.PreparedMersenneClockSync

namespace CollatzConjecture.SymbolicAffineMerger
open Function
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

/-- The shortcut on signed integers, used only to find a finite parity
cylinder. Its restriction to naturals is the project's shortcut. -/
def step (x : ℤ) : ℤ := if x%2=0 then x/2 else (3*x+1)/2

/-- The entire dyadic cylinder merges at one finite common clock. -/
def Good (q : ℕ) (e : ℤ) : Prop :=
  ∃ H : ℕ, ∃ r : ℤ, ∀ z : ℤ,
    step^[H] (r+2^H*z)=step^[H] (3^q*(r+2^H*z)+e)

private theorem step_even (z : ℤ) : step (2*z)=z := by
  have h : (2*z)%2=0 := by omega
  simp only [step,h,if_true]
  omega

private theorem step_odd (z : ℤ) : step (2*z+1)=3*z+2 := by
  have h : (2*z+1)%2≠0 := by omega
  simp only [step,h,if_false]
  omega

private theorem odd_pow (q : ℕ) : (3:ℤ)^q%2=1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [pow_succ,Int.mul_emod,ih]
    decide

private theorem bezout (H : ℕ) : ∃ u v : ℤ, 3*u+2^H*v=1 := by
  induction H with
  | zero => exact ⟨0,1,by norm_num⟩
  | succ H ih =>
    obtain ⟨u,v,h⟩ := ih
    by_cases hv : v%2=0
    · refine ⟨u,v/2,?_⟩
      have hv' : 2*(v/2)=v := by omega
      rw [pow_succ,show (2:ℤ)^H*2*(v/2)=2^H*(2*(v/2)) by ring,hv']
      exact h
    · refine ⟨u+2^H,(v-3)/2,?_⟩
      have hv' : 2*((v-3)/2)=v-3 := by omega
      rw [pow_succ,show (2:ℤ)^H*2*((v-3)/2)=2^H*(2*((v-3)/2)) by ring,hv']
      calc
        _ = 3*u+2^H*v := by ring
        _ = _ := h

private theorem prepend (q q' : ℕ) (e e' p a b : ℤ)
    (ha : a=1 ∨ a=3)
    (hs : ∀ z : ℤ, step (2*z+p)=a*z+b ∧
      step (3^q*(2*z+p)+e)=3^q'*(a*z+b)+e') :
    Good q' e' → Good q e := by
  rintro ⟨H,r,hit⟩
  obtain ⟨u,v,huv⟩ : ∃ u v : ℤ, a*u+2^H*v=1 := by
    rcases ha with h|h
    · exact ⟨1,0,by simp [h]⟩
    · rw [h];exact bezout H
  let z₀ := (r-b)*u
  refine ⟨H+1,2*z₀+p,?_⟩
  intro z
  have hx : 2*z₀+p+2^(H+1)*z=2*(z₀+2^H*z)+p := by rw [pow_succ];ring
  have hy : a*(z₀+2^H*z)+b=r+2^H*(a*z-(r-b)*v) := by
    have he : a*u+2^H*v=1 := huv
    calc
      _ = (r-b)*(a*u+2^H*v)+b+2^H*(a*z-(r-b)*v) := by dsimp [z₀];ring
      _ = _ := by rw [he];ring
  rw [hx,iterate_succ_apply,iterate_succ_apply,(hs _).1,(hs _).2,hy]
  exact hit _

/-- Double a signed offset by prepending a simultaneous even step. -/
theorem double (q : ℕ) (e : ℤ) : Good q e → Good q (2*e) := by
  apply prepend q q (2*e) e 0 1 0 (Or.inl rfl)
  intro z
  constructor
  · simpa using step_even z
  · rw [show 3^q*(2*z+0)+2*e=2*(3^q*z+e) by ring,step_even]
    ring

/-- Odd/even lowers the relative ternary exponent when the offset is odd. -/
theorem raise (q : ℕ) (e : ℤ) : Good q e → Good (q+1) (3^q+2*e) := by
  apply prepend (q+1) q (3^q+2*e) e 1 3 2 (Or.inr rfl)
  intro z
  constructor
  · exact step_odd z
  · rw [pow_succ,show 3^q*3*(2*z+1)+(3^q+2*e)=2*(3^q*(3*z+2)+e) by ring,step_even]

/-- At slope one an odd positive offset can first be sent to slope three. -/
theorem odd_offset (e : ℤ) : Good 1 (3*e+2) → Good 0 (2*e+1) := by
  apply prepend 0 1 (2*e+1) (3*e+2) 0 1 0 (Or.inl rfl)
  intro z
  constructor
  · simpa using step_even z
  · rw [show (3:ℤ)^0*(2*z+0)+(2*e+1)=2*(z+e)+1 by ring,step_odd]
    norm_num <;> ring

/-- Zero offset at positive relative exponent can be reset by a
simultaneous odd step to a nonzero signed offset. -/
theorem reset (q : ℕ) (e : ℤ) (he : 2*e=1-3^q) : Good q e → Good q 0 := by
  apply prepend q q 0 e 1 3 2 (Or.inr rfl)
  intro z
  constructor
  · exact step_odd z
  · have hp := odd_pow q
    let w : ℤ := (3^q-1)/2
    have hw : 2*w=3^q-1 := by dsimp [w];omega
    rw [show 3^q*(2*z+1)+0=2*(3^q*z+w)+1 by
      linear_combination -hw]
    rw [step_odd]
    have hh : 2*(3*w+2)=2*(2*3^q+e) := by linear_combination 3*hw-he
    have heq : 3*w+2=2*3^q+e := by omega
    calc
      _ = 3^q*(3*z)+ (3*w+2) := by ring
      _ = _ := by rw [heq];ring

/-- Strip arbitrarily many factors of two: only bounded odd offsets
need be handled for a nonzero magnitude. The sign stays fixed. -/
private theorem strip (q : ℕ) (s : ℤ) (n : ℕ) (hn : 0<n)
    (h : ∀ u : ℕ, u≤n → u%2=1 → Good q (s*(u:ℤ))) :
    Good q (s*(n:ℤ)) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n%2=0
    · have hlt : n/2<n := by omega
      have hpos : 0<n/2 := by omega
      have hg := ih (n/2) hlt hpos (fun u hu ho => h u (by omega) ho)
      have hh : (n:ℤ)=2*((n/2:ℕ):ℤ) := by omega
      have hf : s*(n:ℤ)=2*(s*((n/2:ℕ):ℤ)) := by rw [hh];ring
      rw [hf]
      exact double q _ hg
    · exact h n le_rfl (by omega)

/-- Reversing the two arms handles the negative unit-slope case. -/
theorem reverse (e : ℤ) : Good 0 e → Good 0 (-e) := by
  rintro ⟨H,r,hit⟩
  refine ⟨H,r+e,?_⟩
  intro z
  have h := (hit z).symm
  simp only [pow_zero,one_mul] at h ⊢
  convert h using 2 <;> ring

private theorem zero_slope_nat (n : ℕ) : Good 0 (n:ℤ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hz : n=0
    · subst n
      exact ⟨0,0,by simp⟩
    · by_cases he : n%2=0
      · have hlt : n/2<n := by omega
        have hh : (n:ℤ)=2*((n/2:ℕ):ℤ) := by omega
        rw [hh]
        exact double 0 _ (ih _ hlt)
      · let k := n/2
        have hk : n=2*k+1 := by dsimp [k];omega
        have hg : Good 1 (3*(k:ℤ)+2) := by
          have gg := strip 1 1 (3*k+2) (by omega) (fun u hu ho => by
            have hu' : u=2*(u/2)+1 := by omega
            have hl : u/2<n := by omega
            have g := raise 0 ((u/2:ℕ):ℤ) (ih _ hl)
            have ee : (1:ℤ)*(u:ℤ)=3^0+2*((u/2:ℕ):ℤ) := by norm_num;omega
            rw [ee]
            exact g)
          simpa using gg
        have hh : (n:ℤ)=2*(k:ℤ)+1 := by omega
        rw [hh]
        exact odd_offset _ hg

private theorem zero_slope (e : ℤ) : Good 0 e := by
  by_cases he : 0≤e
  · have h : (e.toNat:ℤ)=e := by omega
    rw [←h]
    exact zero_slope_nat _
  · have h : (-e).toNat>0 := by omega
    have hh : -(((-e).toNat:ℕ):ℤ)=e := by omega
    rw [←hh]
    exact reverse _ (zero_slope_nat _)

/-- Every signed affine pair with relative slope a nonnegative power
of three has a constructive dyadic cylinder of equal-clock merger.
This is an existence result on subprogressions, not pointwise orbit
merger. -/
theorem affine_merger (q : ℕ) (e : ℤ) : Good q e := by
  induction q generalizing e with
  | zero => exact zero_slope e
  | succ q ih =>
    have ho : ∀ u : ℤ, u%2=1 → Good (q+1) u := by
      intro u hu
      have hp := odd_pow q
      let w := (u-3^q)/2
      have hw : u=3^q+2*w := by dsimp [w];omega
      rw [hw]
      exact raise q w (ih w)
    have hn : ∀ u : ℤ, u≠0 → Good (q+1) u := by
      intro u hu
      by_cases hpos : 0≤u
      · have hh : (u.toNat:ℤ)=u := by omega
        have h := strip (q+1) 1 u.toNat (by omega) (fun v hv hodd => by
          apply ho
          simp only [one_mul]
          omega)
        simpa [hh] using h
      · have hh : -(((-u).toNat:ℕ):ℤ)=u := by omega
        have h := strip (q+1) (-1) (-u).toNat (by omega) (fun v hv hodd => by
          apply ho
          omega)
        rw [neg_one_mul,hh] at h
        exact h
    by_cases he : e=0
    · subst e
      have hp := odd_pow (q+1)
      have hpow : (3:ℤ)^(q+1)≥3 := by
        rw [pow_succ]
        have : 0<(3:ℤ)^q := by positivity
        omega
      let w : ℤ := (1-3^(q+1))/2
      have hw : 2*w=1-3^(q+1) := by dsimp [w];omega
      exact reset (q+1) w hw (hn w (by omega))
    · exact hn e he

#print axioms affine_merger
end CollatzConjecture.SymbolicAffineMerger
