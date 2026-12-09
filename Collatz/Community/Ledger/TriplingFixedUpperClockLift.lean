import Mathlib.Tactic

namespace CollatzConjecture.TriplingFixedUpperClockLift

/-- Every phase surviving the original low-clock residue guard has at least three factors of three. -/
theorem remaining_phase {d D u g v : ℕ} (off : (2^d*u)%4≠1) (clock : 2≤g)
    (phase : D=d+2 ∨ D=d+3) (source : 3^D*u=1+2^g*v) : 3≤D := by
  by_contra! small
  obtain ⟨rfl,rfl⟩ : d=0 ∧ D=2 := by omega
  have div : 4∣2^g*v := (Nat.pow_dvd_pow 2 clock).trans (dvd_mul_right _ _)
  change 9*u=1+2^g*v at source
  simp only [pow_zero,one_mul] at off
  omega

private theorem zero_mod {D u : ℕ} (hd : 3≤D) : (3^D*u)%27=0 :=
  Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 3 hd).trans (dvd_mul_right _ _))

private theorem numerator {d D u : ℕ} (phase : D=d+2 ∨ D=d+3)
    (admitted : (2^d*u)%9=1) : (3^D*u)%27=0 ∨ (3^D*u)%27=9 := by
  by_cases hd : 3≤D
  · exact Or.inl (zero_mod hd)
  obtain ⟨rfl,rfl⟩ : d=0 ∧ D=2 := by omega
  simp only [pow_zero,one_mul] at admitted
  right
  change (9*u)%27=9
  omega

/-- An admitted target with the same upper cofactor forces a congruence on the clock increment. -/
theorem power_residue {D u g v h d' D' u' : ℕ} (hd : 3≤D)
    (source : 3^D*u=1+2^g*v) (phase : D'=d'+2 ∨ D'=d'+3)
    (admitted : (2^d'*u')%9=1) (target : 3^D'*u'=1+2^(g+h)*v) :
    2^h%27=1 ∨ 2^h%27=19 := by
  have first := zero_mod (u:=u) hd
  rw [source] at first
  have r : (2^g*v)%27=26 := by omega
  have last := numerator phase admitted
  have fold : (3^D'*u')%27=(1+(2^h%27)*26)%27 := by
    calc
      _ = (1+2^h*(2^g*v))%27 := by rw [target,pow_add];ring_nf
      _ = (1%27+(2^h*(2^g*v))%27)%27 := Nat.add_mod _ _ _
      _ = (1%27+((2^h%27)*26)%27)%27 := by rw [Nat.mul_mod (2^h) (2^g*v) 27,r]
      _ = _ := (Nat.add_mod _ _ _).symm
  rw [fold] at last
  exact (show ∀ j : Fin 27, ((1+j.val*26)%27=0 ∨ (1+j.val*26)%27=9) →
    j.val=1 ∨ j.val=19 from by decide) ⟨_,Nat.mod_lt _ (by decide)⟩ last

private theorem reduce_exponent (h : ℕ) : (2:ℕ)^h%27=2^(h%18)%27 := by
  have cycles (i : ℕ) : (2:ℕ)^(18*i)%27=1 := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [Nat.mul_succ,pow_add,Nat.mul_mod,ih]
      decide
  calc
    _ = (2^(18*(h/18))*2^(h%18))%27 := by
      rw [←pow_add,show 18*(h/18)+h%18=h by omega]
    _ = _ := by rw [Nat.mul_mod,cycles,one_mul,Nat.mod_mod]

/-- Only shifts zero or twelve modulo eighteen can occur in a fixed-upper-cofactor lift. -/
theorem shift {D u g v h d' D' u' : ℕ} (hd : 3≤D)
    (source : 3^D*u=1+2^g*v) (phase : D'=d'+2 ∨ D'=d'+3)
    (admitted : (2^d'*u')%9=1) (target : 3^D'*u'=1+2^(g+h)*v) :
    h%18=0 ∨ h%18=12 := by
  have r := power_residue hd source phase admitted target
  rw [reduce_exponent] at r
  exact (show ∀ j : Fin 18, ((2:ℕ)^j.val%27=1 ∨ 2^j.val%27=19) →
    j.val=0 ∨ j.val=12 from by decide) ⟨_,Nat.mod_lt _ (by decide)⟩ r

/-- None of the six proposed relocations has an admitted physical target preserving the same v. -/
theorem proposed {D u g G v d' D' u' : ℕ}
    (requested : (g,G)∈[(2,8),(4,8),(3,12),(6,12),(5,10),(7,14)])
    (hd : 3≤D) (source : 3^D*u=1+2^g*v) (phase : D'=d'+2 ∨ D'=d'+3)
    (admitted : (2^d'*u')%9=1) (target : 3^D'*u'=1+2^G*v) : False := by
  have all (p : ℕ×ℕ) (hp : p∈[(2,8),(4,8),(3,12),(6,12),(5,10),(7,14)]) :
      p.1≤p.2 ∧ (p.2-p.1)%18≠0 ∧ (p.2-p.1)%18≠12 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨le,n0,n12⟩:=all _ requested
  change g≤G at le
  have t : 3^D'*u'=1+2^(g+(G-g))*v := by rwa [show g+(G-g)=G by omega]
  exact (shift hd source phase admitted t).elim n0 n12

#print axioms remaining_phase
#print axioms power_residue
#print axioms shift
#print axioms proposed
end CollatzConjecture.TriplingFixedUpperClockLift
