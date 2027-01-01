import Collatz.Community.Ledger.PureTernaryPhaseLift

namespace CollatzConjecture.PureTernaryPhaseUniqueness
open Function PureTernaryPhaseLift

private theorem phase_pow (h : ℕ) : (3:ℕ)^(h+2)=9*3^h := by
  rw [pow_add]
  ring

/-- The finite grade-phase map has no collisions. The surjectivity
certificate from the constructive ternary lift is enough. -/
theorem phase_injective (h : ℕ) :
    Function.Injective (fun i : Fin (3^h) =>
      (2:ℕ)^(812+66*(i:ℕ))%3^(h+2)) := by
  classical
  let M := (3:ℕ)^h
  have hM : 0<M := by dsimp [M];positivity
  let e (i : Fin M) : Fin M :=
    ⟨((2:ℕ)^(812+66*(i:ℕ))%(9*M))/9,by
      have hlt := Nat.mod_lt ((2:ℕ)^(812+66*(i:ℕ))) (show 0<9*M by omega)
      omega⟩
  have hs : Function.Surjective e := by
    intro y
    let X := 4+9*(y:ℕ)
    have hx : X%9=4 := by dsimp [X];omega
    have hxlt : X<9*M := by dsimp [X];have := y.isLt;omega
    obtain ⟨t,ht,hph⟩ := phase_exists h X hx
    rw [phase_pow] at hph
    change (2:ℕ)^(812+66*t)%(9*M)=X%(9*M) at hph
    rw [Nat.mod_eq_of_lt hxlt] at hph
    refine ⟨⟨t,ht⟩,Fin.ext ?_⟩
    change ((2:ℕ)^(812+66*t)%(9*M))/9=(y:ℕ)
    rw [hph]
    dsimp [X]
    omega
  choose g hg using hs
  have hig : Function.Injective g := by
    intro u v huv
    have h := congrArg e huv
    rw [hg,hg] at h
    exact h
  have hsg : Function.Surjective g := ((Finite.injective_iff_bijective).1 hig).2
  have hie : Function.Injective e := by
    intro u v huv
    obtain ⟨u',hu'⟩ := hsg u
    obtain ⟨v',hv'⟩ := hsg v
    have he : u'=v' := by
      calc
        _ = e (g u') := (hg u').symm
        _ = e u := congrArg e hu'
        _ = e v := huv
        _ = e (g v') := (congrArg e hv').symm
        _ = _ := hg v'
    exact hu'.symm.trans ((congrArg g he).trans hv')
  intro i j hij
  apply hie
  apply Fin.ext
  change ((2:ℕ)^(812+66*(i:ℕ))%(9*M))/9=((2:ℕ)^(812+66*(j:ℕ))%(9*M))/9
  change (2:ℕ)^(812+66*(i:ℕ))%3^(h+2)=(2:ℕ)^(812+66*(j:ℕ))%3^(h+2) at hij
  rw [phase_pow] at hij
  exact congrArg (fun n : ℕ => n/9) hij

private theorem reduce_phase (h t : ℕ) :
    (2:ℕ)^(812+66*t) ≡ (2:ℕ)^(812+66*(t%3^h)) [MOD 3^(h+2)] := by
  have hph : (2:ℕ)^(812+66*(t%3^h)) ≡ (2:ℕ)^(812+66*(t%3^h)) [MOD 3^(h+2)] := rfl
  have hp := phase_progression h _ _ hph (t/3^h)
  rw [Nat.mod_add_div] at hp
  exact hp

/-- The phase at every precision identifies exactly the grade residue.
This gives uniqueness of all lifts, not merely existence. -/
theorem phase_iff (h t s : ℕ) :
    ((2:ℕ)^(812+66*t) ≡ (2:ℕ)^(812+66*s) [MOD 3^(h+2)]) ↔
      t ≡ s [MOD 3^h] := by
  constructor
  · intro hp
    have hEq := (reduce_phase h t).symm.trans (hp.trans (reduce_phase h s))
    let i : Fin (3^h) := ⟨t%3^h,Nat.mod_lt _ (by positivity)⟩
    let j : Fin (3^h) := ⟨s%3^h,Nat.mod_lt _ (by positivity)⟩
    have he : i=j := phase_injective _ (show
      (2:ℕ)^(812+66*(i:ℕ))%3^(h+2)=(2:ℕ)^(812+66*(j:ℕ))%3^(h+2) from hEq)
    exact congrArg Fin.val he
  · intro hp
    change t%3^h=s%3^h at hp
    have ht := reduce_phase h t
    rw [hp] at ht
    exact ht.trans (reduce_phase h s).symm

/-- A chosen finite precision residue is retained by any lift to a
higher ternary precision, whenever the target phase reduces to it. -/
theorem prescribed_lift (h H r X : ℕ) (hh : h≤H) (hr : r<3^h)
    (hx : X%9=4) (hp : (2:ℕ)^(812+66*r) ≡ X [MOD 3^(h+2)]) :
    ∃ t : ℕ, t<3^H ∧ t%3^h=r ∧
      (2:ℕ)^(812+66*t) ≡ X [MOD 3^(H+2)] := by
  obtain ⟨t,ht,hph⟩ := phase_exists H X hx
  have hd : (3:ℕ)^(h+2) ∣ 3^(H+2) := by
    refine ⟨3^(H-h),?_⟩
    rw [←pow_add]
    congr 1
    omega
  have hlow := hph.of_dvd hd
  have hrel := (phase_iff h t r).1 (hlow.trans hp.symm)
  change t%3^h=r%3^h at hrel
  rw [Nat.mod_eq_of_lt hr] at hrel
  exact ⟨t,ht,hrel,hph⟩

#print axioms phase_injective
#print axioms phase_iff
#print axioms prescribed_lift
end CollatzConjecture.PureTernaryPhaseUniqueness
