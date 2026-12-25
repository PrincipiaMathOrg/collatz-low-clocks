import Collatz.Ledger.HLCenterTable

/-!
# Strict descent with two free run lengths
-/

namespace CollatzConjecture.HLCenter

open HLScopeScore

theorem first : Bridge 14 8579 13 41 7 1 := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro x y z f g
    have px := f.opening (by decide) (by decide)
    have l := L_eq (s:=14) (P:=8579) (by decide) px
    have r := R_eq (s:=14) (P:=8579) (x:=z) (by decide)
    have t := f.one
    have u := g.two
    apply link (by decide : 0<95) (ab14_in x z (by linarith only [t,u])) ab14_out
    linarith only [t,u,l,r]
  intro x y z f g
  have pz := g.positive (g.opening (by decide) (by decide))
  have l := L_eq (s:=14) (P:=8579) (by decide) pz
  have r := R_eq (s:=14) (P:=8579) (x:=x) (by decide)
  have t := f.two
  have u := g.one
  apply link (by decide : 0<15) (ba_in x z (by linarith only [t,u])) ba14_out
  linarith only [t,u,l,r]

theorem second : Bridge 15 24901 14 33 7 1 := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro x y z f g
    have px := f.opening (by decide) (by decide)
    have l := L_eq (s:=15) (P:=24901) (by decide) px
    have r := R_eq (s:=15) (P:=24901) (x:=z) (by decide)
    have t := f.one
    have u := g.two
    apply link (by decide : 0<80) (ab15_in x z (by linarith only [t,u])) ab15_out
    linarith only [t,u,l,r]
  intro x y z f g
  have pz := g.positive (g.opening (by decide) (by decide))
  have l := L_eq (s:=15) (P:=24901) (by decide) pz
  have r := R_eq (s:=15) (P:=24901) (x:=x) (by decide)
  have t := f.two
  have u := g.one
  apply link (by decide : 0<15) (ba_in x z (by linarith only [t,u])) ba15_out
  linarith only [t,u,l,r]

#print axioms first
#print axioms second

theorem two_centers {m : ℕ} {X Y u v : Stream} (p : Runs m X Y u v)
    (h : (13 ≤ u 0 ∧ (∀ i, 14 ≤ u (i+1)) ∧ (∀ i, 48 ≤ v i)) ∨
         (14 ≤ u 0 ∧ (∀ i, 15 ≤ u (i+1)) ∧ (∀ i, 40 ≤ v i)))
    (escape : HasUnboundedOrbit m) :
    ∃ y : ℕ, 0 < y ∧ y < m ∧ HasUnboundedOrbit y ∧
      shortcutLimitScore y < shortcutLimitScore m := by
  have z : 0 < shortcutLimitScore m := by
    have pm : 0 < m := p.start ▸
      (p.ones 0).opening (by decide) (by rcases h with ⟨u,_⟩|⟨u,_⟩ <;> omega)
    exact lt_of_lt_of_le (by exact_mod_cast pm) (shortcutLimitScore_ge_start pm escape)
  rcases h with ⟨a,b,c⟩|⟨a,b,c⟩
  · obtain ⟨y,l,w,e,f⟩ := first.descent p a b c escape
    exact ⟨y,l,w,e,f.trans_lt (mul_lt_of_lt_one_left z (by norm_num))⟩
  obtain ⟨y,l,w,e,f⟩ := second.descent p a b c escape
  exact ⟨y,l,w,e,f.trans_lt (mul_lt_of_lt_one_left z (by norm_num))⟩

#print axioms two_centers

end CollatzConjecture.HLCenter
