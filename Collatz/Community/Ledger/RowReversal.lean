import Collatz.Ledger.MixedResiduesMore

/-!
# Steering distinct affine inputs in either order

A single finite binary word on the common parameter puts the first form
one grade above the second, with a unit leading offset. Applying the
same theorem in the other order gives the second reduction. This is the
algebraic step of the harmonic comparison, not a finiteness theorem.
-/

namespace CollatzConjecture.RowReversal
open Function

set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

/-- One common word, with one shortcut per low bit, for the two inputs. -/
def Reach (p h q k a u b v : ℕ) : Prop :=
  ∃ t r : ℕ, r < 2^t ∧ ∀ n : ℕ,
    shortcutStep^[t] (3^p * (2^t * n+r)+h) = 3^a * n+u ∧
    shortcutStep^[t] (3^q * (2^t * n+r)+k) = 3^b * n+v

variable {p h q k a u b v c i d j : ℕ}

theorem Reach.refl (p h q k : ℕ) : Reach p h q k p h q k := by
  exact ⟨0,0,by decide,fun n => by simp⟩

theorem Reach.swap (H : Reach p h q k a u b v) : Reach q k p h b v a u := by
  obtain ⟨t,r,hr,H⟩ := H
  exact ⟨t,r,hr,fun n => (H n).symm⟩

theorem Reach.trans (H : Reach p h q k a u b v)
    (K : Reach a u b v c i d j) : Reach p h q k c i d j := by
  obtain ⟨t,r,hr,H⟩ := H
  obtain ⟨s,w,hw,K⟩ := K
  refine ⟨s+t, 2^t*w+r, ?_, ?_⟩
  · rw [pow_add, Nat.mul_comm (2^s)]
    have hh := Nat.mul_le_mul_left (2^t) (show w+1 ≤ 2^s by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  · intro n
    have E : (2:ℕ)^(s+t)*n+(2^t*w+r) = 2^t*(2^s*n+w)+r := by
      rw [pow_add]
      ring
    rw [E, iterate_add_apply, iterate_add_apply,
      (H (2^s*n+w)).1, (H (2^s*n+w)).2]
    exact K n

private theorem mod3pow (p : ℕ) : (3:ℕ)^p % 2 = 1 :=
  Nat.odd_iff.mp ((by decide : Odd (3:ℕ)).pow)

private theorem onebit (p h r n : ℕ) :
    shortcutStep (3^p * (2*n+r)+h) =
      3^(p+(3^p*r+h)%2)*n+shortcutStep (3^p*r+h) := by
  have E : (3:ℕ)^p*(2*n+r)+h = 2*(3^p*n)+(3^p*r+h) := by ring
  rw [E]
  generalize (3:ℕ)^p*r+h=x
  have L : (2*(3^p*n)+x)%2=x%2 := by omega
  by_cases hx : x%2=0
  · rw [hx, Nat.add_zero]
    simp only [shortcutStep,Nat.even_iff,L,hx,ite_true]
    omega
  · rw [show x%2=1 by omega,pow_succ]
    simp only [shortcutStep,Nat.even_iff,L,ite_eq_right hx]
    rw [Nat.mul_right_comm (3^p) 3 n]
    omega

/-- Choose the parity of the lower arm and record the preserved signed offset. -/
private theorem pick (p h g k e : ℕ) (he : e≤1) :
    ∃ x y : ℕ, x%2=e ∧ y+3^g*h=3^g*x+k ∧
      Reach p h (p+g) k (p+x%2) (shortcutStep x) (p+g+y%2) (shortcutStep y) := by
  let r := (h+e)%2
  have hr : r<2 := by unfold r; omega
  refine ⟨3^p*r+h,3^(p+g)*r+k,?_,?_,1,r,by simpa using hr,?_⟩
  · rw [Nat.add_mod, Nat.mul_mod, mod3pow]
    unfold r
    omega
  · rw [pow_add]; ring
  · intro n
    simpa using And.intro (onebit p h r n) (onebit (p+g) k r n)

private theorem ev {x : ℕ} (hx : x%2=0) : x=2*shortcutStep x := by
  rw [shortcutStep,ite_eq_left (Nat.even_iff.mpr hx)]
  omega

private theorem od {x : ℕ} (hx : x%2=1) : 3*x+1=2*shortcutStep x := by
  rw [shortcutStep,ite_eq_right (show ¬ Even x by rw [Nat.even_iff]; omega)]
  omega

private theorem parities {g x y : ℕ} (d : y+3^g*h=3^g*x+k) :
    (y+x)%2=(k+h)%2 := by
  have e := congrArg (fun v : ℕ => v%2) d
  rw [Nat.add_mod, Nat.add_mod (3^g*x) k, Nat.mul_mod, Nat.mul_mod (3^g) x, mod3pow, one_mul, one_mul] at e
  omega

/-- Halve a nonzero offset until the two parities differ. -/
private theorem cross_nonzero {g : ℕ} (p h k : ℕ) (hn : k ≠ 3^g*h) :
    ∃ a u v : ℕ, Reach p h (p+g) k a u (a+g) v ∧ u%2 ≠ v%2 := by
  by_cases hc : h%2 ≠ k%2
  · exact ⟨p,h,k,Reach.refl ..,hc⟩
  obtain ⟨x,y,hx,D,H⟩ := pick p h g k 0 (by decide)
  have hy : y%2=0 := by have := parities D; omega
  rw [hx,hy,Nat.add_zero,Nat.add_zero] at H
  have E : 2*shortcutStep y+3^g*h=2*(3^g*shortcutStep x)+k := by
    have M := congrArg (fun v : ℕ => 3^g*v) (ev hx)
    change 3^g*x=3^g*(2*shortcutStep x) at M
    rw [Nat.mul_left_comm] at M
    have := ev hy
    omega
  have h1 : shortcutStep y ≠ 3^g*shortcutStep x := by omega
  obtain ⟨a,u,v,U,V⟩ := cross_nonzero (g:=g) p (shortcutStep x) (shortcutStep y) h1
  exact ⟨a,u,v,H.trans U,V⟩
termination_by (k-3^g*h)+(3^g*h-k)
decreasing_by omega

private theorem cross {g : ℕ} (p h k : ℕ) (hn : g ≠ 0 ∨ h ≠ k) :
    ∃ a u v : ℕ, Reach p h (p+g) k a u (a+g) v ∧ u%2 ≠ v%2 := by
  by_cases hc : k ≠ 3^g*h
  · exact cross_nonzero p h k hc
  push Not at hc
  have hg : 0<g := by
    by_contra! h0
    have : g=0 := by omega
    rw [this,pow_zero,Nat.one_mul] at hc
    omega
  have hp : 1 < (3:ℕ)^g := one_lt_pow₀ (by decide) hg.ne'
  obtain ⟨x,y,hx,D,H⟩ := pick p h g k 1 (by decide)
  have hyx : y=3^g*x := by omega
  have hy : y%2=1 := by rw [hyx,Nat.mul_mod,mod3pow,hx]
  rw [hx,hy,show p+g+1=p+1+g by omega] at H
  have h1 : shortcutStep y ≠ 3^g*shortcutStep x := by
    intro h0
    have E := od hy
    rw [h0,hyx] at E
    have B := od hx
    have Q : 3*(3^g*x)+3^g=2*(3^g*shortcutStep x) := by
      calc
        _=3^g*(3*x+1) := by ring
        _=_ := by rw [B]; ring
    omega
  obtain ⟨a,u,v,U,V⟩ := cross_nonzero (g:=g) (p+1) (shortcutStep x) (shortcutStep y) h1
  exact ⟨a,u,v,H.trans U,V⟩

/-- Force a real disagreement of parities. -/
private theorem different (p h g k e : ℕ) (he : e≤1) (hc : h%2 ≠ k%2) :
    ∃ x y : ℕ, x%2=e ∧ y%2=1-e ∧ y+3^g*h=3^g*x+k ∧
      Reach p h (p+g) k (p+e) (shortcutStep x) (p+g+(1-e)) (shortcutStep y) := by
  obtain ⟨x,y,hx,D,H⟩ := pick p h g k e he
  have hy : y%2=1-e := by have := parities D; omega
  rw [hx,hy] at H
  exact ⟨x,y,hx,hy,D,H⟩

/-- Avoid merging at grade gap one and signed offset one.
The temporary gap two permits a distinct tie at the end. -/
private theorem detour (p h k : ℕ) (hk : k=3*h+1) :
    ∃ a u v : ℕ, Reach p h (p+1) k a u a v ∧ u ≠ v := by
  obtain ⟨x,y,hx,D,H⟩ := pick p h 1 k 0 (by decide)
  rw [pow_one] at D
  have hy : y%2=1 := by omega
  have E : shortcutStep y=9*shortcutStep x+2 := by
    have := ev hx
    have h2 := od hy
    omega
  rw [hx,hy,Nat.add_zero,show p+1+1=p+2 by omega] at H
  obtain ⟨s,t,hs,D₁,H₁⟩ :=
    pick p (shortcutStep x) 2 (shortcutStep y) 0 (by decide)
  norm_num at D₁
  have ht : t%2=0 := by omega
  have E₁ : shortcutStep t=9*shortcutStep s+1 := by
    have := ev hs
    have h2 := ev ht
    omega
  rw [hs,ht,Nat.add_zero,Nat.add_zero] at H₁
  obtain ⟨a,b,ha,D₂,H₂⟩ :=
    pick p (shortcutStep s) 2 (shortcutStep t) 1 (by decide)
  norm_num at D₂
  have hb : b%2=0 := by omega
  have E₂ : shortcutStep b+1=3*shortcutStep a := by
    have := od ha
    have h2 := ev hb
    omega
  rw [ha,hb,Nat.add_zero,show p+2=p+1+1 by omega] at H₂
  obtain ⟨u,v,hu,D₃,H₃⟩ :=
    pick (p+1) (shortcutStep a) 1 (shortcutStep b) 1 (by decide)
  rw [pow_one] at D₃
  have hv : v%2=0 := by omega
  rw [hu,hv,Nat.add_zero] at H₃
  refine ⟨_,_,_,((H.trans H₁).trans H₂).trans H₃,?_⟩
  have := od hu
  have h2 := ev hv
  omega

/-- Reach the same grade, keeping two distinct offsets. -/
private theorem climb (g p h k : ℕ) (ne : g ≠ 0 ∨ h ≠ k) :
    ∃ a u v : ℕ, Reach p h (p+g) k a u a v ∧ u ≠ v := by
  induction g generalizing p h k with
  | zero => exact ⟨p,h,k,Reach.refl ..,ne.resolve_left (by decide)⟩
  | succ g ih =>
    obtain ⟨a,b,c,H,P⟩ := cross (g:=g+1) p h k (Or.inl (by omega))
    by_cases stop : g=0 ∧ c=3*b+1
    · obtain ⟨rfl,stop⟩ := stop
      obtain ⟨s,u,v,K,D⟩ := detour a b c stop
      exact ⟨s,u,v,H.trans K,D⟩
    obtain ⟨x,y,hx,hy,E,K⟩ := different a b (g+1) c 1 (by decide) P
    have L : g ≠ 0 ∨ shortcutStep x ≠ shortcutStep y := by
      by_cases hg : g=0
      · subst g
        right
        norm_num at E hy
        have := od hx
        have h2 := ev hy
        omega
      exact Or.inl hg
    rw [show 1-1=0 by rfl,Nat.add_zero,show a+(g+1)=a+1+g by omega] at K
    rw [show a+(g+1)=a+1+g by omega] at H
    obtain ⟨s,u,v,M,D⟩ := ih (a+1) (shortcutStep x) (shortcutStep y) L
    exact ⟨s,u,v,(H.trans K).trans M,D⟩

theorem tie (p h q k : ℕ) (ne : p ≠ q ∨ h ≠ k) :
    ∃ a u v : ℕ, Reach p h q k a u a v ∧ u ≠ v := by
  rcases le_total p q with le|le
  · have m := climb (q-p) p h k (by omega)
    rwa [show p+(q-p)=q by omega] at m
  · have m := climb (p-q) q k h (by omega)
    rw [show q+(p-q)=p by omega] at m
    obtain ⟨a,u,v,H,D⟩ := m
    exact ⟨a,v,u,H.swap,Ne.symm D⟩

/-- A common progression always puts the chosen first arm one grade higher.
Its offset is a unit, of residue 2 modulo 3. -/
theorem higher (p h q k : ℕ) (ne : p ≠ q ∨ h ≠ k) :
    ∃ a u v : ℕ, Reach p h q k (a+1) u a v ∧ u%3=2 := by
  obtain ⟨a,u,v,H,D⟩ := tie p h q k ne
  obtain ⟨b,i,j,K,C⟩ := cross (g:=0) a u v (Or.inr D)
  obtain ⟨x,y,hx,_,_,M⟩ := different b i 0 j 1 (by decide) C
  refine ⟨b,shortcutStep x,shortcutStep y,(H.trans K).trans M,?_⟩
  have := od hx
  omega

/-- Both designated directions follow from the same pair of forms. -/
theorem both (p h q k : ℕ) (ne : p ≠ q ∨ h ≠ k) :
    (∃ a u v : ℕ, Reach p h q k (a+1) u a v ∧ u%3=2) ∧
    (∃ a u v : ℕ, Reach p h q k a u (a+1) v ∧ v%3=2) := by
  obtain ⟨b,i,j,H,M⟩ := higher q k p h (by omega)
  exact ⟨higher p h q k ne,b,j,i,H.swap,M⟩

end CollatzConjecture.RowReversal

#print axioms CollatzConjecture.RowReversal.tie
#print axioms CollatzConjecture.RowReversal.higher
#print axioms CollatzConjecture.RowReversal.both
