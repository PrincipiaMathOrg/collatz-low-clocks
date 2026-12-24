import Collatz.Ledger.PowerGapThirteen

/-!
# Exclusion at the least ordinary or weighted failure

Only arbitrarily long finite prefixes are needed. The paths chosen for
different lengths need not be consistent. In particular one may vary
each leg and return segment of the displayed block family independently.
-/

namespace CollatzConjecture.PowerGapClocks

theorem Walk.append {a b c : ℕ} {w t : List ℕ} (l : Walk a w b) (r : Walk b t c) :
    Walk a (w++t) c := by
  induction l with
  | nil => exact r
  | cons g _ ih => exact .cons g (ih r)

end CollatzConjecture.PowerGapClocks

namespace CollatzConjecture.PowerGapThirteen
open PowerGapClocks (Path Walk Fits val)
open PowerLateMarkers (Mark Returns Separated)
open CatalanDimerPartner (Bad Least price)
set_option maxHeartbeats 5200000
set_option maxRecDepth 61000

def partner (m : ℕ) := (13*(m-1)+10)/16

def Long (m : ℕ) := ∀ t : ℕ, ∃ w y, t ≤ w.length ∧ Walk m w y ∧ Path 13 A w O

def Blocks (m : ℕ) :=
  ∃ x : ℕ → ℕ, x 0=m ∧ ∀ i : ℕ, ∃ w v y,
    Leg w ∧ Back v ∧ Walk (x i) w y ∧ Walk y v (x (i+1))

variable {m n : ℕ} {K : Prop → Prop}

theorem unique (e : Fits 13 A m n) : n=partner m := by
  simp only [Fits,A,val] at e
  unfold partner
  omega

theorem cheaper (p : 1 < m) :
    0 < partner m ∧ partner m < m ∧ price (partner m) < price m := by
  unfold partner price
  split_ifs <;> omega

theorem returns (p : 0 < m) (l : Long m) : Returns m (partner m) 13 := by
  intro t
  obtain ⟨w,y,h,q,g⟩:=l t
  obtain ⟨i,j,c,b,d,s⟩:=PowerGapClocks.mark p (by decide : 5 ≤ 13) g q
    (partner m) (fun _ e => unique e)
  exact ⟨i,j,c,h.trans b,h.trans d,s⟩

theorem down (a : Bad K m) (l : Long m) :
    Bad K (partner m) ∧ partner m < m ∧ price (partner m) < price m := by
  have p : 1 < m := by
    by_contra! h
    have e:=a.1
    exact a.2.1 ⟨0,show m=1 by omega⟩
  have h:=cheaper p
  exact ⟨PowerLateMarkers.transfer h.1 a (returns a.1 l),h.2⟩

theorem absent (a : Least K m) : ¬Long m := by
  intro l
  obtain ⟨q,_,r⟩:=down a.1 l
  exact r.not_ge (a.2 _ q)

theorem long (b : Blocks m) : Long m := by
  obtain ⟨x,e,f⟩:=b
  have h (i : ℕ) : ∃ w, i ≤ w.length ∧ Walk m w (x i) ∧ Path 13 A w A := by
    induction i with
    | zero => rw [e];exact ⟨[],le_rfl,.nil _,.nil _⟩
    | succ i ih =>
      obtain ⟨t,k,h,g⟩:=ih
      obtain ⟨w,v,y,l,r,u,z⟩:=f i
      refine ⟨t++w++v,?_,(h.append u).append z,(g.append l.path).append r.path⟩
      rw [List.length_append,List.length_append]
      have := l.pos
      omega
  intro t
  obtain ⟨w,k,l,a⟩:=h t
  obtain ⟨v,_,y,b,_,r,_⟩:=f t
  exact ⟨w++v,y,by rw [List.length_append];omega,l.append r,a.append b.path⟩

theorem excludes_blocks (a : Least K m) : ¬Blocks m := fun g => absent a (long g)

def Remaining (K : Prop → Prop) :=
  ∃ m t : ℕ, Least K m ∧ Separated m ∧ ¬Long m ∧ ¬Blocks m ∧
    (collatzStep^[t] m % 8 = 5 ∨ collatzStep^[t] m % 8 = 7) ∧
    ∀ j < t, collatzStep^[j] m % 8 ≠ 5 ∧ collatzStep^[j] m % 8 ≠ 7

theorem exact_remaining (K : Prop → Prop) : PowerLateMarkers.Remaining K ↔ Remaining K := by
  constructor
  · rintro ⟨x,t,a,g,f⟩
    exact ⟨x,t,a,g,absent a,excludes_blocks a,f⟩
  rintro ⟨x,t,a,g,_,_,f⟩
  exact ⟨x,t,a,g,f⟩

theorem cycles : NoNontrivialCycle ↔ ¬Remaining (fun b => b) :=
  PowerLateMarkers.cycles.trans (not_congr (exact_remaining _))

theorem escape : NoDivergentOrbit ↔ ¬Remaining (fun b => ¬b) :=
  PowerLateMarkers.escape.trans (not_congr (exact_remaining _))

#print axioms cheaper
#print axioms returns
#print axioms down
#print axioms absent
#print axioms long
#print axioms excludes_blocks
#print axioms exact_remaining
#print axioms cycles
#print axioms escape
end CollatzConjecture.PowerGapThirteen
