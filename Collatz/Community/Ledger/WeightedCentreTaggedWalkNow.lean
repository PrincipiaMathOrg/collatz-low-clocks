import Collatz.Community.Ledger.WeightedCentreActualStepNow

namespace CollatzConjecture.WeightedCentreTaggedWalkNow
open WeightedCentreSteeringCoreNow
open WeightedCentreActualStepNow (gap factor_up factor_down)
set_option maxHeartbeats 4000000

/-- Label each edge with its actual paired bits, rather than forget
which disjunct of the weighted transition was used. -/
def edge (p : Bool × Bool) (s t : State) : Prop :=
  match p with
  | (false,false) => t.g=s.g ∧ t.d=2*s.d+up s.g-down s.g
  | (false,true) => t.g=s.g+1 ∧ (if s.g<0 then 3 else 1)*t.d=2*s.d-down s.g
  | (true,false) => t.g=s.g-1 ∧ (if 0<s.g then 3 else 1)*t.d=2*s.d+up s.g
  | (true,true) => t.g=s.g ∧ 3*t.d=2*s.d

inductive tagged : List (Bool × Bool) → State → State → Prop
  | nil (s : State) : tagged [] s s
  | cons {p w s t z} : edge p s t → tagged w t z → tagged (p::w) s z

def lo (w : List (Bool × Bool)) : ℕ := (w.map Prod.fst).count true
def hi (w : List (Bool × Bool)) : ℕ := (w.map Prod.snd).count true

theorem edge_step {p : Bool × Bool} {s t : State} (h : edge p s t) : step s t := by
  rcases p with ⟨l,u⟩
  cases l <;> cases u
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem forget {w : List (Bool × Bool)} {s t : State} (h : tagged w s t) :
    walk w.length s t := by
  induction h with
  | nil s => exact walk.nil s
  | cons h1 h2 ih => exact walk.cons (edge_step h1) ih

theorem append {w v : List (Bool × Bool)} {s t z : State}
    (h : tagged w s t) (k : tagged v t z) : tagged (w++v) s z := by
  induction h with
  | nil => exact k
  | cons h1 h2 ih => exact tagged.cons h1 (ih k)

theorem lo_append (w v : List (Bool × Bool)) : lo (w++v)=lo w+lo v := by
  simp [lo,List.count_append]

theorem hi_append (w v : List (Bool × Bool)) : hi (w++v)=hi w+hi v := by
  simp [hi,List.count_append]

/-- The actual integer recurrence retains the exact label. The
headroom/phase wrapper can therefore charge the selected word's odd
counts, rather than the counts of an unspecified witness. -/
theorem cleared_of_edge (A b : ℕ) (D : ℤ) (t : State) (l u : Bool)
    (h : edge (l,u) ⟨gap A b,D⟩ t) :
    t.g=gap (A+(if l then 1 else 0)) (b+(if u then 1 else 0)) ∧
    (3:ℤ)^(min (A+(if l then 1 else 0)) (b+(if u then 1 else 0)))*t.d =
      2*((3:ℤ)^(min A b)*D) - (if l then 0 else (3:ℤ)^A) +
        (if u then 0 else (3:ℤ)^b) := by
  let M := min A b
  let g := gap A b
  have hu := factor_up A b
  have hd := factor_down A b
  change (3:ℤ)^b=3^M*up g at hu
  change (3:ℤ)^A=3^M*down g at hd
  cases l <;> cases u
  · change t.g=g ∧ t.d=2*D+up g-down g at h
    simp only [Bool.false_eq_true,if_false,Nat.add_zero]
    refine ⟨h.1,?_⟩
    rw [hu,hd]
    change (3:ℤ)^M*t.d=2*(3^M*D)-3^M*down g+3^M*up g
    rw [h.2]
    ring
  · change t.g=g+1 ∧ (if g<0 then 3 else 1)*t.d=2*D-down g at h
    simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero]
    have hg : gap A (b+1)=g+1 := by simp only [g,gap,Nat.cast_add,Nat.cast_one]; ring
    refine ⟨h.1.trans hg.symm,?_⟩
    have hm : min A (b+1)=M+(if g<0 then 1 else 0) := by unfold M g gap; split <;> omega
    rw [hm,hd,pow_add]
    have hp : (3:ℤ)^(if g<0 then 1 else 0)=(if g<0 then 3 else 1) := by split <;> simp
    rw [hp]
    change (3:ℤ)^M*(if g<0 then 3 else 1)*t.d=2*(3^M*D)-3^M*down g+0
    rw [mul_assoc,h.2]
    ring
  · change t.g=g-1 ∧ (if 0<g then 3 else 1)*t.d=2*D+up g at h
    simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero]
    have hg : gap (A+1) b=g-1 := by simp only [g,gap,Nat.cast_add,Nat.cast_one]; ring
    refine ⟨h.1.trans hg.symm,?_⟩
    have hm : min (A+1) b=M+(if 0<g then 1 else 0) := by unfold M g gap; split <;> omega
    rw [hm,hu,pow_add]
    have hp : (3:ℤ)^(if 0<g then 1 else 0)=(if 0<g then 3 else 1) := by split <;> simp
    rw [hp]
    change (3:ℤ)^M*(if 0<g then 3 else 1)*t.d=2*(3^M*D)-0+3^M*up g
    rw [mul_assoc,h.2]
    ring
  · change t.g=g ∧ 3*t.d=2*D at h
    simp only [if_true]
    have hg : gap (A+1) (b+1)=g := by simp only [g,gap,Nat.cast_add,Nat.cast_one]; ring
    refine ⟨h.1.trans hg.symm,?_⟩
    have hm : min (A+1) (b+1)=M+1 := by unfold M;omega
    rw [hm,pow_succ]
    change (3:ℤ)^M*3*t.d=2*(3^M*D)-0+0
    rw [mul_assoc,h.2]
    ring

/-- Reflect the path and exchange the two actual words. -/
theorem edge_reflect {l u : Bool} {s t : State} (h : edge (l,u) s t) :
    edge (u,l) (WeightedCentreSteeringCoreNow.refl s) (WeightedCentreSteeringCoreNow.refl t) := by
  have h1 : up (-s.g)=down s.g := rfl
  have h2 : down (-s.g)=up s.g := by simp [down]
  cases l <;> cases u
  · change t.g=s.g ∧ t.d=2*s.d+up s.g-down s.g at h
    change -t.g = -s.g ∧ -t.d=2*(-s.d)+up (-s.g)-down (-s.g)
    rw [h1,h2]
    omega
  · change t.g=s.g+1 ∧ (if s.g<0 then 3 else 1)*t.d=2*s.d-down s.g at h
    change -t.g = -s.g-1 ∧ (if 0 < -s.g then 3 else 1) * (-t.d) = 2 * (-s.d) + up (-s.g)
    rw [h1]
    by_cases hg : s.g<0
    · have hn : 0< -s.g := by omega
      simp only [if_pos hg] at h
      simp only [if_pos hn]
      omega
    · have hn : ¬ 0< -s.g := by omega
      simp only [if_neg hg] at h
      simp only [if_neg hn]
      omega
  · change t.g=s.g-1 ∧ (if 0<s.g then 3 else 1)*t.d=2*s.d+up s.g at h
    change -t.g = -s.g+1 ∧ (if -s.g < 0 then 3 else 1) * (-t.d) = 2 * (-s.d) - down (-s.g)
    rw [h2]
    by_cases hg : 0<s.g
    · have hn : -s.g<0 := by omega
      simp only [if_pos hg] at h
      simp only [if_pos hn]
      omega
    · have hn : ¬ -s.g<0 := by omega
      simp only [if_neg hg] at h
      simp only [if_neg hn]
      omega
  · change t.g=s.g ∧ 3*t.d=2*s.d at h
    change -t.g= -s.g ∧ 3*(-t.d)=2*(-s.d)
    omega

def swap (p : Bool × Bool) : Bool × Bool := (p.2,p.1)

theorem reflect {w : List (Bool × Bool)} {s t : State} (h : tagged w s t) :
    tagged (w.map swap) (WeightedCentreSteeringCoreNow.refl s) (WeightedCentreSteeringCoreNow.refl t) := by
  induction h with
  | nil s => exact tagged.nil _
  | @cons p w s t z h1 h2 ih =>
    rcases p with ⟨l,u⟩
    exact tagged.cons (edge_reflect h1) ih

#print axioms cleared_of_edge
#print axioms forget
#print axioms append
#print axioms reflect
end CollatzConjecture.WeightedCentreTaggedWalkNow
