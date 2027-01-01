import Collatz.Community.Ledger.WeightedCentreSteeringCoreNow

namespace CollatzConjecture.WeightedCentreGapEqualizeNow
open WeightedCentreSteeringCoreNow
set_option maxHeartbeats 4000000

/-- The six powers of 2 give exactly the six units modulo 9.
This is just a finite constant arithmetic identity, not a word or
grade enumeration. -/
private theorem unit9 :
    ∀ u v : Fin 9, (u.val:ℤ)%3≠0 → (v.val:ℤ)%3≠0 →
      ∃ k : Fin 6, ((2:ℤ)^k.val*(u.val:ℤ))%9=(v.val:ℤ) := by
  decide

theorem unit_move (u v : ℤ) (hu : u%3≠0) (hv : v%3≠0) :
    ∃ k : ℕ, k<6 ∧ ((2:ℤ)^k*u)%9=v%9 := by
  let U : Fin 9 := ⟨(u%9).toNat,by omega⟩
  let V : Fin 9 := ⟨(v%9).toNat,by omega⟩
  have hU : (U.val:ℤ)=u%9 := by dsimp [U]; omega
  have hV : (V.val:ℤ)=v%9 := by dsimp [V]; omega
  obtain ⟨k,hk⟩ := unit9 U V (by rw [hU]; omega) (by rw [hV]; omega)
  refine ⟨k.val,k.isLt,?_⟩
  rw [hU,hV] at hk
  rw [Int.mul_emod]
  rw [Int.mul_emod] at hk
  simpa only [Int.emod_emod] using hk

def ee (g : ℤ) (k : ℕ) (d : ℤ) : ℤ :=
  2^k*(d+up g-down g)-(up g-down g)

theorem ee_walk (g : ℤ) (k : ℕ) (d : ℤ) :
    walk k ⟨g,d⟩ ⟨g,ee g k d⟩ := by
  induction k with
  | zero =>
    have h : ee g 0 d=d := by simp [ee]
    rw [h]
    exact walk.nil _
  | succ k ih =>
    have hstep : step ⟨g,ee g k d⟩ ⟨g,ee g (k+1) d⟩ :=
      Or.inl ⟨rfl,by simp only [ee,pow_succ]; ring⟩
    exact walk_trans ih (walk.cons hstep (walk.nil _))

/-- At a positive nonforbidden gap, at most five EE ticks and one OE
tick lower the gap by one and leave the next residual divisible by 3. -/
theorem one_positive (g d : ℤ) (hg : 0<g) (hd : d%3≠1) :
    ∃ k : ℕ, ∃ D : ℤ, k≤6 ∧ D%3=0 ∧
      walk k ⟨g,d⟩ ⟨g-1,D⟩ := by
  let P := up g
  have hP : P%3=0 := up_mod_three g hg
  have hm : down g=1 := up_of_nonpos (-g) (by omega)
  obtain ⟨k,hk,heq⟩ := unit_move (d+P-1) (-4*P-1) (by omega) (by omega)
  let X := ee g k d
  have hx : X=2^k*(d+P-1)-(P-1) := by simp only [X,ee,P,hm]
  have h9 : (2*X+P)%9=0 := by omega
  let D := 3*((2*X+P)/9)
  have hD : D%3=0 := by dsimp [D]; omega
  have hstep : step ⟨g,X⟩ ⟨g-1,D⟩ := by
    right; right; left
    change g-1=g-1 ∧ (if 0<g then 3 else 1)*D=2*X+up g
    rw [if_pos hg]
    exact ⟨rfl,by change 3*D=2*X+P; dsimp [D]; omega⟩
  exact ⟨k+1,D,by omega,hD,walk_trans (ee_walk g k d) (walk.cons hstep (walk.nil _))⟩

theorem positive_equalize (n : ℕ) (d : ℤ)
    (h0 : n=0 → d%3=0) (hn : d%3≠1) :
    ∃ k : ℕ, ∃ D : ℤ, k≤6*n ∧ D%3=0 ∧
      walk k ⟨(n:ℤ),d⟩ ⟨0,D⟩ := by
  induction n generalizing d with
  | zero =>
    exact ⟨0,d,by simp,h0 rfl,walk.nil _⟩
  | succ n ih =>
    obtain ⟨k,F,hk,hF,hw⟩ := one_positive ((n+1:ℕ):ℤ) d (by omega) hn
    have hw' : walk k ⟨((n+1:ℕ):ℤ),d⟩ ⟨(n:ℤ),F⟩ := by
      have he : ((n+1:ℕ):ℤ)-1=(n:ℤ) := by omega
      rw [he] at hw
      exact hw
    obtain ⟨l,D,hl,hD,hwalk⟩ := ih F (fun _ => hF) (by omega)
    exact ⟨k+l,D,by omega,hD,walk_trans hw' hwalk⟩

/-- Every nonzero nonforbidden gap can be balanced in at most six
paired ticks per unit of initial gap. No residual decrease is claimed. -/
theorem equalize (s : State) (hg : s.g≠0) (hs : ¬ forbidden s) :
    ∃ k : ℕ, ∃ D : ℤ, k≤6*s.g.natAbs ∧ D%3=0 ∧ walk k s ⟨0,D⟩ := by
  by_cases hp : 0<s.g
  · have hg' : (s.g.toNat:ℤ)=s.g := by omega
    have hpos : s.g.toNat≠0 := by omega
    have hd : s.d%3≠1 := fun h => hs (Or.inl ⟨hp,h⟩)
    obtain ⟨k,D,hk,hD,hw⟩ := positive_equalize s.g.toNat s.d
      (fun h => (hpos h).elim) hd
    have ht : s.g.toNat=s.g.natAbs := by omega
    rw [hg'] at hw
    have he : (⟨s.g,s.d⟩:State)=s := by cases s; rfl
    rw [he] at hw
    exact ⟨k,D,by rw [←ht]; exact hk,hD,hw⟩
  · have hn : s.g<0 := by omega
    have hg' : ((-s.g).toNat:ℤ)= -s.g := by omega
    have hpos : (-s.g).toNat≠0 := by omega
    have hd : (-s.d)%3≠1 := by
      intro h
      exact hs (Or.inr ⟨hn,by omega⟩)
    obtain ⟨k,D,hk,hD,hw⟩ := positive_equalize (-s.g).toNat (-s.d)
      (fun h => (hpos h).elim) hd
    have ht : (-s.g).toNat=s.g.natAbs := by omega
    rw [hg'] at hw
    have hwr := walk_reflect hw
    have hleft : WeightedCentreSteeringCoreNow.refl ⟨-s.g,-s.d⟩=s := by cases s; simp [WeightedCentreSteeringCoreNow.refl]
    have hright : WeightedCentreSteeringCoreNow.refl ⟨0,D⟩=⟨0,-D⟩ := by simp [WeightedCentreSteeringCoreNow.refl]
    rw [hleft,hright] at hwr
    exact ⟨k,-D,by rw [←ht]; exact hk,by omega,hwr⟩

#print axioms unit_move
#print axioms ee_walk
#print axioms equalize
end CollatzConjecture.WeightedCentreGapEqualizeNow
