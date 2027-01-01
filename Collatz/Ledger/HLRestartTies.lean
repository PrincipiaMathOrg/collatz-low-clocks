import Collatz.Ledger.HLPhaseCap

/-!
# Actual bounded gaps from the absence of residue ties

At the minimum unit price include every odd visitor, including
multiples of three. If they all agree modulo three, one can lift
any unit minimum backwards, using the double and quadruple
visitors at the exceptional residues. The three affine states
give actual exponents at most four, uniformly in the phase word.
-/

namespace CollatzConjecture.HLRestartTies

open Function Erdos1135.Tao HLPhaseBudget

variable {a i j x y z k t : ℕ} {b : ℤ} {n d : Seq}

def Tied (a : ℕ) (b : ℤ) (n : Seq) (i : ℕ) : Prop :=
  ∃ x, Odd x ∧ Visit a (b+i) x (K (n i)) ∧ x%3 ≠ n i%3

theorem agree (u : ¬ Tied a b n i) (p : At a b n i x 0) : x%3=n i%3 := by
  by_contra h
  exact u ⟨x,p.1.odd,⟨p.1.phase,by simpa using p.2⟩,h⟩

inductive Edge (x y : ℕ) : Prop
  | one (eq : 3*x+1=2*y)
  | two (eq : 3*x+1=4*y)
  | double (eq : 3*x+1=2*(2*y+1)) (c : x%3=1) (q : y%3=2)
  | quad (eq : 3*x+1=2*(4*y+1)) (c : x%3=1)

theorem predecessor (r : Row a b n d) (u : ¬ Tied a b n i)
    (p : At a b n (i+1) y 0) (o : Odd x) (eq : 3*x+1=2^(d i)*y) :
    At a b n i x 0 := by
  have q : Visit a ((b+i)+1) y (K (n (i+1))) := by
    rw [add_assoc,← Nat.cast_one (R:=ℤ),← Nat.cast_add]
    exact ⟨p.1.phase,by simpa using p.2⟩
  have w : (2:ℝ)^d i * K (n (i+1)) = 3*K (n i) := by
    rw [r.step]
    field_simp
  have v := (Visit.affine r.escape o (r.pos i) eq w).mp q
  have z : ¬3 ∣ x := by
    intro h
    have := (r.point i).unit
    exact u ⟨x,o,v,by omega⟩
  exact ⟨⟨o,z,v.1⟩,by simpa using v.2⟩

theorem back (r : Row a b n d) (u : ¬ Tied a b n i) (v : ¬ Tied a b n (i+1))
    (p : At a b n (i+1) y 0) :
    ∃ x, At a b n i x 0 ∧ Edge x y := by
  have w := p.cap r
  have lo := r.pos i
  rcases (show d i=1 ∨ d i=2 ∨ d i=3 by omega) with h|h|h
  · obtain ⟨m,_,c⟩ := (r.arrival i).unit_step r h
    have cy := agree v p
    have cz := agree v m
    have eq : 3*((2*y-1)/3)+1=2*y := by omega
    exact ⟨(2*y-1)/3,predecessor r u p (by rw [Nat.odd_iff]; omega)
      (by rw [h,pow_one]; exact eq),.one eq⟩
  · by_cases cy : y%3=1
    · have eq : 3*((4*y-1)/3)+1=4*y := by omega
      exact ⟨(4*y-1)/3,predecessor r u p (by rw [Nat.odd_iff]; omega)
        (by rw [h]; exact eq),.two eq⟩
    have q := p.cheap r
    have t := p.1.unit
    have y5 : y%9=5 := by
      unfold leastOddUnitParentExponent at q
      split_ifs at q <;> omega
    exact ⟨_,(p.five r y5).2 h,.double (by omega) (by omega) (by omega)⟩
  have y7 := w.2 h
  exact ⟨_,(p.seven r y7).2 h,.quad (by omega) (by omega)⟩

inductive Frame (x : ℕ) : ℕ → Prop
  | base : Frame x x
  | quad : Frame x (4*x+1)
  | double (c : x%3=2) : Frame x (2*x+1)

theorem hit {v w e : ℕ} (o : Odd w) (l : e≤4) (eq : 3*v+1=2^e*w)
    (h : Frame y w) : syracuseExponent v ≤ 4 ∧ Frame y (syracuse v) := by
  obtain ⟨u,z⟩ := two_pow_mul_odd_cancel (syracuse_odd v) o
    ((two_pow_syracuseExponent_mul_syracuse v).trans eq)
  rw [u,z]
  exact ⟨l,h⟩

theorem advance (v : Edge x y) (o : Odd y) (z' : Frame x z) :
    syracuseExponent z ≤ 4 ∧ Frame y (syracuse z) := by
  have q : Odd (4*y+1) := by rw [Nat.odd_iff]; omega
  have p : Odd (2*y+1) := by rw [Nat.odd_iff]; omega
  cases v with
  | one eq =>
    cases z' with
    | base => exact hit (e:=1) o (by decide) eq .base
    | quad => exact hit (e:=3) o (by decide) (by norm_num; omega) .base
    | double _ => exact hit (e:=1) p (by decide) (by norm_num; omega) (.double (by omega))
  | two eq =>
    cases z' with
    | base => exact hit (e:=2) o (by decide) eq .base
    | quad => exact hit (e:=4) o (by decide) (by norm_num; omega) .base
    | double _ => exact hit (e:=1) q (by decide) (by norm_num; omega) .quad
  | double eq c t =>
    cases z' with
    | base => exact hit (e:=1) p (by decide) eq (.double t)
    | quad => exact hit (e:=3) p (by decide) (by norm_num; omega) (.double t)
    | double _ => omega
  | quad eq c =>
    cases z' with
    | base => exact hit (e:=1) q (by decide) eq .quad
    | quad => exact hit (e:=3) q (by decide) (by norm_num; omega) .quad
    | double _ => omega

#print axioms agree
#print axioms predecessor
#print axioms back
#print axioms advance

theorem track (r : Row a b n d) (k : ℕ)
    (u : ∀ j, i ≤ j → j ≤ i+k → ¬ Tied a b n j) :
    ∃ x, At a b n i x 0 ∧ ∀ z, Frame x z →
      ∀ j<k, syracuseExponent (syracuse^[j] z) ≤ 4 := by
  induction k generalizing i with
  | zero => exact ⟨_,r.arrival i,fun _ _ j h => by omega⟩
  | succ k ih =>
    obtain ⟨y,q,g⟩ := ih (i:=i+1) (fun j l t => u _ (by omega) (by omega))
    obtain ⟨x,p,v⟩ := back r (u i le_rfl (by omega)) (u (i+1) (by omega) (by omega)) q
    refine ⟨x,p,fun z h => ?_⟩
    have m := advance v q.1.odd h
    rintro (_|j) t
    · exact m.1
    rw [iterate_succ_apply]
    exact g _ m.2 _ (by omega)

theorem common (r : Row a b n d) (p : Point a (b+i) y) :
    ∃ k : ℕ, ∀ x, At a b n i x 0 → ∀ j ≥ k, syracuse^[j] y=syracuse^[j] x := by
  have small (N : ℕ) : ∃ k : ℕ, ∀ x<N, At a b n i x 0 →
      ∀ j ≥ k, syracuse^[j] y=syracuse^[j] x := by
    induction N with
    | zero => exact ⟨0,fun x u => by omega⟩
    | succ N ih =>
      obtain ⟨k,m⟩ := ih
      by_cases h : At a b n i N 0
      · obtain ⟨l,q⟩ := exists_syracuse_common_hit_of_same_oddOffset
          p.odd h.1.odd p.phase h.1.phase
        refine ⟨max k l,fun x z v j w => ?_⟩
        rcases (show x<N ∨ x=N by omega) with t|rfl
        · exact m _ t v _ (by omega)
        rw [← Nat.sub_add_cancel (by omega : l≤j),iterate_add_apply,iterate_add_apply,q]
      exact ⟨k,fun x z v j w => m _ (by
        have t : x ≠ N := by rintro rfl; exact h v
        omega) v j w⟩
  obtain ⟨N,H⟩ := exists_nat_gt (K (n i))
  obtain ⟨k,m⟩ := small N
  refine ⟨k,fun x v => m _ ?_ v⟩
  have t : K x=K (n i) := by simpa using v.2
  have l := shortcutLimitScore_ge_start v.1.odd.pos (v.1.phase.hasUnboundedOrbit r.escape)
  exact_mod_cast (lt_of_le_of_lt l (t.trans_lt H))

/-- No restriction on the word of phase transitions is imposed. -/
theorem interval (r : Row a b n d) (p : Point a (b+i) y) :
    ∃ k : ℕ, ∀ j ≥ k, 4 < syracuseExponent (syracuse^[j] y) →
      ∃ t, i ≤ t ∧ t ≤ i+j+1 ∧ Tied a b n t := by
  obtain ⟨k,m⟩ := common r p
  refine ⟨k,fun j l v => ?_⟩
  by_contra! no
  obtain ⟨x,w,u⟩ := track r (i:=i) (j+1) (fun t a b => no t a (by omega))
  rw [m x w j l] at v
  exact (not_lt_of_ge (u x .base j (by omega))) v

theorem eventually (r : Row a b n d) (p : Point a (b+i) y)
    (h : ∀ t ≥ i, ¬ Tied a b n t) :
    ∃ k : ℕ, ∀ j ≥ k, syracuseExponent (syracuse^[j] y) ≤ 4 := by
  obtain ⟨k,m⟩ := interval r p
  refine ⟨k,fun j u => le_of_not_gt fun z => ?_⟩
  obtain ⟨t,l,_,w⟩ := m j u z
  exact h _ l w

theorem often (r : Row a 0 n d) (o : Odd a) (u : ¬3 ∣ a)
    (big : ∀ m, ∃ j, m ≤ j ∧ 4 < syracuseExponent (syracuse^[j] a))
    (t : ℕ) : ∃ j ≥ t, Tied a 0 n j := by
  have p : Point a ((0:ℤ)+↑(0:ℕ)) a := ⟨o,u,0,0,rfl,by simp⟩
  have q : Point a ((0:ℤ)+↑t) (syracuse^[t] a) := by
    simpa only [Nat.zero_add] using p.iter t
  obtain ⟨k,m⟩ := interval r q
  obtain ⟨j,l,w⟩ := big (k+t)
  have v := m (j-t) (by omega)
  rw [← iterate_add_apply,Nat.sub_add_cancel (by omega)] at v
  obtain ⟨s,h,_,z⟩ := v w
  exact ⟨s,h,z⟩

#print axioms track
#print axioms common
#print axioms interval
#print axioms eventually
#print axioms often

end CollatzConjecture.HLRestartTies
