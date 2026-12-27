import Collatz.Ledger.HLScopeForks

/-!
# A common congruence on return vectors of every bounded descendant

Write a return vector as the change in step and excess date between
two copies of a long word. One modulus and one slope constrain all
these vectors at each chosen scale, even for different words.
-/

namespace CollatzConjecture.HLScopeClock

open HLPriority HLScopeFilter HLScopeLagScore HLScopeFactors
open HLScopeRange (Bounded)
open HLScopeThin (Supply)
open HLScopeTerminal (Above)

variable {e f : Seq} {m k C n r q i j a b N D : ℕ}

def pulseCount (e : Seq) (i : ℕ) : ℤ := (date e i:ℤ)-i

def Returns (e : Seq) (n N i j : ℕ) := N ≤ i ∧ N ≤ j ∧ read e n i=read e n j

def Congruent (e : Seq) (r q n N : ℕ) :=
  ∀ i j, Returns e n N i j →
    (q:ℤ) ∣ (i:ℤ)-j-r*(pulseCount e i-pulseCount e j)

def area (e : Seq) (i j a b : ℕ) : ℤ :=
  ((i:ℤ)-j)*((date e a:ℤ)-date e b)-((a:ℤ)-b)*((date e i:ℤ)-date e j)

theorem primitive (p : 0 < m) (l : D*m < C) :
    ∃ q, D < q ∧ ∀ x : ℤ, (C:ℤ) ∣ (m:ℤ)*x → (q:ℤ) ∣ x := by
  let g := Nat.gcd C m
  have low : 0 < g := Nat.gcd_pos_of_pos_right C p
  have high : g ≤ m := Nat.le_of_dvd p (Nat.gcd_dvd_right C m)
  obtain ⟨q,y⟩ : g ∣ C := Nat.gcd_dvd_left C m
  have lt : D < q := by
    by_contra! h
    have t := Nat.mul_le_mul h high
    rw [Nat.mul_comm q g] at t
    omega
  refine ⟨q,lt,fun x d => ?_⟩
  have w : (C:ℤ) ∣ (g:ℤ)*x := by
    unfold g
    rw [Nat.gcd_eq_gcd_ab,add_mul,mul_assoc,mul_right_comm (m:ℤ)]
    exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left d _)
  obtain ⟨a,b⟩ := w
  rw [y,Nat.cast_mul,mul_assoc] at b
  have nz : (g:ℤ)≠0 := by omega
  exact ⟨a,mul_left_cancel₀ nz b⟩

theorem local_return (c : C ≤ m*r) (p : 0 < m) (l : D*m < C)
    (v : Local e m (m*r-C) C n) : ∃ q N, D < q ∧ Congruent e r q n N := by
  obtain ⟨q,h,u⟩ := primitive p l
  obtain ⟨N,z⟩ := v
  refine ⟨q,N,h,?_⟩
  rintro i j ⟨a,b,w⟩
  apply u
  have s := z i j a b w
  have v : (m:ℤ)*((i:ℤ)-j-r*(pulseCount e i-pulseCount e j))=
      height e m (m*r-C) i-height e m (m*r-C) j-
        C*(pulseCount e i-pulseCount e j) := by
    unfold height pulseCount
    rw [Int.natCast_sub c,Nat.cast_mul]
    ring
  rw [v]
  exact dvd_sub s (dvd_mul_right _ _)

theorem congruent (s : Supply e) (v : Above e f) (b : Bounded f) (D : ℕ) :
    ∃ r q n N, D < r ∧ D < q ∧ Congruent f r q n N := by
  obtain ⟨g,r,t,⟨P,X,Q,m,U,C,d,j,c⟩,_⟩ := s v 0
  obtain ⟨x,h,u⟩ := t.2
  have den := c.row.win.strong.lower h (Nat.add_pos_left c.pu _) c.row.win.bounded
  let B := U+r*j
  obtain ⟨g',r',t',⟨P',X',Q',m',U',C',d',j',c'⟩,l⟩ := s (v.trans t) (B+D)
  obtain ⟨x',h',u'⟩ := t'.2
  have ly := c'.row.win.weak.ratio (den.retain t'.1)
  have cap : U' ≤ B*d' :=
    (Nat.le_mul_of_pos_left _ (Nat.add_pos_right _ c.pj)).trans ly
  have p := (price c' h' u' cap l).2
  obtain ⟨_,n,z⟩ := (clock c' h' u').pull (t.trans t').1 b
  obtain ⟨q,N,u,t⟩ := local_return (budget c') c'.pm p z
  exact ⟨r',q,n,N,by omega,u,t⟩

theorem Congruent.area_dvd (h : Congruent e r q n N)
    (u : Returns e n N i j) (v : Returns e n N a b) : (q:ℤ) ∣ area e i j a b := by
  have t := dvd_sub (dvd_mul_of_dvd_left (h i j u) (pulseCount e a-pulseCount e b))
    (dvd_mul_of_dvd_left (h a b v) (pulseCount e i-pulseCount e j))
  convert t using 1
  unfold area pulseCount
  ring

theorem areas (s : Supply e) (v : Above e f) (b : Bounded f) (D : ℕ) :
    ∃ q n N, D < q ∧ ∀ i j a b, Returns f n N i j → Returns f n N a b →
      (q:ℤ) ∣ area f i j a b := by
  obtain ⟨_,q,n,N,_,l,h⟩ := congruent s v b D
  exact ⟨q,n,N,l,fun _ _ _ _ u w => h.area_dvd u w⟩

theorem large_areas (s : Supply e) (v : Above e f) (b : Bounded f) (D : ℕ) :
    ∃ n N, ∀ i j a b, Returns f n N i j → Returns f n N a b →
      area f i j a b=0 ∨ D < (area f i j a b).natAbs := by
  obtain ⟨q,n,N,l,h⟩ := areas s v b D
  refine ⟨n,N,fun i j a b u w => ?_⟩
  by_cases z : area f i j a b=0
  · exact Or.inl z
  have m : q ∣ (area f i j a b).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (h i j a b u w)
  exact Or.inr (l.trans_le (Nat.le_of_dvd (Int.natAbs_pos.mpr z) m))

#print axioms primitive
#print axioms congruent
#print axioms areas
#print axioms large_areas

end CollatzConjecture.HLScopeClock
