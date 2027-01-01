import Collatz.Ledger.PowerGapExclusion

/-!
# Comparing halving counts with no bound on their difference

At each odd step, the product of the current input with the accumulated power of two
is multiplied by 3+1/x. Along a bounded orbit this eventually exceeds the multiplier
on an escaping orbit by a fixed factor. The estimate below keeps just the linear
term of the advantage. No limiting frequency of the gaps is assumed.
-/

namespace CollatzConjecture.PowerGapMass

open Function PowerGapClocks
open CatalanDimerPartner (Bad Least price)

set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

def D (H : ℕ) := 4 * H * (H+1)
def mass (w : List ℕ) (u : ℕ) := 2^w.sum * u

variable {x y u v H g C : ℕ} {w z : List ℕ} {K : Prop → Prop}

private theorem factor {a b a' b' x' y' e f U V : ℕ}
    (p : 0 < a') (h : Gap x e x') (k : Gap y f y')
    (h₁ : a' * x' * V ≤ b' * y' * U)
    (h₂ : a * b' * x * (3*y+1) ≤ b * a' * y * (3*x+1)) :
    a * x * (2^f * V) ≤ b * y * (2^e * U) := by
  have hx : 0 < x' := by have := h.2.2.2; omega
  have hy : 0 < y' := by have := k.2.2.2; omega
  rw [h.2.2.1, k.2.2.1] at h₂
  apply le_of_mul_le_mul_left _ (show 0 < a' * x' * y' by positivity)
  calc
    _ = (a*x*2^f*y') * (a'*x'*V) := by ring
    _ ≤ (a*x*2^f*y') * (b'*y'*U) := Nat.mul_le_mul_left _ h₁
    _ = a*b'*x*(2^f*y') * (y'*U) := by ring
    _ ≤ b*a'*y*(2^e*x') * (y'*U) := Nat.mul_le_mul_right _ h₂
    _ = _ := by ring

private theorem late (h : x ≤ H) (k : H < y) (s : ℕ) :
    (D H+s+1)*x*(3*y+1) ≤ (D H+s)*y*(3*x+1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show x+1 ≤ y by omega)
  have l : x+1+j ≤ (H+1)*(1+j) := by nlinarith
  have t : x*(3*(x+1+j)+1) ≤ (D H+s)*(1+j) := by
    calc
      _ ≤ H*(4*((H+1)*(1+j))) := Nat.mul_le_mul h (by omega)
      _ = D H*(1+j) := by unfold D; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  linarith only [t]

/-- The estimate is uniform over *all* finite odd walks, also with no upper
bound on the early inputs on the second walk. -/
theorem compare_walks (hH : 0 < H)
    (hx : ∀ i : ℕ, collatzStep^[i] x ≤ H)
    (hy : ∀ i : ℕ, g ≤ i → H < collatzStep^[i] y)
    (p : Walk x w u) (q : Walk y z v) (r : w.length = z.length) :
    (D H + (w.length - g)) * x * mass z v ≤ 2^g * D H * y * mass w u := by
  have hD : 0 < D H := by unfold D; positivity
  induction p generalizing g y z with
  | nil a =>
    cases q with
    | nil =>
      simp only [List.length_nil, Nat.zero_sub, add_zero, mass, List.sum_nil, pow_zero, one_mul]
      calc
        _ = 1 * D H * v * a := by ring
        _ ≤ _ := by gcongr; exact Nat.one_le_two_pow
    | cons => simp at r
  | @cons x e x' w u h p ih =>
    cases q with
    | nil => simp at r
    | @cons y f y' z v k q =>
      simp only [List.length_cons, Nat.succ.injEq] at r
      obtain ⟨i, _, hi⟩ := one h.1 h.2.2.1
      obtain ⟨j, hj, hj'⟩ := one k.1 k.2.2.1
      have hx' : ∀ l, collatzStep^[l] x' ≤ H := by
        intro l
        simpa only [iterate_add_apply, hi] using hx (l+i)
      have hy' : ∀ l, g-1 ≤ l → H < collatzStep^[l] y' := by
        intro l hl
        simpa only [iterate_add_apply, hj'] using hy (l+j) (by omega)
      have t := ih hx' hy' q r
      simp only [List.length_cons, mass, List.sum_cons, pow_add, mul_assoc (2^_) (2^_)]
      unfold mass at t
      have h0 : 0 < y := by have := k.1; omega
      apply factor (by positivity) h k t
      cases g with
      | zero =>
        simp only [Nat.sub_zero, Nat.zero_sub, pow_zero, one_mul]
        have b := late (show x ≤ H from hx 0) (show H < y from hy 0 le_rfl) w.length
        linarith only [Nat.mul_le_mul_left (D H) b]
      | succ g =>
        simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, pow_succ]
        have b : x*(3*y+1) ≤ 2*y*(3*x+1) := by nlinarith
        linarith only [Nat.mul_le_mul_left ((D H+(w.length-g))*2^g*D H) b]

/-- At equal odd counts the normalized masses cannot remain within any
fixed factor of one another at arbitrarily late times if the types differ. -/
theorem separate (xp : 0 < x) (yp : 0 < y) (hx : HasBoundedOrbit x)
    (hy : ¬ HasBoundedOrbit y) (C : ℕ) :
    ∃ N, ∀ (w z : List ℕ) (u v : ℕ), N ≤ w.length → Walk x w u → Walk y z v →
      w.length = z.length → C * mass z v < mass w u := by
  obtain ⟨H,hH⟩ := hx
  have hp : 0 < H := xp.trans_le (hH 0)
  obtain ⟨g,_,hg⟩ := exists_last_visit_of_unbounded (f:=collatzStep) (le_max_left y H)
    ((hasUnboundedOrbit_iff_not_hasBoundedOrbit y).mpr hy)
  set L := 2^(g+1)*D H*y
  have hL : 0 < L := by unfold L D; positivity
  refine ⟨g+1+C*L+1, ?_⟩
  intro w z u v hl p q r
  have h := compare_walks (g:=g+1) hp hH (fun i hi => by have := hg i hi; omega) p q r
  have hv : 0 < v := by
    obtain ⟨i,_,e⟩ := original q
    exact e ▸ iterate_collatzStep_pos yp i
  have b : C * L < (D H + (w.length - (g+1))) * x :=
    lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ xp)
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le L)
  calc
    _ = (C*L) * mass z v := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right b (show 0 < mass z v by unfold mass; positivity)
    _ ≤ _ := h

def Comparable (x y C : ℕ) : Prop :=
  ∀ N : ℕ, ∃ (w z : List ℕ) (u v : ℕ), N ≤ w.length ∧
    Walk x w u ∧ Walk y z v ∧ w.length = z.length ∧
    mass w u ≤ C * mass z v ∧ mass z v ≤ C * mass w u ∧ v%2=1 ∧ 1 < v

theorem bounded (xp : 0 < x) (yp : 0 < y) (h : Comparable x y C) :
    HasBoundedOrbit x ↔ HasBoundedOrbit y := by
  constructor
  · intro hx
    by_contra hy
    obtain ⟨N,l⟩ := separate xp yp hx hy C
    obtain ⟨w,z,u,v,b,p,q,r,s,_⟩ := h N
    exact (l w z u v b p q r).not_ge s
  intro hy
  by_contra hx
  obtain ⟨N,l⟩ := separate yp xp hy hx C
  obtain ⟨w,z,u,v,b,p,q,r,_,s,_⟩ := h N
  exact (l z w v u (by omega) q p r.symm).not_ge s

theorem transfer (a : Bad K x) (yp : 0 < y) (h : Comparable x y C) : Bad K y := by
  refine ⟨yp, ?_, ?_⟩
  · rintro ⟨i,hi⟩
    obtain ⟨w,z,u,v,b,_,q,r,_,_,o,p⟩ := h i
    obtain ⟨j,c,d⟩ := original q
    have g : collatzStep^[j-i] 1 = v := by
      rw [← hi, ← iterate_add_apply, Nat.sub_add_cancel (show i ≤ j by omega), d]
    have t := iterate_one_mem (j-i)
    rw [g] at t
    omega
  rw [← bounded a.1 yp h]
  exact a.2.2

theorem exclude (a : Least K x) (yp : 0 < y) (l : price y < price x)
    (h : Comparable x y C) : False :=
  l.not_ge (a.2 _ (transfer a.1 yp h))

#print axioms compare_walks
#print axioms separate
#print axioms bounded
#print axioms transfer
#print axioms exclude

end CollatzConjecture.PowerGapMass
