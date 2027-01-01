import Collatz.Ledger.HLScopeScore
import Collatz.Ledger.SignedShortcutClock
import Collatz.Ledger.ShortcutOddCountMoment

/-!
# A dyadic denominator through arbitrary changes of affine chart

A shortcut word is certified on one residue. Matching times and odd
counts permit composition with a second, initially rational itinerary.
One bit of denominator is recovered across each nonempty segment.
-/

namespace CollatzConjecture.HLCenter

open Function HLScopeScore

variable {t k j r a b x y z w v u h m s : ℕ}

def Hit (x y t k : ℕ) := shortcutStep^[t] x = y ∧ shortcutOddCount t x = k

theorem Hit.join (p : Hit x y t k) (q : Hit y z a b) : Hit x z (t+a) (k+b) := by
  constructor
  · rw [Nat.add_comm,iterate_add_apply,p.1,q.1]
  · rw [shortcutOddCount_add,p.1,p.2,q.2]

def Valid (t k h : ℕ) := ∀ x y : ℕ, 2^t*y = 3^k*x+h → Hit x y t k

theorem certify (r : ℕ) (lo : r < 2^t)
    (a₀ : shortcutOddCount t r = k) (b₀ : 2^t * shortcutStep^[t] r = 3^k*r+h) :
    Valid t k h := by
  intro x y e
  have l : Nat.ModEq (2^t) (3^k*x) (3^k*r) := by
    rw [Nat.ModEq]
    have w : 3^k*x + 2^t*shortcutStep^[t] r = 3^k*r + 2^t*y := by omega
    have u := congrArg (fun q => q % 2^t) w
    simpa only [Nat.add_mul_mod_self_left] using u
  have c : Nat.Coprime (2^t) (3^k) := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have f : x % 2^t = r := Eq.trans (l.cancel_left_of_coprime c) (Nat.mod_eq_of_lt lo)
  obtain ⟨q,rfl⟩ : ∃ q, x=r+2^t*q :=
    ⟨x / 2^t,by rw [← f]; exact (Nat.mod_add_div _ _).symm⟩
  constructor
  · rw [shortcutIterate_add_pow,shortcutSlope_eq_three_pow,a₀]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^t)
    rw [mul_add,b₀,e]
    ring
  · rw [shortcutOddCount_add_pow,a₀]

/-- x,y are actual source values and z,w are scaled visitor values.
The scale is 2^s. -/
structure Link (s x y z w : ℕ) : Prop where
  recover : ∀ j < s, 2^j ∣ w → 2^(j+1) ∣ z
  follow : ∀ u v, z=2^s*u → w=2^s*v → ∃ t k, 0<t ∧ Hit x y t k ∧ Hit u v t k

theorem link (h₀ : 0<t) (p : Hit x y t k) (q : Valid t k h)
    (eq : 2^t*w=3^k*z+2^s*h) : Link s x y z w := by
  constructor
  · intro j hj l
    have c : Nat.Coprime (2^(j+1)) (3^k) :=
      ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
    apply c.dvd_of_dvd_mul_left
    have a₁ : 2^(j+1) ∣ 2^t*w := by
      rw [pow_succ']
      exact (mul_dvd_mul (dvd_pow_self _ h₀.ne') l)
    rw [eq] at a₁
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_left (pow_dvd_pow 2 hj) _)).mp a₁
  intro u v e f
  refine ⟨t,k,h₀,p,q u v ?_⟩
  rw [e,f] at eq
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^s)
  calc
    2^s*(2^t*v)=2^t*(2^s*v) := by ring
    _ = _ := by rw [eq];ring

theorem Link.back (p : Link s x y z w) (l : 2^s ∣ w) : 2^s ∣ z := by
  cases s with
  | zero => simp
  | succ j => exact p.recover j (by omega) ((pow_dvd_pow 2 (by omega : j ≤ j+1)).trans l)

theorem Link.join {f g : ℕ} (p : Link s x y z w) (q : Link s y f w g) :
    Link s x f z g := by
  constructor
  · exact fun j l h => p.recover j l ((pow_dvd_pow 2 (by omega : j≤j+1)).trans
      (q.recover j l h))
  intro a b l h
  obtain ⟨c,e⟩ := q.back (show 2^s ∣ g from ⟨b,h⟩)
  obtain ⟨t,k,d,p₁,p₂⟩ := p.follow a c l e
  obtain ⟨u,v,_,q₁,q₂⟩ := q.follow c b e h
  exact ⟨t+u,k+v,by omega,p₁.join q₁,p₂.join q₂⟩

#print axioms Hit.join
#print axioms certify
#print axioms link
#print axioms Link.back
#print axioms Link.join

abbrev Stream := ℕ → ℕ

variable {X Z Y : Stream} {P : ℕ}

def Route (s : ℕ) (X Z : Stream) := ∀ i, Link s (X i) (X (i+1)) (Z i) (Z (i+1))

theorem Route.integral (R : Route s X Z) : ∃ Y : Stream, ∀ i, Z i=2^s*Y i := by
  have aux (j : ℕ) (l : j ≤ s) (i : ℕ) : 2^j ∣ Z i := by
    induction j generalizing i with
    | zero => simp
    | succ j ih => exact (R i).recover _ l (ih (by omega) (i+1))
  exact Classical.axiomOfChoice (fun i => show ∃ a, Z i=2^s*a from aux s le_rfl i)

theorem Route.hit (R : Route s X Z) (q : ∀ i, Z i=2^s*Y i) (i : ℕ) :
    ∃ t k, i ≤ t ∧ Hit (X 0) (X i) t k ∧ Hit (Y 0) (Y i) t k := by
  induction i with
  | zero => exact ⟨0,0,le_rfl,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩
  | succ i ih =>
    obtain ⟨t,k,u,e,f⟩ := ih
    obtain ⟨m,n,w,g,l⟩ := (R i).follow _ _ (q i) (q (i+1))
    exact ⟨t+m,k+n,by omega,e.join g,f.join l⟩

theorem Route.cofinal (R : Route s X Z) (q : ∀ i, Z i=2^s*Y i)
    (p : 0<P) (cap : ∀ i, Z i ≤ P*(X i+1)) :
    Cofinal (X 0) (Y 0) (P/2^s:ℝ) 1 := by
  intro i
  obtain ⟨t,k,u,e,f⟩ := R.hit q i
  refine ⟨t,t,u,u,P/2^s,by positivity,?_,?_⟩
  · rw [pull,pull,e.2,f.2,mul_comm]
  rw [f.1,e.1,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have l := cap i
  rw [q,mul_comm] at l
  exact_mod_cast l

theorem Route.descent (R : Route s X Z) (hp : 0 < X 0) (he : HasUnboundedOrbit (X 0))
    (start : 0<Z 0) (cheap : Z 0 < 2^s*X 0)
    (p : 0<P) (cap : ∀ i, Z i ≤ P*(X i+1)) :
    ∃ y : ℕ, 0<y ∧ y<X 0 ∧ HasUnboundedOrbit y ∧
      shortcutLimitScore y ≤ P/2^s * shortcutLimitScore (X 0) := by
  obtain ⟨Y,q⟩ := R.integral
  rw [q] at start cheap
  have py : 0<Y 0 := Nat.pos_of_mul_pos_left start
  exact ⟨Y 0,py,Nat.lt_of_mul_lt_mul_left cheap,
    (R.cofinal q p cap).transfer hp he py (by positivity) (by norm_num)⟩

#print axioms Route.integral
#print axioms Route.hit
#print axioms Route.cofinal
#print axioms Route.descent

end CollatzConjecture.HLCenter
