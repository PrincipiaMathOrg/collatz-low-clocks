import Collatz.Ledger.PowerPairedControlWords
import Collatz.Ledger.PowerPairedGapA

/-!
# Integer exclusion by the first lift and the slope of an arbitrary word

The integer at the rejected site has no periodicity hypothesis.
A comparison is applied only at its real input price.
-/
namespace CollatzConjecture.PowerPairedControls
open PowerPairedGaps (Data U Reverse)
open PowerCofactorJoins (B)
open PowerPairedLists (Chosen)
open PowerLeftRay (iterate)
set_option maxHeartbeats 5200000
set_option maxRecDepth 64000

variable {D p a b c h k j r t v n K : ℕ} {s : Data}


open PowerPairedGaps (Land Pinned Affordable)

structure Rejected (s : Data) (n K : ℕ) : Prop where
  pos : 0<n
  bad : ¬s.P n
  size : n ≤ K*s.m

theorem chosen (u : U s) (o : Chosen s.w s.u s.c s.e s.f t) :
    Rejected s (6*t+1) 865 := by
  have b:=u.hi
  refine ⟨by omega,u.bad (.inr (.inr ⟨t,o,rfl⟩)),?_⟩
  have w := u.prices.upper
  have v := u.prices.high.upper
  have c := u.prices.rays.upper
  have a := u.prices.rays.left.2.1
  have f := u.prices.rays.right.2.1
  rcases o with e|e|e|e|e <;> omega

theorem buyer (u : U s) (c : Reverse s t) : Rejected s (B t) (2^23) := by
  have h:=c.price.small
  have v:=c.price.pos
  exact ⟨by unfold B; omega,(u.pin c).located.bad,by unfold B; omega⟩

theorem minimum (u : U s) : Rejected s s.m 1 :=
  ⟨by have := u.hi; omega,u.frame.first.missing,by simp⟩

theorem Rejected.floor (x : Rejected s n K) (u : U s) {y : ℕ} (p : 0<y)
    (w : shortcutStep^[k] y=shortcutStep^[h] n) : n ≤ K*y := by
  have l : s.m ≤ y := by
    by_contra! g
    have e := u.frame.first.earlier y p g
    rw [iterate u.frame.inv k y, w, ← iterate u.frame.inv h n] at e
    exact x.bad e
  exact x.size.trans (Nat.mul_le_mul_left K l)

theorem Rejected.fwd (x : Rejected s n K) (u : U s)
    (f : Fwd D a b h r) (q : D*n=a+2^h*v) :
    a+2^h*v ≤ K*(b+3^r*v) := by
  have c := x.floor u (Monks.shortcut_iterate_pos x.pos h) (k:=0) (h:=h) rfl
  rw [← q,← f n v q,mul_left_comm K]
  exact Nat.mul_le_mul_left D c

theorem Rejected.rev (x : Rejected s n K) (u : U s)
    (f : Rev D a b h r) (q : D*n+b=3^r*v) :
    3^r*v+K*a ≤ K*2^h*v+b := by
  obtain ⟨y,t,l,g⟩:=f n v x.pos q
  have c:=x.floor u t (h:=0) l
  have w:=Nat.mul_le_mul_left D c
  rw [← q,mul_assoc K,← g,mul_add K,mul_left_comm K D]
  omega

/-- The same rejected component can be tested on an arbitrary forward
    word followed by an arbitrary inverse word. -/
theorem Rejected.mix (x : Rejected s n K) (u : U s) {d z : ℕ}
    (f : Fwd D a b h r) (g : Rev D d c k j)
    (q : D*n=a+2^h*v) (e : b+3^r*v+c=3^j*z) :
    a+2^h*v+K*d ≤ K*2^k*z ∧ ∃ y, 0<y ∧ ¬s.P y ∧ D*y+d=2^k*z ∧
      shortcutStep^[k] y=shortcutStep^[h] n ∧
      ∀ l p, Land y l p → (s.C p → Affordable s) ∧
        ∀ t, Reverse s t → 3^42*t ≤ 2^l*y+5 := by
  rw [← f n v q] at e
  obtain ⟨y,p,w,a₀⟩:=g _ z (Monks.shortcut_iterate_pos x.pos h) e
  have b₀ : ¬s.P y := by
    rw [iterate u.frame.inv k y,w,← iterate u.frame.inv h n]
    exact x.bad
  refine ⟨?_,y,p,b₀,a₀,w,?_⟩
  · rw [← q,mul_assoc K,← a₀,mul_add K,mul_left_comm K D]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left D (x.floor u p w)) _
  intro l v t
  constructor
  · intro c₀
    exact u.affordable_iff.mpr ⟨v,c₀,fun y₀ => b₀ ((t.labels u.frame.inv).mp y₀)⟩
  exact fun _ z₀ => (u.pin z₀).cost u b₀ t

/-- The first positive lift and slope suffice for every larger lift.
    In the equality case the address has to be the actual integer. -/
theorem Rejected.exact (x : Rejected s n K) (u : U s)
    (f : Fwd D a b h r) (_z : a<2^h)
    (m : K*3^r ≤ 2^h) (first : K*(b+3^r)<a+2^h)
    (e : D*n%2^h=a) : D*n=a := by
  obtain ⟨v,g⟩ : ∃ v, D*n=a+2^h*v :=
    ⟨D*n/2^h,by rw [← e,Nat.mod_add_div]⟩
  cases v with
  | zero => simpa using g
  | succ v =>
    have c:=x.fwd u f g
    rw [Nat.mul_succ,Nat.mul_succ,mul_add K,mul_add K,← mul_assoc K] at c
    rw [mul_add] at first
    have w:=Nat.mul_le_mul_right v m
    omega

theorem Rejected.positive (x : Rejected s n K) (u : U s)
    (f : Fwd D a b h r) (z : a<2^h) (i : ¬D ∣ a)
    (m : K*3^r ≤ 2^h) (first : K*(b+3^r)<a+2^h) : D*n%2^h≠a :=
  fun e => i ⟨n,(x.exact u f z m first e).symm⟩

theorem Rejected.negative (x : Rejected s n K) (u : U s)
    (f : Rev D a b h r) (z : 0<D)
    (m : K*2^h ≤ 3^r) (first : K*2^h+b<3^r+K*a) : ¬3^r ∣ D*n+b := by
  rintro ⟨v,g⟩
  have p:=Nat.mul_pos z x.pos
  cases v with
  | zero => rw [mul_zero] at g; omega
  | succ v =>
    have c:=x.rev u f g
    rw [Nat.mul_succ,Nat.mul_succ] at c
    have w:=Nat.mul_le_mul_right v m
    omega

#print axioms chosen
#print axioms buyer
#print axioms minimum
#print axioms Rejected.floor
#print axioms Rejected.fwd
#print axioms Rejected.rev
#print axioms Rejected.mix
#print axioms Rejected.exact
#print axioms Rejected.positive
#print axioms Rejected.negative
end CollatzConjecture.PowerPairedControls
