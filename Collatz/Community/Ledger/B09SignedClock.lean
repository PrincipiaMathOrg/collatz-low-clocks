import Collatz.Community.Ledger.B09TwoReturns

/-! Contraction at selected block boundaries, allowing negative rank inside
a block. The two clocks may even have unequal lengths. -/
namespace CollatzConjecture.B09SignedClock
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10000

/-- A shortcut segment starting at x, with endpoint u and centered
affine data d (2u+1) = p (2x+1) + a. -/
inductive Word (x : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop
  | nil : Word x x 1 1 0
  | push {u d p a : ℕ} : Word x u d p a →
      Word x (shortcutStep u) (2*d) ((1+2*(u%2))*p) ((1+2*(u%2))*a+d)

private theorem centered (v : ℕ) :
    2*(2*shortcutStep v+1)=(1+2*(v%2))*(2*v+1)+1 := by
  rcases show v%2=0 ∨ v%2=1 by omega with h|h
  · rw [shortcutStep_of_mod_two_eq_zero h,h];omega
  · rw [shortcutStep_of_mod_two_eq_one h,h];omega

theorem data {x u d p a : ℕ} (w : Word x u d p a) :
    0<d ∧ d*(2*u+1)=p*(2*x+1)+a := by
  induction w with
  | nil => simp
  | @push u d p a _ ih =>
    refine ⟨by omega,?_⟩
    linear_combination d * centered u + (1+2*(u%2))*ih.2

private theorem word_label {P : ℕ → Prop} (inv : ∀ v, P v ↔ P (shortcutStep v))
    {x u d p a : ℕ} (w : Word x u d p a) : P x ↔ P u := by
  induction w with
  | nil => rfl
  | push _ ih => exact ih.trans (inv _)

/-- The slope ratio is A at entry and B at exit. Only the two
boundaries are tested. The second inequality compares the offsets. -/
def Good (M A B d p a e q b : ℕ) : Prop :=
  e*B*p=d*A*q ∧ (M+1)*d*b ≤ M*e*B*a+d*q ∧
  (B%2=1 ∨ (M+1)*d*b < M*e*B*a+d*q)

def Safe (M A x y : ℕ) := (M+1)*(2*y+1)<M*A*(2*x+1)

theorem block {M A B x y u v d p a e q b : ℕ}
    (l : Word x u d p a) (r : Word y v e q b)
    (ok : Good M A B d p a e q b) (h : Safe M A x y) :
    Safe M B u v := by
  obtain ⟨dp,eq⟩ := data l
  obtain ⟨ep,er⟩ := data r
  obtain ⟨slope,offset,alt⟩ := ok
  unfold Safe at *
  have h' := Nat.mul_le_mul_left (d*q) (Nat.succ_le_of_lt h)
  have eq' : d*e*((M+1)*(2*v+1)) + (M*e*B*a+d*q) ≤
      d*e*(M*B*(2*u+1)) + (M+1)*d*b := by
    change d*q*((M+1)*(2*y+1)+1) ≤ d*q*(M*A*(2*x+1)) at h'
    linear_combination h' + (M+1)*d*er - M*e*B*eq - M*(2*x+1)*slope
  have mid : d*e*((M+1)*(2*v+1)) ≤ d*e*(M*B*(2*u+1)) := by omega
  have weak := Nat.le_of_mul_le_mul_left mid (Nat.mul_pos dp ep)
  apply lt_of_le_of_ne weak
  intro he
  have odd := alt.resolve_right (by rw [he] at eq';omega)
  have parity := congrArg (fun z : ℕ => z%2) he
  simp [Nat.mul_mod, Nat.add_mod, odd] at parity
  omega

def price (g : ℕ) := (3*g+1)/2

/-- Start after the first shortcut. -/
def first (g : ℕ) := if g%2=0 then 27 else 3

theorem initial {g : ℕ} (pos : 0<g) :
    Safe (price g) (first g) (shortcutStep g) (shortcutStep (9*g-1)) := by
  unfold Safe first
  have e : 2*price g≤3*g+1 ∧ 3*g≤2*price g := by unfold price;omega
  rcases show g%2=0 ∨ g%2=1 by omega with h|h
  · have a : (9*g-1)%2=1 := by omega
    rw [ite_eq_left h,shortcutStep_of_mod_two_eq_zero h,shortcutStep_of_mod_two_eq_one a]
    have y : 2*((3*(9*g-1)+1)/2)+1=27*g-1 := by omega
    rw [y, show 2*(g/2)+1=g+1 by omega]
    have t : 27*g-1+1=27*g := by omega
    nlinarith [congrArg (fun z : ℕ => (price g+1)*z) t]
  · have a : (9*g-1)%2=0 := by omega
    rw [ite_eq_right (by omega),shortcutStep_of_mod_two_eq_one h,shortcutStep_of_mod_two_eq_zero a]
    rw [show 2*((9*g-1)/2)+1=9*g by omega, show 2*((3*g+1)/2)+1=3*g+2 by omega]
    have p : 2*price g=3*g+1 := by unfold price;omega
    nlinarith

inductive Track (g : ℕ) : ℕ → ℕ → ℕ → Prop
  | start : Track g (shortcutStep g) (shortcutStep (9*g-1)) (first g)
  | append {x y A u v B d p a e q b : ℕ} : Track g x y A →
      Word x u d p a → Word y v e q b → Good (price g) A B d p a e q b →
      Track g u v B

theorem invariant {g x y A : ℕ} (pos : 0<g) (path : Track g x y A) :
    Safe (price g) A x y := by
  induction path with
  | start => exact initial pos
  | append _ l r ok ih => exact block l r ok ih

theorem transfer {P : ℕ → Prop} (inv : ∀ v, P v ↔ P (shortcutStep v))
    {g x y A : ℕ} (path : Track g x y A) : Q P g ↔ (P x ↔ P y) := by
  induction path with
  | start => exact iff_congr (inv _) (inv _)
  | append _ l r _ ih => exact ih.trans (iff_congr (word_label inv l) (word_label inv r))

theorem contract {g w : ℕ} (pos : 2≤g) (wp : 0<w)
    (path : Track g w (9*w-1) 9) : 9*w ≤ 5*price g ∧ w<g := by
  have t := invariant (by omega) path
  unfold Safe at t
  rw [show 2*(9*w-1)+1=18*w-1 by omega] at t
  have eq : (price g+1)*(18*w-1)+(price g+1)=(price g+1)*(18*w) := by
    rw [←Nat.mul_succ,show Nat.succ (18*w-1)=18*w by omega]
  have h : 2*price g≤3*g+1 := by unfold price;omega
  have h' : 18*w≤10*price g := by nlinarith
  omega

/-- The ordinary comparisons between successive nonnegative ranks. -/
theorem ordinary {A B f h M : ℕ} (odd : B%2=1) (pos : 1≤h) (slope : B*f=A*h) :
    Good M A B 2 f 1 2 h 1 := by
  unfold Good
  have t : M≤M*B := Nat.le_mul_of_pos_right M (by omega)
  exact ⟨by linear_combination 2*slope,by nlinarith,Or.inl odd⟩

/-- The three successive ranks are −1, 0, 1. -/
theorem dip {M : ℕ} (pos : 5≤M) : Good M 1 3 8 3 7 8 9 19 := by
  unfold Good
  refine ⟨by decide,?_,Or.inl (by decide)⟩
  omega


/-- A genuine asynchronous split. From a tie the left arc has bits 100,
the right arc has bits 01. The intermediate slope ratio is two. -/
theorem lag {M : ℕ} (pos : 2≤M) : Good M 1 2 8 3 7 4 3 5 := by
  unfold Good
  exact ⟨by decide,by omega,Or.inr (by omega)⟩

/-- The left arc has bits 1000 and the right arc has bits 10001. -/
theorem catchup {M : ℕ} (pos : 2≤M) : Good M 2 3 16 3 15 32 9 61 := by
  unfold Good
  exact ⟨by decide,by omega,Or.inl (by decide)⟩

/-- The last ordinary step improves the contraction. -/
theorem finish {g x y A w : ℕ} (pos : 0<g) (wp : 0<w)
    (path : Track g x y A)
    (slope : 9*(1+2*(x%2))=A*(1+2*(y%2)))
    (left : shortcutStep x=w) (right : shortcutStep y=9*w-1) : 2*w≤g := by
  have prior := invariant pos path
  unfold Safe at prior
  have h := Nat.mul_le_mul_left (1+2*(y%2)) (Nat.succ_le_of_lt prior)
  have hx := centered x
  have hy := centered y
  rw [left] at hx
  rw [right,show 2*(9*w-1)+1=18*w-1 by omega] at hy
  have eq : 2*(price g+1)*(18*w-1)+8*price g ≤
      2*price g*9*(2*w+1) := by
    have extra : price g+1 ≤ price g+(1+2*(y%2)) := by omega
    change (1+2*(y%2))*((price g+1)*(2*y+1)+1) ≤
      (1+2*(y%2))*(price g*A*(2*x+1)) at h
    linear_combination h + (price g+1)*hy - 9*price g*hx -
      price g*(2*x+1)*slope + extra
  have t : 2*(price g+1)*(18*w-1)+2*(price g+1)=2*(price g+1)*(18*w) := by
    rw [←Nat.mul_succ,show Nat.succ (18*w-1)=18*w by omega]
  have f : 2*price g≤3*g+1 := by unfold price;omega
  nlinarith

/-- Centered offsets need no scan of parity patterns. -/
theorem offsets {x u d p a : ℕ} (w : Word x u d p a) :
    d≤a+1 ∧ ∃ k : ℕ, p=3^k ∧ 2^k*(a+p+d)≤2*d*p := by
  induction w with
  | nil => exact ⟨by decide,0,by decide,by decide⟩
  | @push u d p a _ ih =>
    obtain ⟨lo,k,eq,hi⟩ := ih
    have le : 2^k ≤ p := by rw [eq];exact Nat.pow_le_pow_left (by decide) _
    rcases show u%2=0 ∨ u%2=1 by omega with h|h
    · rw [h]
      refine ⟨by omega,k,by simpa using eq,?_⟩
      linear_combination hi + 2*d*le
    · rw [h]
      refine ⟨by omega,k+1,by rw [eq,pow_succ];ring,?_⟩
      rw [pow_succ]
      linear_combination 6*hi

/-- From any tie, a sufficiently large future rise covers an arbitrarily
deep intervening dip. The threshold only uses the odd counts. -/
theorem rise {M x y u v d p s a b : ℕ}
    (l : Word x u d (3^p) a) (r : Word y v d (3^(p+s)) b)
    (threshold : 2*(M+1)*3^p ≤ M*2^(p+s)) :
    Good M 1 (3^s) d (3^p) a d (3^(p+s)) b := by
  have dp := (data l).1
  have lo := (offsets l).1
  obtain ⟨k,ek,hi⟩ := (offsets r).2
  have e : p+s=k := Nat.pow_right_injective (by decide : 2≤3) ek
  rw [← e] at hi
  have tt : 2^(p+s)*((M+1)*(b+3^(p+s)+d)) ≤ 2^(p+s)*(M*3^s*d) := by
    rw [pow_add (3:ℕ)] at hi ⊢
    linear_combination (M+1)*hi + d*3^s*threshold
  have u := Nat.le_of_mul_le_mul_left tt (show 0<2^(p+s) by positivity)
  have v := Nat.mul_le_mul_left (M*3^s) lo
  have le : 3^s ≤ 3^(p+s) := Nat.pow_le_pow_right (by decide) (by omega)
  have w : (M+1)*b < M*3^s*a := by
    have ex : 0 < (M+1)*d := by positivity
    linear_combination u + v + Nat.mul_le_mul_left M le + ex + Nat.zero_le (3^(p+s))
  have z : (M+1)*d*b < M*d*3^s*a+d*3^(p+s) := by
    have j := Nat.mul_lt_mul_of_pos_left w dp
    nlinarith [Nat.zero_le (d*3^(p+s))]
  exact ⟨by rw [pow_add];ring,z.le,Or.inr z⟩

theorem threshold_sufficient {M p s : ℕ} (m : 3≤M) (pos : 0<p) (high : p+1 ≤ s) :
    2*(M+1)*3^p ≤ M*2^(p+s) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p≠0)
  apply le_trans _ (Nat.mul_le_mul_left M (Nat.pow_le_pow_right (by decide : 0<2)
    (Nat.add_le_add_left high p)))
  rw [show p+(p+1)=2*p+1 by omega,pow_succ,pow_mul,show (2:ℕ)^2=4 by decide,hk]
  rw [pow_succ,pow_succ]
  have l := Nat.pow_le_pow_left (by decide : (3:ℕ)≤4) k
  nlinarith [Nat.mul_le_mul_left M l,Nat.mul_le_mul_right (3^k) m]

#print axioms rise
#print axioms threshold_sufficient
#print axioms contract
#print axioms transfer
#print axioms finish
end CollatzConjecture.B09SignedClock
