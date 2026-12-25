import Collatz.Community.Ledger.B09TwoReturns

/-! Sharp bound on the linear multiplier of any nonempty synchronous
return from (g,9g-1) to (w,9w-1) with nonnegative rank.
The additive part of the iterate is separate. -/
namespace CollatzConjecture.B09ReturnMultiplier
open AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/-- A is the ratio of linear slopes. On y=A*x-c this is a
downward adjustment of 4*c+2*A-2 at three states. -/
def weight (A c : ℕ) : ℕ :=
  if A=9 ∧ c=1 then 9 else
  if A=9 ∧ c=2 then 18 else
  if A=3 ∧ c=1 then 6 else 4*c+2*A-2

theorem move {A c B d i h : ℕ} (pa : 0<A) (pc : 0<c) (pb : 0<B)
    (bi : i≤1) (bh : h≤1) (slope : B*(1+2*i)=A*(1+2*h))
    (gap : 2*d+h=(1+2*h)*c+B*i) :
    (1+2*h)*weight A c ≤ 2*weight B d ∧
    (A=9 → c=1 → 24*(1+2*h) ≤ 2*weight B d) := by
  interval_cases i <;> interval_cases h <;> norm_num at slope gap ⊢ <;>
    unfold weight <;> split_ifs <;> omega

/-- The rank is 2 plus the upper odd count minus the lower one.
A positive integer ratio B enforces nonnegative rank at each step. -/
inductive Run (g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | start : Run g 0 g (9*g-1) 9 0 0
  | step {n x y A i h B : ℕ} : Run g n x y A i h →
      0<B → B*(1+2*(x%2))=A*(1+2*(y%2)) →
      Run g (n+1) (shortcutStep x) (shortcutStep y) B (i+x%2) (h+y%2)

private theorem shortcut (x : ℕ) :
    2*shortcutStep x=(1+2*(x%2))*x+x%2 := by
  rcases show x%2=0 ∨ x%2=1 by omega with hx|hx
  · rw [shortcutStep_of_mod_two_eq_zero hx, hx];omega
  · rw [shortcutStep_of_mod_two_eq_one hx,hx];omega

private theorem factor (i : ℕ) : 3^(i%2)=1+2*(i%2) := by
  rcases show i%2=0 ∨ i%2=1 by omega with t|t <;> rw [t] <;> decide

private theorem transition {x y A B : ℕ} (pa : 0<A) (less : y<A*x) (pb : 0<B)
    (slope : B*(1+2*(x%2))=A*(1+2*(y%2))) :
    shortcutStep y < B*shortcutStep x ∧
    (1+2*(y%2))*weight A (A*x-y) ≤ 2*weight B (B*shortcutStep x-shortcutStep y) ∧
    (A=9 → A*x-y=1 → 24*(1+2*(y%2)) ≤ 2*weight B (B*shortcutStep x-shortcutStep y)) := by
  have t : 2*(B*shortcutStep x)+y%2 =
      2*shortcutStep y + (1+2*(y%2))*(A*x-y) + B*(x%2) := by
    have l : (1+2*(y%2))*(A*x-y)+(1+2*(y%2))*y=(1+2*(y%2))*(A*x) := by
      rw [←Nat.mul_add,Nat.sub_add_cancel less.le]
    have a := shortcut x
    have b := shortcut y
    have e := congrArg (fun v => v*x) slope
    linear_combination B*a - b + e - l
  have r : shortcutStep y < B*shortcutStep x := by
    have l := Nat.le_mul_of_pos_right (1+2*(y%2)) (show 0<A*x-y by omega)
    omega
  have gap : 2*(B*shortcutStep x-shortcutStep y)+y%2 =
      (1+2*(y%2))*(A*x-y)+B*(x%2) := by omega
  exact ⟨r,move pa (show 0<A*x-y by omega) pb (by omega : x%2≤1)
      (by omega : y%2≤1) slope gap⟩

theorem invariant {g n x y A i h : ℕ} (pg : 0<g) (path : Run g n x y A i h) :
    0<A ∧ y<A*x ∧ A*3^i=9*3^h ∧
    (n=0 → A=9 ∧ A*x-y=1 ∧ h=0) ∧ (0<n → 24*3^h ≤ 2^n*weight A (A*x-y)) := by
  induction path with
  | start => simp; omega
  | @step n x y A i h B prev pb slope ih =>
    obtain ⟨pa,less,eq,base,bd⟩ := ih
    obtain ⟨r,mv⟩ := transition pa less pb slope
    refine ⟨pb,r,?_,by omega,?_⟩
    · rw [pow_add,pow_add,factor,factor]
      calc
        _ = (B*(1+2*(x%2)))*3^i := by ring
        _ = _ := by rw [slope]; linear_combination (1+2*(y%2))*eq
    · intro _
      rw [pow_add,factor,pow_succ]
      by_cases z : n=0
      · obtain ⟨ha,hc,hh⟩ := base z
        rw [hh,z]
        simpa using mv.2 ha hc
      calc
        _ = 24*3^h*(1+2*(y%2)) := by ring
        _ ≤ 2^n*weight A (A*x-y)*(1+2*(y%2)) :=
          Nat.mul_le_mul_right _ (bd (by omega))
        _ = 2^n*((1+2*(y%2))*weight A (A*x-y)) := by ring
        _ ≤ 2^n*(2*weight B (B*shortcutStep x-shortcutStep y)) :=
          Nat.mul_le_mul_left _ mv.1
        _ = _ := by ring

theorem sharp {g w n i h : ℕ} (pg : 0<g) (pn : 0<n)
    (path : Run g n w (9*w-1) 9 i h) :
    i=h ∧ 8*3^i ≤ 3*2^n := by
  obtain ⟨_,less,eq,_,bd⟩ := invariant pg path
  have p : 3^i=3^h := by omega
  have b := bd pn
  rw [show 9*w-(9*w-1)=1 by omega,show weight 9 1=9 by decide] at b
  exact ⟨Nat.pow_right_injective (by decide : 2≤3) p,by omega⟩


/-- Divisibility recovers the two units lost to an even step. -/
theorem round_down {x y B M : ℕ} (odd : B%2=1) (pos : y<B*x)
    (slack : 4*(y+1) ≤ M*weight B (B*x-y)+2) :
    4*(y+1) ≤ M*weight B (B*x-y) := by
  unfold weight at *
  split_ifs at * with a b c
  · obtain ⟨rfl,h⟩ := a
    omega
  · obtain ⟨rfl,h⟩ := b
    omega
  · obtain ⟨rfl,h⟩ := c
    omega
  · obtain ⟨t,e⟩ : ∃ t, B=2*t+1 := ⟨B/2, by omega⟩
    have div : 4*(B*x-y)+2*B-2=4*((B*x-y)+t) := by omega
    rw [div,show M*(4*(B*x-y+t))=4*(M*(B*x-y+t)) by ring] at slack ⊢
    omega

theorem integral {g n x y A i h : ℕ} (pg : 0<g) (path : Run g n x y A i h) :
    A%2=1 ∧ (0<n → 4*(y+1) ≤ ((3*g+1)/2)*weight A (A*x-y)) := by
  induction path with
  | start => simp
  | @step n x y A i h B prev pb slope ih =>
    obtain ⟨pa,less,eq,base,bd⟩ := invariant pg prev
    obtain ⟨r,mv⟩ := transition pa less pb slope
    have odd : B%2=1 := by
      have a := ih.1
      clear * - a slope
      rcases show x%2=0 ∨ x%2=1 by omega with i|i <;>
        rcases show y%2=0 ∨ y%2=1 by omega with h|h <;>
        rw [i,h] at slope <;> omega
    refine ⟨odd,fun _ => round_down odd r ?_⟩
    let M := (3*g+1)/2
    have mid : (1+2*(y%2))*(4*(y+1)) ≤ M*(2*weight B (B*shortcutStep x-shortcutStep y)) := by
      by_cases zz : n=0
      · have p : 4*(y+1) ≤ M*24 := by
          have h₀ : ∀ {n x y A i h}, Run g n x y A i h → n=0 → y=9*g-1 := by
            intro n x y A i h path
            cases path <;> simp
          have := h₀ prev zz
          unfold M
          omega
        apply le_trans (Nat.mul_le_mul_left _ p)
        rw [show (1+2*(y%2))*(M*24)=M*(24*(1+2*(y%2))) by ring]
        exact Nat.mul_le_mul_left _ (mv.2 (base zz).1 (base zz).2.1)
      have p := ih.2 (by omega : 0<n)
      change 4*(y+1) ≤ M*_ at p
      apply le_trans (Nat.mul_le_mul_left _ p)
      rw [←Nat.mul_assoc, Nat.mul_comm _ M, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ mv.1
    have a := shortcut y
    change 4*(shortcutStep y+1) ≤ M*_+2
    rw [show M*(2*weight B (B*shortcutStep x-shortcutStep y))=
          2*(M*weight B (B*shortcutStep x-shortcutStep y)) by ring] at mid
    clear * - a mid
    rcases show y%2=0 ∨ y%2=1 by omega with p|p <;> rw [p] at a mid <;> omega

theorem contract {g w n i h : ℕ} (pg : 0<g) (pn : 0<n)
    (path : Run g n w (9*w-1) 9 i h) : 8*w ≤ 3*g+1 := by
  have p := (invariant pg path).2.1
  have a := (integral pg path).2 pn
  rw [show 9*w-(9*w-1)=1 by omega,show weight 9 1=9 by decide] at a
  omega

theorem transfer {P : ℕ → Prop} (inv : ∀ v, P v ↔ P (shortcutStep v))
    {g n x y A i h : ℕ} (path : Run g n x y A i h) :
    Q P g ↔ (P x ↔ P y) := by
  induction path with
  | start => rfl
  | @step n x y _ _ _ _ _ _ _ ih =>
    exact ih.trans (iff_congr (inv x) (inv y))

/-- Any such return can replace the initial comparison by a strictly
smaller one without an assumption on time or on distinctness of inputs. -/
theorem reduce {P : ℕ → Prop} (inv : ∀ v, P v ↔ P (shortcutStep v))
    {g w n i h : ℕ} (pg : 0<g) (pn : 0<n)
    (path : Run g n w (9*w-1) 9 i h) :
    0<w ∧ 8*w≤3*g+1 ∧ w<g ∧ (Q P g ↔ Q P w) := by
  have le := contract pg pn path
  have pos := (invariant pg path).2.1
  exact ⟨by omega,le,by omega,transfer inv path⟩

#print axioms sharp
#print axioms reduce
end CollatzConjecture.B09ReturnMultiplier
