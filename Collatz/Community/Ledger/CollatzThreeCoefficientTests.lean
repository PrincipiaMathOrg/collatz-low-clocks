import Collatz.Community.Ledger.CollatzCoefficientForms

namespace CollatzConjecture.CollatzThreeCoefficientTests

open CoefficientForms (Joined shortcut upper)

private def run : Nat → Nat → Nat
  | 0, x => x
  | h+1, x => run h (shortcut x)

private theorem concatenate (a b x : Nat) :
    run (a+b) x = run b (run a x) := by
  induction a generalizing x with
  | zero => simp [run]
  | succ a ih => simpa only [Nat.succ_add, run] using ih (shortcut x)

private theorem even_word (h x : Nat) : run h (2^h*x) = x := by
  induction h with
  | zero => simp [run]
  | succ h ih =>
    have e : 2^(h+1)*x = 2*(2^h*x) := by rw [Nat.pow_succ]; ac_rfl
    have half (z : Nat) : shortcut (2*z) = z := by unfold shortcut; split <;> omega
    rw [e, run, half, ih]

private theorem odd_word (h H : Nat) (pos : 0 < H) :
    run h (2^h*H-1) = 3^h*H-1 := by
  induction h generalizing H with
  | zero => simp [run]
  | succ h ih =>
    have d : 2^(h+1)*H = 2*(2^h*H) := by rw [Nat.pow_succ]; ac_rfl
    have step (z : Nat) (hz : 0 < z) : shortcut (2*z-1) = 3*z-1 := by
      unfold shortcut; split <;> omega
    rw [d, run, step _ (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) pos)]
    have rearrange : 3*(2^h*H) = 2^h*(3*H) := by ac_rfl
    rw [rearrange, ih (3*H) (by omega), Nat.pow_succ]; ac_rfl

private theorem path (admit : Nat → Prop) (h x : Nat) : Joined admit x (run h x) := by
  induction h generalizing x with
  | zero => exact .refl x
  | succ h ih => exact (Joined.step x).trans (ih (shortcut x))

/-- Both endpoints of a section return at the same clock; the admission
predicate is fixed at the original buyer throughout the path. -/
theorem sample_pair (admit : Nat → Prop) (j h n H : Nat)
    (hp : 0 < H) (norm : 3^j*H = 2^h*n+1) :
    Joined admit (4^j*(2^j*H-1)) (2^(2*j+j+h)*upper n) ↔
      Joined admit n (upper n) := by
  have p : 4^j = 2^(2*j) := by rw [Nat.pow_mul]
  have low : run (2*j+j+h) (4^j*(2^j*H-1)) = n := by
    rw [p, concatenate (2*j+j) h, concatenate (2*j) j, even_word, odd_word j H hp, norm]
    simpa using even_word h n
  have high := even_word (2*j+j+h) (upper n)
  have l := path admit (2*j+j+h) (4^j*(2^j*H-1))
  have r := path admit (2*j+j+h) (2^(2*j+j+h)*upper n)
  rw [low] at l
  rw [high] at r
  exact ⟨fun e => (l.symm.trans e).trans r, fun e => (l.trans e).trans r.symm⟩

def thirdClock (n : Nat) := if n%27=1 then 27 else if n%27=10 then 21 else 15

private theorem modulus (n : Nat) (hn : n%9=1) :
    (2^(thirdClock n)*n+1)%27 = 0 := by
  unfold thirdClock
  split <;> (try split) <;> simp only [Nat.reducePow] <;> omega

def first (n : Nat) := 2*((32*n+1)/3)-1
def second (n : Nat) := 4*((512*n+1)/9)-1
def third (n : Nat) := 8*((2^(thirdClock n)*n+1)/27)-1

/-- Three bounded physical comparisons on every original 1 mod 9 buyer.
The common clocks are 8, 15 and at most 36. -/
theorem physical (admit : Nat → Prop) (n : Nat) (hn : n%9=1) :
    (Joined admit (4*first n) (2^8*upper n) ↔ Joined admit n (upper n)) ∧
    (Joined admit (16*second n) (2^15*upper n) ↔ Joined admit n (upper n)) ∧
    (Joined admit (64*third n) (2^(9+thirdClock n)*upper n) ↔ Joined admit n (upper n)) := by
  refine ⟨sample_pair admit 1 5 n ((32*n+1)/3) (by omega) (by simp; omega),
    sample_pair admit 2 9 n ((512*n+1)/9) (by omega) (by simp; omega), ?_⟩
  have mod := modulus n hn
  have large : 27 ≤ 2^(thirdClock n)*n+1 := by
    unfold thirdClock
    split <;> (try split) <;> simp only [Nat.reducePow] <;> omega
  exact sample_pair admit 3 (thirdClock n) n _ (by omega) (by simp; omega)

/-- The three odd evaluation arguments have distinct initial strings of
ones. These residues force the off-diagonal zeros of the encoded mask. -/
theorem residues (n : Nat) (hn : n%9=1) :
    first n % 4 = 1 ∧ second n % 8 = 3 ∧ third n % 16 = 7 := by
  unfold first second third thirdClock
  split <;> (try split) <;> simp only [Nat.reducePow] <;> omega

/-- A dependent triple of integer coefficient sections cannot have three
nonzero diagonal readings with all six off-diagonal readings zero. -/
theorem finite_test (f : Nat → Int) (u v w : Nat)
    (rel : ∃ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      ∀ t, a*f (4*t)+b*f (16*t)+c*f (64*t)=0)
    (zeros : f (16*u)=0 ∧ f (64*u)=0 ∧ f (4*v)=0 ∧ f (64*v)=0 ∧
      f (4*w)=0 ∧ f (16*w)=0) :
    f (4*u)=0 ∨ f (16*v)=0 ∨ f (64*w)=0 := by
  obtain ⟨a,b,c,nonzero,all⟩ := rel
  obtain ⟨zu,zu',zv,zv',zw,zw'⟩ := zeros
  rcases nonzero with ha | hb | hc
  · left
    have eq := all u
    simp [zu,zu'] at eq
    exact (Int.mul_eq_zero.mp eq).resolve_left ha
  · right; left
    have eq := all v
    simp [zv,zv'] at eq
    exact (Int.mul_eq_zero.mp eq).resolve_left hb
  · right; right
    have eq := all w
    simp [zw,zw'] at eq
    exact (Int.mul_eq_zero.mp eq).resolve_left hc

/-- A sufficient attachment theorem for a proposed coefficient model.
Each zero must produce a path in the original graph. The sections may be
chosen locally, so this interface also applies to one guarded family. -/
theorem original_test (admit : Nat → Prop) (n : Nat) (hn : n%9=1)
    (f : Nat → Int)
    (rel : ∃ a b c : Int, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      ∀ t, a*f (4*t)+b*f (16*t)+c*f (64*t)=0)
    (zeros : f (16*first n)=0 ∧ f (64*first n)=0 ∧
      f (4*second n)=0 ∧ f (64*second n)=0 ∧
      f (4*third n)=0 ∧ f (16*third n)=0)
    (one : f (4*first n)=0 → Joined admit (4*first n) (2^8*upper n))
    (two : f (16*second n)=0 → Joined admit (16*second n) (2^15*upper n))
    (three : f (64*third n)=0 →
      Joined admit (64*third n) (2^(9+thirdClock n)*upper n)) :
    Joined admit n (upper n) := by
  obtain ⟨p,q,r⟩ := physical admit n hn
  rcases finite_test f _ _ _ rel zeros with hit | hit | hit
  · exact p.mp (one hit)
  · exact q.mp (two hit)
  · exact r.mp (three hit)

/-- At this concrete guarded Sparse control the physical arms themselves
reach 1, independently of the tickets allowed by the original wallet. -/
theorem sparse_control (admit : Nat → Prop) : Joined admit 6490 (upper 6490) := by
  have a : run 89 6490 = 1 := by decide +kernel
  have b : run 70 (upper 6490) = 1 := by decide +kernel
  have p := path admit 89 6490
  have q := path admit 70 (upper 6490)
  rw [a] at p
  rw [b] at q
  exact p.trans q.symm

#print axioms sample_pair
#print axioms physical
#print axioms residues
#print axioms finite_test
#print axioms original_test
#print axioms sparse_control

end CollatzConjecture.CollatzThreeCoefficientTests
