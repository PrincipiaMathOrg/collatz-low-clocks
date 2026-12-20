import Mathlib

/-! Local contraction of the number of unpaid binary cylinders.
A state may carry a buyer, a priced wallet and a graph, or just the
residue and the modulus. The number of additional splits before the
next checkpoint may depend on the state. -/
namespace CollatzConjecture.RayLocalContraction
variable {S : Type} (child : S → Bool → S) (paid : S → Bool)

/-- Count open descendants, pruning an entire subtree on a paid comparison. -/
def live : ℕ → S → ℕ
  | 0, s => if paid s then 0 else 1
  | d+1, s => if paid s then 0 else
    live d (child s false) + live d (child s true)

/-- The guard is required only at descendants reached before payment. -/
def atLevel (guard : S → Prop) : ℕ → S → Prop
  | 0, s => guard s
  | d+1, s => paid s = false → ∀ b, atLevel guard d (child s b)

variable {child paid} {guard goal : S → Prop}
variable (base : ∀ s, paid s = true → goal s)
    (combine : ∀ s, goal (child s false) → goal (child s true) → goal s)

include base combine in
theorem zero (d : ℕ) (s : S) (empty : live child paid d s = 0) : goal s := by
  induction d generalizing s with
  | zero =>
    cases e : paid s with
    | false => simp [live,e] at empty
    | true => exact base s e
  | succ d ih =>
    cases e : paid s with
    | true => exact base s e
    | false =>
      simp only [live,e,Bool.false_eq_true,ite_false] at empty
      exact combine s (ih _ (by omega)) (ih _ (by omega))

include base combine in
theorem block {h m : ℕ} (ih : ∀ s, guard s → live child paid h s ≤ m → goal s)
    (k : ℕ) (s : S) (tag : atLevel child paid guard k s)
    (total : live child paid (k+h) s ≤ m) : goal s := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_add] at total
    exact ih s tag total
  | succ k recHyp =>
    cases e : paid s with
    | true => exact base s e
    | false =>
      rw [Nat.succ_add] at total
      simp only [live,e,Bool.false_eq_true,ite_false] at total
      exact combine s (recHyp _ (tag e false) (by omega)) (recHyp _ (tag e true) (by omega))

/- A strictly decreasing lookahead count at checkpoints suffices.
There is no assumption that the search terminates. -/
include base combine in
theorem adaptive (h : ℕ)
    (drop : ∀ s, guard s → 0 < live child paid h s →
      ∃ k, atLevel child paid guard k s ∧ live child paid (k+h) s < live child paid h s)
    (s : S) (tag : guard s) : goal s := by
  suffices aux : ∀ m t, guard t → live child paid h t ≤ m → goal t from
    aux _ s tag le_rfl
  intro m
  induction m with
  | zero =>
    intro t _ le
    exact zero base combine h t (by omega)
  | succ m ih =>
    intro t ok le
    by_cases he : live child paid h t = 0
    · exact zero base combine h t he
    obtain ⟨k,g,l⟩ := drop t ok (by omega)
    exact block base combine ih k t g (by omega)

/-- A uniform block inequality lifts through any number of initial splits. -/
theorem lift {a b h j : ℕ} (bound : ∀ s, guard s →
    a * live child paid j s ≤ b * live child paid h s)
    (k : ℕ) (s : S) (tag : atLevel child paid guard k s) :
    a * live child paid (k+j) s ≤ b * live child paid (k+h) s := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_add,Nat.zero_add]
    exact bound s tag
  | succ k ih =>
    rw [Nat.succ_add,Nat.succ_add]
    cases e : paid s with
    | true => simp [live,e]
    | false =>
      simp only [live,e,Bool.false_eq_true,ite_false,Nat.mul_add]
      exact Nat.add_le_add (ih _ (tag e false)) (ih _ (tag e true))

/-- At a grid of stride k it suffices to compare only h and k+h. -/
theorem geometric {a b h k : ℕ}
    (next : ∀ s, guard s → atLevel child paid guard k s)
    (bound : ∀ s, guard s →
      a * live child paid (k+h) s ≤ b * live child paid h s)
    (n : ℕ) (s : S) (tag : guard s) :
    a^n * live child paid (n*k+h) s ≤ b^n * live child paid h s := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
    have l := lift ih k s (next s tag)
    rw [Nat.succ_mul,show n*k+k+h=k+(n*k+h) by omega,pow_succ',pow_succ]
    calc
      _ = a * (a^n * live child paid (k+(n*k+h)) s) := by rw [Nat.mul_assoc]
      _ ≤ a * (b^n * live child paid (k+h) s) := Nat.mul_le_mul_left a l
      _ = b^n * (a * live child paid (k+h) s) := by rw [Nat.mul_left_comm]
      _ ≤ b^n * (b * live child paid h s) := Nat.mul_le_mul_left _ (bound s tag)
      _ = _ := by rw [Nat.mul_assoc]

abbrev Cell := ℕ × ℕ
def split (s : Cell) (b : Bool) : Cell :=
  (s.1 + (if b then s.2 else 0), 2*s.2)
def onCell (Q : ℕ → Prop) (s : Cell) := ∀ z, Q (s.1+s.2*z)

theorem halves (Q : ℕ → Prop) (s : Cell)
    (left : onCell Q (split s false)) (right : onCell Q (split s true)) : onCell Q s := by
  intro z
  rcases Nat.even_or_odd z with ⟨w,hw⟩|⟨w,hw⟩
  · have eq : s.1+s.2*z=(split s false).1+(split s false).2*w := by
      rw [hw];simp [split];ring
    rw [eq];exact left w
  · have eq : s.1+s.2*z=(split s true).1+(split s true).2*w := by
      rw [hw];simp [split];ring
    rw [eq];exact right w

/-- Set Q t to the desired lower-rank implication at the physical buyer B(t). -/
theorem seven {test : Cell → Bool} {G : Cell → Prop} {Q : ℕ → Prop}
    (root : G (0,1)) (valid : ∀ s, test s = true → onCell Q s)
    (grid : ∀ s, G s → atLevel split test G 7 s)
    (rate : ∀ s, G s → 17 * live split test 25 s ≤ 13 * live split test 18 s) :
    ∀ t, Q t := by
  have c : onCell Q (0,1) := by
    apply adaptive valid (halves Q) 18 _ _ root
    intro s tag pos
    have le := rate s tag
    exact ⟨7,grid s tag,by norm_num;omega⟩
  simpa [onCell] using c

def gridCell (s : Cell) := s.1 < s.2 ∧ ∃ m : ℕ, s.2 = 128^m

theorem reach {test : Cell → Bool} (s : Cell) (tag : gridCell s) :
    atLevel split test gridCell 7 s := by
  have aux : ∀ k : ℕ, ∀ t : Cell, t.1 < t.2 → 2^k*t.2 = 128*s.2 →
      atLevel split test gridCell k t := by
    intro k
    induction k with
    | zero =>
      intro t lt e
      obtain ⟨m,hm⟩ := tag.2
      refine ⟨lt,m+1,?_⟩
      rw [pow_zero,one_mul,hm] at e
      exact e.trans (pow_succ' 128 m).symm
    | succ k ih =>
      intro t lt e
      apply (show (test t = false → ∀ b, atLevel split test gridCell k (split t b)) →
        atLevel split test gridCell (k+1) t from id)
      intro _ b
      apply ih
      · cases b <;> simp [split] <;> omega
      · change 2^k*(2*t.2) = _
        rw [← Nat.mul_assoc,← pow_succ]
        exact e
  exact aux 7 s tag.1 rfl

theorem live_le (n : ℕ) (s : S) : live child paid n s ≤ 2^n := by
  induction n generalizing s with
  | zero => simp [live];split <;> decide
  | succ n ih =>
    rw [live,pow_succ]
    split
    · exact Nat.zero_le _
    · have a := ih (child s false)
      have b := ih (child s true)
      omega

/-- A numerical horizon, conditional only on the stated local comparisons.
A payment theorem is also needed to derive the mathematical conclusion. -/
theorem horizon {test : Cell → Bool}
    (rate : ∀ s, gridCell s → 17 * live split test 25 s ≤ 13 * live split test 18 s) :
    live split test 347 (0,1) = 0 := by
  have h := geometric (k:=7) (h:=18) reach rate 47 (0,1) ⟨by decide,0,rfl⟩
  have cap := live_le (child:=split) (paid:=test) 18 (0,1)
  have small : 13^47 * 2^18 < (17:ℕ)^47 := by decide +kernel
  have lt := lt_of_le_of_lt (h.trans (Nat.mul_le_mul_left _ cap)) small
  change 17^47 * live split test 347 (0,1) < (17:ℕ)^47 at lt
  by_contra ne
  have lo : 1 ≤ live split test 347 (0,1) := Nat.one_le_iff_ne_zero.mpr ne
  exact lt.not_ge (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (17^47) lo)

#print axioms horizon
#print axioms adaptive
#print axioms geometric
#print axioms seven
end CollatzConjecture.RayLocalContraction
