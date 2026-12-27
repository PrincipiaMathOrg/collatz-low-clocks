import Collatz.Community.Ledger.CatalanDimerPartner

/-!
Single-file replay for the Principia runner. The local ledger imports
PowerShortTree and PowerShortBoundary. Here the elementary affine
identities and first-failure restriction are proved directly to avoid
rebuilding their entire dependency chain. The certificate data and
the walk checker are identical.
-/
namespace CollatzConjecture.CatalanMiddleBase
open Function

set_option maxHeartbeats 5000000
variable {P : ℕ → Prop} {n m a b : ℕ}

abbrev Inv (P : ℕ → Prop) := ∀ n, P n ↔ P (shortcutStep n)

structure First (P : ℕ → Prop) (m : ℕ) : Prop where
  high : 1 < m
  missing : ¬ P m
  earlier : ∀ y, 0 < y → y < m → P y

theorem halves (inv : Inv P) (x : ℕ) : P (2*x) ↔ P x := by
  have h := inv (2*x)
  rwa [shortcutStep, ite_eq_left (show Even (2*x) from ⟨x, by omega⟩),
    show 2*x/2=x by omega] at h

theorem turn {x y : ℕ} (inv : Inv P)
    (o : x%2=1) (s : 3*x+1=2*y) : P x ↔ P y := by
  have h := inv x
  rwa [shortcutStep, ite_eq_right (show ¬ Even x by rw [Nat.even_iff]; omega),
    show (3*x+1)/2=y by omega] at h

def val (a b j : ℕ) := a*j+b

theorem odd (r : a%2=0) (s : b%2=1) (j : ℕ) : val a b j%2=1 := by
  unfold val
  rw [Nat.add_mod,Nat.mul_mod,r,s]
  simp

theorem same (a b c d n k h j : ℕ) (l : n*a=k*c) (r : n*b+h=k*d) :
    n*val a b j+h=k*val c d j := by
  unfold val
  rw [mul_add,mul_add,←mul_assoc,l,add_assoc,r,mul_assoc]

theorem first (one : P 1) (pos : 0<n) (miss : ¬P n) :
    ∃ m ≤ n, First P m := by
  classical
  have e : ∃ i, 0 < i ∧ ¬P i := ⟨n,pos,miss⟩
  obtain ⟨a,b⟩:=Nat.find_spec e
  refine ⟨Nat.find e,Nat.find_min' e ⟨pos,miss⟩,?_,b,?_⟩
  · by_contra! h
    rw [show Nat.find e=1 by omega] at b
    exact b one
  intro y p l
  by_contra d
  exact Nat.find_min e l ⟨p,d⟩

structure Missing (P : ℕ → Prop) (v : ℕ) : Prop where
  odd : v%2=1
  start : P v
  middle : ¬P (6*v+1)
  last : P (3*v)

def Complete (P : ℕ → Prop) :=
  ∀ v, v%2=1 → P v → P (3*v) → P (6*v+1)

theorem rows (i : Inv P) (h : First P m) :
    m%24=7 ∨ m%24=15 ∨ m%96=27 ∨ m%96=91 := by
  have big := h.high
  have o : m%2=1 := by
    by_contra q
    have a := h.earlier (m/2) (by omega) (by omega)
    apply h.missing
    rw [show m=2*(m/2) by omega]
    exact (halves i _).mpr a
  have k : m%4=3 := by
    by_contra q
    have a := h.earlier ((3*m+1)/4) (by omega) (by omega)
    exact h.missing ((turn i (y:=2*((3*m+1)/4)) o (by omega)).mpr
      ((halves i _).mpr a))
  have f : m%3 ≠ 2 := by
    intro q
    have a := h.earlier ((2*m-1)/3) (by omega) (by omega)
    exact h.missing ((turn i (x:=(2*m-1)/3) (y:=m) (by omega) (by omega)).mp a)
  by_cases r : m%8=7
  · omega
  let z := (9*m+5)/8
  have e : 8*z=9*m+5 := by unfold z; omega
  have nz : ¬P z := by
    intro ok
    have a := (halves i _).mpr ok
    have b := (turn i (x:=(3*m+1)/2) (y:=2*z) (by omega) (by omega)).mpr a
    exact h.missing ((turn i o (by omega)).mpr b)
  have oddz : z%2=1 := by
    by_contra q
    have a := h.earlier (z/2) (by omega) (by omega)
    apply nz
    rw [show z=2*(z/2) by omega]
    exact (halves i _).mpr a
  have tz : z%4=3 := by
    by_contra q
    have a := h.earlier ((3*z+1)/4) (by omega) (by omega)
    exact nz ((turn i (y:=2*((3*z+1)/4)) oddz (by omega)).mpr
      ((halves i _).mpr a))
  omega

def Good (K : Prop → Prop) (x : ℕ) := K (HasBoundedOrbit x) → ReachesOne x

theorem inv (K : Prop → Prop) : Inv (Good K) := by
  intro x
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate 1 x
  change collatzStep^[i] x = shortcutStep x at hi
  rw [←hi]
  have h : HasBoundedOrbit (collatzStep^[i] x) = HasBoundedOrbit x :=
    propext (hasBoundedOrbit_iterate_iff x i)
  unfold Good
  rw [h,reachesOne_iff_iterate]

theorem one (K : Prop → Prop) : Good K 1 := fun _ => ⟨0,rfl⟩

end CollatzConjecture.CatalanMiddleBase

/-!
# One residue for the missing middle

A walk propagates failure from n to n/3 only at n = 54t+39. In the
success direction this uses 18t+13 to pay for 54t+39. Every t used in
the walk has an explicit bound in terms of the input. The step is a
hypothesis of the checker, not an orbit identity.

Based on the affine-checker proof of PowerShortTree. The five moves
have a single continuation. No search code enters this proof.
-/
namespace CollatzConjecture.CatalanMiddleWalk

open CatalanMiddleBase

set_option maxHeartbeats 6000000
set_option maxRecDepth 65000

inductive Move where
  | H | O | I | E | D

def License (P : ℕ → Prop) (m : ℕ) : Prop :=
  ∀ t : ℕ, t ≤ 102*m → P (18*t+13) → P (54*t+39)

def check (A B : ℕ) : List Move → ℕ → ℕ → Bool
  | [], a, b => decide (a ≤ A ∧ 0 < b ∧ b < B)
  | .E :: p, a, b => check A B p (2*a) (2*b)
  | .H :: p, a, b => decide (a%2=0 ∧ b%2=0) && check A B p (a/2) (b/2)
  | .O :: p, a, b => decide (a%2=0 ∧ b%2=1) && check A B p (3*a/2) ((3*b+1)/2)
  | .I :: p, a, b => decide (a%3=0 ∧ b%3=2) && check A B p (2*a/3) ((2*b-1)/3)
  | .D :: p, a, b =>
    let u := a/54
    let v := b/54
    decide (a=54*u ∧ b=54*v+39 ∧ u ≤ 102*A ∧ v ≤ 102*B) &&
      check A B p (18*u) (18*v+13)

variable {A B a b u v j : ℕ} {P : ℕ → Prop}

theorem call (l : License P (val A B j)) (e : u ≤ 102*A) (f : v ≤ 102*B)
    (p : P (val (18*u) (18*v+13) j)) : P (val (54*u) (54*v+39) j) := by
  have bound : val u v j ≤ 102 * val A B j := by
    unfold val
    rw [mul_add, ← mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right j e) f
  rw [show val (18*u) (18*v+13) j = 18*val u v j+13 by unfold val; ring] at p
  rw [show val (54*u) (54*v+39) j = 54*val u v j+39 by unfold val; ring]
  exact l _ bound p

theorem sound (p : List Move) (i : Inv P) (f : First P (val A B j))
    (l : License P (val A B j)) (h : check A B p a b = true) : P (val a b j) := by
  induction p generalizing a b with
  | nil =>
    simp only [check, decide_eq_true_eq] at h
    exact f.earlier _ (by unfold val; omega)
      (Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right j h.1) h.2.2)
  | cons t p ih =>
    cases t with
    | E =>
      rw [check] at h
      have w := ih h
      rw [show val (2*a) (2*b) j = 2*val a b j by unfold val; ring] at w
      exact (halves i _).mp w
    | H =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      have e := same a b (a/2) (b/2) 1 2 0 j (by omega) (by omega)
      simp only [one_mul, add_zero] at e
      rw [e]
      exact (halves i _).mpr (ih h.2)
    | O =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      have e := same a b (3*a/2) ((3*b+1)/2) 3 2 1 j (by omega) (by omega)
      exact (turn i (odd h.1.1 h.1.2 j) e).mpr (ih h.2)
    | I =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      have e := same (2*a/3) ((2*b-1)/3) a b 3 2 1 j (by omega) (by omega)
      exact (turn i (odd (by omega) (by omega) j) e).mp (ih h.2)
    | D =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨ea, eb, e, g⟩, ok⟩ := h
      have w := call l e g (ih ok)
      rwa [← ea, ← eb] at w

def Solves (A B : ℕ) : Prop :=
  ∀ P : ℕ → Prop, Inv P → ∀ j, First P (val A B j) → License P (val A B j) → False

theorem leaf (p : List Move) (h : check A B p A B = true) : Solves A B :=
  fun _ i _ f l => f.missing (sound p i f l h)

theorem split (x : Solves (3*A) B) (y : Solves (3*A) (A+B))
    (z : Solves (3*A) (2*A+B)) : Solves A B := by
  intro P i j
  obtain ⟨t, h⟩ : ∃ t, j=3*t ∨ j=3*t+1 ∨ j=3*t+2 := ⟨j/3, by omega⟩
  rcases h with rfl | rfl | rfl
  · rw [show val A B (3*t) = val (3*A) B t by unfold val; ring]
    exact x P i t
  · rw [show val A B (3*t+1) = val (3*A) (A+B) t by unfold val; ring]
    exact y P i t
  rw [show val A B (3*t+2) = val (3*A) (2*A+B) t by unfold val; ring]
  exact z P i t

#print axioms call
#print axioms sound
#print axioms leaf
#print axioms split

end CollatzConjecture.CatalanMiddleWalk

/-!
# All four rows of the one-class certificate

Generated by catalan_middle_lean.py after integer replay.
Each leaf evaluates in the kernel. Each internal node covers
the three residues of the next unused trit.
-/
namespace CollatzConjecture.CatalanMiddleData
open CatalanMiddleWalk (Solves leaf)
set_option maxHeartbeats 15000000
set_option maxRecDepth 65000

namespace Row7

private theorem w5_0 : Solves 5832 7 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .O,
      .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .H,
      .H, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .E, .I, .I, .D, .O,
      .H, .O, .O, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .E,
      .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w5_81 : Solves 5832 1951 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .H,
      .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D,
      .O, .O, .O, .H, .O, .O, .H, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .I, .E,
      .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_162 : Solves 17496 3895 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .H, .H, .H, .O, .H, .O, .O, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .E, .I, .I,
      .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_405 : Solves 17496 9727 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .H, .O, .O, .H,
      .O, .H, .H, .I, .D, .E, .I, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .I,
      .I]
    (by decide +kernel)

private theorem w6_648 : Solves 17496 15559 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H,
      .H, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w5_162 : Solves 5832 3895 :=
  CatalanMiddleWalk.split w6_162 w6_405 w6_648

private theorem w4_0 : Solves 1944 7 :=
  CatalanMiddleWalk.split w5_0 w5_81 w5_162

private theorem w5_27 : Solves 5832 655 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .O, .H, .H,
      .H, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O,
      .H, .O, .H, .H, .O, .H, .H, .I, .E, .I, .E, .E, .E, .E, .E, .I, .D, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .H, .H, .O, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_108 : Solves 17496 2599 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_351 : Solves 17496 8431 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H,
      .H, .O, .H, .H, .H, .O, .H, .O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .O,
      .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_594 : Solves 17496 14263 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .O, .H, .H, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .E, .I, .I, .E, .E, .E, .I, .E, .I, .I,
      .I, .D, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_108 : Solves 5832 2599 :=
  CatalanMiddleWalk.split w6_108 w6_351 w6_594

private theorem w5_189 : Solves 5832 4543 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .O, .H, .O, .H, .O, .H, .H,
      .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w4_27 : Solves 1944 655 :=
  CatalanMiddleWalk.split w5_27 w5_108 w5_189

private theorem w5_54 : Solves 5832 1303 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H,
      .H]
    (by decide +kernel)

private theorem w6_135 : Solves 17496 3247 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O,
      .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w6_378 : Solves 17496 9079 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_621 : Solves 17496 14911 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I,
      .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H,
      .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w5_135 : Solves 5832 3247 :=
  CatalanMiddleWalk.split w6_135 w6_378 w6_621

private theorem w5_216 : Solves 5832 5191 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w4_54 : Solves 1944 1303 :=
  CatalanMiddleWalk.split w5_54 w5_135 w5_216

private theorem w3_0 : Solves 648 7 :=
  CatalanMiddleWalk.split w4_0 w4_27 w4_54

private theorem w4_9 : Solves 1944 223 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w4_36 : Solves 1944 871 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_63 : Solves 5832 1519 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_144 : Solves 5832 3463 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E,
      .I, .E, .E, .E, .I, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I,
      .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .H, .O, .H, .H, .H,
      .H, .H]
    (by decide +kernel)

private theorem w5_225 : Solves 5832 5407 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E,
      .I, .E, .I, .D, .E, .I, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem w4_63 : Solves 1944 1519 :=
  CatalanMiddleWalk.split w5_63 w5_144 w5_225

private theorem w3_9 : Solves 648 223 :=
  CatalanMiddleWalk.split w4_9 w4_36 w4_63

private theorem w3_18 : Solves 648 439 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w2_0 : Solves 216 7 :=
  CatalanMiddleWalk.split w3_0 w3_9 w3_18

private theorem w4_3 : Solves 1944 79 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E,
      .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E,
      .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .E, .E, .I, .E, .E, .I, .D,
      .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .E,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .E, .I, .D,
      .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_30 : Solves 17496 727 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I,
      .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .E,
      .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .O, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O,
      .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .E, .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .H, .O,
      .O, .H, .O, .O, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I,
      .D, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_273 : Solves 17496 6559 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H,
      .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_516 : Solves 17496 12391 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .O, .H, .H, .H, .H,
      .H, .H, .I]
    (by decide +kernel)

private theorem w5_30 : Solves 5832 727 :=
  CatalanMiddleWalk.split w6_30 w6_273 w6_516

private theorem w6_111 : Solves 17496 2671 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .O, .O, .O, .O,
      .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .I, .E, .I, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O,
      .O, .O, .O, .H, .O, .H, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .E,
      .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_354 : Solves 17496 8503 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E,
      .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .O, .O, .H, .O, .O, .O, .O, .O, .E,
      .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_597 : Solves 17496 14335 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .D, .E, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w5_111 : Solves 5832 2671 :=
  CatalanMiddleWalk.split w6_111 w6_354 w6_597

private theorem w5_192 : Solves 5832 4615 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E,
      .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .O, .O, .H, .H, .O, .E, .E,
      .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .O, .H,
      .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O,
      .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E,
      .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .O, .O, .O, .O, .O,
      .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem w4_30 : Solves 1944 727 :=
  CatalanMiddleWalk.split w5_30 w5_111 w5_192

private theorem w5_57 : Solves 5832 1375 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w5_138 : Solves 5832 3319 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E,
      .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .O, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .E,
      .E, .I, .I, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_219 : Solves 5832 5263 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H,
      .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .O, .H,
      .O, .H, .H, .O, .H, .H, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .H, .O,
      .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_57 : Solves 1944 1375 :=
  CatalanMiddleWalk.split w5_57 w5_138 w5_219

private theorem w3_3 : Solves 648 79 :=
  CatalanMiddleWalk.split w4_3 w4_30 w4_57

private theorem w4_12 : Solves 1944 295 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .O, .H,
      .H, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .O,
      .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H,
      .H, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w4_39 : Solves 1944 943 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .O,
      .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O,
      .H, .H, .H, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .O, .H, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .E, .I,
      .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_66 : Solves 5832 1591 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .H, .H, .O, .O, .H, .O, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E,
      .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H]
    (by decide +kernel)

private theorem w5_147 : Solves 5832 3535 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .O,
      .H, .O, .E, .E, .I, .E, .E, .I, .D, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_228 : Solves 5832 5479 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .O,
      .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I,
      .D, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H,
      .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_66 : Solves 1944 1591 :=
  CatalanMiddleWalk.split w5_66 w5_147 w5_228

private theorem w3_12 : Solves 648 295 :=
  CatalanMiddleWalk.split w4_12 w4_39 w4_66

private theorem w5_21 : Solves 5832 511 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .O, .H, .O, .H, .O,
      .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E,
      .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E, .I, .E,
      .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_102 : Solves 5832 2455 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .O, .H, .H, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I,
      .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E,
      .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_183 : Solves 17496 4399 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .I, .D]
    (by decide +kernel)

private theorem w6_426 : Solves 17496 10231 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O,
      .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_669 : Solves 17496 16063 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .E, .I, .I, .I, .D, .O, .H, .H, .I,
      .D, .O, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_183 : Solves 5832 4399 :=
  CatalanMiddleWalk.split w6_183 w6_426 w6_669

private theorem w4_21 : Solves 1944 511 :=
  CatalanMiddleWalk.split w5_21 w5_102 w5_183

private theorem w6_48 : Solves 17496 1159 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .O, .O,
      .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_291 : Solves 17496 6991 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .O, .H, .O, .H, .H, .O, .H, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .E,
      .I, .D, .O, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D, .O,
      .E, .E, .I, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w6_534 : Solves 17496 12823 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w5_48 : Solves 5832 1159 :=
  CatalanMiddleWalk.split w6_48 w6_291 w6_534

private theorem w5_129 : Solves 5832 3103 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .O,
      .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O,
      .O, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_210 : Solves 52488 5047 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O,
      .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .E, .I, .I, .I, .I, .I, .E, .I,
      .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w7_939 : Solves 52488 22543 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H]
    (by decide +kernel)

private theorem w7_1668 : Solves 52488 40039 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O,
      .H, .H, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w6_210 : Solves 17496 5047 :=
  CatalanMiddleWalk.split w7_210 w7_939 w7_1668

private theorem w6_453 : Solves 17496 10879 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w6_696 : Solves 17496 16711 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E,
      .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .D, .O, .H,
      .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w5_210 : Solves 5832 5047 :=
  CatalanMiddleWalk.split w6_210 w6_453 w6_696

private theorem w4_48 : Solves 1944 1159 :=
  CatalanMiddleWalk.split w5_48 w5_129 w5_210

private theorem w5_75 : Solves 5832 1807 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .E, .E, .E,
      .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .O, .E,
      .E, .I, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .H, .O, .H, .O,
      .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .O, .H, .O, .H,
      .H, .H, .O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E,
      .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .E, .E, .I, .I, .E, .I,
      .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_156 : Solves 5832 3751 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .H,
      .O, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .I, .D, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_237 : Solves 5832 5695 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w4_75 : Solves 1944 1807 :=
  CatalanMiddleWalk.split w5_75 w5_156 w5_237

private theorem w3_21 : Solves 648 511 :=
  CatalanMiddleWalk.split w4_21 w4_48 w4_75

private theorem w2_3 : Solves 216 79 :=
  CatalanMiddleWalk.split w3_3 w3_12 w3_21

private theorem w3_6 : Solves 648 151 :=
  leaf
    [.E, .I, .D]
    (by decide +kernel)

private theorem w5_15 : Solves 5832 367 :=
  leaf
    [.E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E,
      .E, .I, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .O, .O, .O,
      .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w5_96 : Solves 5832 2311 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I,
      .E, .I, .D, .O, .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .E,
      .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E,
      .E, .I, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_177 : Solves 5832 4255 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .I, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H,
      .O, .H, .H, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .H, .O, .H, .O, .H, .O, .H, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O,
      .E, .E, .I, .E, .E, .I, .D, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .H, .O, .H, .H,
      .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_15 : Solves 1944 367 :=
  CatalanMiddleWalk.split w5_15 w5_96 w5_177

private theorem w6_42 : Solves 17496 1015 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E,
      .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .E,
      .E, .I, .D, .E, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_285 : Solves 17496 6847 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w6_528 : Solves 17496 12679 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .O, .E, .E,
      .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O, .O, .H, .O, .O, .H, .H, .H,
      .H, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .O,
      .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_42 : Solves 5832 1015 :=
  CatalanMiddleWalk.split w6_42 w6_285 w6_528

private theorem w6_123 : Solves 17496 2959 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H,
      .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .D, .O, .H,
      .H, .H]
    (by decide +kernel)

private theorem w6_366 : Solves 17496 8791 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .O, .E, .E,
      .I, .E, .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .O, .O, .H, .O, .O, .O, .H, .H, .I, .E,
      .I, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .O, .H,
      .H, .H, .H, .H, .O, .H, .H, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .E,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I,
      .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_609 : Solves 17496 14623 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H,
      .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w5_123 : Solves 5832 2959 :=
  CatalanMiddleWalk.split w6_123 w6_366 w6_609

private theorem w5_204 : Solves 5832 4903 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E,
      .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .E,
      .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w4_42 : Solves 1944 1015 :=
  CatalanMiddleWalk.split w5_42 w5_123 w5_204

private theorem w6_69 : Solves 17496 1663 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_312 : Solves 17496 7495 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .O,
      .H, .H, .O, .O, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_555 : Solves 17496 13327 :=
  leaf
    [.E, .E, .E, .I, .E, .I, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w5_69 : Solves 5832 1663 :=
  CatalanMiddleWalk.split w6_69 w6_312 w6_555

private theorem w5_150 : Solves 5832 3607 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_231 : Solves 17496 5551 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O,
      .H, .H, .H, .O, .O, .H, .O, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I,
      .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_474 : Solves 17496 11383 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H,
      .H, .H, .H, .O, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .E,
      .E, .I, .D, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .H, .O, .H, .H, .O, .H, .H, .I, .E,
      .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem w6_717 : Solves 17496 17215 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .I, .E, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .E, .E,
      .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H,
      .I, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_231 : Solves 5832 5551 :=
  CatalanMiddleWalk.split w6_231 w6_474 w6_717

private theorem w4_69 : Solves 1944 1663 :=
  CatalanMiddleWalk.split w5_69 w5_150 w5_231

private theorem w3_15 : Solves 648 367 :=
  CatalanMiddleWalk.split w4_15 w4_42 w4_69

private theorem w4_24 : Solves 1944 583 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .I, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .H,
      .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H,
      .H, .H, .O, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .E, .E, .I, .I,
      .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .O, .O,
      .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H,
      .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_51 : Solves 1944 1231 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .I, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .H,
      .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H,
      .H, .H, .O, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .E, .I, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_78 : Solves 1944 1879 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H]
    (by decide +kernel)

private theorem w3_24 : Solves 648 583 :=
  CatalanMiddleWalk.split w4_24 w4_51 w4_78

private theorem w2_6 : Solves 216 151 :=
  CatalanMiddleWalk.split w3_6 w3_15 w3_24

private theorem w1_0 : Solves 72 7 :=
  CatalanMiddleWalk.split w2_0 w2_3 w2_6

private theorem w1_1 : Solves 72 31 :=
  leaf
    [.E, .I, .I]
    (by decide +kernel)

private theorem w3_2 : Solves 648 55 :=
  leaf
    [.O, .E, .E, .I, .I, .D]
    (by decide +kernel)

private theorem w4_11 : Solves 1944 271 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O,
      .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .E, .I, .I, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I,
      .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I,
      .D, .O, .H, .H, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_38 : Solves 1944 919 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .H, .O, .E, .E,
      .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O,
      .O, .O, .H, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H,
      .H, .I, .D, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .H, .H, .H, .O, .E, .E, .I, .D, .O, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E,
      .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_65 : Solves 5832 1567 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H,
      .O, .H, .O, .H, .O, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H,
      .H, .O, .H, .O, .H, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H,
      .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H,
      .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .O, .E,
      .E, .I, .D, .O, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_146 : Solves 5832 3511 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .H,
      .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E,
      .E, .I, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .O,
      .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .O, .H, .O, .H, .H,
      .H, .H, .I]
    (by decide +kernel)

private theorem w5_227 : Solves 5832 5455 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O,
      .H, .H, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .H, .O, .H, .H, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O,
      .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .O,
      .H, .O, .H, .H, .H, .H, .O, .H, .H, .I, .E, .I, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_65 : Solves 1944 1567 :=
  CatalanMiddleWalk.split w5_65 w5_146 w5_227

private theorem w3_11 : Solves 648 271 :=
  CatalanMiddleWalk.split w4_11 w4_38 w4_65

private theorem w5_20 : Solves 5832 487 :=
  leaf
    [.E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H]
    (by decide +kernel)

private theorem w5_101 : Solves 5832 2431 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H, .H,
      .I]
    (by decide +kernel)

private theorem w5_182 : Solves 5832 4375 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .H, .O, .O,
      .H, .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E,
      .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_20 : Solves 1944 487 :=
  CatalanMiddleWalk.split w5_20 w5_101 w5_182

private theorem w4_47 : Solves 1944 1135 :=
  leaf
    [.E, .E, .E, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w5_74 : Solves 5832 1783 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .O, .H,
      .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E,
      .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w5_155 : Solves 5832 3727 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I,
      .E, .E, .I, .D, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H,
      .H, .H, .H, .I, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O,
      .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_236 : Solves 5832 5671 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .O, .H,
      .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O,
      .O, .H, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w4_74 : Solves 1944 1783 :=
  CatalanMiddleWalk.split w5_74 w5_155 w5_236

private theorem w3_20 : Solves 648 487 :=
  CatalanMiddleWalk.split w4_20 w4_47 w4_74

private theorem w2_2 : Solves 216 55 :=
  CatalanMiddleWalk.split w3_2 w3_11 w3_20

private theorem w4_5 : Solves 1944 127 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H,
      .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O,
      .H, .H, .H, .O, .O, .H, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w4_32 : Solves 1944 775 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H,
      .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w5_59 : Solves 5832 1423 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .O, .H, .O,
      .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O,
      .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_140 : Solves 52488 3367 :=
  leaf
    [.E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w7_869 : Solves 52488 20863 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I,
      .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1598 : Solves 52488 38359 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H,
      .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_140 : Solves 17496 3367 :=
  CatalanMiddleWalk.split w7_140 w7_869 w7_1598

private theorem w6_383 : Solves 17496 9199 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D,
      .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_626 : Solves 17496 15031 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O,
      .H, .H, .O, .H, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w5_140 : Solves 5832 3367 :=
  CatalanMiddleWalk.split w6_140 w6_383 w6_626

private theorem w6_221 : Solves 17496 5311 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H,
      .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .H, .O, .O, .H, .O, .H, .O, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I,
      .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I,
      .I, .D]
    (by decide +kernel)

private theorem w6_464 : Solves 17496 11143 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H,
      .H, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_707 : Solves 17496 16975 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .O, .O, .O, .O, .O, .H, .O, .E, .E,
      .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_221 : Solves 5832 5311 :=
  CatalanMiddleWalk.split w6_221 w6_464 w6_707

private theorem w4_59 : Solves 1944 1423 :=
  CatalanMiddleWalk.split w5_59 w5_140 w5_221

private theorem w3_5 : Solves 648 127 :=
  CatalanMiddleWalk.split w4_5 w4_32 w4_59

private theorem w5_14 : Solves 5832 343 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O,
      .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O,
      .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .E,
      .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_95 : Solves 5832 2287 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .E, .I,
      .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D,
      .O, .O, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w5_176 : Solves 5832 4231 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_14 : Solves 1944 343 :=
  CatalanMiddleWalk.split w5_14 w5_95 w5_176

private theorem w5_41 : Solves 5832 991 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .E, .E, .I,
      .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w5_122 : Solves 5832 2935 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I,
      .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_203 : Solves 5832 4879 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w4_41 : Solves 1944 991 :=
  CatalanMiddleWalk.split w5_41 w5_122 w5_203

private theorem w4_68 : Solves 1944 1639 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H,
      .H, .O, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I,
      .D, .O, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .D]
    (by decide +kernel)

private theorem w3_14 : Solves 648 343 :=
  CatalanMiddleWalk.split w4_14 w4_41 w4_68

private theorem w4_23 : Solves 1944 559 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w4_50 : Solves 1944 1207 :=
  leaf
    [.E, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w5_77 : Solves 5832 1855 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .O, .H, .O, .E, .E,
      .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E,
      .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w5_158 : Solves 5832 3799 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O,
      .H, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w5_239 : Solves 5832 5743 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H,
      .H, .I, .D]
    (by decide +kernel)

private theorem w4_77 : Solves 1944 1855 :=
  CatalanMiddleWalk.split w5_77 w5_158 w5_239

private theorem w3_23 : Solves 648 559 :=
  CatalanMiddleWalk.split w4_23 w4_50 w4_77

private theorem w2_5 : Solves 216 127 :=
  CatalanMiddleWalk.split w3_5 w3_14 w3_23

private theorem w4_8 : Solves 1944 199 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I,
      .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .I,
      .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_35 : Solves 5832 847 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H,
      .H, .I, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_116 : Solves 5832 2791 :=
  leaf
    [.E, .I, .E, .I, .I, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w5_197 : Solves 5832 4735 :=
  leaf
    [.E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .O, .E,
      .E, .I, .I, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w4_35 : Solves 1944 847 :=
  CatalanMiddleWalk.split w5_35 w5_116 w5_197

private theorem w4_62 : Solves 1944 1495 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w3_8 : Solves 648 199 :=
  CatalanMiddleWalk.split w4_8 w4_35 w4_62

private theorem w3_17 : Solves 648 415 :=
  leaf
    [.E, .I, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w5_26 : Solves 5832 631 :=
  leaf
    [.E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E,
      .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .H, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_107 : Solves 5832 2575 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_188 : Solves 5832 4519 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .O, .H, .O,
      .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .H, .O, .H,
      .H, .H]
    (by decide +kernel)

private theorem w4_26 : Solves 1944 631 :=
  CatalanMiddleWalk.split w5_26 w5_107 w5_188

private theorem w4_53 : Solves 1944 1279 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I,
      .D, .O, .O, .O, .H, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .D,
      .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .O, .O, .H, .O, .O, .O, .O, .O, .E, .E,
      .E, .E, .I, .E, .I, .D, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem w5_80 : Solves 5832 1927 :=
  leaf
    [.E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .H, .O, .H, .H,
      .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .E, .E, .I,
      .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I,
      .I, .E, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .D,
      .O, .O, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I,
      .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .O, .O, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w5_161 : Solves 5832 3871 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E,
      .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I,
      .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_242 : Solves 17496 5815 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I,
      .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .I, .E, .E, .E, .I, .E, .I,
      .E, .E, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .O, .H, .H, .H, .H, .H, .O,
      .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_485 : Solves 17496 11647 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_728 : Solves 17496 17479 :=
  leaf
    [.E, .E, .E, .I, .I, .I, .E, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w5_242 : Solves 5832 5815 :=
  CatalanMiddleWalk.split w6_242 w6_485 w6_728

private theorem w4_80 : Solves 1944 1927 :=
  CatalanMiddleWalk.split w5_80 w5_161 w5_242

private theorem w3_26 : Solves 648 631 :=
  CatalanMiddleWalk.split w4_26 w4_53 w4_80

private theorem w2_8 : Solves 216 199 :=
  CatalanMiddleWalk.split w3_8 w3_17 w3_26

private theorem w1_2 : Solves 72 55 :=
  CatalanMiddleWalk.split w2_2 w2_5 w2_8

theorem solved : Solves 24 7 :=
  CatalanMiddleWalk.split w1_0 w1_1 w1_2

#print axioms solved
end Row7

namespace Row15

private theorem w4_0 : Solves 1944 15 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I,
      .I, .D, .O, .H, .H, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .E, .E, .I, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_27 : Solves 5832 663 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .I, .E, .I,
      .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E,
      .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H,
      .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_108 : Solves 5832 2607 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H,
      .H, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_189 : Solves 5832 4551 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .D, .E, .I, .I, .D, .O, .H,
      .O, .O, .O, .O, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I,
      .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_27 : Solves 1944 663 :=
  CatalanMiddleWalk.split w5_27 w5_108 w5_189

private theorem w4_54 : Solves 1944 1311 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .H,
      .H, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w3_0 : Solves 648 15 :=
  CatalanMiddleWalk.split w4_0 w4_27 w4_54

private theorem w5_9 : Solves 5832 231 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I,
      .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .H, .O,
      .O, .H, .O, .H, .O, .H, .H, .O, .H, .H, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H,
      .O, .H, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .E, .E, .I, .D, .E, .I, .E, .E, .I, .I, .I,
      .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_90 : Solves 5832 2175 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .H, .O, .O, .H, .H, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O,
      .H, .H, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_171 : Solves 17496 4119 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E,
      .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O,
      .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_414 : Solves 52488 9951 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .E, .E,
      .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1143 : Solves 52488 27447 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .E, .I, .I, .D,
      .O, .H, .O, .O, .O, .H, .H, .H, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .E,
      .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1872 : Solves 52488 44943 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .H, .O, .O, .O,
      .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H,
      .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_414 : Solves 17496 9951 :=
  CatalanMiddleWalk.split w7_414 w7_1143 w7_1872

private theorem w6_657 : Solves 17496 15783 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .I, .D, .O, .H, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_171 : Solves 5832 4119 :=
  CatalanMiddleWalk.split w6_171 w6_414 w6_657

private theorem w4_9 : Solves 1944 231 :=
  CatalanMiddleWalk.split w5_9 w5_90 w5_171

private theorem w4_36 : Solves 1944 879 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .E, .I, .I, .D,
      .O, .H, .O, .O, .O, .H, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O,
      .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_63 : Solves 1944 1527 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H,
      .H, .O, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .E, .I, .I, .I, .I,
      .D, .O, .H, .H, .H, .O, .O, .H, .H, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H,
      .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_9 : Solves 648 231 :=
  CatalanMiddleWalk.split w4_9 w4_36 w4_63

private theorem w4_18 : Solves 1944 447 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .I, .I, .D]
    (by decide +kernel)

private theorem w5_45 : Solves 5832 1095 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D,
      .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .I, .E, .I, .I, .E, .E,
      .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H,
      .O, .H, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .H,
      .H, .H, .I, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_126 : Solves 17496 3039 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_369 : Solves 17496 8871 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .O, .O, .H, .O, .O, .O, .H, .O, .O, .H, .O, .E, .E,
      .I, .I, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H,
      .I, .D, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_612 : Solves 17496 14703 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .I, .E, .I, .E, .I,
      .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E,
      .E, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem w5_126 : Solves 5832 3039 :=
  CatalanMiddleWalk.split w6_126 w6_369 w6_612

private theorem w5_207 : Solves 5832 4983 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E, .I, .I,
      .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .E, .E, .E,
      .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_45 : Solves 1944 1095 :=
  CatalanMiddleWalk.split w5_45 w5_126 w5_207

private theorem w5_72 : Solves 5832 1743 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .I, .I,
      .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .H,
      .H, .H, .H, .H, .H, .I, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem w5_153 : Solves 5832 3687 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H]
    (by decide +kernel)

private theorem w5_234 : Solves 5832 5631 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O,
      .H, .O, .H, .H, .H, .H, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .H,
      .H, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_72 : Solves 1944 1743 :=
  CatalanMiddleWalk.split w5_72 w5_153 w5_234

private theorem w3_18 : Solves 648 447 :=
  CatalanMiddleWalk.split w4_18 w4_45 w4_72

private theorem w2_0 : Solves 216 15 :=
  CatalanMiddleWalk.split w3_0 w3_9 w3_18

private theorem w4_3 : Solves 1944 87 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .O, .H, .O, .H, .H, .O, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O,
      .E, .E, .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_30 : Solves 5832 735 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E,
      .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .E, .I, .E, .E, .I,
      .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_111 : Solves 17496 2679 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H,
      .I, .D, .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_354 : Solves 17496 8511 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I,
      .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .O, .O, .H, .O, .H, .H, .O, .H, .O, .O, .H, .O, .O,
      .E, .E, .E, .E, .E, .E, .I, .I, .D, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H,
      .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_597 : Solves 17496 14343 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .I, .I, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w5_111 : Solves 5832 2679 :=
  CatalanMiddleWalk.split w6_111 w6_354 w6_597

private theorem w5_192 : Solves 5832 4623 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H,
      .O, .O, .H, .H, .H, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I,
      .D, .O, .H, .H, .I, .D, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_30 : Solves 1944 735 :=
  CatalanMiddleWalk.split w5_30 w5_111 w5_192

private theorem w4_57 : Solves 1944 1383 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I,
      .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_3 : Solves 648 87 :=
  CatalanMiddleWalk.split w4_3 w4_30 w4_57

private theorem w3_12 : Solves 648 303 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w6_21 : Solves 17496 519 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .O, .H, .O, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I,
      .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .O, .H, .H, .H, .H, .O, .H, .H,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_264 : Solves 17496 6351 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .E, .I, .D, .E, .I, .I]
    (by decide +kernel)

private theorem w6_507 : Solves 17496 12183 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .E, .I, .E, .I,
      .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .O, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E,
      .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H,
      .H, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_21 : Solves 5832 519 :=
  CatalanMiddleWalk.split w6_21 w6_264 w6_507

private theorem w5_102 : Solves 5832 2463 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .E, .I, .E, .I,
      .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .E,
      .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .O, .H, .H,
      .H, .H]
    (by decide +kernel)

private theorem w5_183 : Solves 5832 4407 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .I, .I, .I, .D]
    (by decide +kernel)

private theorem w4_21 : Solves 1944 519 :=
  CatalanMiddleWalk.split w5_21 w5_102 w5_183

private theorem w5_48 : Solves 5832 1167 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O,
      .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .H, .O, .O, .O, .O, .O,
      .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O,
      .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_129 : Solves 5832 3111 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O,
      .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O,
      .H, .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .O,
      .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H,
      .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .H, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_210 : Solves 5832 5055 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .E, .E,
      .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E,
      .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_48 : Solves 1944 1167 :=
  CatalanMiddleWalk.split w5_48 w5_129 w5_210

private theorem w5_75 : Solves 5832 1815 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .I, .I,
      .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_156 : Solves 5832 3759 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .I, .I,
      .D, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .O, .H, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E,
      .E, .I, .I, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .O, .H, .H, .H, .O,
      .E, .E, .E, .E, .I, .D, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H,
      .H, .I]
    (by decide +kernel)

private theorem w5_237 : Solves 5832 5703 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I,
      .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w4_75 : Solves 1944 1815 :=
  CatalanMiddleWalk.split w5_75 w5_156 w5_237

private theorem w3_21 : Solves 648 519 :=
  CatalanMiddleWalk.split w4_21 w4_48 w4_75

private theorem w2_3 : Solves 216 87 :=
  CatalanMiddleWalk.split w3_3 w3_12 w3_21

private theorem w5_6 : Solves 5832 159 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .D, .E, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w5_87 : Solves 5832 2103 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I,
      .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_168 : Solves 5832 4047 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .E,
      .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I,
      .E, .I, .E, .I, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .O, .O, .H, .O, .H, .H,
      .H, .H, .O, .H, .H, .I, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_6 : Solves 1944 159 :=
  CatalanMiddleWalk.split w5_6 w5_87 w5_168

private theorem w4_33 : Solves 1944 807 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_60 : Solves 5832 1455 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O,
      .O, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .O, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .I,
      .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_141 : Solves 17496 3399 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H,
      .H, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_384 : Solves 17496 9231 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I,
      .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I,
      .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_627 : Solves 17496 15063 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O,
      .E, .E, .I, .I, .I, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .H, .H, .H, .O, .O, .H, .O,
      .O, .H, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .H, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H,
      .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I,
      .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_141 : Solves 5832 3399 :=
  CatalanMiddleWalk.split w6_141 w6_384 w6_627

private theorem w6_222 : Solves 17496 5343 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w6_465 : Solves 17496 11175 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O,
      .O, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .O, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .I,
      .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H,
      .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_708 : Solves 17496 17007 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem w5_222 : Solves 5832 5343 :=
  CatalanMiddleWalk.split w6_222 w6_465 w6_708

private theorem w4_60 : Solves 1944 1455 :=
  CatalanMiddleWalk.split w5_60 w5_141 w5_222

private theorem w3_6 : Solves 648 159 :=
  CatalanMiddleWalk.split w4_6 w4_33 w4_60

private theorem w4_15 : Solves 1944 375 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w4_42 : Solves 1944 1023 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O,
      .H, .H, .I, .D, .O, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H,
      .H, .H, .H, .H, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O,
      .H, .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_69 : Solves 5832 1671 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H]
    (by decide +kernel)

private theorem w5_150 : Solves 5832 3615 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O,
      .H, .H, .I, .D, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .O, .H, .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_231 : Solves 5832 5559 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O,
      .H, .H, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O,
      .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I,
      .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_69 : Solves 1944 1671 :=
  CatalanMiddleWalk.split w5_69 w5_150 w5_231

private theorem w3_15 : Solves 648 375 :=
  CatalanMiddleWalk.split w4_15 w4_42 w4_69

private theorem w6_24 : Solves 17496 591 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .E, .I, .I, .I,
      .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .H, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .I,
      .D, .O, .H, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_267 : Solves 17496 6423 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .O,
      .H, .H, .H, .H, .I, .I, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_510 : Solves 17496 12255 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I,
      .D, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w5_24 : Solves 5832 591 :=
  CatalanMiddleWalk.split w6_24 w6_267 w6_510

private theorem w5_105 : Solves 5832 2535 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .I, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .H, .O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H,
      .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E,
      .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_186 : Solves 17496 4479 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .O,
      .H, .H, .H, .H, .I, .E, .E, .I, .I, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H,
      .H, .I]
    (by decide +kernel)

private theorem w6_429 : Solves 17496 10311 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .H, .O, .E, .E, .I,
      .I, .E, .E, .I, .E, .E, .E, .I, .I, .D, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O, .H, .O, .H,
      .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O,
      .H, .H, .I, .D, .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_672 : Solves 17496 16143 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E,
      .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I,
      .I, .I, .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_186 : Solves 5832 4479 :=
  CatalanMiddleWalk.split w6_186 w6_429 w6_672

private theorem w4_24 : Solves 1944 591 :=
  CatalanMiddleWalk.split w5_24 w5_105 w5_186

private theorem w5_51 : Solves 5832 1239 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .O, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O,
      .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .H, .I, .D, .O,
      .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_132 : Solves 5832 3183 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .I, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w6_213 : Solves 17496 5127 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H,
      .H, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_456 : Solves 17496 10959 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .H, .O, .E, .E, .I,
      .I, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O,
      .O, .H, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w6_699 : Solves 17496 16791 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I,
      .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .O, .H, .H, .O, .O, .E,
      .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H,
      .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_213 : Solves 5832 5127 :=
  CatalanMiddleWalk.split w6_213 w6_456 w6_699

private theorem w4_51 : Solves 1944 1239 :=
  CatalanMiddleWalk.split w5_51 w5_132 w5_213

private theorem w4_78 : Solves 1944 1887 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H,
      .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I,
      .D, .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_24 : Solves 648 591 :=
  CatalanMiddleWalk.split w4_24 w4_51 w4_78

private theorem w2_6 : Solves 216 159 :=
  CatalanMiddleWalk.split w3_6 w3_15 w3_24

private theorem w1_0 : Solves 72 15 :=
  CatalanMiddleWalk.split w2_0 w2_3 w2_6

private theorem w2_1 : Solves 216 39 :=
  leaf
    [.D]
    (by decide +kernel)

private theorem w6_4 : Solves 17496 111 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .I, .I, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w6_247 : Solves 17496 5943 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H,
      .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .H, .O, .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_490 : Solves 52488 11775 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .H,
      .O, .O, .H, .O, .H, .H, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I,
      .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .H, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I,
      .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1219 : Solves 52488 29271 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .E, .E,
      .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w7_1948 : Solves 52488 46767 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O,
      .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_490 : Solves 17496 11775 :=
  CatalanMiddleWalk.split w7_490 w7_1219 w7_1948

private theorem w5_4 : Solves 5832 111 :=
  CatalanMiddleWalk.split w6_4 w6_247 w6_490

private theorem w6_85 : Solves 17496 2055 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D,
      .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_328 : Solves 17496 7887 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .O, .H, .O, .H, .O, .E, .E, .E, .E,
      .E, .E, .I, .E, .I, .I, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H,
      .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .H,
      .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .O,
      .H, .H, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O,
      .H, .H, .H, .O, .H, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .E, .E, .E, .E,
      .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H,
      .H, .H, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w7_571 : Solves 52488 13719 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .E, .E, .E,
      .E, .I, .E, .I, .D, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D,
      .O, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1300 : Solves 52488 31215 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O,
      .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_2029 : Solves 52488 48711 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w6_571 : Solves 17496 13719 :=
  CatalanMiddleWalk.split w7_571 w7_1300 w7_2029

private theorem w5_85 : Solves 5832 2055 :=
  CatalanMiddleWalk.split w6_85 w6_328 w6_571

private theorem w6_166 : Solves 17496 3999 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H,
      .H, .O, .H, .H, .H, .O, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .E, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .O, .O, .O, .H, .H, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I,
      .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .O, .H, .O, .O, .O, .O, .O, .O,
      .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H,
      .H, .H]
    (by decide +kernel)

private theorem w7_409 : Solves 52488 9831 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H,
      .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H,
      .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_1138 : Solves 52488 27327 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O,
      .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .O, .H,
      .H, .I, .E, .E, .E, .I, .I, .E, .I, .I, .E, .E, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .O, .O, .O, .O, .H, .H, .H, .H, .H, .H, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_1867 : Solves 52488 44823 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_409 : Solves 17496 9831 :=
  CatalanMiddleWalk.split w7_409 w7_1138 w7_1867

private theorem w6_652 : Solves 17496 15663 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w5_166 : Solves 5832 3999 :=
  CatalanMiddleWalk.split w6_166 w6_409 w6_652

private theorem w4_4 : Solves 1944 111 :=
  CatalanMiddleWalk.split w5_4 w5_85 w5_166

private theorem w6_31 : Solves 17496 759 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H,
      .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O,
      .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_274 : Solves 17496 6591 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .I, .I, .I, .E, .I, .I]
    (by decide +kernel)

private theorem w6_517 : Solves 17496 12423 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I,
      .D, .O, .H, .O, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_31 : Solves 5832 759 :=
  CatalanMiddleWalk.split w6_31 w6_274 w6_517

private theorem w5_112 : Solves 5832 2703 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O,
      .O, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .D, .E, .I, .I, .E, .I, .D,
      .O, .O, .H, .H, .O, .O, .H, .O, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .E,
      .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .O, .H, .O, .O, .O, .O, .O, .O, .E, .E, .E, .E,
      .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_193 : Solves 5832 4647 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w4_31 : Solves 1944 759 :=
  CatalanMiddleWalk.split w5_31 w5_112 w5_193

private theorem w5_58 : Solves 5832 1407 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_139 : Solves 17496 3351 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H,
      .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_382 : Solves 17496 9183 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .I, .I, .D]
    (by decide +kernel)

private theorem w6_625 : Solves 17496 15015 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H,
      .O, .O, .H, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .E, .I, .E, .I, .I, .I, .E,
      .I, .D, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_139 : Solves 5832 3351 :=
  CatalanMiddleWalk.split w6_139 w6_382 w6_625

private theorem w6_220 : Solves 17496 5295 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O,
      .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E,
      .E, .I, .I, .D, .E, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .O, .O, .H,
      .O, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H,
      .H, .I, .D, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .O,
      .H, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w7_463 : Solves 52488 11127 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .I, .E, .I,
      .D, .O, .O, .H, .H, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H, .O, .H, .O, .E,
      .E, .I, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I,
      .I, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .O,
      .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D,
      .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .O, .H, .O, .E,
      .E, .I, .I, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w7_1192 : Solves 52488 28623 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O,
      .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .O, .O,
      .H, .H, .I, .E, .I, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O,
      .O, .O, .H, .O, .O, .H, .H, .H, .H, .O, .H, .H, .I, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .E, .I,
      .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .O, .H, .O, .H, .O, .O, .E,
      .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I,
      .D, .O, .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O,
      .H, .O, .O, .H, .O, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w7_1921 : Solves 52488 46119 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .O, .O, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O,
      .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H,
      .I]
    (by decide +kernel)

private theorem w6_463 : Solves 17496 11127 :=
  CatalanMiddleWalk.split w7_463 w7_1192 w7_1921

private theorem w7_706 : Solves 52488 16959 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H,
      .H, .O, .H, .O, .O, .H, .H, .H, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w7_1435 : Solves 52488 34455 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H,
      .H, .I, .D, .O, .H, .O, .H, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .E, .I, .I, .E,
      .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .I, .I,
      .I, .D, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_2164 : Solves 52488 51951 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O,
      .H, .O, .O, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O,
      .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w6_706 : Solves 17496 16959 :=
  CatalanMiddleWalk.split w7_706 w7_1435 w7_2164

private theorem w5_220 : Solves 5832 5295 :=
  CatalanMiddleWalk.split w6_220 w6_463 w6_706

private theorem w4_58 : Solves 1944 1407 :=
  CatalanMiddleWalk.split w5_58 w5_139 w5_220

private theorem w3_4 : Solves 648 111 :=
  CatalanMiddleWalk.split w4_4 w4_31 w4_58

private theorem w5_13 : Solves 5832 327 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w5_94 : Solves 5832 2271 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .O, .H,
      .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I,
      .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w6_175 : Solves 17496 4215 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .O, .O,
      .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .E, .I, .I, .D, .O, .H,
      .O, .O, .O, .H, .H, .H, .O, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H,
      .O, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I,
      .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .E, .E, .E, .E, .E, .E, .I, .E,
      .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E,
      .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_418 : Solves 17496 10047 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w6_661 : Solves 17496 15879 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_175 : Solves 5832 4215 :=
  CatalanMiddleWalk.split w6_175 w6_418 w6_661

private theorem w4_13 : Solves 1944 327 :=
  CatalanMiddleWalk.split w5_13 w5_94 w5_175

private theorem w5_40 : Solves 5832 975 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .E, .E, .E, .E, .I, .D,
      .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .O, .O, .H, .H, .O, .E,
      .E, .E, .E, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O,
      .H, .H, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_121 : Solves 5832 2919 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O,
      .H, .O, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I,
      .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_202 : Solves 5832 4863 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .E,
      .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .H, .H, .H, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E,
      .I, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I,
      .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w4_40 : Solves 1944 975 :=
  CatalanMiddleWalk.split w5_40 w5_121 w5_202

private theorem w6_67 : Solves 17496 1623 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .I, .E, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w6_310 : Solves 17496 7455 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O,
      .H, .H, .H, .O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I,
      .I, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .H, .O, .H,
      .H, .I, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w7_553 : Solves 52488 13287 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem w7_1282 : Solves 52488 30783 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H,
      .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .O, .O, .O,
      .H, .O, .H, .H, .H, .H, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_2011 : Solves 52488 48279 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .O, .H, .O, .H,
      .H, .I]
    (by decide +kernel)

private theorem w6_553 : Solves 17496 13287 :=
  CatalanMiddleWalk.split w7_553 w7_1282 w7_2011

private theorem w5_67 : Solves 5832 1623 :=
  CatalanMiddleWalk.split w6_67 w6_310 w6_553

private theorem w5_148 : Solves 5832 3567 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .O, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H,
      .H, .I, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_229 : Solves 5832 5511 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E,
      .I, .D, .O, .O, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w4_67 : Solves 1944 1623 :=
  CatalanMiddleWalk.split w5_67 w5_148 w5_229

private theorem w3_13 : Solves 648 327 :=
  CatalanMiddleWalk.split w4_13 w4_40 w4_67

private theorem w6_22 : Solves 17496 543 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I,
      .E, .E, .I, .D, .O, .O, .O, .O, .O, .O, .H, .O, .H, .H, .O, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I,
      .I, .I, .I, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .H,
      .H, .I, .E, .I, .I, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w6_265 : Solves 17496 6375 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E,
      .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .E, .I, .I, .E, .I, .E,
      .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I,
      .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .O, .H, .O, .H, .O, .E,
      .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H,
      .H, .I]
    (by decide +kernel)

private theorem w6_508 : Solves 17496 12207 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O,
      .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H, .O, .O,
      .O, .O, .H, .H, .I, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O,
      .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_22 : Solves 5832 543 :=
  CatalanMiddleWalk.split w6_22 w6_265 w6_508

private theorem w5_103 : Solves 5832 2487 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H,
      .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .D, .O, .H,
      .H, .H]
    (by decide +kernel)

private theorem w5_184 : Solves 5832 4431 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E,
      .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .D,
      .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .E, .E, .I, .I, .I, .I,
      .D, .O, .H, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w4_22 : Solves 1944 543 :=
  CatalanMiddleWalk.split w5_22 w5_103 w5_184

private theorem w5_49 : Solves 5832 1191 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H,
      .I, .D, .O, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_130 : Solves 17496 3135 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I,
      .D, .O, .H, .H, .O, .H, .O, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_373 : Solves 17496 8967 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_616 : Solves 17496 14799 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .O,
      .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I,
      .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H,
      .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_130 : Solves 5832 3135 :=
  CatalanMiddleWalk.split w6_130 w6_373 w6_616

private theorem w5_211 : Solves 5832 5079 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .E, .E,
      .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I,
      .D, .O, .O, .O, .H, .O, .H, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .I, .E, .I, .E, .E, .I,
      .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w4_49 : Solves 1944 1191 :=
  CatalanMiddleWalk.split w5_49 w5_130 w5_211

private theorem w5_76 : Solves 5832 1839 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .I, .D]
    (by decide +kernel)

private theorem w5_157 : Solves 5832 3783 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E,
      .I, .D, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I,
      .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .O, .E, .E, .I, .D, .O, .O, .O, .O,
      .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_238 : Solves 5832 5727 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .E, .E,
      .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .O, .O, .H,
      .O, .E, .E, .I, .I, .E, .E, .I, .D, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .O, .O, .H, .H,
      .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .O,
      .E, .E, .I, .D, .O, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_76 : Solves 1944 1839 :=
  CatalanMiddleWalk.split w5_76 w5_157 w5_238

private theorem w3_22 : Solves 648 543 :=
  CatalanMiddleWalk.split w4_22 w4_49 w4_76

private theorem w2_4 : Solves 216 111 :=
  CatalanMiddleWalk.split w3_4 w3_13 w3_22

private theorem w5_7 : Solves 5832 183 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .O,
      .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E,
      .I, .I, .E, .E, .I, .E, .I, .E, .I, .D, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .O, .O,
      .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .H, .H, .O,
      .E, .E, .I, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem w5_88 : Solves 5832 2127 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E,
      .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .O, .O, .H, .H, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E,
      .I, .E, .I, .E, .E, .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .H, .O, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_169 : Solves 5832 4071 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .O,
      .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E,
      .I, .D, .O, .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .E, .I,
      .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E,
      .I, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_7 : Solves 1944 183 :=
  CatalanMiddleWalk.split w5_7 w5_88 w5_169

private theorem w4_34 : Solves 1944 831 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w5_61 : Solves 5832 1479 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_142 : Solves 17496 3423 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .H, .O, .O, .O, .H, .H, .O, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .E, .E, .I, .E, .I, .I, .I, .D,
      .O, .H, .H]
    (by decide +kernel)

private theorem w6_385 : Solves 17496 9255 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w7_628 : Solves 52488 15087 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H,
      .O, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O,
      .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .I, .I, .E,
      .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1357 : Solves 52488 32583 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .O, .H, .H, .O, .O, .H, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E,
      .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .E, .I, .I, .I, .D, .O,
      .H, .H, .I, .D, .O, .H, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem w8_2086 : Solves 157464 50079 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .E, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O,
      .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H,
      .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O,
      .H, .H, .H, .O, .O, .H, .H, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w8_4273 : Solves 157464 102567 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H,
      .H, .O, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .H, .O, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .E,
      .E, .I, .I, .E, .I, .D, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .O, .O, .O, .H, .H]
    (by decide +kernel)

private theorem w8_6460 : Solves 157464 155055 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H,
      .O, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I, .I, .I, .E, .E, .I, .I, .E,
      .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .O, .O, .H, .O, .H, .O, .H, .O, .H, .H,
      .H, .H, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .I, .E, .I, .D, .O, .O,
      .H, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_2086 : Solves 52488 50079 :=
  CatalanMiddleWalk.split w8_2086 w8_4273 w8_6460

private theorem w6_628 : Solves 17496 15087 :=
  CatalanMiddleWalk.split w7_628 w7_1357 w7_2086

private theorem w5_142 : Solves 5832 3423 :=
  CatalanMiddleWalk.split w6_142 w6_385 w6_628

private theorem w5_223 : Solves 5832 5367 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O,
      .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I,
      .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I,
      .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w4_61 : Solves 1944 1479 :=
  CatalanMiddleWalk.split w5_61 w5_142 w5_223

private theorem w3_7 : Solves 648 183 :=
  CatalanMiddleWalk.split w4_7 w4_34 w4_61

private theorem w6_16 : Solves 17496 399 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w8_259 : Solves 157464 6231 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w8_2446 : Solves 157464 58719 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .O,
      .O, .H, .H, .I]
    (by decide +kernel)

private theorem w8_4633 : Solves 157464 111207 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H,
      .H, .O, .H, .H, .H, .O, .O, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w7_259 : Solves 52488 6231 :=
  CatalanMiddleWalk.split w8_259 w8_2446 w8_4633

private theorem w7_988 : Solves 52488 23727 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .H, .O,
      .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .H, .H, .O,
      .H, .H, .H, .H, .I, .I, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H,
      .O, .O, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w7_1717 : Solves 52488 41223 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w6_259 : Solves 17496 6231 :=
  CatalanMiddleWalk.split w7_259 w7_988 w7_1717

private theorem w7_502 : Solves 52488 12063 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .H, .O,
      .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H,
      .H, .O, .O, .H, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H,
      .O, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .I, .I, .E, .I, .E, .I, .I, .I,
      .D, .O, .H, .H, .O, .H, .O, .O, .O, .O, .O, .H, .H, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I,
      .I, .E, .E, .I, .D, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I,
      .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1231 : Solves 52488 29559 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .H,
      .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w7_1960 : Solves 52488 47055 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .H, .O,
      .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H,
      .H, .I, .D, .O, .H, .H, .O, .H, .H, .H, .O, .O, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w6_502 : Solves 17496 12063 :=
  CatalanMiddleWalk.split w7_502 w7_1231 w7_1960

private theorem w5_16 : Solves 5832 399 :=
  CatalanMiddleWalk.split w6_16 w6_259 w6_502

private theorem w6_97 : Solves 17496 2343 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O,
      .O, .H, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w6_340 : Solves 17496 8175 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H,
      .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I,
      .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_583 : Solves 52488 14007 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H,
      .H, .H, .H, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .E, .I,
      .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I,
      .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w7_1312 : Solves 52488 31503 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O,
      .O, .H, .O, .O, .H, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .I, .E,
      .I, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .H, .O, .H, .O, .H, .O,
      .H, .H, .H, .H, .I, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O,
      .H, .H, .I, .D]
    (by decide +kernel)

private theorem w7_2041 : Solves 52488 48999 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .H, .H, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w6_583 : Solves 17496 14007 :=
  CatalanMiddleWalk.split w7_583 w7_1312 w7_2041

private theorem w5_97 : Solves 5832 2343 :=
  CatalanMiddleWalk.split w6_97 w6_340 w6_583

private theorem w6_178 : Solves 17496 4287 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H,
      .O, .O, .H, .H, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w6_421 : Solves 17496 10119 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .O,
      .H, .H, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w6_664 : Solves 17496 15951 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O,
      .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H,
      .O, .O, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_178 : Solves 5832 4287 :=
  CatalanMiddleWalk.split w6_178 w6_421 w6_664

private theorem w4_16 : Solves 1944 399 :=
  CatalanMiddleWalk.split w5_16 w5_97 w5_178

private theorem w7_43 : Solves 52488 1047 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H,
      .O, .H, .H, .H, .H, .H, .H, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w7_772 : Solves 52488 18543 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H,
      .O, .H, .H, .H, .H, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .E, .I, .E,
      .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I,
      .D, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w8_1501 : Solves 157464 36039 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .H, .O, .O, .H, .H, .O, .H, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w8_3688 : Solves 157464 88527 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .H, .H, .O, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E,
      .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .H,
      .O, .H, .H, .H, .H, .I, .I, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w8_5875 : Solves 157464 141015 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w7_1501 : Solves 52488 36039 :=
  CatalanMiddleWalk.split w8_1501 w8_3688 w8_5875

private theorem w6_43 : Solves 17496 1047 :=
  CatalanMiddleWalk.split w7_43 w7_772 w7_1501

private theorem w7_286 : Solves 52488 6879 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I,
      .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .O, .O, .H, .O, .H, .H,
      .I, .D]
    (by decide +kernel)

private theorem w8_1015 : Solves 157464 24375 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w8_3202 : Solves 157464 76863 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I,
      .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .E,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w8_5389 : Solves 157464 129351 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H,
      .H, .O, .H, .O, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w7_1015 : Solves 52488 24375 :=
  CatalanMiddleWalk.split w8_1015 w8_3202 w8_5389

private theorem w8_1744 : Solves 157464 41871 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D,
      .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .E,
      .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .O, .H, .H, .O, .H, .O, .O, .H, .H, .O, .H, .H, .I, .E,
      .I, .D]
    (by decide +kernel)

private theorem w8_3931 : Solves 157464 94359 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .H, .H, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w8_6118 : Solves 157464 146847 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E,
      .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .H, .H, .O, .H, .H, .O, .O, .E, .E, .E,
      .E, .E, .E, .I, .I, .E, .I, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H,
      .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1744 : Solves 52488 41871 :=
  CatalanMiddleWalk.split w8_1744 w8_3931 w8_6118

private theorem w6_286 : Solves 17496 6879 :=
  CatalanMiddleWalk.split w7_286 w7_1015 w7_1744

private theorem w8_529 : Solves 157464 12711 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O,
      .O, .O, .H, .H, .H, .O, .H, .H, .H, .H, .I, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I,
      .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w8_2716 : Solves 157464 65199 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .E, .E, .I, .I, .I, .I, .D,
      .O, .H, .H, .H, .O, .H, .H, .H, .H, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w8_4903 : Solves 157464 117687 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w7_529 : Solves 52488 12711 :=
  CatalanMiddleWalk.split w8_529 w8_2716 w8_4903

private theorem w7_1258 : Solves 52488 30207 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O,
      .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w7_1987 : Solves 52488 47703 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .H, .O, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w6_529 : Solves 17496 12711 :=
  CatalanMiddleWalk.split w7_529 w7_1258 w7_1987

private theorem w5_43 : Solves 5832 1047 :=
  CatalanMiddleWalk.split w6_43 w6_286 w6_529

private theorem w5_124 : Solves 5832 2991 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .O,
      .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .O, .H, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E,
      .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .O, .H, .H, .O,
      .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_205 : Solves 5832 4935 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D,
      .O, .H, .O, .O, .O, .O, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .E, .E, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H,
      .I, .D]
    (by decide +kernel)

private theorem w4_43 : Solves 1944 1047 :=
  CatalanMiddleWalk.split w5_43 w5_124 w5_205

private theorem w7_70 : Solves 52488 1695 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O,
      .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .O,
      .H, .H, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w7_799 : Solves 52488 19191 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .E, .E,
      .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .H, .O, .O, .O, .O, .O, .H, .H,
      .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H,
      .H, .H]
    (by decide +kernel)

private theorem w7_1528 : Solves 52488 36687 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .E,
      .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .O,
      .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w6_70 : Solves 17496 1695 :=
  CatalanMiddleWalk.split w7_70 w7_799 w7_1528

private theorem w6_313 : Solves 17496 7527 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O,
      .O, .H, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w8_556 : Solves 157464 13359 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O,
      .O, .O, .O, .O, .H, .H, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w8_2743 : Solves 157464 65847 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .H, .H, .O, .O, .H, .H, .H, .O, .O, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I,
      .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H,
      .O, .E, .E, .I, .I, .I, .I, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .H, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w8_4930 : Solves 157464 118335 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_556 : Solves 52488 13359 :=
  CatalanMiddleWalk.split w8_556 w8_2743 w8_4930

private theorem w7_1285 : Solves 52488 30855 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O,
      .O, .H, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w7_2014 : Solves 52488 48351 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I,
      .I, .D, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_556 : Solves 17496 13359 :=
  CatalanMiddleWalk.split w7_556 w7_1285 w7_2014

private theorem w5_70 : Solves 5832 1695 :=
  CatalanMiddleWalk.split w6_70 w6_313 w6_556

private theorem w7_151 : Solves 52488 3639 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H,
      .O, .O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .O, .H, .O, .H, .O, .H, .O, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D,
      .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_880 : Solves 52488 21135 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O,
      .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1609 : Solves 52488 38631 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .H, .O, .H, .O, .H, .O, .O, .H, .O, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .E,
      .E, .I, .E, .E, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .O, .H, .O, .O, .O, .O,
      .O, .E, .E, .E, .E, .I, .E, .I, .D, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_151 : Solves 17496 3639 :=
  CatalanMiddleWalk.split w7_151 w7_880 w7_1609

private theorem w7_394 : Solves 52488 9471 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .H, .O, .H, .O, .O, .H, .H, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w8_1123 : Solves 157464 26967 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H,
      .H, .O, .H, .H, .H, .O, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w8_3310 : Solves 157464 79455 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w8_5497 : Solves 157464 131943 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .H, .H, .H, .O, .H, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1123 : Solves 52488 26967 :=
  CatalanMiddleWalk.split w8_1123 w8_3310 w8_5497

private theorem w7_1852 : Solves 52488 44463 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O,
      .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w6_394 : Solves 17496 9471 :=
  CatalanMiddleWalk.split w7_394 w7_1123 w7_1852

private theorem w7_637 : Solves 52488 15303 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .O, .H, .O, .O, .H,
      .H, .O, .O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .E, .I, .I, .D, .E, .I, .I, .E, .E,
      .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .H, .O, .H, .O, .O, .O, .O, .O, .E, .E, .E,
      .E, .I, .E, .I, .D, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1366 : Solves 52488 32799 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H,
      .H, .O, .H, .O, .O, .O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .D, .E, .I,
      .I, .D, .O, .H, .O, .O, .H, .O, .H, .O, .H, .O, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I,
      .D, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w8_2095 : Solves 157464 50295 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O,
      .H, .H, .O, .H, .O, .H, .O, .O, .O, .O, .H, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E,
      .I, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H, .O, .E, .E, .I,
      .I, .E, .E, .E, .E, .I, .E, .E, .I, .D, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem w8_4282 : Solves 157464 102783 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .H, .H, .H, .O, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .E,
      .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem w9_6469 : Solves 472392 155271 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w9_13030 : Solves 472392 312735 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .I, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O,
      .O, .H, .O, .H, .O, .H, .O, .H, .H, .H, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w9_19591 : Solves 472392 470199 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .E, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .O,
      .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .I, .E, .I, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .I,
      .D, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w8_6469 : Solves 157464 155271 :=
  CatalanMiddleWalk.split w9_6469 w9_13030 w9_19591

private theorem w7_2095 : Solves 52488 50295 :=
  CatalanMiddleWalk.split w8_2095 w8_4282 w8_6469

private theorem w6_637 : Solves 17496 15303 :=
  CatalanMiddleWalk.split w7_637 w7_1366 w7_2095

private theorem w5_151 : Solves 5832 3639 :=
  CatalanMiddleWalk.split w6_151 w6_394 w6_637

private theorem w7_232 : Solves 52488 5583 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H,
      .O, .O, .H, .H, .O, .H, .H, .H, .O, .E, .E, .E, .E, .I, .D, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .O, .O, .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D,
      .E, .I, .I, .D, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w8_961 : Solves 157464 23079 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w8_3148 : Solves 157464 75567 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D,
      .O, .O, .H, .H, .O, .H, .H, .H, .O, .H, .O, .O, .H, .H, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w8_5335 : Solves 157464 128055 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .H, .O, .O, .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I,
      .D, .E, .I, .I, .D, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_961 : Solves 52488 23079 :=
  CatalanMiddleWalk.split w8_961 w8_3148 w8_5335

private theorem w7_1690 : Solves 52488 40575 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_232 : Solves 17496 5583 :=
  CatalanMiddleWalk.split w7_232 w7_961 w7_1690

private theorem w6_475 : Solves 17496 11415 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .H, .O, .O, .H, .H, .O,
      .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .D, .O, .E, .E, .I, .I, .I,
      .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_718 : Solves 52488 17247 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O,
      .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w8_1447 : Solves 157464 34743 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O,
      .H, .O, .H, .H, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w8_3634 : Solves 157464 87231 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .I, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .O, .O, .H, .O, .O, .O, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .O, .E, .E,
      .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I,
      .E, .I, .D]
    (by decide +kernel)

private theorem w8_5821 : Solves 157464 139719 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .O,
      .O, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I,
      .I, .D, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1447 : Solves 52488 34743 :=
  CatalanMiddleWalk.split w8_1447 w8_3634 w8_5821

private theorem w8_2176 : Solves 157464 52239 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O,
      .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w8_4363 : Solves 157464 104727 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .H, .O, .O,
      .H, .H, .H, .H, .H, .O, .O, .H, .H, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w8_6550 : Solves 157464 157215 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_2176 : Solves 52488 52239 :=
  CatalanMiddleWalk.split w8_2176 w8_4363 w8_6550

private theorem w6_718 : Solves 17496 17247 :=
  CatalanMiddleWalk.split w7_718 w7_1447 w7_2176

private theorem w5_232 : Solves 5832 5583 :=
  CatalanMiddleWalk.split w6_232 w6_475 w6_718

private theorem w4_70 : Solves 1944 1695 :=
  CatalanMiddleWalk.split w5_70 w5_151 w5_232

private theorem w3_16 : Solves 648 399 :=
  CatalanMiddleWalk.split w4_16 w4_43 w4_70

private theorem w6_25 : Solves 17496 615 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H,
      .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .O, .O, .O, .H, .H,
      .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .O,
      .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .H, .O, .H, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O,
      .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .D, .O, .E, .E, .I, .E, .E, .I, .D,
      .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H,
      .I, .E, .E, .E, .E, .I, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_268 : Solves 17496 6447 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w7_511 : Solves 52488 12279 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .O, .H,
      .H, .H]
    (by decide +kernel)

private theorem w7_1240 : Solves 52488 29775 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H,
      .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1969 : Solves 52488 47271 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O,
      .H, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .H, .H, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_511 : Solves 17496 12279 :=
  CatalanMiddleWalk.split w7_511 w7_1240 w7_1969

private theorem w5_25 : Solves 5832 615 :=
  CatalanMiddleWalk.split w6_25 w6_268 w6_511

private theorem w5_106 : Solves 5832 2559 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_187 : Solves 5832 4503 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O,
      .H, .H, .O, .O, .O, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .H, .I]
    (by decide +kernel)

private theorem w4_25 : Solves 1944 615 :=
  CatalanMiddleWalk.split w5_25 w5_106 w5_187

private theorem w4_52 : Solves 1944 1263 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .O,
      .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_79 : Solves 5832 1911 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .E,
      .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .O, .E, .E, .E,
      .E, .I, .D, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .O, .O, .O, .H, .H, .H, .O, .O, .E, .E,
      .E, .E, .I, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H,
      .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_160 : Solves 5832 3855 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O,
      .H, .H, .I]
    (by decide +kernel)

private theorem w5_241 : Solves 5832 5799 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O,
      .H, .H, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w4_79 : Solves 1944 1911 :=
  CatalanMiddleWalk.split w5_79 w5_160 w5_241

private theorem w3_25 : Solves 648 615 :=
  CatalanMiddleWalk.split w4_25 w4_52 w4_79

private theorem w2_7 : Solves 216 183 :=
  CatalanMiddleWalk.split w3_7 w3_16 w3_25

private theorem w1_1 : Solves 72 39 :=
  CatalanMiddleWalk.split w2_1 w2_4 w2_7

private theorem w4_2 : Solves 1944 63 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_29 : Solves 5832 711 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_110 : Solves 5832 2655 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .O, .H, .O, .H, .O, .O, .E,
      .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I,
      .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .O, .O, .O, .E,
      .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O,
      .O, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H,
      .H, .H, .H, .H, .I, .I, .I, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w6_191 : Solves 17496 4599 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .H, .H,
      .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_434 : Solves 17496 10431 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .H, .H, .H, .O, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_677 : Solves 17496 16263 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .H,
      .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_191 : Solves 5832 4599 :=
  CatalanMiddleWalk.split w6_191 w6_434 w6_677

private theorem w4_29 : Solves 1944 711 :=
  CatalanMiddleWalk.split w5_29 w5_110 w5_191

private theorem w6_56 : Solves 17496 1359 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .O, .H,
      .H, .H, .O, .H, .O, .E, .E, .E, .E, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_299 : Solves 17496 7191 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .O, .O, .H, .O,
      .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O,
      .H, .O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .H, .H, .H, .O, .O, .O, .H, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_542 : Solves 17496 13023 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .H, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I,
      .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_56 : Solves 5832 1359 :=
  CatalanMiddleWalk.split w6_56 w6_299 w6_542

private theorem w7_137 : Solves 52488 3303 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O,
      .H, .O, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_866 : Solves 52488 20799 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .O,
      .H, .O, .H, .H, .O, .H, .H, .I, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .H, .H,
      .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1595 : Solves 52488 38295 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_137 : Solves 17496 3303 :=
  CatalanMiddleWalk.split w7_137 w7_866 w7_1595

private theorem w6_380 : Solves 17496 9135 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .H, .O,
      .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H,
      .O, .O, .H, .H, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E,
      .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .O, .O, .E, .E, .E,
      .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .I,
      .D, .O, .H, .H]
    (by decide +kernel)

private theorem w6_623 : Solves 17496 14967 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .I, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w5_137 : Solves 5832 3303 :=
  CatalanMiddleWalk.split w6_137 w6_380 w6_623

private theorem w7_218 : Solves 52488 5247 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .I, .I, .I, .D]
    (by decide +kernel)

private theorem w8_947 : Solves 157464 22743 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H,
      .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w8_3134 : Solves 157464 75231 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w8_5321 : Solves 157464 127719 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .H, .O, .H, .O, .H, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_947 : Solves 52488 22743 :=
  CatalanMiddleWalk.split w8_947 w8_3134 w8_5321

private theorem w7_1676 : Solves 52488 40239 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .H, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_218 : Solves 17496 5247 :=
  CatalanMiddleWalk.split w7_218 w7_947 w7_1676

private theorem w7_461 : Solves 52488 11079 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H,
      .H, .O, .O, .O, .H, .O, .H, .H, .O, .H, .H, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H,
      .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1190 : Solves 52488 28575 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H,
      .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1919 : Solves 52488 46071 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H,
      .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_461 : Solves 17496 11079 :=
  CatalanMiddleWalk.split w7_461 w7_1190 w7_1919

private theorem w6_704 : Solves 17496 16911 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H,
      .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_218 : Solves 5832 5247 :=
  CatalanMiddleWalk.split w6_218 w6_461 w6_704

private theorem w4_56 : Solves 1944 1359 :=
  CatalanMiddleWalk.split w5_56 w5_137 w5_218

private theorem w3_2 : Solves 648 63 :=
  CatalanMiddleWalk.split w4_2 w4_29 w4_56

private theorem w5_11 : Solves 5832 279 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H,
      .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H,
      .H]
    (by decide +kernel)

private theorem w5_92 : Solves 5832 2223 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .H,
      .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H,
      .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_173 : Solves 17496 4167 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H,
      .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_416 : Solves 17496 9999 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H,
      .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .I,
      .E, .I, .D, .O, .O, .H, .H, .H, .H, .H, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_659 : Solves 17496 15831 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_173 : Solves 5832 4167 :=
  CatalanMiddleWalk.split w6_173 w6_416 w6_659

private theorem w4_11 : Solves 1944 279 :=
  CatalanMiddleWalk.split w5_11 w5_92 w5_173

private theorem w6_38 : Solves 17496 927 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_281 : Solves 52488 6759 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I,
      .D]
    (by decide +kernel)

private theorem w7_1010 : Solves 52488 24255 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O,
      .H, .H, .O, .O, .O, .H, .H, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .E, .I, .I, .I, .I, .D,
      .O, .H, .H, .H, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1739 : Solves 52488 41751 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem w6_281 : Solves 17496 6759 :=
  CatalanMiddleWalk.split w7_281 w7_1010 w7_1739

private theorem w6_524 : Solves 17496 12591 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_38 : Solves 5832 927 :=
  CatalanMiddleWalk.split w6_38 w6_281 w6_524

private theorem w7_119 : Solves 52488 2871 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O,
      .H, .O, .H, .O, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_848 : Solves 52488 20367 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .O,
      .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .O, .H, .O, .O, .O, .H, .O, .H, .O, .O, .H, .O, .O, .H, .H, .I, .E, .E, .E, .I, .E, .E, .E, .I, .E,
      .I, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .H, .O, .H, .O, .O, .O, .H, .O, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I,
      .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1577 : Solves 52488 37863 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .H, .O, .O, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_119 : Solves 17496 2871 :=
  CatalanMiddleWalk.split w7_119 w7_848 w7_1577

private theorem w6_362 : Solves 17496 8703 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H,
      .O, .H, .O, .H, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w6_605 : Solves 17496 14535 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .O,
      .O, .H, .O, .H, .O, .O, .H, .O, .O, .H, .H, .I, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .I, .I,
      .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .H, .O, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .D,
      .O, .H, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w5_119 : Solves 5832 2871 :=
  CatalanMiddleWalk.split w6_119 w6_362 w6_605

private theorem w5_200 : Solves 5832 4815 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w4_38 : Solves 1944 927 :=
  CatalanMiddleWalk.split w5_38 w5_119 w5_200

private theorem w5_65 : Solves 5832 1575 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O,
      .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .E, .E,
      .I, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .H, .I, .E, .I,
      .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I,
      .I, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .H,
      .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_146 : Solves 52488 3519 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .E,
      .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .O, .O, .O, .O, .H, .H,
      .H, .H, .O, .O, .H, .H, .I, .E, .I, .I, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O,
      .O, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .I,
      .D, .O, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_875 : Solves 52488 21015 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .O, .H, .O, .H, .H, .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .E, .I, .E,
      .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E,
      .E, .I, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .O, .H, .H,
      .O, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_1604 : Solves 52488 38511 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O,
      .H, .H, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w6_146 : Solves 17496 3519 :=
  CatalanMiddleWalk.split w7_146 w7_875 w7_1604

private theorem w7_389 : Solves 52488 9351 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O,
      .H, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H,
      .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .I, .E, .I, .E, .I, .D, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w8_1118 : Solves 157464 26847 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O,
      .O, .O, .H, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H, .H, .I, .E, .I, .D, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w8_3305 : Solves 157464 79335 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O,
      .H, .H, .O, .H, .O, .H, .H, .I, .D, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w8_5492 : Solves 157464 131823 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I,
      .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1118 : Solves 52488 26847 :=
  CatalanMiddleWalk.split w8_1118 w8_3305 w8_5492

private theorem w7_1847 : Solves 52488 44343 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .H, .H, .O,
      .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H,
      .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E,
      .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .H, .H, .H, .H, .O, .H, .H, .H, .H, .H,
      .H, .I]
    (by decide +kernel)

private theorem w6_389 : Solves 17496 9351 :=
  CatalanMiddleWalk.split w7_389 w7_1118 w7_1847

private theorem w8_632 : Solves 157464 15183 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H,
      .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I,
      .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .O, .O, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w8_2819 : Solves 157464 67671 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w8_5006 : Solves 157464 120159 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H,
      .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .D,
      .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .H,
      .H, .O, .O, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_632 : Solves 52488 15183 :=
  CatalanMiddleWalk.split w8_632 w8_2819 w8_5006

private theorem w7_1361 : Solves 52488 32679 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .O, .H, .O,
      .H, .H]
    (by decide +kernel)

private theorem w7_2090 : Solves 52488 50175 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .I,
      .D, .O, .O, .O, .H, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H, .I,
      .E, .I, .E, .I, .D, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w6_632 : Solves 17496 15183 :=
  CatalanMiddleWalk.split w7_632 w7_1361 w7_2090

private theorem w5_146 : Solves 5832 3519 :=
  CatalanMiddleWalk.split w6_146 w6_389 w6_632

private theorem w9_227 : Solves 472392 5463 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D,
      .O, .O, .O, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H, .O, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .E,
      .E, .I, .E, .I, .E, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .O, .H, .H, .O, .H, .H, .H, .O,
      .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .E, .E,
      .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I,
      .E, .E, .E, .E, .I, .I, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I,
      .I, .E, .I, .I]
    (by decide +kernel)

private theorem w9_6788 : Solves 472392 162927 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .H, .O, .O, .O, .H, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D,
      .O, .H, .H]
    (by decide +kernel)

private theorem w9_13349 : Solves 472392 320391 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .I, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .O, .O, .O, .O, .O, .H, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I,
      .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w8_227 : Solves 157464 5463 :=
  CatalanMiddleWalk.split w9_227 w9_6788 w9_13349

private theorem w8_2414 : Solves 157464 57951 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O,
      .O, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E,
      .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .I]
    (by decide +kernel)

private theorem w8_4601 : Solves 157464 110439 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .O, .H, .H, .O, .H, .H, .O,
      .O, .O, .H, .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E,
      .E, .E, .I, .I, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E,
      .I, .I]
    (by decide +kernel)

private theorem w7_227 : Solves 52488 5463 :=
  CatalanMiddleWalk.split w8_227 w8_2414 w8_4601

private theorem w8_956 : Solves 157464 22959 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H,
      .H, .H]
    (by decide +kernel)

private theorem w8_3143 : Solves 157464 75447 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .O, .H, .O,
      .O, .H, .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O,
      .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .I]
    (by decide +kernel)

private theorem w8_5330 : Solves 157464 127935 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .O, .H, .H, .O, .O, .O, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .I,
      .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_956 : Solves 52488 22959 :=
  CatalanMiddleWalk.split w8_956 w8_3143 w8_5330

private theorem w7_1685 : Solves 52488 40455 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O,
      .H, .O, .O, .O, .O, .H, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .I, .I, .D,
      .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .O, .H, .H, .O, .O, .O, .H, .O, .O, .O,
      .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H,
      .O, .H, .H, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_227 : Solves 17496 5463 :=
  CatalanMiddleWalk.split w7_227 w7_956 w7_1685

private theorem w7_470 : Solves 52488 11295 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .E,
      .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .H,
      .H, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1199 : Solves 52488 28791 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O,
      .H, .O, .H, .H, .H, .O, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O,
      .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1928 : Solves 52488 46287 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H,
      .O, .H, .H, .I, .D, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_470 : Solves 17496 11295 :=
  CatalanMiddleWalk.split w7_470 w7_1199 w7_1928

private theorem w6_713 : Solves 17496 17127 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O,
      .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_227 : Solves 5832 5463 :=
  CatalanMiddleWalk.split w6_227 w6_470 w6_713

private theorem w4_65 : Solves 1944 1575 :=
  CatalanMiddleWalk.split w5_65 w5_146 w5_227

private theorem w3_11 : Solves 648 279 :=
  CatalanMiddleWalk.split w4_11 w4_38 w4_65

private theorem w5_20 : Solves 5832 495 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E,
      .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .E, .E, .I, .E, .E,
      .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .E, .E,
      .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .O, .E, .E, .E, .E, .I,
      .D, .O, .O, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w5_101 : Solves 5832 2439 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w5_182 : Solves 5832 4383 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .H, .O, .O, .H,
      .H, .I, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .H, .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O,
      .H, .O, .H, .H, .I, .D, .O, .E, .E, .I, .E, .E, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .O,
      .O, .H, .H, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .H, .H, .H, .O, .H, .O, .E, .E, .E, .E, .I, .D, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E,
      .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I,
      .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .I, .I, .I]
    (by decide +kernel)

private theorem w4_20 : Solves 1944 495 :=
  CatalanMiddleWalk.split w5_20 w5_101 w5_182

private theorem w5_47 : Solves 5832 1143 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w6_128 : Solves 17496 3087 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w6_371 : Solves 17496 8919 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O,
      .H, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O,
      .O, .H, .O, .H, .H, .H, .H, .O, .O, .H, .H, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .E, .E,
      .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .O, .E, .E, .E,
      .E, .I, .E, .I, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_614 : Solves 52488 14751 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .H, .O, .H,
      .O, .O, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w7_1343 : Solves 52488 32247 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .O,
      .H, .O, .H, .H, .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .E, .E, .E, .I, .D, .E, .I, .I, .I, .E, .I,
      .D, .O, .O, .H, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w7_2072 : Solves 52488 49743 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H,
      .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w6_614 : Solves 17496 14751 :=
  CatalanMiddleWalk.split w7_614 w7_1343 w7_2072

private theorem w5_128 : Solves 5832 3087 :=
  CatalanMiddleWalk.split w6_128 w6_371 w6_614

private theorem w5_209 : Solves 5832 5031 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O,
      .H, .O, .O, .H, .H, .H, .O, .H, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .D, .E,
      .I, .I, .D, .O, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .H, .H, .H, .H, .O, .H, .O, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I,
      .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I,
      .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O, .O, .O, .H, .O, .H, .O, .H,
      .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H,
      .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .O, .H, .H, .H, .O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I,
      .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .H, .O, .O, .O, .H, .H, .I, .E,
      .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_47 : Solves 1944 1143 :=
  CatalanMiddleWalk.split w5_47 w5_128 w5_209

private theorem w5_74 : Solves 5832 1791 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O, .O, .O,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_155 : Solves 17496 3735 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H,
      .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .H, .O,
      .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_398 : Solves 17496 9567 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H,
      .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_641 : Solves 52488 15399 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .H,
      .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .I, .E, .I, .I, .D,
      .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w7_1370 : Solves 52488 32895 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w7_2099 : Solves 52488 50391 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w6_641 : Solves 17496 15399 :=
  CatalanMiddleWalk.split w7_641 w7_1370 w7_2099

private theorem w5_155 : Solves 5832 3735 :=
  CatalanMiddleWalk.split w6_155 w6_398 w6_641

private theorem w6_236 : Solves 17496 5679 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .O, .H,
      .H, .H, .O, .E, .E, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H,
      .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w7_479 : Solves 52488 11511 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .O, .H, .H, .H, .H, .I, .I, .E, .I, .I]
    (by decide +kernel)

private theorem w8_1208 : Solves 157464 29007 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H,
      .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .E, .E, .I, .E, .E, .I, .D, .E, .I, .I, .D, .E, .I, .I,
      .D, .O, .H, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w8_3395 : Solves 157464 81495 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O,
      .O, .H, .O, .H, .O, .O, .O, .H, .H, .H, .H, .O, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w8_5582 : Solves 157464 133983 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H,
      .H, .H, .I]
    (by decide +kernel)

private theorem w7_1208 : Solves 52488 29007 :=
  CatalanMiddleWalk.split w8_1208 w8_3395 w8_5582

private theorem w7_1937 : Solves 52488 46503 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I,
      .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_479 : Solves 17496 11511 :=
  CatalanMiddleWalk.split w7_479 w7_1208 w7_1937

private theorem w6_722 : Solves 17496 17343 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H,
      .H, .O, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_236 : Solves 5832 5679 :=
  CatalanMiddleWalk.split w6_236 w6_479 w6_722

private theorem w4_74 : Solves 1944 1791 :=
  CatalanMiddleWalk.split w5_74 w5_155 w5_236

private theorem w3_20 : Solves 648 495 :=
  CatalanMiddleWalk.split w4_20 w4_47 w4_74

private theorem w2_2 : Solves 216 63 :=
  CatalanMiddleWalk.split w3_2 w3_11 w3_20

private theorem w5_5 : Solves 5832 135 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E,
      .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H,
      .I, .E, .I, .I, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H,
      .I, .E, .I, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_86 : Solves 5832 2079 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .E,
      .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .O, .E, .E, .E, .E, .I, .D, .O, .O, .O,
      .H, .O, .H, .H, .H, .H, .O, .H, .H, .I, .E, .I, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H,
      .O, .H, .H]
    (by decide +kernel)

private theorem w6_167 : Solves 17496 4023 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .O, .O, .H, .H, .I, .E, .I, .I,
      .E, .I, .E, .I, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .H,
      .H, .O, .O, .H, .O, .H, .H, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H,
      .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w6_410 : Solves 17496 9855 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .E, .E,
      .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .O, .O, .H, .O, .H, .H, .H,
      .H, .O, .H, .H, .I, .E, .I, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_653 : Solves 17496 15687 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w5_167 : Solves 5832 4023 :=
  CatalanMiddleWalk.split w6_167 w6_410 w6_653

private theorem w4_5 : Solves 1944 135 :=
  CatalanMiddleWalk.split w5_5 w5_86 w5_167

private theorem w4_32 : Solves 1944 783 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_59 : Solves 5832 1431 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_140 : Solves 5832 3375 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_221 : Solves 5832 5319 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .O, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H,
      .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .I,
      .I, .D, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_59 : Solves 1944 1431 :=
  CatalanMiddleWalk.split w5_59 w5_140 w5_221

private theorem w3_5 : Solves 648 135 :=
  CatalanMiddleWalk.split w4_5 w4_32 w4_59

private theorem w5_14 : Solves 5832 351 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_95 : Solves 5832 2295 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H,
      .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_176 : Solves 17496 4239 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .H, .H, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_419 : Solves 52488 10071 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H,
      .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w8_1148 : Solves 157464 27567 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .E, .I, .I, .D]
    (by decide +kernel)

private theorem w8_3335 : Solves 157464 80055 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O,
      .H, .O, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .D]
    (by decide +kernel)

private theorem w8_5522 : Solves 157464 132543 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H,
      .O, .O, .H, .H, .O, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1148 : Solves 52488 27567 :=
  CatalanMiddleWalk.split w8_1148 w8_3335 w8_5522

private theorem w7_1877 : Solves 52488 45063 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_419 : Solves 17496 10071 :=
  CatalanMiddleWalk.split w7_419 w7_1148 w7_1877

private theorem w6_662 : Solves 17496 15903 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O,
      .H, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O,
      .H, .H, .H, .O, .O, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_176 : Solves 5832 4239 :=
  CatalanMiddleWalk.split w6_176 w6_419 w6_662

private theorem w4_14 : Solves 1944 351 :=
  CatalanMiddleWalk.split w5_14 w5_95 w5_176

private theorem w5_41 : Solves 5832 999 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H,
      .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_122 : Solves 17496 2943 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H,
      .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_365 : Solves 17496 8775 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H,
      .H, .H, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_608 : Solves 17496 14607 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .O, .H, .O, .O, .H, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .I, .E, .E,
      .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .O, .H, .H, .O, .H, .H, .O, .H, .O,
      .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_122 : Solves 5832 2943 :=
  CatalanMiddleWalk.split w6_122 w6_365 w6_608

private theorem w6_203 : Solves 17496 4887 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_446 : Solves 17496 10719 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_689 : Solves 52488 16551 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O,
      .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w7_1418 : Solves 52488 34047 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H, .O,
      .H, .H]
    (by decide +kernel)

private theorem w7_2147 : Solves 52488 51543 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H,
      .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_689 : Solves 17496 16551 :=
  CatalanMiddleWalk.split w7_689 w7_1418 w7_2147

private theorem w5_203 : Solves 5832 4887 :=
  CatalanMiddleWalk.split w6_203 w6_446 w6_689

private theorem w4_41 : Solves 1944 999 :=
  CatalanMiddleWalk.split w5_41 w5_122 w5_203

private theorem w5_68 : Solves 5832 1647 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .O, .H, .H, .O,
      .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H,
      .H, .O, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I,
      .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_149 : Solves 5832 3591 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H,
      .O, .H, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .I, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E,
      .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .H, .O, .O,
      .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H]
    (by decide +kernel)

private theorem w6_230 : Solves 17496 5535 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .O, .H, .O, .H, .H, .H, .H, .H, .H, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_473 : Solves 17496 11367 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H,
      .O, .H, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .I, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E,
      .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .H, .O, .E,
      .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .E, .I, .I, .I, .E,
      .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_716 : Solves 17496 17199 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H,
      .O, .H, .O, .O, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H, .I, .I, .E, .E, .I, .E, .E, .E, .I, .E, .E,
      .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .H, .O, .O,
      .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .H, .O, .O, .O, .O, .O, .H, .H, .H, .H, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E,
      .I, .I, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .O, .H, .H, .O, .O, .O,
      .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I,
      .D, .O, .H, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_230 : Solves 5832 5535 :=
  CatalanMiddleWalk.split w6_230 w6_473 w6_716

private theorem w4_68 : Solves 1944 1647 :=
  CatalanMiddleWalk.split w5_68 w5_149 w5_230

private theorem w3_14 : Solves 648 351 :=
  CatalanMiddleWalk.split w4_14 w4_41 w4_68

private theorem w5_23 : Solves 5832 567 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .E, .E,
      .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .E, .E, .E, .I,
      .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_104 : Solves 17496 2511 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .E, .E,
      .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .I, .E, .E, .I, .E, .E, .E, .I,
      .E, .E, .I, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .H, .H, .O, .H, .H, .H,
      .O, .E, .E, .I, .I, .D, .E, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w6_347 : Solves 17496 8343 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .O, .H,
      .H, .I, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H,
      .I]
    (by decide +kernel)

private theorem w6_590 : Solves 17496 14175 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H,
      .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I,
      .D, .O, .H, .H, .H, .H, .O, .H, .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_104 : Solves 5832 2511 :=
  CatalanMiddleWalk.split w6_104 w6_347 w6_590

private theorem w6_185 : Solves 17496 4455 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O,
      .O, .H, .O, .H, .H, .O, .H, .H, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_428 : Solves 17496 10287 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_671 : Solves 17496 16119 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_185 : Solves 5832 4455 :=
  CatalanMiddleWalk.split w6_185 w6_428 w6_671

private theorem w4_23 : Solves 1944 567 :=
  CatalanMiddleWalk.split w5_23 w5_104 w5_185

private theorem w4_50 : Solves 1944 1215 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_77 : Solves 5832 1863 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O,
      .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_158 : Solves 5832 3807 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I,
      .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O,
      .H, .O, .H, .H, .I, .D, .O, .H, .H, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w5_239 : Solves 5832 5751 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w4_77 : Solves 1944 1863 :=
  CatalanMiddleWalk.split w5_77 w5_158 w5_239

private theorem w3_23 : Solves 648 567 :=
  CatalanMiddleWalk.split w4_23 w4_50 w4_77

private theorem w2_5 : Solves 216 135 :=
  CatalanMiddleWalk.split w3_5 w3_14 w3_23

private theorem w5_8 : Solves 5832 207 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .H, .H,
      .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_89 : Solves 5832 2151 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .E, .E, .E, .E, .E,
      .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_170 : Solves 17496 4095 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .H, .H, .H, .O, .E, .E, .I,
      .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_413 : Solves 17496 9927 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .E, .E, .E, .E, .E,
      .E, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_656 : Solves 17496 15759 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w5_170 : Solves 5832 4095 :=
  CatalanMiddleWalk.split w6_170 w6_413 w6_656

private theorem w4_8 : Solves 1944 207 :=
  CatalanMiddleWalk.split w5_8 w5_89 w5_170

private theorem w5_35 : Solves 5832 855 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .H, .O,
      .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .O, .H, .O, .H, .H, .H, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_116 : Solves 5832 2799 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .E, .E, .E, .E,
      .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_197 : Solves 5832 4743 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .O,
      .H, .O, .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D,
      .O, .O, .O, .H, .O, .H, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .E, .I,
      .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w4_35 : Solves 1944 855 :=
  CatalanMiddleWalk.split w5_35 w5_116 w5_197

private theorem w5_62 : Solves 5832 1503 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H,
      .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_143 : Solves 5832 3447 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .O, .E, .E, .E,
      .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E,
      .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .E,
      .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .O, .O, .H, .H, .O, .O, .H, .H, .H, .O, .E, .E, .I, .E,
      .E, .I, .E, .I, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .O, .H,
      .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_224 : Solves 5832 5391 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .E, .E, .E, .E,
      .I, .E, .E, .E, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H,
      .I, .E, .I, .I, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H,
      .I, .E, .I, .I, .E, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w4_62 : Solves 1944 1503 :=
  CatalanMiddleWalk.split w5_62 w5_143 w5_224

private theorem w3_8 : Solves 648 207 :=
  CatalanMiddleWalk.split w4_8 w4_35 w4_62

private theorem w4_17 : Solves 1944 423 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O,
      .H, .H]
    (by decide +kernel)

private theorem w5_44 : Solves 5832 1071 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O,
      .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_125 : Solves 5832 3015 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .E,
      .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H,
      .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w6_206 : Solves 17496 4959 :=
  leaf
    [.O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .H, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_449 : Solves 17496 10791 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_692 : Solves 17496 16623 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_206 : Solves 5832 4959 :=
  CatalanMiddleWalk.split w6_206 w6_449 w6_692

private theorem w4_44 : Solves 1944 1071 :=
  CatalanMiddleWalk.split w5_44 w5_125 w5_206

private theorem w4_71 : Solves 1944 1719 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .H, .H, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D,
      .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I,
      .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H,
      .H, .I, .D, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_17 : Solves 648 423 :=
  CatalanMiddleWalk.split w4_17 w4_44 w4_71

private theorem w4_26 : Solves 1944 639 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H,
      .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E,
      .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .I, .E, .E, .E, .E,
      .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .I, .E, .I, .E, .E, .I, .I, .I, .I, .D,
      .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_53 : Solves 5832 1287 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .E, .E, .E, .E, .I, .D, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .H, .H, .O, .O, .H, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_134 : Solves 5832 3231 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .H, .H, .O, .O, .O, .E, .E,
      .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O, .O, .H, .O, .O, .E, .E, .E,
      .E, .E, .E, .I, .I, .D, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .O, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_215 : Solves 5832 5175 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_53 : Solves 1944 1287 :=
  CatalanMiddleWalk.split w5_53 w5_134 w5_215

private theorem w4_80 : Solves 1944 1935 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .H,
      .I, .D, .O, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O,
      .H, .O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .E, .I, .I, .I, .I, .D, .O, .H, .H, .I,
      .D, .O, .O, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_26 : Solves 648 639 :=
  CatalanMiddleWalk.split w4_26 w4_53 w4_80

private theorem w2_8 : Solves 216 207 :=
  CatalanMiddleWalk.split w3_8 w3_17 w3_26

private theorem w1_2 : Solves 72 63 :=
  CatalanMiddleWalk.split w2_2 w2_5 w2_8

theorem solved : Solves 24 15 :=
  CatalanMiddleWalk.split w1_0 w1_1 w1_2

#print axioms solved
end Row15

namespace Row27

private theorem w3_0 : Solves 2592 27 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w4_9 : Solves 7776 891 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .O, .H, .H, .O, .H, .H,
      .H, .H]
    (by decide +kernel)

private theorem w4_36 : Solves 7776 3483 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_63 : Solves 23328 6075 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_144 : Solves 23328 13851 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .I, .E, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_225 : Solves 23328 21627 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .O, .H, .H, .H,
      .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_63 : Solves 7776 6075 :=
  CatalanMiddleWalk.split w5_63 w5_144 w5_225

private theorem w3_9 : Solves 2592 891 :=
  CatalanMiddleWalk.split w4_9 w4_36 w4_63

private theorem w4_18 : Solves 7776 1755 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_45 : Solves 23328 4347 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O,
      .H, .H]
    (by decide +kernel)

private theorem w5_126 : Solves 23328 12123 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_207 : Solves 23328 19899 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O,
      .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O,
      .H, .H, .H, .H, .O, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_45 : Solves 7776 4347 :=
  CatalanMiddleWalk.split w5_45 w5_126 w5_207

private theorem w6_72 : Solves 69984 6939 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H,
      .I]
    (by decide +kernel)

private theorem w6_315 : Solves 69984 30267 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I,
      .I, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O,
      .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_558 : Solves 69984 53595 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .D, .O, .O,
      .O, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E,
      .I, .I, .D, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H,
      .H, .I, .D, .O, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H,
      .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_72 : Solves 23328 6939 :=
  CatalanMiddleWalk.split w6_72 w6_315 w6_558

private theorem w5_153 : Solves 23328 14715 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .H, .H, .O, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O,
      .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D]
    (by decide +kernel)

private theorem w5_234 : Solves 23328 22491 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .H, .H,
      .O, .O, .H, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H,
      .I, .D, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w4_72 : Solves 7776 6939 :=
  CatalanMiddleWalk.split w5_72 w5_153 w5_234

private theorem w3_18 : Solves 2592 1755 :=
  CatalanMiddleWalk.split w4_18 w4_45 w4_72

private theorem w2_0 : Solves 864 27 :=
  CatalanMiddleWalk.split w3_0 w3_9 w3_18

private theorem w4_3 : Solves 7776 315 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O,
      .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .O, .E, .E,
      .E, .E, .I, .D, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I,
      .I, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H,
      .O, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H,
      .H, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_30 : Solves 7776 2907 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O,
      .O, .H, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .E, .E,
      .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H,
      .H, .H, .H]
    (by decide +kernel)

private theorem w5_57 : Solves 23328 5499 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .E, .E,
      .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_138 : Solves 23328 13275 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .I, .D]
    (by decide +kernel)

private theorem w5_219 : Solves 23328 21051 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .E, .E,
      .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .O, .O, .O, .O, .H, .H, .I,
      .E, .I, .I, .I, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H,
      .H, .H]
    (by decide +kernel)

private theorem w4_57 : Solves 7776 5499 :=
  CatalanMiddleWalk.split w5_57 w5_138 w5_219

private theorem w3_3 : Solves 2592 315 :=
  CatalanMiddleWalk.split w4_3 w4_30 w4_57

private theorem w4_12 : Solves 7776 1179 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O,
      .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .H, .H, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_39 : Solves 7776 3771 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H,
      .H]
    (by decide +kernel)

private theorem w4_66 : Solves 7776 6363 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .H, .O,
      .H, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_12 : Solves 2592 1179 :=
  CatalanMiddleWalk.split w4_12 w4_39 w4_66

private theorem w3_21 : Solves 2592 2043 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .O,
      .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .O, .E, .E,
      .E, .E, .I, .D, .E, .I, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w2_3 : Solves 864 315 :=
  CatalanMiddleWalk.split w3_3 w3_12 w3_21

private theorem w4_6 : Solves 7776 603 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w4_33 : Solves 7776 3195 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H,
      .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w5_60 : Solves 23328 5787 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H,
      .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w5_141 : Solves 23328 13563 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_222 : Solves 23328 21339 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .I, .I, .D, .O,
      .H, .H, .H, .O, .H, .H, .O, .O, .O, .O, .H, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .E,
      .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .O, .E, .E,
      .E, .E, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_60 : Solves 7776 5787 :=
  CatalanMiddleWalk.split w5_60 w5_141 w5_222

private theorem w3_6 : Solves 2592 603 :=
  CatalanMiddleWalk.split w4_6 w4_33 w4_60

private theorem w4_15 : Solves 7776 1467 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .O,
      .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H,
      .H, .O, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_42 : Solves 7776 4059 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .H,
      .H, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D,
      .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .I, .I]
    (by decide +kernel)

private theorem w4_69 : Solves 7776 6651 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .H, .H, .O, .H, .H, .O, .H, .O, .O, .H, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I,
      .I, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I, .D,
      .O, .H, .H]
    (by decide +kernel)

private theorem w3_15 : Solves 2592 1467 :=
  CatalanMiddleWalk.split w4_15 w4_42 w4_69

private theorem w4_24 : Solves 7776 2331 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H, .O, .H, .H,
      .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_51 : Solves 7776 4923 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_78 : Solves 23328 7515 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O,
      .O, .O, .H, .H, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .I,
      .D, .O, .H, .O, .H, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_159 : Solves 23328 15291 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_240 : Solves 23328 23067 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .H, .O, .O,
      .H, .O, .H, .O, .H, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_78 : Solves 7776 7515 :=
  CatalanMiddleWalk.split w5_78 w5_159 w5_240

private theorem w3_24 : Solves 2592 2331 :=
  CatalanMiddleWalk.split w4_24 w4_51 w4_78

private theorem w2_6 : Solves 864 603 :=
  CatalanMiddleWalk.split w3_6 w3_15 w3_24

private theorem w1_0 : Solves 288 27 :=
  CatalanMiddleWalk.split w2_0 w2_3 w2_6

private theorem w5_1 : Solves 23328 123 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .E, .I,
      .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E,
      .I, .I, .D, .O, .H, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_82 : Solves 69984 7899 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H,
      .H]
    (by decide +kernel)

private theorem w6_325 : Solves 69984 31227 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .O, .H, .H, .H, .O, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_568 : Solves 69984 54555 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O,
      .H, .O, .H, .H, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .H,
      .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_82 : Solves 23328 7899 :=
  CatalanMiddleWalk.split w6_82 w6_325 w6_568

private theorem w5_163 : Solves 23328 15675 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .O, .O,
      .O, .H, .H, .I, .E, .I, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .H,
      .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_1 : Solves 7776 123 :=
  CatalanMiddleWalk.split w5_1 w5_82 w5_163

private theorem w5_28 : Solves 23328 2715 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O,
      .H, .O, .H, .H, .H, .H, .I, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .H, .H, .H,
      .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_109 : Solves 23328 10491 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .E, .E, .E, .I, .I, .I, .I, .D,
      .O, .H, .H, .H, .O, .H, .O, .H, .O, .H, .H, .O, .H, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I,
      .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_190 : Solves 23328 18267 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H]
    (by decide +kernel)

private theorem w4_28 : Solves 7776 2715 :=
  CatalanMiddleWalk.split w5_28 w5_109 w5_190

private theorem w4_55 : Solves 7776 5307 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .I, .I, .D]
    (by decide +kernel)

private theorem w3_1 : Solves 2592 123 :=
  CatalanMiddleWalk.split w4_1 w4_28 w4_55

private theorem w5_10 : Solves 23328 987 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H, .O, .H,
      .H, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .H,
      .H, .H, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_91 : Solves 23328 8763 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_172 : Solves 69984 16539 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .H, .O, .O, .O, .H, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .I, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_415 : Solves 69984 39867 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .O, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_658 : Solves 69984 63195 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w5_172 : Solves 23328 16539 :=
  CatalanMiddleWalk.split w6_172 w6_415 w6_658

private theorem w4_10 : Solves 7776 987 :=
  CatalanMiddleWalk.split w5_10 w5_91 w5_172

private theorem w5_37 : Solves 23328 3579 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O,
      .H, .O, .H, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .D, .O, .E, .E, .I,
      .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_118 : Solves 23328 11355 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .O, .H, .O, .O, .H, .O, .H, .O, .O, .O, .H, .H, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .E, .I,
      .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_199 : Solves 23328 19131 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .E, .I, .E, .I, .I, .I, .D, .O,
      .H, .H, .O, .H, .O, .H, .O, .H, .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O,
      .H, .O, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .I, .D, .O, .H, .H, .I, .D, .O, .O, .H, .H]
    (by decide +kernel)

private theorem w4_37 : Solves 7776 3579 :=
  CatalanMiddleWalk.split w5_37 w5_118 w5_199

private theorem w4_64 : Solves 7776 6171 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O,
      .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w3_10 : Solves 2592 987 :=
  CatalanMiddleWalk.split w4_10 w4_37 w4_64

private theorem w3_19 : Solves 2592 1851 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .H, .H,
      .H, .H]
    (by decide +kernel)

private theorem w2_1 : Solves 864 123 :=
  CatalanMiddleWalk.split w3_1 w3_10 w3_19

private theorem w5_4 : Solves 23328 411 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H,
      .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_85 : Solves 23328 8187 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H,
      .O, .H, .H, .O, .O, .H, .O, .H, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .E, .I, .I, .I,
      .I, .I, .D, .O, .H, .H, .H, .H, .O, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_166 : Solves 23328 15963 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D]
    (by decide +kernel)

private theorem w4_4 : Solves 7776 411 :=
  CatalanMiddleWalk.split w5_4 w5_85 w5_166

private theorem w4_31 : Solves 7776 3003 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H,
      .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_58 : Solves 7776 5595 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H,
      .O, .O, .H, .H, .H, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .E,
      .I, .D, .O, .O, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w3_4 : Solves 2592 411 :=
  CatalanMiddleWalk.split w4_4 w4_31 w4_58

private theorem w3_13 : Solves 2592 1275 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .I, .I, .I, .I]
    (by decide +kernel)

private theorem w5_22 : Solves 23328 2139 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .E, .E, .I,
      .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E,
      .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_103 : Solves 23328 9915 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .I, .E, .I, .I,
      .D, .O, .H, .O, .O, .H, .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .E,
      .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_184 : Solves 23328 17691 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .O, .O,
      .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .H,
      .O, .E, .E, .I, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .O, .H, .O, .H,
      .H, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .H,
      .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H,
      .H, .O, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_22 : Solves 7776 2139 :=
  CatalanMiddleWalk.split w5_22 w5_103 w5_184

private theorem w5_49 : Solves 23328 4731 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .E, .I, .I, .D,
      .O, .H, .O, .O, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .E, .I, .I,
      .D, .O, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_130 : Solves 69984 12507 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .I, .I,
      .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_373 : Solves 69984 35835 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w6_616 : Solves 69984 59163 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .H,
      .O, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_130 : Solves 23328 12507 :=
  CatalanMiddleWalk.split w6_130 w6_373 w6_616

private theorem w5_211 : Solves 23328 20283 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .I,
      .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w4_49 : Solves 7776 4731 :=
  CatalanMiddleWalk.split w5_49 w5_130 w5_211

private theorem w4_76 : Solves 7776 7323 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O,
      .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .O, .H,
      .H, .H]
    (by decide +kernel)

private theorem w3_22 : Solves 2592 2139 :=
  CatalanMiddleWalk.split w4_22 w4_49 w4_76

private theorem w2_4 : Solves 864 411 :=
  CatalanMiddleWalk.split w3_4 w3_13 w3_22

private theorem w4_7 : Solves 7776 699 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .O,
      .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_34 : Solves 7776 3291 :=
  leaf
    [.O, .O, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w4_61 : Solves 7776 5883 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I,
      .D, .O, .H, .O, .O, .O, .O, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .I, .I,
      .D, .O, .H, .H, .I, .D, .O, .H, .O, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_7 : Solves 2592 699 :=
  CatalanMiddleWalk.split w4_7 w4_34 w4_61

private theorem w4_16 : Solves 7776 1563 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O,
      .O, .O, .H, .O, .H, .O, .O, .O, .H, .O, .H, .H, .O, .H, .H, .I, .E, .I, .E, .I, .E, .E, .E, .E, .E,
      .I, .D, .O, .O, .O, .H, .O, .H, .H, .O, .H, .H, .H, .H, .H, .H, .I, .I, .E, .I, .E, .E, .E, .E, .E,
      .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_43 : Solves 7776 4155 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O,
      .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .I, .I, .I, .I,
      .D, .O, .H, .H, .H, .H, .O, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_70 : Solves 7776 6747 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H,
      .O, .H, .H, .I, .D, .O, .H, .O, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O,
      .H, .H, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O,
      .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_16 : Solves 2592 1563 :=
  CatalanMiddleWalk.split w4_16 w4_43 w4_70

private theorem w5_25 : Solves 23328 2427 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H,
      .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .I, .E, .E, .E, .I, .I, .D,
      .O, .H, .O, .H, .O, .H, .H, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_106 : Solves 69984 10203 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H,
      .O, .H, .O, .H, .H, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w6_349 : Solves 69984 33531 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .D, .E, .I, .I, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w6_592 : Solves 69984 56859 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O,
      .O, .O, .H, .O, .H, .O, .H, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_106 : Solves 23328 10203 :=
  CatalanMiddleWalk.split w6_106 w6_349 w6_592

private theorem w5_187 : Solves 23328 17979 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .D, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H,
      .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .H, .H, .O, .H, .H, .H,
      .H]
    (by decide +kernel)

private theorem w4_25 : Solves 7776 2427 :=
  CatalanMiddleWalk.split w5_25 w5_106 w5_187

private theorem w4_52 : Solves 7776 5019 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H,
      .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .I, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H,
      .O, .H, .H, .H, .H, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_79 : Solves 7776 7611 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .H, .H, .H, .H,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_25 : Solves 2592 2427 :=
  CatalanMiddleWalk.split w4_25 w4_52 w4_79

private theorem w2_7 : Solves 864 699 :=
  CatalanMiddleWalk.split w3_7 w3_16 w3_25

private theorem w1_1 : Solves 288 123 :=
  CatalanMiddleWalk.split w2_1 w2_4 w2_7

private theorem w6_2 : Solves 69984 219 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .E, .E, .I,
      .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H, .H, .O, .H, .O, .E,
      .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H,
      .H, .H, .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w6_245 : Solves 69984 23547 :=
  leaf
    [.O, .O, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .O,
      .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w6_488 : Solves 69984 46875 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O,
      .H, .O, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w5_2 : Solves 23328 219 :=
  CatalanMiddleWalk.split w6_2 w6_245 w6_488

private theorem w5_83 : Solves 23328 7995 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .E, .E, .I, .I, .E, .I, .I, .D, .O, .H, .O, .O, .O,
      .O, .H, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H,
      .H, .H, .O, .E, .E, .I, .D, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H,
      .O, .O, .H, .H, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .O, .O, .O, .O, .H, .O,
      .E, .E, .I, .I, .I, .I, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w5_164 : Solves 23328 15771 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .O, .H,
      .O, .O, .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H,
      .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_2 : Solves 7776 219 :=
  CatalanMiddleWalk.split w5_2 w5_83 w5_164

private theorem w4_29 : Solves 7776 2811 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .E, .E, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O,
      .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I,
      .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_56 : Solves 23328 5403 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .H, .H, .O, .O,
      .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w5_137 : Solves 23328 13179 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .E, .E, .I, .E, .I, .D,
      .O, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .I, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .H, .H, .H, .H, .O, .O, .O, .H, .H, .I, .E, .I, .I, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H,
      .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_218 : Solves 23328 20955 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .O, .H, .O,
      .H, .O, .H, .H, .H, .H, .I, .I, .E, .I, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H]
    (by decide +kernel)

private theorem w4_56 : Solves 7776 5403 :=
  CatalanMiddleWalk.split w5_56 w5_137 w5_218

private theorem w3_2 : Solves 2592 219 :=
  CatalanMiddleWalk.split w4_2 w4_29 w4_56

private theorem w3_11 : Solves 2592 1083 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H,
      .O, .H, .O, .H, .H, .H, .O, .H, .O, .H, .O, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .E, .E, .E,
      .E, .E, .E, .I, .I, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w3_20 : Solves 2592 1947 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .O, .O, .H,
      .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .I, .D, .O, .H,
      .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w2_2 : Solves 864 219 :=
  CatalanMiddleWalk.split w3_2 w3_11 w3_20

private theorem w5_5 : Solves 23328 507 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E,
      .I, .D, .O, .O, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .H, .H, .H, .O, .H, .H, .I, .E, .I, .E, .I,
      .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .D, .O,
      .H, .H, .I, .D]
    (by decide +kernel)

private theorem w5_86 : Solves 23328 8283 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O,
      .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O,
      .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H,
      .H, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w5_167 : Solves 23328 16059 :=
  leaf
    [.O, .E, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_5 : Solves 7776 507 :=
  CatalanMiddleWalk.split w5_5 w5_86 w5_167

private theorem w4_32 : Solves 7776 3099 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H,
      .O, .O, .H, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_59 : Solves 7776 5691 :=
  leaf
    [.O, .E, .E, .I, .E, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w3_5 : Solves 2592 507 :=
  CatalanMiddleWalk.split w4_5 w4_32 w4_59

private theorem w3_14 : Solves 2592 1371 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .I, .D]
    (by decide +kernel)

private theorem w4_23 : Solves 7776 2235 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .O,
      .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .H,
      .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_50 : Solves 7776 4827 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .I, .E, .I, .D, .O, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w4_77 : Solves 7776 7419 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .O,
      .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .E, .E, .E, .E, .I, .E, .I, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w3_23 : Solves 2592 2235 :=
  CatalanMiddleWalk.split w4_23 w4_50 w4_77

private theorem w2_5 : Solves 864 507 :=
  CatalanMiddleWalk.split w3_5 w3_14 w3_23

private theorem w2_8 : Solves 864 795 :=
  leaf
    [.D]
    (by decide +kernel)

private theorem w1_2 : Solves 288 219 :=
  CatalanMiddleWalk.split w2_2 w2_5 w2_8

theorem solved : Solves 96 27 :=
  CatalanMiddleWalk.split w1_0 w1_1 w1_2

#print axioms solved
end Row27

namespace Row91

private theorem w3_0 : Solves 2592 91 :=
  leaf
    [.E, .I, .E, .I, .I, .I]
    (by decide +kernel)

private theorem w3_9 : Solves 2592 955 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .E,
      .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E,
      .E, .I, .D, .O, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .E, .E, .I, .E, .I, .E,
      .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .O, .H, .O, .H, .O, .O, .E, .E, .E, .E,
      .I, .E, .I, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .O, .H,
      .H, .I, .D, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H,
      .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_18 : Solves 7776 1819 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .E,
      .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E,
      .E, .I, .D, .O, .O, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .I, .I, .I, .E, .E, .I, .E, .I, .E,
      .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .H, .H, .H, .H, .H, .I, .E, .E, .E, .I, .I, .E, .I, .I, .D,
      .O, .H, .O, .O, .O, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O,
      .E, .E, .I, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_45 : Solves 7776 4411 :=
  leaf
    [.E, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w4_72 : Solves 7776 7003 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H,
      .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .H, .H,
      .O, .H, .O, .E, .E, .I, .I, .E, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w3_18 : Solves 2592 1819 :=
  CatalanMiddleWalk.split w4_18 w4_45 w4_72

private theorem w2_0 : Solves 864 91 :=
  CatalanMiddleWalk.split w3_0 w3_9 w3_18

private theorem w3_3 : Solves 2592 379 :=
  leaf
    [.O, .E, .E, .I, .I, .D]
    (by decide +kernel)

private theorem w3_12 : Solves 2592 1243 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .O, .H,
      .O, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O,
      .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_21 : Solves 7776 2107 :=
  leaf
    [.E, .E, .E, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w4_48 : Solves 7776 4699 :=
  leaf
    [.O, .E, .E, .E, .E, .E, .E, .I, .E, .I, .I, .D, .O, .H, .O, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I,
      .E, .E, .I, .D, .O, .O, .O, .O, .O, .E, .E, .E, .E, .I, .E, .I, .D, .O, .O, .H, .O, .O, .H, .O, .H,
      .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .E, .I, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H,
      .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_75 : Solves 7776 7291 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .O, .O,
      .H, .H, .O, .O, .O, .H, .O, .E, .E, .I, .I, .I, .E, .E, .I, .D, .O, .O, .O, .O, .O, .O, .E, .E, .E,
      .E, .I, .E, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_21 : Solves 2592 2107 :=
  CatalanMiddleWalk.split w4_21 w4_48 w4_75

private theorem w2_3 : Solves 864 379 :=
  CatalanMiddleWalk.split w3_3 w3_12 w3_21

private theorem w2_6 : Solves 864 667 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .I, .I, .D]
    (by decide +kernel)

private theorem w1_0 : Solves 288 91 :=
  CatalanMiddleWalk.split w2_0 w2_3 w2_6

private theorem w3_1 : Solves 2592 187 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .E, .E, .E, .E, .E, .E, .E,
      .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .O, .H, .H, .H,
      .O, .H, .H, .O, .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .I]
    (by decide +kernel)

private theorem w3_10 : Solves 2592 1051 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .O, .H, .O,
      .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E, .I, .E, .E, .E, .I, .I, .D, .E, .I, .I, .D, .O, .H, .O,
      .O, .H, .O, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O,
      .E, .E, .E, .E, .E, .E, .I, .I, .I, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .O, .H, .O, .H, .H, .H,
      .O, .H, .H]
    (by decide +kernel)

private theorem w4_19 : Solves 7776 1915 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .E, .E, .E, .E, .E, .E, .I, .E, .I,
      .D, .O, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O, .H, .H, .I, .D, .O, .O, .H, .H, .H,
      .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_46 : Solves 7776 4507 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .O, .E, .E, .E, .E, .I, .E, .I, .E,
      .E, .E, .I, .I, .D, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H, .O, .O, .H, .O, .E, .E, .I, .I,
      .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .H, .O, .H, .H, .O, .H, .H, .H, .O, .E, .E, .I,
      .E, .E, .I, .E, .I, .I, .I, .I, .I, .D, .O, .H, .H, .H, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .I,
      .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .O, .O, .H, .O, .H, .H, .H, .H, .O, .E, .E, .E,
      .E, .E, .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w4_73 : Solves 7776 7099 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .O, .O, .O, .O, .H, .O, .E, .E, .I, .I, .E, .E, .E, .E, .E,
      .E, .I, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .H, .H, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w3_19 : Solves 2592 1915 :=
  CatalanMiddleWalk.split w4_19 w4_46 w4_73

private theorem w2_1 : Solves 864 187 :=
  CatalanMiddleWalk.split w3_1 w3_10 w3_19

private theorem w3_4 : Solves 2592 475 :=
  leaf
    [.E, .I, .D]
    (by decide +kernel)

private theorem w4_13 : Solves 7776 1339 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .E, .I, .D, .O, .O, .H,
      .H, .H, .O, .O, .H, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I]
    (by decide +kernel)

private theorem w4_40 : Solves 7776 3931 :=
  leaf
    [.O, .E, .E, .I, .I, .E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E,
      .E, .E, .I, .E, .I, .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .O, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w4_67 : Solves 7776 6523 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .E, .E, .I, .E, .E, .I, .E, .E, .E,
      .I, .I, .I, .D, .O, .H, .H, .O, .O, .H, .O, .H, .H, .H, .O, .H, .O, .H, .H, .O, .O, .E, .E, .E, .E,
      .E, .E, .I, .I, .E, .I, .I, .I, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H,
      .H, .O, .H, .H, .H]
    (by decide +kernel)

private theorem w3_13 : Solves 2592 1339 :=
  CatalanMiddleWalk.split w4_13 w4_40 w4_67

private theorem w3_22 : Solves 2592 2203 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .E, .I, .I, .D, .O, .H, .O, .O, .H, .O, .H, .O,
      .O, .O, .O, .E, .E, .E, .E, .I, .E, .E, .E, .E, .E, .I, .I, .I, .E, .I, .E, .I, .D, .O, .O, .H, .O,
      .H, .H, .I, .D, .O, .O, .H, .H, .O, .H, .H, .I, .E, .I, .D, .O, .O, .H, .H, .H, .H, .H]
    (by decide +kernel)

private theorem w2_4 : Solves 864 475 :=
  CatalanMiddleWalk.split w3_4 w3_13 w3_22

private theorem w3_7 : Solves 2592 763 :=
  leaf
    [.E, .E, .E, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .H, .O, .H, .H, .O, .E, .E, .E, .E, .I, .E, .I,
      .I, .I, .D, .O, .H, .H, .O, .H, .O, .H, .H, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w3_16 : Solves 2592 1627 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .E, .E, .I, .D, .O, .O, .O, .H, .O, .O, .O, .O, .H, .H, .H, .O, .E, .E, .E, .E,
      .E, .E, .E, .E, .I, .I, .I, .I, .D, .O, .H, .H, .H, .O, .H, .O, .H, .H, .H, .O, .E, .E, .I, .I, .E,
      .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H]
    (by decide +kernel)

private theorem w4_25 : Solves 7776 2491 :=
  leaf
    [.O, .O, .H, .O, .O, .E, .E, .E, .E, .E, .E, .I, .I, .D, .O, .H, .O, .H, .O, .O, .H, .O, .E, .E, .I, .E,
      .E, .E, .E, .I, .E, .I, .I, .D, .O, .E, .E, .I, .I, .I, .D, .O, .H, .H, .I, .D, .O, .H, .H, .O, .H,
      .H, .I]
    (by decide +kernel)

private theorem w4_52 : Solves 7776 5083 :=
  leaf
    [.O, .O, .H, .O, .E, .E, .I, .E, .E, .I, .D, .E, .I, .I, .D, .O, .H]
    (by decide +kernel)

private theorem w4_79 : Solves 7776 7675 :=
  leaf
    [.O, .E, .E, .I, .E, .E, .I, .I, .D, .O, .H, .O, .H, .H]
    (by decide +kernel)

private theorem w3_25 : Solves 2592 2491 :=
  CatalanMiddleWalk.split w4_25 w4_52 w4_79

private theorem w2_7 : Solves 864 763 :=
  CatalanMiddleWalk.split w3_7 w3_16 w3_25

private theorem w1_1 : Solves 288 187 :=
  CatalanMiddleWalk.split w2_1 w2_4 w2_7

private theorem w1_2 : Solves 288 283 :=
  leaf
    [.E, .I, .I]
    (by decide +kernel)

theorem solved : Solves 96 91 :=
  CatalanMiddleWalk.split w1_0 w1_1 w1_2

#print axioms solved
end Row91

end CollatzConjecture.CatalanMiddleData

/-!
# The missing middle at v = 32t + 23 suffices

The two successful trajectories meet after five shortcut applications.
Every first failure forces one on this single progression. Equivalently
the only required implication is from 54t + 40 to 54t + 39. That
implication remains open.
-/
namespace CollatzConjecture.CatalanMiddle

open Function
open CatalanMiddleBase
open CatalanMiddleWalk (License)

set_option maxHeartbeats 4200000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {m t x : ℕ}

def Test (P : ℕ → Prop) : Prop :=
  ∀ t : ℕ, P (54*t+40) → P (54*t+39)

def Gap (P : ℕ → Prop) (t : ℕ) : Prop :=
  P (54*t+40) ∧ ¬P (54*t+39)

def Prior (P : ℕ → Prop) (t : ℕ) : Prop :=
  ∀ j : ℕ, j < t → P (54*j+40) → P (54*j+39)

theorem coincident (t : ℕ) :
    shortcutStep^[5] (32*t+23) = 27*t+20 ∧
    shortcutStep^[5] (3*(32*t+23)) = 27*t+20 ∧
    shortcutStep^[6] (6*(32*t+23)+1) = 81*t+59 := by
  constructor
  · rw [show 32*t+23 = 23+2^5*t by omega, shortcutIterate_add_pow,
      show shortcutStep^[5] 23 = 20 by decide, show shortcutSlope 5 23 = 27 by decide]
    omega
  constructor
  · rw [show 3*(32*t+23) = 69+2^5*(3*t) by omega, shortcutIterate_add_pow,
      show shortcutStep^[5] 69 = 20 by decide, show shortcutSlope 5 69 = 9 by decide]
    omega
  rw [show 6*(32*t+23)+1 = 139+2^6*(3*t) by omega, shortcutIterate_add_pow,
    show shortcutStep^[6] 139 = 59 by decide, show shortcutSlope 6 139 = 27 by decide]
  omega

private theorem label (i : Inv P) (k x : ℕ) : P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (i _)

theorem lower (i : Inv P) (t : ℕ) : P (18*t+13) ↔ P (54*t+40) := by
  have e := turn i (x:=18*t+13) (y:=27*t+20) (by omega) (by omega)
  rw [show 54*t+40=2*(27*t+20) by omega, halves i]
  exact e

theorem gap_iff (i : Inv P) (t : ℕ) : Gap P t ↔ Missing P (32*t+23) := by
  obtain ⟨a,b,c⟩ := coincident t
  have a' := label i 5 (32*t+23)
  have b' := label i 5 (3*(32*t+23))
  have c' := label i 6 (6*(32*t+23)+1)
  rw [a] at a'
  rw [b] at b'
  rw [c] at c'
  have l : P (54*t+40) ↔ P (27*t+20) := by
    rw [show 54*t+40=2*(27*t+20) by omega, halves i]
  have h := turn i (x:=54*t+39) (y:=81*t+59) (by omega) (by omega)
  constructor
  · rintro ⟨yes,no⟩
    exact ⟨by omega, a'.mpr (l.mp yes), fun g => no (h.mpr (c'.mp g)), b'.mpr (l.mp yes)⟩
  intro g
  exact ⟨l.mpr (a'.mp g.start), fun r => g.middle (c'.mpr (h.mp r))⟩

theorem eliminate (i : Inv P) (h : First P m) (l : License P m) : False := by
  have a := rows i h
  rcases a with a | a | a | a
  · obtain ⟨j,rfl⟩ : ∃ j, m=24*j+7 := ⟨m/24,by omega⟩
    exact CatalanMiddleData.Row7.solved P i j h l
  · obtain ⟨j,rfl⟩ : ∃ j, m=24*j+15 := ⟨m/24,by omega⟩
    exact CatalanMiddleData.Row15.solved P i j h l
  · obtain ⟨j,rfl⟩ : ∃ j, m=96*j+27 := ⟨m/96,by omega⟩
    exact CatalanMiddleData.Row27.solved P i j h l
  obtain ⟨j,rfl⟩ : ∃ j, m=96*j+91 := ⟨m/96,by omega⟩
  exact CatalanMiddleData.Row91.solved P i j h l

theorem witness (i : Inv P) (h : First P m) :
    ∃ t, m ≤ 54*t+39 ∧ t ≤ 102*m ∧ Gap P t ∧ Prior P t ∧ Missing P (32*t+23) := by
  classical
  have e : ∃ t, t ≤ 102*m ∧ Gap P t := by
    by_contra no
    apply eliminate i h
    intro t k y
    by_contra r
    exact no ⟨t,k,(lower i t).mp y,r⟩
  obtain ⟨k,g⟩ := Nat.find_spec e
  refine ⟨Nat.find e,?_,k,g,?_,(gap_iff i _).mp g⟩
  · exact le_of_not_gt fun l => g.2 (h.earlier _ (by omega) l)
  intro j lt p
  by_contra no
  exact Nat.find_min e lt ⟨le_trans (le_of_lt lt) k,p,no⟩

theorem interval (i : Inv P) (o : P 1) (a : Prior P t) (p : 0 < x)
    (b : 102*x < t) : P x := by
  by_contra no
  obtain ⟨m,k,h⟩ := CatalanMiddleBase.first o p no
  exact eliminate i h fun j l v => a j (by omega) ((lower i _).mp v)

theorem complete (i : Inv P) (o : P 1) (r : Test P) : ∀ x, 0 < x → P x := by
  intro x p
  by_contra no
  obtain ⟨_,_,h⟩ := CatalanMiddleBase.first o p no
  exact eliminate i h fun t _ y => r t ((lower i t).mp y)

/-- The reduction from all odd buyers to the one residue. -/
theorem test_iff (i : Inv P) (o : P 1) : Test P ↔ CatalanMiddleBase.Complete P := by
  constructor
  · exact fun r _ _ _ _ => complete i o r _ (by omega)
  intro r t y
  by_contra no
  have g := (gap_iff i t).mp ⟨y,no⟩
  exact g.middle (r _ g.odd g.start g.last)

private theorem reachInv : Inv ReachesOne := by
  intro x
  obtain ⟨j,e⟩ := exists_collatzIterate_eq_shortcutIterate 1 x
  change collatzStep^[j] x = shortcutStep x at e
  rw [←e, reachesOne_iff_iterate]

theorem byFate (K : Prop → Prop) :
    ¬CatalanDimerPartner.Remaining K ↔ Test (Good K) := by
  rw [CatalanDimerPartner.remaining_iff]
  constructor
  · intro no t _
    by_contra bad
    unfold Good at bad
    exact no ⟨54*t+39,by omega,(not_imp.mp bad).2,(not_imp.mp bad).1⟩
  rintro test ⟨x,p,n,k⟩
  exact n (complete (CatalanMiddleBase.inv K) (CatalanMiddleBase.one K) test x p k)

theorem noNontrivialCycle_iff : NoNontrivialCycle ↔ Test (Good (fun b => b)) :=
  CatalanDimerPartner.noNontrivialCycle_iff.trans (byFate _)

theorem noDivergentOrbit_iff : NoDivergentOrbit ↔ Test (Good (fun b => ¬b)) :=
  CatalanDimerPartner.noDivergentOrbit_iff.trans (byFate _)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Test ReachesOne := by
  constructor
  · exact fun both t _ => collatz_of_open_steps both.1 both.2 _ (by omega)
  intro r
  have h := complete reachInv ⟨0,rfl⟩ r
  exact ⟨noNontrivialCycle_iff.mpr (fun t _ _ => h _ (by omega)),
    noDivergentOrbit_iff.mpr (fun t _ _ => h _ (by omega))⟩

#print axioms coincident
#print axioms lower
#print axioms gap_iff
#print axioms eliminate
#print axioms witness
#print axioms interval
#print axioms complete
#print axioms test_iff
#print axioms open_steps_iff
#print axioms noNontrivialCycle_iff
#print axioms noDivergentOrbit_iff

end CollatzConjecture.CatalanMiddle
