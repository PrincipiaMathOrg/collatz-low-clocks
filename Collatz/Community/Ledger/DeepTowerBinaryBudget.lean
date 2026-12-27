import Collatz.Community.Ledger.TowerJumpIsCollatz
import Mathlib.Data.Nat.Factorization.Basic

/-!
# A finite bound for the level-two binary comparisons

Let P be invariant under the shortcut Collatz step, with P 1 true.
To establish P n for every positive n up to N it suffices to know the
implication from P (4*u - 1) to P (8*u - 1) for positive u at most 3*N.
When N is a multiple of nine one may instead use 3^11*u ≤ 2^19*N.

The certificate splits positive shifted indices x = n+1 ≥ 3 into 472
arithmetic progressions. Each path leads to a strictly smaller positive n.
The checker verifies the size of u at each use of a binary comparison.
-/

namespace CollatzConjecture.DeepTowerBinaryBudget

open TowerJumpIsCollatz

private abbrev F (P : ℕ → Prop) (x : ℕ) := P (x - 1)

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

include hp

private theorem oddEdge {x y : ℕ} (eqn : x+1 = 2*y) : F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_even _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

private theorem evenEdge {x y : ℕ} (hx : 0 < x) (eqn : 3*x = 2*y) :
    F P x ↔ F P y := by
  have e : shortcutStep (x-1) = y-1 := by rw [ss_odd _ (by omega)]; omega
  simpa only [F,e] using hp (x-1)

/-- At an odd point of residue three both labels meet after two steps. -/
private theorem freeJump {x : ℕ} (hx : x % 4 = 3) : F P x ↔ F P (3*x) := by
  let q := x/4
  have ex : x = 4*q+3 := by dsimp [q]; omega
  exact (oddEdge hp (y:=2*q+2) (by omega)).trans
    ((evenEdge hp (y:=3*q+3) (by omega) (by omega)).trans
    (((oddEdge hp (x:=6*q+5) (by omega)).symm).trans
    (oddEdge hp (x:=3*x) (by omega)).symm))

/-- Binary comparisons available when proving a label up to `N`. -/
def BinaryThrough (P : ℕ → Prop) (N : ℕ) : Prop :=
  ∀ u : ℕ, 0 < u → u ≤ 3*N → (N % 9 = 0 → 177147*u ≤ 524288*N) → P (4*u-1) → P (8*u-1)

/-- A descent for every member of one affine progression. -/
private def Descent (P : ℕ → Prop) (a b : ℕ) : Prop :=
  ∀ t N : ℕ, a*t+b-1 ≤ N → BinaryThrough P N → ∃ y, 2 ≤ y ∧ y < a*t+b ∧ (F P y → F P (a*t+b))

omit hp in
private theorem splitTwo {a b : ℕ} (h0 : Descent P (2*a) b)
    (h1 : Descent P (2*a) (b+a)) : Descent P a b := by
  intro t
  rcases Nat.mod_two_eq_zero_or_one t with e | o
  · have et : t = 2*(t/2) := by omega
    simpa only [show a*t+b = (2*a)*(t/2)+b by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h0 (t/2)
  · have et : t = 2*(t/2)+1 := by omega
    simpa only [show a*t+b = (2*a)*(t/2)+(b+a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h1 (t/2)

omit hp in
private theorem splitThree {a b : ℕ} (h0 : Descent P (3*a) b)
    (h1 : Descent P (3*a) (b+a)) (h2 : Descent P (3*a) (b+2*a)) : Descent P a b := by
  intro t
  have rem : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases rem with r | r | r
  · have et : t = 3*(t/3) := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+b by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h0 (t/3)
  · have et : t = 3*(t/3)+1 := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+(b+a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h1 (t/3)
  · have et : t = 3*(t/3)+2 := by omega
    simpa only [show a*t+b = (3*a)*(t/3)+(b+2*a) by
      calc _ = _ := congrArg (fun z => a*z+b) et
           _ = _ := by ring] using h2 (t/3)


private abbrev Aff := ℕ × ℕ

private def atIndex (p : Aff) (t : ℕ) := p.1*t + p.2

/-- Check that L*x+s = R*y holds throughout two progressions. -/
private def aligns (L : ℕ) (x : Aff) (s R : ℕ) (y : Aff) : Bool :=
  decide (L*x.1 = R*y.1 ∧ L*x.2+s = R*y.2)

omit hp in
private theorem aligns_sound {L s R : ℕ} {x y : Aff} (h : aligns L x s R y = true) (t : ℕ) :
    L*atIndex x t+s = R*atIndex y t := by
  obtain ⟨h1,h2⟩ := of_decide_eq_true h
  unfold atIndex
  calc L*(x.1*t+x.2)+s = (L*x.1)*t+(L*x.2+s) := by ring
       _ = R*(y.1*t+y.2) := by rw [h1,h2]; ring

private def residue (p : Aff) (m r : ℕ) : Bool := decide (p.1 % m = 0 ∧ p.2 % m = r)

omit hp in
private theorem residue_sound {p : Aff} {m r : ℕ} (h : residue p m r = true) (t : ℕ) :
    atIndex p t % m = r := by
  obtain ⟨h0,hr⟩ := of_decide_eq_true h
  unfold atIndex
  rw [Nat.add_mod, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod, hr]

/-- A path is followed from the proposed parent toward its cheaper predecessor.
The moves J and j use the unconditional merge. The binary move p runs from 8u to 4u and its guard verifies the price of u. -/
private inductive Move where
  | halfOdd | invHalfOdd | toThree | toTwo | freeUp | freeDown | binaryDown

private def parseMove : Char → Option Move
  | 'A' => some .halfOdd
  | 'a' => some .invHalfOdd
  | 'B' => some .toThree
  | 'b' => some .toTwo
  | 'J' => some .freeUp
  | 'j' => some .freeDown
  | 'p' => some .binaryDown
  | _ => none

private def next (m : Move) (x : Aff) : Aff :=
  match m with
  | .halfOdd => (x.1/2, (x.2+1)/2)
  | .invHalfOdd => (2*x.1, 2*x.2-1)
  | .toThree => (3*x.1/2, 3*x.2/2)
  | .toTwo => (2*x.1/3, 2*x.2/3)
  | .freeUp => (3*x.1,3*x.2)
  | .freeDown => (x.1/3,x.2/3)
  | .binaryDown => (x.1/2,x.2/2)

/-- A root slope divisible by nine pins every parent to its base residue.
For a multiple-of-nine target bound, the gap to the next multiple can be used in the price. -/
private def gap (budget : Aff) : ℕ :=
  if budget.1 % 9 = 0 then (9-budget.2%9)%9 else 0

omit hp in
private theorem gap_le {budget : Aff} (t N : ℕ) (hle : atIndex budget t ≤ N)
    (hN : N % 9 = 0) : atIndex budget t + gap budget ≤ N := by
  by_cases h : budget.1 % 9 = 0
  · have r : atIndex budget t % 9 = budget.2 % 9 := by
      unfold atIndex
      rw [Nat.add_mod, Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
    simp only [gap, ite_eq_left h]
    omega
  · simpa [gap,h] using hle

private def within (u budget : Aff) : Bool :=
  decide (u.1 ≤ 3*budget.1 ∧ u.2 ≤ 3*budget.2 ∧
     177147*u.1 ≤ 524288*budget.1 ∧ 177147*u.2 ≤ 524288*(budget.2 + gap budget))

omit hp in
private theorem within_sound {u budget : Aff} (h : within u budget = true) (t N : ℕ)
    (hle : atIndex budget t ≤ N) :
    atIndex u t ≤ 3*N ∧ (N % 9 = 0 → 177147*atIndex u t ≤ 524288*N) := by
  obtain ⟨a,b,c,d⟩ := of_decide_eq_true h
  have basic := Nat.add_le_add (Nat.mul_le_mul_right t a) b
  have sharp := Nat.add_le_add (Nat.mul_le_mul_right t c) d
  have e1 : (3*budget.1)*t+3*budget.2 = 3*atIndex budget t := by unfold atIndex; ring
  rw [e1] at basic
  constructor
  · exact basic.trans (Nat.mul_le_mul_left 3 hle)
  · intro hN
    have e2 : (177147*u.1)*t + 177147*u.2 = 177147*atIndex u t := by unfold atIndex; ring
    have e3 : (524288*budget.1)*t + 524288*(budget.2+gap budget) =
        524288*(atIndex budget t + gap budget) := by unfold atIndex; ring
    rw [e2,e3] at sharp
    exact sharp.trans (Nat.mul_le_mul_left _ (gap_le t N hle hN))

private def permitted (m : Move) (budget x y : Aff) : Bool :=
  match m with
  | .halfOdd => aligns 1 x 1 2 y
  | .invHalfOdd => aligns 1 y 1 2 x
  | .toThree => decide (0 < x.2) && aligns 3 x 0 2 y
  | .toTwo => decide (0 < y.2) && aligns 3 y 0 2 x
  | .freeUp => residue x 4 3 && aligns 3 x 0 1 y
  | .freeDown => residue y 4 3 && aligns 3 y 0 1 x
  | .binaryDown =>
    let u : Aff := (x.1/8,x.2/8)
    decide (0 < u.2) && aligns 8 u 0 1 x && aligns 4 u 0 1 y && within u budget

private theorem permitted_sound {budget x y : Aff} (m : Move)
    (hm : permitted m budget x y = true) (t N : ℕ) (hle : atIndex budget t ≤ N) (h : BinaryThrough P N) :
    F P (atIndex y t) → F P (atIndex x t) := by
  have pos (p : Aff) (h0 : 0 < p.2) : 0 < atIndex p t := by unfold atIndex; omega
  cases m with
  | halfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mpr
  | invHalfOdd =>
    exact (oddEdge hp (by simpa using aligns_sound hm t)).mp
  | toThree =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos x (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mpr
  | toTwo =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    exact (evenEdge hp (pos y (of_decide_eq_true p)) (by simpa using aligns_sound e t)).mp
  | freeUp =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    have eqv : 3*atIndex x t = atIndex y t := by simpa using aligns_sound e t
    rw [← eqv]
    exact (freeJump hp (residue_sound p t)).mpr
  | freeDown =>
    obtain ⟨p,e⟩ := Bool.and_eq_true_iff.mp hm
    have eqv : 3*atIndex y t = atIndex x t := by simpa using aligns_sound e t
    rw [← eqv]
    exact (freeJump hp (residue_sound p t)).mp
  | binaryDown =>
    let u : Aff := (x.1/8,x.2/8)
    obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp hm
    obtain ⟨ab,e4⟩ := Bool.and_eq_true_iff.mp ab
    obtain ⟨positive,e8⟩ := Bool.and_eq_true_iff.mp ab
    have eq8 : 8*atIndex u t = atIndex x t := by simpa using aligns_sound e8 t
    have eq4 : 4*atIndex u t = atIndex y t := by simpa using aligns_sound e4 t
    rw [← eq8, ← eq4]
    obtain ⟨cheap,sharp⟩ := within_sound c t N hle
    exact h (atIndex u t) (pos u (of_decide_eq_true positive)) cheap sharp

private def replay (budget x : Aff) : List Char → Option Aff
  | [] => some x
  | c :: w => do
    let m ← parseMove c
    let y := next m x
    if permitted m budget x y then replay budget y w else none

private theorem replay_sound (w : List Char) (budget x z : Aff)
    (hw : replay budget x w = some z) (t N : ℕ) (hle : atIndex budget t ≤ N) (h : BinaryThrough P N) : F P (atIndex z t) → F P (atIndex x t) := by
  induction w generalizing x with
  | nil =>
    have e : x = z := Option.some.inj hw
    rw [e]; exact id
  | cons c w ih =>
    cases e : parseMove c with
    | none => simp [replay, e] at hw
    | some m =>
      by_cases ok : permitted m budget x (next m x) = true
      · have hx : replay budget (next m x) w = some z := by simpa [replay,e,ok] using hw
        exact fun hz => permitted_sound hp m ok t N hle h (ih _ hx hz)
      · simp [replay,e,ok] at hw

private def validLeaf (x : Aff) (word : String) : Bool :=
  match replay (x.1,x.2-1) x word.toList with
  | some y => decide (0 < x.2 ∧ 2 ≤ y.2 ∧ y.1 ≤ x.1 ∧ y.2 < x.2)
  | none => false

private theorem validLeaf_sound (a b : ℕ) (w : String)
    (v : validLeaf (a,b) w = true) : Descent P a b := by
  cases e : replay (a,b-1) (a,b) w.toList with
  | none => simp [validLeaf,e] at v
  | some z =>
    have ⟨hb,lo,sl,base⟩ : 0 < b ∧ 2 ≤ z.2 ∧ z.1 ≤ a ∧ z.2 < b := by simpa [validLeaf,e] using v
    intro t N hle h
    have budget : atIndex (a,b-1) t = a*t+b-1 := by change a*t+(b-1)=a*t+b-1; omega
    refine ⟨atIndex z t, ?_, ?_, replay_sound hp _ _ _ _ e t N (budget ▸ hle) h⟩
    · unfold atIndex; omega
    · unfold atIndex; exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right t sl) base

private inductive Tree where
  | leaf : String → Tree
  | two : Tree → Tree → Tree
  | three : Tree → Tree → Tree → Tree

private def validTree : Tree → ℕ → ℕ → Bool
  | .leaf w, a, b => validLeaf (a,b) w
  | .two s t, a, b => validTree s (2*a) b && validTree t (2*a) (b+a)
  | .three r s t, a, b =>
    validTree r (3*a) b && validTree s (3*a) (b+a) && validTree t (3*a) (b+2*a)

private theorem validTree_sound (tr : Tree) (a b : ℕ)
    (ht : validTree tr a b = true) : Descent P a b := by
  induction tr generalizing a b with
  | leaf w => exact validLeaf_sound hp a b w ht
  | two s t ihs iht =>
    have ⟨hs,ht'⟩ := Bool.and_eq_true_iff.mp ht
    exact splitTwo (ihs _ _ hs) (iht _ _ ht')
  | three r s t ihr ihs iht =>
    have ⟨hrs,ht'⟩ := Bool.and_eq_true_iff.mp ht
    have ⟨hr,hs⟩ := Bool.and_eq_true_iff.mp hrs
    exact splitThree (ihr _ _ hr) (ihs _ _ hs) (iht _ _ ht')

/- Each leaf covers one progression of positive indices. The letters are the
seven elementary moves defined in `parseMove`. -/
set_option Elab.async false

private def block1 : Tree :=
  (.leaf "A")

private theorem block1_sound : Descent P 2 3 :=
  validTree_sound hp block1 2 3 (by decide +kernel)

private def block2 : Tree :=
  (.leaf "BBj")

private theorem block2_sound : Descent P 48 4 :=
  validTree_sound hp block2 48 4 (by decide +kernel)

private def block3 : Tree :=
  (.three
  (.leaf "BBAp")
  (.leaf "BBAp")
  (.leaf "BBAp"))

private theorem block3_sound : Descent P 192 28 :=
  validTree_sound hp block3 192 28 (by decide +kernel)

private def block4 : Tree :=
  (.leaf "BBJAJaababababbbbpBBBAAAAj")

private theorem block4_sound : Descent P 3456 124 :=
  validTree_sound hp block4 3456 124 (by decide +kernel)

private def block5 : Tree :=
  (.leaf "BBJbbbabbbpB")

private theorem block5_sound : Descent P 3456 1276 :=
  validTree_sound hp block5 3456 1276 (by decide +kernel)

private def block6 : Tree :=
  (.leaf "BBABBABA")

private theorem block6_sound : Descent P 6912 2428 :=
  validTree_sound hp block6 6912 2428 (by decide +kernel)

private def block7 : Tree :=
  (.leaf "BBABBAp")

private theorem block7_sound : Descent P 13824 5884 :=
  validTree_sound hp block7 13824 5884 (by decide +kernel)

private def block8 : Tree :=
  (.leaf "BBABBJbbaabaaabbbabbbpBBAABABBABjA")

private theorem block8_sound : Descent P 41472 12796 :=
  validTree_sound hp block8 41472 12796 (by decide +kernel)

private def block9 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block9_sound : Descent P 995328 26620 :=
  validTree_sound hp block9 995328 26620 (by decide +kernel)

private def block10 : Tree :=
  (.two
  (.three
    (.leaf "aJbaaababbbpBBjaababbbpBBAAABBABA")
    (.leaf "aJbaaaaabbbbabbbpBBAABAABABA")
    (.two
      (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBbpabbbpBBAA")
      (.leaf "BBABBABBABBABBAA")))
  (.leaf "BBABBABBABBAp"))

private theorem block10_sound : Descent P 11943936 524284 :=
  validTree_sound hp block10 11943936 524284 (by decide +kernel)

private def block11 : Tree :=
  (.two
  (.leaf "BBABBABBABBABj")
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpBbpabbbpBBAA"))

private theorem block11_sound : Descent P 11943936 6496252 :=
  validTree_sound hp block11 11943936 6496252 (by decide +kernel)

private def block12 : Tree :=
  (.leaf "aJaabaabbababbbpBBAAAABABA")

private theorem block12_sound : Descent P 5971968 2514940 :=
  validTree_sound hp block12 5971968 2514940 (by decide +kernel)

private def block13 : Tree :=
  (.two
  (.leaf "BBABBABBABBAp")
  (.three
    (.leaf "aJbaaababbbpabbbpBBjA")
    (.two
      (.leaf "BBABBABBABBABBAA")
      (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBbpabbbpBBAA"))
    (.leaf "BBJbbaabbaababbabbbpBBAAbp")))

private theorem block13_sound : Descent P 11943936 4505596 :=
  validTree_sound hp block13 11943936 4505596 (by decide +kernel)

private def block14 : Tree :=
  (.two
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpBbpabbbpBBAA")
  (.leaf "BBABBABBABBABj"))

private theorem block14_sound : Descent P 11943936 10477564 :=
  validTree_sound hp block14 11943936 10477564 (by decide +kernel)

private def block15 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block15_sound : Descent P 1990656 1519612 :=
  validTree_sound hp block15 1990656 1519612 (by decide +kernel)

private def block16 : Tree :=
  (.two
  (.two
    (.leaf "BBABBABBABBAA")
    (.three
      (.leaf "BBABBJbbaabaaabbaabbbabbbpBBAABABBBAABABjA")
      (.leaf "aJbaaababbbpBBjbbbpBBA")
      (.leaf "BBJbbbaaaaabababbbbpBBBAAAAABA")))
  (.leaf "BBABBABBAp"))

private theorem block16_sound : Descent P 497664 192508 :=
  validTree_sound hp block16 497664 192508 (by decide +kernel)

private def block17 : Tree :=
  (.leaf "BBJbbaabbaababbbpBBAAABA")

private theorem block17_sound : Descent P 497664 358396 :=
  validTree_sound hp block17 497664 358396 (by decide +kernel)

private def block18 : Tree :=
  (.three
  (.leaf "BBJbbaabbaababbbpBBAAABA")
  (.two
    (.leaf "BBABBABBABj")
    (.two
      (.leaf "BBABBABBABABA")
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")))
  (.two
    (.two
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")
      (.leaf "BBABBABBABABA"))
    (.leaf "BBABBABBABj")))

private theorem block18_sound : Descent P 165888 109564 :=
  validTree_sound hp block18 165888 109564 (by decide +kernel)

private def block19 : Tree :=
  (.leaf "BBABBABBj")

private theorem block19_sound : Descent P 82944 68092 :=
  validTree_sound hp block19 82944 68092 (by decide +kernel)

private def block20 : Tree :=
  (.leaf "BBABBABBj")

private theorem block20_sound : Descent P 82944 40444 :=
  validTree_sound hp block20 82944 40444 (by decide +kernel)

private def block21 : Tree :=
  (.two
  (.leaf "BBABBABBABBAp")
  (.three
    (.two
      (.leaf "BBABBABBABBABBAA")
      (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBbbpBaabbbabbbpBBAABAp"))
    (.leaf "BBJbbbabaabaabbabbbpBBAAbp")
    (.leaf "BaJaababbababbabbbpBBAAbpp")))

private theorem block21_sound : Descent P 11943936 81916 :=
  validTree_sound hp block21 11943936 81916 (by decide +kernel)

private def block22 : Tree :=
  (.two
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpBBbbpBaabbbabbbpBBAABAp")
  (.leaf "BBABBABBABBABj"))

private theorem block22_sound : Descent P 11943936 6053884 :=
  validTree_sound hp block22 11943936 6053884 (by decide +kernel)

private def block23 : Tree :=
  (.leaf "BBJbbbabbaaababbbpBBAAA")

private theorem block23_sound : Descent P 5971968 2072572 :=
  validTree_sound hp block23 5971968 2072572 (by decide +kernel)

private def block24 : Tree :=
  (.leaf "BBABBABBJAJaaaabaababbabbbbbbabbbbpBBBAABAAAA")

private theorem block24_sound : Descent P 5971968 4063228 :=
  validTree_sound hp block24 5971968 4063228 (by decide +kernel)

private def block25 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block25_sound : Descent P 1990656 1077244 :=
  validTree_sound hp block25 1990656 1077244 (by decide +kernel)

private def block26 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block26_sound : Descent P 995328 579580 :=
  validTree_sound hp block26 995328 579580 (by decide +kernel)

private def block27 : Tree :=
  (.leaf "BaJaababbababbbpBBAAjA")

private theorem block27_sound : Descent P 497664 247804 :=
  validTree_sound hp block27 497664 247804 (by decide +kernel)

private def block28 : Tree :=
  (.leaf "BBABBJaaaaaabbabbbbbbbbpBBbbpBbppp")

private theorem block28_sound : Descent P 497664 413692 :=
  validTree_sound hp block28 497664 413692 (by decide +kernel)

private def block29 : Tree :=
  (.three
  (.leaf "BBABBJaaaaaabbabbbbbbbbpBBbbpBbppp")
  (.two
    (.two
      (.leaf "BBABBABBABABA")
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA"))
    (.leaf "BBABBABBABj"))
  (.leaf "BaJaababbababbbpBBAAjA"))

private theorem block29_sound : Descent P 165888 164860 :=
  validTree_sound hp block29 165888 164860 (by decide +kernel)

private def block30 : Tree :=
  (.leaf "BBJbbbaaababbbpBBAAA")

private theorem block30_sound : Descent P 41472 508 :=
  validTree_sound hp block30 41472 508 (by decide +kernel)

private def block31 : Tree :=
  (.leaf "aJaabbbabbbpBBjA")

private theorem block31_sound : Descent P 497664 14332 :=
  validTree_sound hp block31 497664 14332 (by decide +kernel)

private def block32 : Tree :=
  (.leaf "BBJbbaabaabbabbbpBBAAbp")

private theorem block32_sound : Descent P 497664 180220 :=
  validTree_sound hp block32 497664 180220 (by decide +kernel)

private def block33 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block33_sound : Descent P 995328 346108 :=
  validTree_sound hp block33 995328 346108 (by decide +kernel)

private def block34 : Tree :=
  (.two
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpabbbpBBAABAp")
  (.leaf "BBABBABBABBABj"))

private theorem block34_sound : Descent P 11943936 843772 :=
  validTree_sound hp block34 11943936 843772 (by decide +kernel)

private def block35 : Tree :=
  (.two
  (.three
    (.leaf "BBJbbaabaabbabbabbbpBBAAbp")
    (.leaf "aJaabbbabbabbbpBBjA")
    (.two
      (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpabbbpBBAABAp")
      (.leaf "BBABBABBABBABBAA")))
  (.leaf "BBABBABBABBAp"))

private theorem block35_sound : Descent P 11943936 6815740 :=
  validTree_sound hp block35 11943936 6815740 (by decide +kernel)

private def block36 : Tree :=
  (.leaf "BBJbbbaaababbabbbpBBAAbp")

private theorem block36_sound : Descent P 5971968 2834428 :=
  validTree_sound hp block36 5971968 2834428 (by decide +kernel)

private def block37 : Tree :=
  (.two
  (.leaf "BBABBABBABBABj")
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpabbbpBBAABAp"))

private theorem block37_sound : Descent P 11943936 4825084 :=
  validTree_sound hp block37 11943936 4825084 (by decide +kernel)

private def block38 : Tree :=
  (.leaf "BBABBABBABBAp")

private theorem block38_sound : Descent P 23887872 10797052 :=
  validTree_sound hp block38 23887872 10797052 (by decide +kernel)

private def block39 : Tree :=
  (.three
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpabbbpBBAABAp")
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpabbbpBBAABAp")
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpabbbpBBAABAp"))

private theorem block39_sound : Descent P 47775744 22740988 :=
  validTree_sound hp block39 47775744 22740988 (by decide +kernel)

private def block40 : Tree :=
  (.three
  (.leaf "BBABBABBABBABBAA")
  (.leaf "BBABBABBABBABBAA")
  (.leaf "BBABBABBABBABBAA"))

private theorem block40_sound : Descent P 47775744 46628860 :=
  validTree_sound hp block40 47775744 46628860 (by decide +kernel)

private def block41 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block41_sound : Descent P 1990656 1839100 :=
  validTree_sound hp block41 1990656 1839100 (by decide +kernel)

private def block42 : Tree :=
  (.three
  (.two
    (.two
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")
      (.leaf "BBABBABBABABA"))
    (.leaf "BBABBABBABj"))
  (.leaf "aJaabbbabbbpBBjA")
  (.leaf "BBJbbaabaabbabbbpBBAAbp"))

private theorem block42_sound : Descent P 165888 97276 :=
  validTree_sound hp block42 165888 97276 (by decide +kernel)

private def block43 : Tree :=
  (.leaf "BBABBABBj")

private theorem block43_sound : Descent P 82944 55804 :=
  validTree_sound hp block43 82944 55804 (by decide +kernel)

private def block44 : Tree :=
  (.leaf "BBABBABBj")

private theorem block44_sound : Descent P 82944 28156 :=
  validTree_sound hp block44 82944 28156 (by decide +kernel)

private def block45 : Tree :=
  (.leaf "BBJbbaabbaaababbbpBBAAABBjA")

private theorem block45_sound : Descent P 497664 69628 :=
  validTree_sound hp block45 497664 69628 (by decide +kernel)

private def block46 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block46_sound : Descent P 995328 235516 :=
  validTree_sound hp block46 995328 235516 (by decide +kernel)

private def block47 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block47_sound : Descent P 1990656 733180 :=
  validTree_sound hp block47 1990656 733180 (by decide +kernel)

private def block48 : Tree :=
  (.two
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpBBBAApBBAABABBABBjA")
  (.leaf "BBABBABBABBABj"))

private theorem block48_sound : Descent P 11943936 1728508 :=
  validTree_sound hp block48 11943936 1728508 (by decide +kernel)

private def block49 : Tree :=
  (.leaf "BBABBABBABBABBAA")

private theorem block49_sound : Descent P 143327232 7700476 :=
  validTree_sound hp block49 143327232 7700476 (by decide +kernel)

private def block50 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBjA")

private theorem block50_sound : Descent P 286654464 79364092 :=
  validTree_sound hp block50 286654464 79364092 (by decide +kernel)

private def block51 : Tree :=
  (.three
  (.leaf "BBJbbaabaabbaaababbbbbpBBBBjbbbpBBjA")
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaJbbababbabaaababbbpBBAAABBABjA")
  (.leaf "BBJbbbaaaaabbbabababbbpBBAAjA"))

private theorem block51_sound : Descent P 286654464 222691324 :=
  validTree_sound hp block51 286654464 222691324 (by decide +kernel)

private def block52 : Tree :=
  (.leaf "aJaabbbaaabbabbbpBBAABBbbbpBBAA")

private theorem block52_sound : Descent P 71663616 31588348 :=
  validTree_sound hp block52 71663616 31588348 (by decide +kernel)

private def block53 : Tree :=
  (.leaf "BBABBABBABBABBAA")

private theorem block53_sound : Descent P 143327232 55476220 :=
  validTree_sound hp block53 143327232 55476220 (by decide +kernel)

private def block54 : Tree :=
  (.leaf "BBABBABBABBABBABBjA")

private theorem block54_sound : Descent P 3439853568 127139836 :=
  validTree_sound hp block54 3439853568 127139836 (by decide +kernel)

private def block55 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBApBBjbaaababbabababbbpBBAAjA")

private theorem block55_sound : Descent P 20639121408 1847066620 :=
  validTree_sound hp block55 20639121408 1847066620 (by decide +kernel)

private def block56 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBApBBjbaaababbabababbbpBBAAjA")

private theorem block56_sound : Descent P 20639121408 8726773756 :=
  validTree_sound hp block56 20639121408 8726773756 (by decide +kernel)

private def block57 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBApBBjbaaababbabababbbpBBAAjA")

private theorem block57_sound : Descent P 20639121408 15606480892 :=
  validTree_sound hp block57 20639121408 15606480892 (by decide +kernel)

private def block58 : Tree :=
  (.leaf "BBABBABBABBABBABBABBjA")

private theorem block58_sound : Descent P 247669456896 5286920188 :=
  validTree_sound hp block58 247669456896 5286920188 (by decide +kernel)

private def block59 : Tree :=
  (.leaf "BBJbbbaaaaabbaabaababbbbbbbpBBbbpBbppp")

private theorem block59_sound : Descent P 1486016741376 129121648636 :=
  validTree_sound hp block59 1486016741376 129121648636 (by decide +kernel)

private def block60 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA")
  (.leaf "BBABBABBABBABBABBABBABAA"))

private theorem block60_sound : Descent P 1486016741376 624460562428 :=
  validTree_sound hp block60 1486016741376 624460562428 (by decide +kernel)

private def block61 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaaabaaabaabbababbbabbbbpBBBAABABABBBAAjA")

private theorem block61_sound : Descent P 1486016741376 1119799476220 :=
  validTree_sound hp block61 1486016741376 1119799476220 (by decide +kernel)

private def block62 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaaabaaabaabbababbbabbbbpBBBAABABABBBAAjA")

private theorem block62_sound : Descent P 1486016741376 376791105532 :=
  validTree_sound hp block62 1486016741376 376791105532 (by decide +kernel)

private def block63 : Tree :=
  (.leaf "BBJbbbaaaaabbaabaababbbbbbbpBBbbpBbppp")

private theorem block63_sound : Descent P 1486016741376 872130019324 :=
  validTree_sound hp block63 1486016741376 872130019324 (by decide +kernel)

private def block64 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA")
  (.two
    (.leaf "BBABBABBABBABBABBABBABBjA")
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")))

private theorem block64_sound : Descent P 1486016741376 1367468933116 :=
  validTree_sound hp block64 1486016741376 1367468933116 (by decide +kernel)

private def block65 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA")
  (.two
    (.leaf "BBABBABBABBABBABBABBABBjA")
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")))

private theorem block65_sound : Descent P 1486016741376 46565163004 :=
  validTree_sound hp block65 1486016741376 46565163004 (by decide +kernel)

private def block66 : Tree :=
  (.two
  (.two
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")
    (.leaf "BBABBABBABBABBABBABBABBjA"))
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA"))

private theorem block66_sound : Descent P 1486016741376 541904076796 :=
  validTree_sound hp block66 1486016741376 541904076796 (by decide +kernel)

private def block67 : Tree :=
  (.leaf "aJbabaabababbabaababbbbpBBBAAABApp")

private theorem block67_sound : Descent P 1486016741376 1037242990588 :=
  validTree_sound hp block67 1486016741376 1037242990588 (by decide +kernel)

private def block68 : Tree :=
  (.leaf "aJbabaabababbabaababbbbpBBBAAABApp")

private theorem block68_sound : Descent P 1486016741376 294234619900 :=
  validTree_sound hp block68 1486016741376 294234619900 (by decide +kernel)

private def block69 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBABBABBABAA")
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA"))

private theorem block69_sound : Descent P 1486016741376 789573533692 :=
  validTree_sound hp block69 1486016741376 789573533692 (by decide +kernel)

private def block70 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA")
  (.leaf "BBABBABBABBABBABBABBABAA"))

private theorem block70_sound : Descent P 1486016741376 1284912447484 :=
  validTree_sound hp block70 1486016741376 1284912447484 (by decide +kernel)

private def block71 : Tree :=
  (.leaf "BBABBABBABBABBABBABBjA")

private theorem block71_sound : Descent P 247669456896 170399891452 :=
  validTree_sound hp block71 247669456896 170399891452 (by decide +kernel)

private def block72 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaJbbababbaaabbabababbbpBBAAjA")

private theorem block72_sound : Descent P 123834728448 87843405820 :=
  validTree_sound hp block72 123834728448 87843405820 (by decide +kernel)

private def block73 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbpaJaabbababaabababbbbbbbpBBbbpBbppp")

private theorem block73_sound : Descent P 1486016741376 19046334460 :=
  validTree_sound hp block73 1486016741376 19046334460 (by decide +kernel)

private def block74 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA")
  (.leaf "BBABBABBABBABBABBABBABAA"))

private theorem block74_sound : Descent P 1486016741376 514385248252 :=
  validTree_sound hp block74 1486016741376 514385248252 (by decide +kernel)

private def block75 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaJbbababbaaabbababababbbpBBAAAAA")

private theorem block75_sound : Descent P 1486016741376 1009724162044 :=
  validTree_sound hp block75 1486016741376 1009724162044 (by decide +kernel)

private def block76 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaJbbababbaaabbababababbbpBBAAAAA")

private theorem block76_sound : Descent P 1486016741376 266715791356 :=
  validTree_sound hp block76 1486016741376 266715791356 (by decide +kernel)

private def block77 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbpaJaabbababaabababbbbbbbpBBbbpBbppp")

private theorem block77_sound : Descent P 1486016741376 762054705148 :=
  validTree_sound hp block77 1486016741376 762054705148 (by decide +kernel)

private def block78 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA")
  (.two
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")
    (.leaf "BBABBABBABBABBABBABBABBjA")))

private theorem block78_sound : Descent P 1486016741376 1257393618940 :=
  validTree_sound hp block78 1486016741376 1257393618940 (by decide +kernel)

private def block79 : Tree :=
  (.leaf "BBABBABBABBABBABBABBjA")

private theorem block79_sound : Descent P 247669456896 142881062908 :=
  validTree_sound hp block79 247669456896 142881062908 (by decide +kernel)

private def block80 : Tree :=
  (.leaf "aJbabaabababaabbbabbbpBBAABApp")

private theorem block80_sound : Descent P 123834728448 60324577276 :=
  validTree_sound hp block80 123834728448 60324577276 (by decide +kernel)

private def block81 : Tree :=
  (.leaf "aJaabbbaaabbabaabbabbbbpBBBAABBAAbpp")

private theorem block81_sound : Descent P 1486016741376 101602820092 :=
  validTree_sound hp block81 1486016741376 101602820092 (by decide +kernel)

private def block82 : Tree :=
  (.leaf "BBJbbbaaababaabababababbbbbpBBBBjbbbpBBAAA")

private theorem block82_sound : Descent P 1486016741376 596941733884 :=
  validTree_sound hp block82 1486016741376 596941733884 (by decide +kernel)

private def block83 : Tree :=
  (.two
  (.two
    (.leaf "BBABBABBABBABBABBABBABBjA")
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb"))
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA"))

private theorem block83_sound : Descent P 1486016741376 1092280647676 :=
  validTree_sound hp block83 1486016741376 1092280647676 (by decide +kernel)

private def block84 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBABBABBABAA")
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA"))

private theorem block84_sound : Descent P 1486016741376 349272276988 :=
  validTree_sound hp block84 1486016741376 349272276988 (by decide +kernel)

private def block85 : Tree :=
  (.leaf "aJaabbbaaabbabaabbabbbbpBBBAABBAAbpp")

private theorem block85_sound : Descent P 1486016741376 844611190780 :=
  validTree_sound hp block85 1486016741376 844611190780 (by decide +kernel)

private def block86 : Tree :=
  (.leaf "BBJbbbaaababaabababababbbbbpBBBBjbbbpBBAAA")

private theorem block86_sound : Descent P 1486016741376 1339950104572 :=
  validTree_sound hp block86 1486016741376 1339950104572 (by decide +kernel)

private def block87 : Tree :=
  (.leaf "BBABBABBABBABBABBABBjA")

private theorem block87_sound : Descent P 247669456896 225437548540 :=
  validTree_sound hp block87 247669456896 225437548540 (by decide +kernel)

private def block88 : Tree :=
  (.leaf "BBABBJbbaabababbababaabbababbbbpBBBAAAABABj")

private theorem block88_sound : Descent P 123834728448 32805748732 :=
  validTree_sound hp block88 123834728448 32805748732 (by decide +kernel)

private def block89 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA")
  (.leaf "BBABBABBABBABBABBABBABAA"))

private theorem block89_sound : Descent P 1486016741376 74083991548 :=
  validTree_sound hp block89 1486016741376 74083991548 (by decide +kernel)

private def block90 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaJbbababbabaaababababbbbpBBBAAAAj")

private theorem block90_sound : Descent P 1486016741376 569422905340 :=
  validTree_sound hp block90 1486016741376 569422905340 (by decide +kernel)

private def block91 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA")
  (.leaf "BBABBABBABBABBABBABBABAA"))

private theorem block91_sound : Descent P 1486016741376 1064761819132 :=
  validTree_sound hp block91 1486016741376 1064761819132 (by decide +kernel)

private def block92 : Tree :=
  (.two
  (.two
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")
    (.leaf "BBABBABBABBABBABBABBABBjA"))
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA"))

private theorem block92_sound : Descent P 1486016741376 321753448444 :=
  validTree_sound hp block92 1486016741376 321753448444 (by decide +kernel)

private def block93 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA")
  (.two
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")
    (.leaf "BBABBABBABBABBABBABBABBjA")))

private theorem block93_sound : Descent P 1486016741376 817092362236 :=
  validTree_sound hp block93 1486016741376 817092362236 (by decide +kernel)

private def block94 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaJbbababbabaaababababbbbpBBBAAAAj")

private theorem block94_sound : Descent P 1486016741376 1312431276028 :=
  validTree_sound hp block94 1486016741376 1312431276028 (by decide +kernel)

private def block95 : Tree :=
  (.leaf "BBABBABBABBABBABBABBjA")

private theorem block95_sound : Descent P 247669456896 197918719996 :=
  validTree_sound hp block95 247669456896 197918719996 (by decide +kernel)

private def block96 : Tree :=
  (.leaf "BBABBABBABBABBABBABBjA")

private theorem block96_sound : Descent P 247669456896 115362234364 :=
  validTree_sound hp block96 247669456896 115362234364 (by decide +kernel)

private def block97 : Tree :=
  (.three
  (.leaf "BBJbbaabaabbaaababbbabbabbbpBBAAbppp")
  (.leaf "aJbabaabababaabbbababbbpBBAAAAbp")
  (.two
    (.leaf "BBABBABBABBABBABBABBABAA")
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA")))

private theorem block97_sound : Descent P 495338913792 239196962812 :=
  validTree_sound hp block97 495338913792 239196962812 (by decide +kernel)

private def block98 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA")
  (.two
    (.leaf "BBABBABBABBABBABBABBABBjA")
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")))

private theorem block98_sound : Descent P 1486016741376 486866419708 :=
  validTree_sound hp block98 1486016741376 486866419708 (by decide +kernel)

private def block99 : Tree :=
  (.leaf "BBJbbaabaabbaaababbbabbabbbpBBAAbppp")

private theorem block99_sound : Descent P 1486016741376 982205333500 :=
  validTree_sound hp block99 1486016741376 982205333500 (by decide +kernel)

private def block100 : Tree :=
  (.leaf "aJbabaabababaabbbababbbpBBAAAAbp")

private theorem block100_sound : Descent P 1486016741376 1477544247292 :=
  validTree_sound hp block100 1486016741376 1477544247292 (by decide +kernel)

private def block101 : Tree :=
  (.three
  (.leaf "BBABBABBABBABBABBApBaJaababbabababbbpBBAAAAA")
  (.leaf "BBABBABBABBABBABBApBaJaababbabababbbpBBAAAAA")
  (.leaf "BBABBABBABBABBABBApBaJaababbabababbbpBBAAAAA"))

private theorem block101_sound : Descent P 13759414272 12166627324 :=
  validTree_sound hp block101 13759414272 12166627324 (by decide +kernel)

private def block102 : Tree :=
  (.leaf "BBABBABBABBABBAp")

private theorem block102_sound : Descent P 1719926784 987103228 :=
  validTree_sound hp block102 1719926784 987103228 (by decide +kernel)

private def block103 : Tree :=
  (.leaf "BBABBABBABBABBAp")

private theorem block103_sound : Descent P 1719926784 413794300 :=
  validTree_sound hp block103 1719926784 413794300 (by decide +kernel)

private def block104 : Tree :=
  (.leaf "BBABBABBABBABBABBjA")

private theorem block104_sound : Descent P 3439853568 1273757692 :=
  validTree_sound hp block104 3439853568 1273757692 (by decide +kernel)

private def block105 : Tree :=
  (.leaf "aJaabbbaaabbabbabbbpBBAAbpp")

private theorem block105_sound : Descent P 10319560704 2993684476 :=
  validTree_sound hp block105 10319560704 2993684476 (by decide +kernel)

private def block106 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBApBBjbaaababbabababbbpBBAAjA")

private theorem block106_sound : Descent P 20639121408 6433538044 :=
  validTree_sound hp block106 20639121408 6433538044 (by decide +kernel)

private def block107 : Tree :=
  (.leaf "BBABBABBABBABBABBApBaJaababbabababbbpBBAAAAA")

private theorem block107_sound : Descent P 41278242816 16753098748 :=
  validTree_sound hp block107 41278242816 16753098748 (by decide +kernel)

private def block108 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA")

private theorem block108_sound : Descent P 2972033482752 37392220156 :=
  validTree_sound hp block108 2972033482752 37392220156 (by decide +kernel)

private def block109 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA")

private theorem block109_sound : Descent P 2972033482752 1028070047740 :=
  validTree_sound hp block109 2972033482752 1028070047740 (by decide +kernel)

private def block110 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA")

private theorem block110_sound : Descent P 2972033482752 2018747875324 :=
  validTree_sound hp block110 2972033482752 2018747875324 (by decide +kernel)

private def block111 : Tree :=
  (.three
  (.leaf "BBABBABBABBABBABBABBABAA")
  (.leaf "BBABBABBABBABBABBABBABAA")
  (.leaf "BBABBABBABBABBABBABBABAA"))

private theorem block111_sound : Descent P 990677827584 532731133948 :=
  validTree_sound hp block111 990677827584 532731133948 (by decide +kernel)

private def block112 : Tree :=
  (.three
  (.leaf "BBABBABBABBABBABBABBABBjA")
  (.leaf "BBABBABBABBABBABBABBABBjA")
  (.leaf "BBABBABBABBABBABBABBABBjA"))

private theorem block112_sound : Descent P 1981355655168 285061677052 :=
  validTree_sound hp block112 1981355655168 285061677052 (by decide +kernel)

private def block113 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")

private theorem block113_sound : Descent P 5944066965504 1275739504636 :=
  validTree_sound hp block113 5944066965504 1275739504636 (by decide +kernel)

private def block114 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")

private theorem block114_sound : Descent P 5944066965504 3257095159804 :=
  validTree_sound hp block114 5944066965504 3257095159804 (by decide +kernel)

private def block115 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")

private theorem block115_sound : Descent P 5944066965504 5238450814972 :=
  validTree_sound hp block115 5944066965504 5238450814972 (by decide +kernel)

private def block116 : Tree :=
  (.three
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA")
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA")
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA"))

private theorem block116_sound : Descent P 990677827584 780400590844 :=
  validTree_sound hp block116 990677827584 780400590844 (by decide +kernel)

private def block117 : Tree :=
  (.leaf "BBABBABBABBABBABBABBjA")

private theorem block117_sound : Descent P 247669456896 161226948604 :=
  validTree_sound hp block117 247669456896 161226948604 (by decide +kernel)

private def block118 : Tree :=
  (.leaf "BBABBABBABBABBABBABBjA")

private theorem block118_sound : Descent P 247669456896 78670462972 :=
  validTree_sound hp block118 247669456896 78670462972 (by decide +kernel)

private def block119 : Tree :=
  (.three
  (.leaf "aJaabbbaaabbabaabbbabbbpBBAABAppp")
  (.leaf "aJbabaabababbabbababbbpBBAAAA")
  (.two
    (.leaf "BBABBABBABBABBABBABBABAA")
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBABBABBAAA")))

private theorem block119_sound : Descent P 495338913792 202505191420 :=
  validTree_sound hp block119 495338913792 202505191420 (by decide +kernel)

private def block120 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBABBABBApaJbaaababbabababbbpBBAAAAA")
  (.two
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBABBBAAAppabbabbabbabbabb")
    (.leaf "BBABBABBABBABBABBABBABBjA")))

private theorem block120_sound : Descent P 1486016741376 450174648316 :=
  validTree_sound hp block120 1486016741376 450174648316 (by decide +kernel)

private def block121 : Tree :=
  (.leaf "aJaabbbaaabbabaabbbabbbpBBAABAppp")

private theorem block121_sound : Descent P 1486016741376 945513562108 :=
  validTree_sound hp block121 1486016741376 945513562108 (by decide +kernel)

private def block122 : Tree :=
  (.leaf "aJbabaabababbabbababbbpBBAAAA")

private theorem block122_sound : Descent P 1486016741376 1440852475900 :=
  validTree_sound hp block122 1486016741376 1440852475900 (by decide +kernel)

private def block123 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaJbbababbabaaabababbbbpBBBAAAAA")

private theorem block123_sound : Descent P 123834728448 119948705788 :=
  validTree_sound hp block123 123834728448 119948705788 (by decide +kernel)

private def block124 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababaabbbbbababbababbbbbpBBBBjbbbpBBjA")

private theorem block124_sound : Descent P 123834728448 9873391612 :=
  validTree_sound hp block124 123834728448 9873391612 (by decide +kernel)

private def block125 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaaabaaabaabbababbbbbbpBBbbpBpBBAAA")

private theorem block125_sound : Descent P 123834728448 51151634428 :=
  validTree_sound hp block125 123834728448 51151634428 (by decide +kernel)

private def block126 : Tree :=
  (.leaf "aJbabaabababbabbabbbpBBAAbp")

private theorem block126_sound : Descent P 123834728448 92429877244 :=
  validTree_sound hp block126 123834728448 92429877244 (by decide +kernel)

private def block127 : Tree :=
  (.leaf "BBABBABBABBABBABBApBaJaababbabababbbpBBAAAAA")

private theorem block127_sound : Descent P 41278242816 30512513020 :=
  validTree_sound hp block127 41278242816 30512513020 (by decide +kernel)

private def block128 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAABBBABBBAAABBBBApBBjbaaababbabababbbpBBAAjA")

private theorem block128_sound : Descent P 20639121408 20192952316 :=
  validTree_sound hp block128 20639121408 20192952316 (by decide +kernel)

private def block129 : Tree :=
  (.leaf "aJbabaabababbabbbpBBAAbp")

private theorem block129_sound : Descent P 859963392 700448764 :=
  validTree_sound hp block129 859963392 700448764 (by decide +kernel)

private def block130 : Tree :=
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAApBBAABABBABBABBjA")

private theorem block130_sound : Descent P 286654464 270467068 :=
  validTree_sound hp block130 286654464 270467068 (by decide +kernel)

private def block131 : Tree :=
  (.leaf "BBABBABBABBAp")

private theorem block131_sound : Descent P 23887872 19644412 :=
  validTree_sound hp block131 23887872 19644412 (by decide +kernel)

private def block132 : Tree :=
  (.leaf "BBABBABBABBAp")

private theorem block132_sound : Descent P 23887872 3719164 :=
  validTree_sound hp block132 23887872 3719164 (by decide +kernel)

private def block133 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaJbbaaabbaababbbpBBAAABjA")
  (.leaf "BBABBABBABBABBAA"))

private theorem block133_sound : Descent P 71663616 15663100 :=
  validTree_sound hp block133 71663616 15663100 (by decide +kernel)

private def block134 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBAA")
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBBAAbppaJbbaaabbaababbbpBBAAABjA"))

private theorem block134_sound : Descent P 71663616 39550972 :=
  validTree_sound hp block134 71663616 39550972 (by decide +kernel)

private def block135 : Tree :=
  (.leaf "BBJbbbaaaaabbbababbbpBBAAjA")

private theorem block135_sound : Descent P 71663616 63438844 :=
  validTree_sound hp block135 71663616 63438844 (by decide +kernel)

private def block136 : Tree :=
  (.two
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpBBBAApBBAABABBABBjA")
  (.leaf "BBABBABBABBABj"))

private theorem block136_sound : Descent P 11943936 9691132 :=
  validTree_sound hp block136 11943936 9691132 (by decide +kernel)

private def block137 : Tree :=
  (.leaf "aJbabaabababbbpBBAAAA")

private theorem block137_sound : Descent P 5971968 5709820 :=
  validTree_sound hp block137 5971968 5709820 (by decide +kernel)

private def block138 : Tree :=
  (.leaf "BBJbbbaaaaabbbabbbpBBAABABBjA")

private theorem block138_sound : Descent P 5971968 401404 :=
  validTree_sound hp block138 5971968 401404 (by decide +kernel)

private def block139 : Tree :=
  (.three
  (.leaf "BBJbbaabbaaababbabbbpBBAAbpp")
  (.two
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpabbabbbpBBAAbp")
    (.leaf "BBABBABBABBABBAA"))
  (.two
    (.leaf "BBABBABBABBABBAA")
    (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpabbabbbpBBAAbp")))

private theorem block139_sound : Descent P 23887872 2392060 :=
  validTree_sound hp block139 23887872 2392060 (by decide +kernel)

private def block140 : Tree :=
  (.leaf "BBABBABBABBAp")

private theorem block140_sound : Descent P 23887872 14335996 :=
  validTree_sound hp block140 23887872 14335996 (by decide +kernel)

private def block141 : Tree :=
  (.two
  (.leaf "BBABBABBABBABj")
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpabbabbbpBBAAbp"))

private theorem block141_sound : Descent P 11943936 8364028 :=
  validTree_sound hp block141 11943936 8364028 (by decide +kernel)

private def block142 : Tree :=
  (.leaf "aJaabbbababbbpBBAAA")

private theorem block142_sound : Descent P 5971968 4382716 :=
  validTree_sound hp block142 5971968 4382716 (by decide +kernel)

private def block143 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block143_sound : Descent P 1990656 1396732 :=
  validTree_sound hp block143 1990656 1396732 (by decide +kernel)

private def block144 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block144_sound : Descent P 995328 899068 :=
  validTree_sound hp block144 995328 899068 (by decide +kernel)

private def block145 : Tree :=
  (.three
  (.two
    (.leaf "BBABBABBABj")
    (.two
      (.leaf "BBABBABBABABA")
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")))
  (.leaf "BBJbbaabbaaababbbpBBAAABBjA")
  (.two
    (.leaf "BBABBABBABj")
    (.two
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")
      (.leaf "BBABBABBABABA"))))

private theorem block145_sound : Descent P 165888 152572 :=
  validTree_sound hp block145 165888 152572 (by decide +kernel)

private def block146 : Tree :=
  (.leaf "BBABBAp")

private theorem block146_sound : Descent P 13824 7420 :=
  validTree_sound hp block146 13824 7420 (by decide +kernel)

private def block147 : Tree :=
  (.leaf "BBABBABA")

private theorem block147_sound : Descent P 6912 3964 :=
  validTree_sound hp block147 6912 3964 (by decide +kernel)

private def block148 : Tree :=
  (.leaf "BBABBABA")

private theorem block148_sound : Descent P 6912 1660 :=
  validTree_sound hp block148 6912 1660 (by decide +kernel)

private def block149 : Tree :=
  (.leaf "BBJbbaabbabbbpBBAA")

private theorem block149_sound : Descent P 41472 5116 :=
  validTree_sound hp block149 41472 5116 (by decide +kernel)

private def block150 : Tree :=
  (.leaf "BBABBJbbaabababbabbbpBBAAbp")

private theorem block150_sound : Descent P 41472 18940 :=
  validTree_sound hp block150 41472 18940 (by decide +kernel)

private def block151 : Tree :=
  (.leaf "aJbabbabbbpBBj")

private theorem block151_sound : Descent P 497664 32764 :=
  validTree_sound hp block151 497664 32764 (by decide +kernel)

private def block152 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block152_sound : Descent P 995328 198652 :=
  validTree_sound hp block152 995328 198652 (by decide +kernel)

private def block153 : Tree :=
  (.leaf "BBABBJbbaabababbabbabbbpBBAAbp")

private theorem block153_sound : Descent P 5971968 696316 :=
  validTree_sound hp block153 5971968 696316 (by decide +kernel)

private def block154 : Tree :=
  (.leaf "BBJbbaabbabbabbbpBBAA")

private theorem block154_sound : Descent P 5971968 2686972 :=
  validTree_sound hp block154 5971968 2686972 (by decide +kernel)

private def block155 : Tree :=
  (.two
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpBBbbpBaababbbpBBAAABAp")
  (.leaf "BBABBABBABBABj"))

private theorem block155_sound : Descent P 11943936 4677628 :=
  validTree_sound hp block155 11943936 4677628 (by decide +kernel)

private def block156 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBAA")
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBbbpBaababbbpBBAAABAp"))

private theorem block156_sound : Descent P 71663616 10649596 :=
  validTree_sound hp block156 71663616 10649596 (by decide +kernel)

private def block157 : Tree :=
  (.leaf "aJbabbabbabbbpBBj")

private theorem block157_sound : Descent P 71663616 34537468 :=
  validTree_sound hp block157 71663616 34537468 (by decide +kernel)

private def block158 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBAA")
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBbbpBaababbbpBBAAABAp"))

private theorem block158_sound : Descent P 71663616 58425340 :=
  validTree_sound hp block158 71663616 58425340 (by decide +kernel)

private def block159 : Tree :=
  (.leaf "BBABBABBABBAp")

private theorem block159_sound : Descent P 23887872 22593532 :=
  validTree_sound hp block159 23887872 22593532 (by decide +kernel)

private def block160 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block160_sound : Descent P 1990656 1691644 :=
  validTree_sound hp block160 1990656 1691644 (by decide +kernel)

private def block161 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block161_sound : Descent P 1990656 364540 :=
  validTree_sound hp block161 1990656 364540 (by decide +kernel)

private def block162 : Tree :=
  (.leaf "aJaabbaabababbbpBBAAAAA")

private theorem block162_sound : Descent P 5971968 1359868 :=
  validTree_sound hp block162 5971968 1359868 (by decide +kernel)

private def block163 : Tree :=
  (.two
  (.leaf "BBABBABBABBABj")
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpBBbbpBaababbbpBBAAABAp"))

private theorem block163_sound : Descent P 11943936 3350524 :=
  validTree_sound hp block163 11943936 3350524 (by decide +kernel)

private def block164 : Tree :=
  (.two
  (.leaf "BBABBABBABBAp")
  (.three
    (.leaf "BBJbbaabbabaabbabbbpBBAAbp")
    (.leaf "aJbabaabbbabbbpBBjA")
    (.two
      (.leaf "BBABBABBABBABBAA")
      (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBbbpBaababbbpBBAAABAp"))))

private theorem block164_sound : Descent P 11943936 9322492 :=
  validTree_sound hp block164 11943936 9322492 (by decide +kernel)

private def block165 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBAA")
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBbbpBaababbbpBBAAABAp"))

private theorem block165_sound : Descent P 71663616 5341180 :=
  validTree_sound hp block165 71663616 5341180 (by decide +kernel)

private def block166 : Tree :=
  (.leaf "aJbabbabaababbbpBBAAABA")

private theorem block166_sound : Descent P 71663616 29229052 :=
  validTree_sound hp block166 71663616 29229052 (by decide +kernel)

private def block167 : Tree :=
  (.two
  (.leaf "BBABBABBABBABBAA")
  (.leaf "BBABBABBABBABBJbbaabaaabbababbabbbbpBBbbpBaababbbpBBAAABAp"))

private theorem block167_sound : Descent P 71663616 53116924 :=
  validTree_sound hp block167 71663616 53116924 (by decide +kernel)

private def block168 : Tree :=
  (.leaf "BBABBABBABBAp")

private theorem block168_sound : Descent P 23887872 17285116 :=
  validTree_sound hp block168 23887872 17285116 (by decide +kernel)

private def block169 : Tree :=
  (.two
  (.leaf "BBABBABBABBABj")
  (.leaf "BBABBABBABBABJbaabaaabbababbabbbbpBBbbpBaababbbpBBAAABAp"))

private theorem block169_sound : Descent P 11943936 11313148 :=
  validTree_sound hp block169 11943936 11313148 (by decide +kernel)

private def block170 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block170_sound : Descent P 995328 862204 :=
  validTree_sound hp block170 995328 862204 (by decide +kernel)

private def block171 : Tree :=
  (.three
  (.two
    (.leaf "BBABBABBABj")
    (.two
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")
      (.leaf "BBABBABBABABA")))
  (.leaf "aJbabbabbbpBBj")
  (.two
    (.leaf "BBABBABBABj")
    (.two
      (.leaf "BBABBABBABABA")
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA"))))

private theorem block171_sound : Descent P 165888 115708 :=
  validTree_sound hp block171 165888 115708 (by decide +kernel)

private def block172 : Tree :=
  (.leaf "BBABBABBj")

private theorem block172_sound : Descent P 82944 74236 :=
  validTree_sound hp block172 82944 74236 (by decide +kernel)

private def block173 : Tree :=
  (.leaf "BBABBAp")

private theorem block173_sound : Descent P 13824 12028 :=
  validTree_sound hp block173 13824 12028 (by decide +kernel)

private def block174 : Tree :=
  (.leaf "aJbabbbpBBj")

private theorem block174_sound : Descent P 3456 2812 :=
  validTree_sound hp block174 3456 2812 (by decide +kernel)

private def block175 : Tree :=
  (.leaf "BBABBJbbaabababbbpBBAAj")

private theorem block175_sound : Descent P 1152 892 :=
  validTree_sound hp block175 1152 892 (by decide +kernel)

private def block176 : Tree :=
  (.three
  (.leaf "BBABBj")
  (.leaf "BBABBj")
  (.leaf "BBABBj"))

private theorem block176_sound : Descent P 384 316 :=
  validTree_sound hp block176 384 316 (by decide +kernel)

private def block177 : Tree :=
  (.leaf "BBABA")

private theorem block177_sound : Descent P 96 76 :=
  validTree_sound hp block177 96 76 (by decide +kernel)

private def block178 : Tree :=
  (.leaf "b")

private theorem block178_sound : Descent P 24 12 :=
  validTree_sound hp block178 24 12 (by decide +kernel)

private def block179 : Tree :=
  (.leaf "BBj")

private theorem block179_sound : Descent P 48 20 :=
  validTree_sound hp block179 48 20 (by decide +kernel)

private def block180 : Tree :=
  (.leaf "BBABA")

private theorem block180_sound : Descent P 96 44 :=
  validTree_sound hp block180 96 44 (by decide +kernel)

private def block181 : Tree :=
  (.two
  (.leaf "BBAp")
  (.two
    (.leaf "BBABBJbaaaababbbbpBBBjbbbpBBjA")
    (.leaf "BBABBj")))

private theorem block181_sound : Descent P 288 92 :=
  validTree_sound hp block181 288 92 (by decide +kernel)

private def block182 : Tree :=
  (.leaf "BBABBj")

private theorem block182_sound : Descent P 1152 188 :=
  validTree_sound hp block182 1152 188 (by decide +kernel)

private def block183 : Tree :=
  (.three
  (.leaf "BBABBAp")
  (.leaf "BBABBAp")
  (.leaf "BBABBAp"))

private theorem block183_sound : Descent P 4608 764 :=
  validTree_sound hp block183 4608 764 (by decide +kernel)

private def block184 : Tree :=
  (.three
  (.two
    (.two
      (.leaf "BBABBABBABABA")
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA"))
    (.leaf "BBABBABBABj"))
  (.leaf "aJbaabbabbbpBBjA")
  (.two
    (.two
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")
      (.leaf "BBABBABBABABA"))
    (.leaf "BBABBABBABj")))

private theorem block184_sound : Descent P 165888 3068 :=
  validTree_sound hp block184 165888 3068 (by decide +kernel)

private def block185 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block185_sound : Descent P 1990656 86012 :=
  validTree_sound hp block185 1990656 86012 (by decide +kernel)

private def block186 : Tree :=
  (.two
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAApaJbaaabbababbabbbababbbpBBAAjA")
  (.leaf "BBABBABBABBAp"))

private theorem block186_sound : Descent P 11943936 1081340 :=
  validTree_sound hp block186 11943936 1081340 (by decide +kernel)

private def block187 : Tree :=
  (.two
  (.leaf "BBABBABBABBABj")
  (.three
    (.leaf "BBJbbaaaabbabbababbbpBBAAjA")
    (.two
      (.leaf "BBABBABBABBABABA")
      (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA"))
    (.two
      (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA")
      (.leaf "BBABBABBABBABABA"))))

private theorem block187_sound : Descent P 11943936 7053308 :=
  validTree_sound hp block187 11943936 7053308 (by decide +kernel)

private def block188 : Tree :=
  (.leaf "aaaaabbaababbbpBBAAABjA")

private theorem block188_sound : Descent P 5971968 3071996 :=
  validTree_sound hp block188 5971968 3071996 (by decide +kernel)

private def block189 : Tree :=
  (.two
  (.leaf "BBABBABBABBAp")
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAApaJbaaabbababbabbbababbbpBBAAjA"))

private theorem block189_sound : Descent P 11943936 5062652 :=
  validTree_sound hp block189 11943936 5062652 (by decide +kernel)

private def block190 : Tree :=
  (.two
  (.three
    (.two
      (.leaf "BBABBABBABBABABA")
      (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA"))
    (.leaf "aJbaabaabbbabbbpBBAABAp")
    (.leaf "aaababbababbbpBBjA"))
  (.leaf "BBABBABBABBABj"))

private theorem block190_sound : Descent P 11943936 11034620 :=
  validTree_sound hp block190 11943936 11034620 (by decide +kernel)

private def block191 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block191_sound : Descent P 995328 583676 :=
  validTree_sound hp block191 995328 583676 (by decide +kernel)

private def block192 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block192_sound : Descent P 995328 251900 :=
  validTree_sound hp block192 995328 251900 (by decide +kernel)

private def block193 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block193_sound : Descent P 1990656 749564 :=
  validTree_sound hp block193 1990656 749564 (by decide +kernel)

private def block194 : Tree :=
  (.leaf "BBJbaaaababbabbabbbpBBAAbppp")

private theorem block194_sound : Descent P 5971968 1744892 :=
  validTree_sound hp block194 5971968 1744892 (by decide +kernel)

private def block195 : Tree :=
  (.leaf "aaababbabbbpBBAA")

private theorem block195_sound : Descent P 5971968 3735548 :=
  validTree_sound hp block195 5971968 3735548 (by decide +kernel)

private def block196 : Tree :=
  (.two
  (.three
    (.two
      (.leaf "BBABBABBABBABABA")
      (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA"))
    (.leaf "aJbaabbabbabbbpBBjA")
    (.two
      (.leaf "BBABBABBABBABABA")
      (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA")))
  (.leaf "BBABBABBABBABj"))

private theorem block196_sound : Descent P 11943936 5726204 :=
  validTree_sound hp block196 11943936 5726204 (by decide +kernel)

private def block197 : Tree :=
  (.two
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAApaJbaaabbababbabbbababbbpBBAAjA")
  (.leaf "BBABBABBABBAp"))

private theorem block197_sound : Descent P 11943936 11698172 :=
  validTree_sound hp block197 11943936 11698172 (by decide +kernel)

private def block198 : Tree :=
  (.leaf "aJbaabbabbbpBBjA")

private theorem block198_sound : Descent P 497664 417788 :=
  validTree_sound hp block198 497664 417788 (by decide +kernel)

private def block199 : Tree :=
  (.leaf "BBABBABBj")

private theorem block199_sound : Descent P 82944 44540 :=
  validTree_sound hp block199 82944 44540 (by decide +kernel)

private def block200 : Tree :=
  (.leaf "aaababbbpBBAA")

private theorem block200_sound : Descent P 41472 16892 :=
  validTree_sound hp block200 41472 16892 (by decide +kernel)

private def block201 : Tree :=
  (.leaf "BBJbaaaababbabbbbpBBBAAbppBBj")

private theorem block201_sound : Descent P 497664 30716 :=
  validTree_sound hp block201 497664 30716 (by decide +kernel)

private def block202 : Tree :=
  (.leaf "aJbbaaababbbpBBAAABBj")

private theorem block202_sound : Descent P 497664 196604 :=
  validTree_sound hp block202 497664 196604 (by decide +kernel)

private def block203 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block203_sound : Descent P 995328 362492 :=
  validTree_sound hp block203 995328 362492 (by decide +kernel)

private def block204 : Tree :=
  (.leaf "aJbaabaabbabbbpBBAABBAABj")

private theorem block204_sound : Descent P 5971968 860156 :=
  validTree_sound hp block204 5971968 860156 (by decide +kernel)

private def block205 : Tree :=
  (.two
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAApaJbaaabbababbabbbababbbpBBAAjA")
  (.leaf "BBABBABBABBAp"))

private theorem block205_sound : Descent P 11943936 2850812 :=
  validTree_sound hp block205 11943936 2850812 (by decide +kernel)

private def block206 : Tree :=
  (.two
  (.leaf "BBABBABBABBABj")
  (.three
    (.leaf "aJbbaaababbabbbpBBAAbp")
    (.two
      (.leaf "BBABBABBABBABABA")
      (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA"))
    (.leaf "BBABBJbaaaababbbbpBbpababaababbbpBBAAABABBAp")))

private theorem block206_sound : Descent P 11943936 8822780 :=
  validTree_sound hp block206 11943936 8822780 (by decide +kernel)

private def block207 : Tree :=
  (.leaf "aaaaabbbabbbpBBAABABBj")

private theorem block207_sound : Descent P 5971968 4841468 :=
  validTree_sound hp block207 5971968 4841468 (by decide +kernel)

private def block208 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block208_sound : Descent P 1990656 1855484 :=
  validTree_sound hp block208 1990656 1855484 (by decide +kernel)

private def block209 : Tree :=
  (.three
  (.two
    (.two
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")
      (.leaf "BBABBABBABABA"))
    (.leaf "BBABBABBABj"))
  (.leaf "BBJbaaaababbabbbbpBBBAAbppBBj")
  (.leaf "aJbbaaababbbpBBAAABBj"))

private theorem block209_sound : Descent P 165888 113660 :=
  validTree_sound hp block209 165888 113660 (by decide +kernel)

private def block210 : Tree :=
  (.leaf "BBABBABBj")

private theorem block210_sound : Descent P 82944 72188 :=
  validTree_sound hp block210 82944 72188 (by decide +kernel)

private def block211 : Tree :=
  (.leaf "BBABBABBj")

private theorem block211_sound : Descent P 82944 7676 :=
  validTree_sound hp block211 82944 7676 (by decide +kernel)

private def block212 : Tree :=
  (.leaf "aJbaabaababbbpBBAAABABj")

private theorem block212_sound : Descent P 497664 49148 :=
  validTree_sound hp block212 497664 49148 (by decide +kernel)

private def block213 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block213_sound : Descent P 995328 215036 :=
  validTree_sound hp block213 995328 215036 (by decide +kernel)

private def block214 : Tree :=
  (.two
  (.three
    (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA")
    (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA")
    (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA"))
  (.three
    (.leaf "BBABBABBABBABABA")
    (.leaf "BBABBABBABBABABA")
    (.leaf "BBABBABBABBABABA")))

private theorem block214_sound : Descent P 23887872 712700 :=
  validTree_sound hp block214 23887872 712700 (by decide +kernel)

private def block215 : Tree :=
  (.leaf "BBABBABBABBABj")

private theorem block215_sound : Descent P 23887872 12656636 :=
  validTree_sound hp block215 23887872 12656636 (by decide +kernel)

private def block216 : Tree :=
  (.three
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAAppabbabb")
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAAppabbabb")
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAAppabbabb"))

private theorem block216_sound : Descent P 47775744 6684668 :=
  validTree_sound hp block216 47775744 6684668 (by decide +kernel)

private def block217 : Tree :=
  (.three
  (.leaf "BBABBABBABBABBAA")
  (.leaf "BBABBABBABBABBAA")
  (.leaf "BBABBABBABBABBAA"))

private theorem block217_sound : Descent P 47775744 30572540 :=
  validTree_sound hp block217 47775744 30572540 (by decide +kernel)

private def block218 : Tree :=
  (.leaf "BBABBABBABBAp")

private theorem block218_sound : Descent P 23887872 18628604 :=
  validTree_sound hp block218 23887872 18628604 (by decide +kernel)

private def block219 : Tree :=
  (.leaf "BaJaabaaabbabbbbbpBBBBAABBbbbpBBAAj")

private theorem block219_sound : Descent P 5971968 2703356 :=
  validTree_sound hp block219 5971968 2703356 (by decide +kernel)

private def block220 : Tree :=
  (.leaf "aJbbabababbbpBBAA")

private theorem block220_sound : Descent P 5971968 4694012 :=
  validTree_sound hp block220 5971968 4694012 (by decide +kernel)

private def block221 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block221_sound : Descent P 1990656 1708028 :=
  validTree_sound hp block221 1990656 1708028 (by decide +kernel)

private def block222 : Tree :=
  (.two
  (.two
    (.leaf "BBABBABBABBAA")
    (.three
      (.leaf "aaababababbbpBBAAA")
      (.leaf "BBABBJbaaaababbbaabbbabbbpBBAABApBBjA")
      (.leaf "BBABBJbaaaababbbbpBBbbpBaabbababbbpBBAAAA")))
  (.leaf "BBABBABBAp"))

private theorem block222_sound : Descent P 497664 380924 :=
  validTree_sound hp block222 497664 380924 (by decide +kernel)

private def block223 : Tree :=
  (.three
  (.two
    (.leaf "BBABBABBABj")
    (.two
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")
      (.leaf "BBABBABBABABA")))
  (.leaf "aJbaabaababbbpBBAAABABj")
  (.two
    (.leaf "BBABBABBABj")
    (.two
      (.leaf "BBABBABBABABA")
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA"))))

private theorem block223_sound : Descent P 165888 132092 :=
  validTree_sound hp block223 165888 132092 (by decide +kernel)

private def block224 : Tree :=
  (.three
  (.two
    (.leaf "BBABBABBABj")
    (.two
      (.leaf "BBABBABBABABA")
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")))
  (.leaf "aJbbababbbpBBj")
  (.two
    (.leaf "BBABBABBABj")
    (.two
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")
      (.leaf "BBABBABBABABA"))))

private theorem block224_sound : Descent P 165888 21500 :=
  validTree_sound hp block224 165888 21500 (by decide +kernel)

private def block225 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block225_sound : Descent P 995328 104444 :=
  validTree_sound hp block225 995328 104444 (by decide +kernel)

private def block226 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block226_sound : Descent P 1990656 602108 :=
  validTree_sound hp block226 1990656 602108 (by decide +kernel)

private def block227 : Tree :=
  (.leaf "BBABBJbaaaababbbbabbabbbpBBAAbpp")

private theorem block227_sound : Descent P 5971968 1597436 :=
  validTree_sound hp block227 5971968 1597436 (by decide +kernel)

private def block228 : Tree :=
  (.leaf "BBABBABBABBAp")

private theorem block228_sound : Descent P 23887872 3588092 :=
  validTree_sound hp block228 23887872 3588092 (by decide +kernel)

private def block229 : Tree :=
  (.three
  (.leaf "aJbbababbabbbpBBj")
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAApaJbaaabbababbabbbababbabbabbbpBBAAbpp")
  (.two
    (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAAppabbabb")
    (.leaf "BBABBABBABBABBAA")))

private theorem block229_sound : Descent P 23887872 15532028 :=
  validTree_sound hp block229 23887872 15532028 (by decide +kernel)

private def block230 : Tree :=
  (.two
  (.three
    (.two
      (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA")
      (.leaf "BBABBABBABBABABA"))
    (.leaf "aJbbababbabbbpBBj")
    (.two
      (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA")
      (.leaf "BBABBABBABBABABA")))
  (.leaf "BBABBABBABBABj"))

private theorem block230_sound : Descent P 11943936 9560060 :=
  validTree_sound hp block230 11943936 9560060 (by decide +kernel)

private def block231 : Tree :=
  (.two
  (.leaf "BBABBABBABBABj")
  (.three
    (.two
      (.leaf "BBABBABBABBABABA")
      (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA"))
    (.leaf "aJbbaaabbaababbbpBBAAABAA")
    (.two
      (.leaf "BBABBABBABBABABA")
      (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA"))))

private theorem block231_sound : Descent P 11943936 5578748 :=
  validTree_sound hp block231 11943936 5578748 (by decide +kernel)

private def block232 : Tree :=
  (.two
  (.leaf "BBABBABBABBAp")
  (.three
    (.leaf "aJbbaaabbaababbbpBBAAABAA")
    (.two
      (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAAppabbabb")
      (.leaf "BBABBABBABBABBAA"))
    (.two
      (.leaf "BBABBABBABBABBAA")
      (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAAppabbabb"))))

private theorem block232_sound : Descent P 11943936 11550716 :=
  validTree_sound hp block232 11943936 11550716 (by decide +kernel)

private def block233 : Tree :=
  (.leaf "aJbaabaabababbbpBBAAAAA")

private theorem block233_sound : Descent P 5971968 270332 :=
  validTree_sound hp block233 5971968 270332 (by decide +kernel)

private def block234 : Tree :=
  (.two
  (.two
    (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAApaJbaaabbababbabbbababbabbbpBBAAbpp")
    (.leaf "BBABBABBABBAp"))
  (.two
    (.leaf "BBABBABBABBABj")
    (.leaf "BBABBABBABBABJbaabaaabbababbabbaabbabbbbbpBBBBAABBAAABAAA")))

private theorem block234_sound : Descent P 5971968 2260988 :=
  validTree_sound hp block234 5971968 2260988 (by decide +kernel)

private def block235 : Tree :=
  (.leaf "aJaaaabababbbbbpBBBBjbbbpBBAAA")

private theorem block235_sound : Descent P 5971968 4251644 :=
  validTree_sound hp block235 5971968 4251644 (by decide +kernel)

private def block236 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block236_sound : Descent P 1990656 1265660 :=
  validTree_sound hp block236 1990656 1265660 (by decide +kernel)

private def block237 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block237_sound : Descent P 995328 767996 :=
  validTree_sound hp block237 995328 767996 (by decide +kernel)

private def block238 : Tree :=
  (.leaf "aJbbababbbpBBj")

private theorem block238_sound : Descent P 497664 436220 :=
  validTree_sound hp block238 497664 436220 (by decide +kernel)

private def block239 : Tree :=
  (.leaf "BBABBABBj")

private theorem block239_sound : Descent P 82944 62972 :=
  validTree_sound hp block239 82944 62972 (by decide +kernel)

private def block240 : Tree :=
  (.leaf "BBABBJbaaaababbbbabbbpBBAABjA")

private theorem block240_sound : Descent P 41472 35324 :=
  validTree_sound hp block240 41472 35324 (by decide +kernel)

private def block241 : Tree :=
  (.leaf "BBABBJbaaaababbbbpBbpabbbpBBAA")

private theorem block241_sound : Descent P 41472 12284 :=
  validTree_sound hp block241 41472 12284 (by decide +kernel)

private def block242 : Tree :=
  (.leaf "aJbbabbbpBBA")

private theorem block242_sound : Descent P 41472 26108 :=
  validTree_sound hp block242 41472 26108 (by decide +kernel)

private def block243 : Tree :=
  (.three
  (.leaf "BBABBJbaaaababbbbababbbpBBAAjA")
  (.two
    (.leaf "BBABBABBABj")
    (.two
      (.leaf "BBABBABBABJAJaabababbbpBBAAjA")
      (.leaf "BBABBABBABABA")))
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBJbbbbaaaabbbabbbbbpBBBBjbbbpBBjA"))

private theorem block243_sound : Descent P 165888 39932 :=
  validTree_sound hp block243 165888 39932 (by decide +kernel)

private def block244 : Tree :=
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBJbbbbaaaabbbabbbbbpBBBBjbbbpBBjA")

private theorem block244_sound : Descent P 497664 122876 :=
  validTree_sound hp block244 497664 122876 (by decide +kernel)

private def block245 : Tree :=
  (.leaf "BBABBJbaaaababbbbababbbpBBAAjA")

private theorem block245_sound : Descent P 497664 288764 :=
  validTree_sound hp block245 497664 288764 (by decide +kernel)

private def block246 : Tree :=
  (.leaf "BBABBABBABBAA")

private theorem block246_sound : Descent P 1990656 454652 :=
  validTree_sound hp block246 1990656 454652 (by decide +kernel)

private def block247 : Tree :=
  (.leaf "BBABBABBABBABj")

private theorem block247_sound : Descent P 23887872 1449980 :=
  validTree_sound hp block247 23887872 1449980 (by decide +kernel)

private def block248 : Tree :=
  (.two
  (.three
    (.leaf "BBABBABBABBABABA")
    (.leaf "BBABBABBABBABABA")
    (.leaf "BBABBABBABBABABA"))
  (.three
    (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA")
    (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA")
    (.leaf "BBABBABBABBABJAJaabababbbpBBAAAAA")))

private theorem block248_sound : Descent P 23887872 13393916 :=
  validTree_sound hp block248 23887872 13393916 (by decide +kernel)

private def block249 : Tree :=
  (.two
  (.leaf "BBABBABBABBAp")
  (.leaf "BBABBJbaaaababbbbpBBBAAABBBBABBBAAApaJbaaabbababbabbbaaabbbabbbbpBBBAABABBABBAAjA"))

private theorem block249_sound : Descent P 11943936 7421948 :=
  validTree_sound hp block249 11943936 7421948 (by decide +kernel)

private def block250 : Tree :=
  (.leaf "aJbbabbabbbpBBA")

private theorem block250_sound : Descent P 5971968 3440636 :=
  validTree_sound hp block250 5971968 3440636 (by decide +kernel)

private def block251 : Tree :=
  (.leaf "BBABBJbaaaababbbbpBbpabbabbbpBBAA")

private theorem block251_sound : Descent P 5971968 5431292 :=
  validTree_sound hp block251 5971968 5431292 (by decide +kernel)

private def block252 : Tree :=
  (.leaf "BBABBABBAp")

private theorem block252_sound : Descent P 995328 952316 :=
  validTree_sound hp block252 995328 952316 (by decide +kernel)

private def block253 : Tree :=
  (.leaf "BBABBABBj")

private theorem block253_sound : Descent P 82944 81404 :=
  validTree_sound hp block253 82944 81404 (by decide +kernel)

private def block254 : Tree :=
  (.three
  (.leaf "BBABBABA")
  (.leaf "BBABBABA")
  (.leaf "BBABBABA"))

private theorem block254_sound : Descent P 2304 1916 :=
  validTree_sound hp block254 2304 1916 (by decide +kernel)

private def block255 : Tree :=
  (.leaf "BBAp")

private theorem block255_sound : Descent P 576 476 :=
  validTree_sound hp block255 576 476 (by decide +kernel)

private def block256 : Tree :=
  (.leaf "abb")

private theorem block256_sound : Descent P 288 284 :=
  validTree_sound hp block256 288 284 (by decide +kernel)

private def block257 : Tree :=
  (.leaf "p")

private theorem block257_sound : Descent P 8 8 :=
  validTree_sound hp block257 8 8 (by decide +kernel)

private def block258 : Tree :=
  (.leaf "BA")

private theorem block258_sound : Descent P 4 6 :=
  validTree_sound hp block258 4 6 (by decide +kernel)

private theorem cover : Descent P 1 3 :=
  (splitTwo (block1_sound hp)
    (splitTwo
      (splitTwo
        (splitThree
          (splitTwo (block2_sound hp)
            (splitTwo
              (splitTwo (block3_sound hp)
                (splitTwo
                  (splitThree
                    (splitThree (block4_sound hp) (block5_sound hp)
                      (splitTwo (block6_sound hp)
                        (splitTwo (block7_sound hp)
                          (splitThree (block8_sound hp)
                            (splitTwo
                              (splitTwo
                                (splitThree
                                  (splitTwo (block9_sound hp)
                                    (splitTwo
                                      (splitThree
                                        (splitTwo (block10_sound hp) (block11_sound hp)) (block12_sound hp)
                                        (splitTwo (block13_sound hp) (block14_sound hp))) (block15_sound hp))) (block16_sound hp) (block17_sound hp)) (block18_sound hp)) (block19_sound hp))
                            (splitTwo (block20_sound hp)
                              (splitTwo
                                (splitThree
                                  (splitTwo
                                    (splitTwo
                                      (splitThree
                                        (splitTwo (block21_sound hp) (block22_sound hp)) (block23_sound hp) (block24_sound hp)) (block25_sound hp)) (block26_sound hp)) (block27_sound hp) (block28_sound hp)) (block29_sound hp)))))))
                    (splitThree
                      (splitTwo
                        (splitTwo
                          (splitThree (block30_sound hp)
                            (splitTwo
                              (splitTwo
                                (splitThree (block31_sound hp) (block32_sound hp)
                                  (splitTwo (block33_sound hp)
                                    (splitTwo
                                      (splitThree
                                        (splitTwo (block34_sound hp) (block35_sound hp)) (block36_sound hp)
                                        (splitTwo (block37_sound hp)
                                          (splitTwo (block38_sound hp)
                                            (splitTwo (block39_sound hp) (block40_sound hp))))) (block41_sound hp)))) (block42_sound hp)) (block43_sound hp))
                            (splitTwo (block44_sound hp)
                              (splitTwo
                                (splitThree (block45_sound hp)
                                  (splitTwo (block46_sound hp)
                                    (splitTwo (block47_sound hp)
                                      (splitThree
                                        (splitTwo (block48_sound hp)
                                          (splitTwo
                                            (splitThree
                                              (splitTwo (block49_sound hp)
                                                (splitTwo (block50_sound hp) (block51_sound hp))) (block52_sound hp)
                                              (splitTwo (block53_sound hp)
                                                (splitTwo
                                                  (splitThree
                                                    (splitTwo
                                                      (splitTwo (block54_sound hp)
                                                        (splitTwo
                                                          (splitThree (block55_sound hp) (block56_sound hp) (block57_sound hp))
                                                          (splitTwo
                                                            (splitThree
                                                              (splitThree
                                                                (splitTwo (block58_sound hp)
                                                                  (splitTwo
                                                                    (splitThree (block59_sound hp) (block60_sound hp) (block61_sound hp))
                                                                    (splitThree (block62_sound hp) (block63_sound hp) (block64_sound hp))))
                                                                (splitTwo
                                                                  (splitTwo
                                                                    (splitThree (block65_sound hp) (block66_sound hp) (block67_sound hp))
                                                                    (splitThree (block68_sound hp) (block69_sound hp) (block70_sound hp))) (block71_sound hp)) (block72_sound hp))
                                                              (splitThree
                                                                (splitTwo
                                                                  (splitTwo
                                                                    (splitThree (block73_sound hp) (block74_sound hp) (block75_sound hp))
                                                                    (splitThree (block76_sound hp) (block77_sound hp) (block78_sound hp))) (block79_sound hp)) (block80_sound hp)
                                                                (splitTwo
                                                                  (splitTwo
                                                                    (splitThree (block81_sound hp) (block82_sound hp) (block83_sound hp))
                                                                    (splitThree (block84_sound hp) (block85_sound hp) (block86_sound hp))) (block87_sound hp)))
                                                              (splitThree (block88_sound hp)
                                                                (splitTwo
                                                                  (splitTwo
                                                                    (splitThree (block89_sound hp) (block90_sound hp) (block91_sound hp))
                                                                    (splitThree (block92_sound hp) (block93_sound hp) (block94_sound hp))) (block95_sound hp))
                                                                (splitTwo (block96_sound hp)
                                                                  (splitTwo (block97_sound hp)
                                                                    (splitThree (block98_sound hp) (block99_sound hp) (block100_sound hp)))))) (block101_sound hp)))) (block102_sound hp))
                                                    (splitTwo (block103_sound hp)
                                                      (splitTwo (block104_sound hp)
                                                        (splitThree (block105_sound hp)
                                                          (splitTwo (block106_sound hp)
                                                            (splitTwo (block107_sound hp)
                                                              (splitThree
                                                                (splitTwo
                                                                  (splitTwo
                                                                    (splitTwo
                                                                      (splitThree (block108_sound hp) (block109_sound hp) (block110_sound hp)) (block111_sound hp))
                                                                    (splitTwo
                                                                      (splitTwo (block112_sound hp)
                                                                        (splitThree (block113_sound hp) (block114_sound hp) (block115_sound hp))) (block116_sound hp))) (block117_sound hp))
                                                                (splitTwo (block118_sound hp)
                                                                  (splitTwo (block119_sound hp)
                                                                    (splitThree (block120_sound hp) (block121_sound hp) (block122_sound hp)))) (block123_sound hp))))
                                                          (splitTwo
                                                            (splitTwo
                                                              (splitThree (block124_sound hp) (block125_sound hp) (block126_sound hp)) (block127_sound hp)) (block128_sound hp))))) (block129_sound hp)) (block130_sound hp)))) (block131_sound hp)))
                                        (splitTwo
                                          (splitTwo (block132_sound hp)
                                            (splitThree (block133_sound hp) (block134_sound hp) (block135_sound hp))) (block136_sound hp)) (block137_sound hp))))
                                  (splitTwo
                                    (splitTwo
                                      (splitThree (block138_sound hp)
                                        (splitTwo
                                          (splitTwo (block139_sound hp) (block140_sound hp)) (block141_sound hp)) (block142_sound hp)) (block143_sound hp)) (block144_sound hp))) (block145_sound hp)))) (block146_sound hp)) (block147_sound hp))
                      (splitTwo (block148_sound hp)
                        (splitTwo
                          (splitThree (block149_sound hp) (block150_sound hp)
                            (splitTwo
                              (splitTwo
                                (splitThree (block151_sound hp)
                                  (splitTwo (block152_sound hp)
                                    (splitTwo
                                      (splitThree (block153_sound hp) (block154_sound hp)
                                        (splitTwo (block155_sound hp)
                                          (splitTwo
                                            (splitThree (block156_sound hp) (block157_sound hp) (block158_sound hp)) (block159_sound hp)))) (block160_sound hp)))
                                  (splitTwo
                                    (splitTwo (block161_sound hp)
                                      (splitThree (block162_sound hp)
                                        (splitTwo (block163_sound hp) (block164_sound hp))
                                        (splitTwo
                                          (splitTwo
                                            (splitThree (block165_sound hp) (block166_sound hp) (block167_sound hp)) (block168_sound hp)) (block169_sound hp)))) (block170_sound hp))) (block171_sound hp)) (block172_sound hp))) (block173_sound hp))) (block174_sound hp)) (block175_sound hp)) (block176_sound hp))) (block177_sound hp))) (block178_sound hp)
          (splitTwo (block179_sound hp)
            (splitTwo (block180_sound hp)
              (splitThree (block181_sound hp)
                (splitTwo
                  (splitTwo (block182_sound hp)
                    (splitTwo
                      (splitTwo (block183_sound hp)
                        (splitThree
                          (splitThree
                            (splitTwo
                              (splitTwo (block184_sound hp)
                                (splitThree
                                  (splitTwo
                                    (splitTwo (block185_sound hp)
                                      (splitThree
                                        (splitTwo (block186_sound hp) (block187_sound hp)) (block188_sound hp)
                                        (splitTwo (block189_sound hp) (block190_sound hp)))) (block191_sound hp))
                                  (splitTwo (block192_sound hp)
                                    (splitTwo (block193_sound hp)
                                      (splitThree (block194_sound hp) (block195_sound hp)
                                        (splitTwo (block196_sound hp) (block197_sound hp))))) (block198_sound hp))) (block199_sound hp)) (block200_sound hp)
                            (splitTwo
                              (splitTwo
                                (splitThree (block201_sound hp) (block202_sound hp)
                                  (splitTwo (block203_sound hp)
                                    (splitTwo
                                      (splitThree (block204_sound hp)
                                        (splitTwo (block205_sound hp) (block206_sound hp)) (block207_sound hp)) (block208_sound hp)))) (block209_sound hp)) (block210_sound hp)))
                          (splitThree
                            (splitTwo (block211_sound hp)
                              (splitTwo
                                (splitThree (block212_sound hp)
                                  (splitTwo (block213_sound hp)
                                    (splitTwo
                                      (splitThree
                                        (splitTwo
                                          (splitTwo (block214_sound hp) (block215_sound hp))
                                          (splitTwo
                                            (splitTwo (block216_sound hp) (block217_sound hp)) (block218_sound hp))) (block219_sound hp) (block220_sound hp)) (block221_sound hp))) (block222_sound hp)) (block223_sound hp)))
                            (splitTwo
                              (splitTwo (block224_sound hp)
                                (splitThree
                                  (splitTwo (block225_sound hp)
                                    (splitTwo (block226_sound hp)
                                      (splitThree (block227_sound hp)
                                        (splitTwo
                                          (splitTwo (block228_sound hp) (block229_sound hp)) (block230_sound hp))
                                        (splitTwo (block231_sound hp) (block232_sound hp)))))
                                  (splitTwo
                                    (splitTwo
                                      (splitThree (block233_sound hp) (block234_sound hp) (block235_sound hp)) (block236_sound hp)) (block237_sound hp)) (block238_sound hp))) (block239_sound hp)) (block240_sound hp))
                          (splitThree (block241_sound hp) (block242_sound hp)
                            (splitTwo
                              (splitTwo (block243_sound hp)
                                (splitThree (block244_sound hp) (block245_sound hp)
                                  (splitTwo
                                    (splitTwo (block246_sound hp)
                                      (splitThree
                                        (splitTwo
                                          (splitTwo (block247_sound hp) (block248_sound hp)) (block249_sound hp)) (block250_sound hp) (block251_sound hp))) (block252_sound hp)))) (block253_sound hp))))) (block254_sound hp))) (block255_sound hp)) (block256_sound hp))))) (block257_sound hp)) (block258_sound hp)))

/-- Binary comparisons within the stated finite bound give every positive label up to N. -/
theorem label_of_binary_through (N : ℕ) (h : BinaryThrough P N) (h1 : P 1)
    (n : ℕ) (hn : 0 < n) (bound : n ≤ N) : P n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases one : n = 1
    · simpa only [one] using h1
    · have eqn : 1*(n-2)+3-1 = n := by omega
      obtain ⟨y, lo, hi, step⟩ := cover hp (n-2) N (eqn.symm ▸ bound) h
      have e : 1*(n-2)+3 = n+1 := by omega
      rw [e] at step hi
      have lower : P (y-1) := ih (y-1) (by omega) (by omega) (by omega)
      simpa only [F, Nat.add_sub_cancel] using step lower

/-- The directed comparisons with parameter at most three times the bound suffice. -/
theorem label_below_three (N : ℕ) (h1 : P 1)
    (hb : ∀ u : ℕ, 0 < u → u ≤ 3*N → P (4*u-1) → P (8*u-1))
    (n : ℕ) (hn : 0 < n) (hle : n ≤ N) : P n :=
  label_of_binary_through hp N (fun u hu hcheap _ => hb u hu hcheap) h1 n hn hle

/-- At a multiple of nine the permitted parameter is at most (2^19/3^11)*N. -/
theorem label_below_nine_multiple (N : ℕ) (hN : N % 9 = 0) (h1 : P 1)
    (hb : ∀ u : ℕ, 0 < u → 177147*u ≤ 524288*N → P (4*u-1) → P (8*u-1))
    (n : ℕ) (hn : 0 < n) (hle : n ≤ N) : P n :=
  label_of_binary_through hp N (fun u hu _ hsharp => hb u hu (hsharp hN)) h1 n hn hle

private theorem swapFactors (j u : ℕ) (hu : 0<u) : F P (2^j*u) ↔ F P (3^j*u) := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc]
    have a := ih (2*u) (by omega)
    have b := evenEdge hp (x:=2*(3^j*u)) (y:=3*(3^j*u))
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) hu)) (by omega)
    rw [show 3^j*(2*u) = 2*(3^j*u) by rw [← Nat.mul_assoc, Nat.mul_comm (3^j) 2, Nat.mul_assoc]] at a
    rw [show 3^j*(3*u) = 3*(3^j*u) by rw [← Nat.mul_assoc, Nat.mul_comm (3^j) 3, Nat.mul_assoc]]
    exact a.trans b

/-- A failed positive label up to N forces a counterexample to the exact
progression criterion. Its odd cofactor is obtained by exchanging the twos
in a bounded binary parameter for threes. -/
theorem failed_nine_progression {N n : ℕ} (h1 : P 1)
    (hn : 0 < n) (hle : n ≤ N) (failed : ¬ P n) :
    ∃ t : ℕ, P (9*t+2) ∧ ¬ P (81*t+20) ∧
      ∃ s w : ℕ, Odd w ∧ 4*t+1 = 3^s*w ∧ 2^s*w ≤ 3*N ∧
        (N % 9 = 0 → 177147*(2^s*w) ≤ 524288*N) := by
  classical
  by_contra absent
  apply failed
  apply label_of_binary_through hp N ?_ h1 n hn hle
  intro u hu cheap sharp lower
  by_contra upper
  obtain ⟨s, w, ow, eu⟩ := Nat.exists_eq_two_pow_mul_odd (n := u) (by omega)
  obtain ⟨k, ek⟩ := ow
  have hw : 0 < w := by omega
  let d := 3^s*w
  have swap (j m z : ℕ) (h2 : m*u=2^(s+j)*w) (h3 : z*d=3^(s+j)*w) :
      F P (m*u) ↔ F P (z*d) := by
    rw [h2,h3]
    exact swapFactors hp (s+j) w hw
  have lo : F P (9*d) := (swap 2 4 9 (by rw [eu]; ring) (by dsimp [d]; ring)).mp lower
  have hi : ¬ F P (27*d) := fun p =>
    upper ((swap 3 8 27 (by rw [eu]; ring) (by dsimp [d]; ring)).mpr p)
  have powOdd (j : ℕ) : (3^j)%2=1 := by
    induction j with
    | zero => decide
    | succ j ih => rw [Nat.pow_succ, Nat.mul_mod, ih]
  have odd : d%2 = 1 := by dsimp [d]; rw [Nat.mul_mod,powOdd,show w%2=1 by omega]
  by_cases near : d%4=1
  · let t := d/4
    have ed : d=4*t+1 := by dsimp [t]; omega
    have xlo : F P (9*d) ↔ P (9*t+2) := by
      have e := (oddEdge hp (x:=9*d) (y:=18*t+5) (by omega)).trans
        (oddEdge hp (y:=9*t+3) (by omega))
      simpa only [F,show 9*t+3-1 = 9*t+2 by omega] using e
    have xhi : F P (27*d) ↔ P (81*t+20) := by
      have e := (oddEdge hp (x:=27*d) (y:=54*t+14) (by omega)).trans
        (evenEdge hp (y:=81*t+21) (by omega) (by omega))
      simpa only [F,show 81*t+21-1 = 81*t+20 by omega] using e
    exact absent ⟨t,xlo.mp lo,fun p => hi (xhi.mpr p),s,w,⟨k,ek⟩,ed.symm,eu ▸ cheap,eu ▸ sharp⟩
  · have e := (freeJump hp (x:=9*d) (by omega)).mp lo
    exact hi (by rwa [show 3*(9*d) = 27*d by omega] at e)

/-- A rational upper approximation to log base 2 of 3 gives a polynomial
bound on the parameter of a failing progression. For example a = 8, b = 5. -/
theorem failed_nine_progression_power_bound {N n : ℕ} (h1 : P 1)
    (hn : 0 < n) (hle : n ≤ N) (failed : ¬ P n)
    (a b : ℕ) (hba : b ≤ a) (hpow : (3:ℕ)^b ≤ 2^a) :
    ∃ t : ℕ, P (9*t+2) ∧ ¬ P (81*t+20) ∧ (4*t+1)^b ≤ (3*N)^a := by
  obtain ⟨t,lo,hi,s,w,⟨k,hk⟩,ed,price,_⟩ := failed_nine_progression hp h1 hn hle failed
  refine ⟨t,lo,hi,?_⟩
  rw [ed,mul_pow]
  calc (3^s)^b*w^b = (3^b)^s*w^b := by rw [← pow_mul, ← pow_mul, Nat.mul_comm s b]
       _ ≤ (2^a)^s*w^a :=
         Nat.mul_le_mul (Nat.pow_le_pow_left hpow s) (Nat.pow_le_pow_right (by omega) hba)
       _ = (2^s*w)^a := by rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm a s]
       _ ≤ (3*N)^a := Nat.pow_le_pow_left price a

#print axioms failed_nine_progression
#print axioms failed_nine_progression_power_bound
#print axioms label_below_three
#print axioms label_below_nine_multiple

end CollatzConjecture.DeepTowerBinaryBudget
