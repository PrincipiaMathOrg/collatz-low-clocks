import Collatz.Ledger.ATGExcursionTree
import Collatz.Ledger.ATGDigitColumn

/-!
# Signed resolution of an affine first crossing

A common variable u remains free in both arms. Every child starts at
2^a * (base + 3^grade * u). The type determines a = 0, 1, 2. The
resolution retains all signed occurrences, including the negative
free edge at the zero trit. The proof uses only local equalities.
-/

namespace CollatzConjecture.ATGExcursionEdges
open ATGSeries

inductive Kind
  | free | even | four
  deriving DecidableEq, Repr

def Kind.bits : Kind → ℕ
  | .free => 0
  | .even => 1
  | .four => 2

structure Edge where
  kind : Kind
  base : ℕ
  grade : ℕ
  neg : Bool
  deriving Repr

def arm (g x u : ℕ) := x + 3^g*u
def Edge.start (e : Edge) (u : ℕ) := 2^e.kind.bits * arm e.grade e.base u
def Edge.flip (e : Edge) : Edge := { e with neg := !e.neg }

def diff (f : ℕ → ℤ) (x : ℕ) : ℤ := f (x+1) - f x

def Edge.value (f : ℕ → ℤ) (u : ℕ) (e : Edge) : ℤ :=
  if e.neg then -diff f (e.start u) else diff f (e.start u)

def bill (f : ℕ → ℤ) (u : ℕ) (es : List Edge) : ℤ :=
  (es.map (Edge.value f u)).sum

theorem bill_append (f : ℕ → ℤ) (u : ℕ) (a b : List Edge) :
    bill f u (a ++ b) = bill f u a + bill f u b := by
  simp [bill]

theorem bill_flip (f : ℕ → ℤ) (u : ℕ) (a : List Edge) :
    bill f u (a.map Edge.flip) = - bill f u a := by
  induction a with
  | nil => simp [bill]
  | cons e es ih =>
    have he : Edge.value f u e.flip = -Edge.value f u e := by
      cases e with
      | mk k x g s => cases s <;> simp [Edge.flip, Edge.value, Edge.start]
    simp only [List.map_cons, bill, List.sum_cons] at ih ⊢
    rw [he, ih]
    ring

theorem child_prefix (e : Edge) (u v : ℕ) :
    2^e.kind.bits ∣ e.start u ∧
    e.start (u+v) = e.start u + 2^e.kind.bits * (3^e.grade*v) ∧
    Odd ((3:ℕ)^e.grade) := by
  refine ⟨dvd_mul_right _ _, ?_, (by decide : Odd (3:ℕ)).pow⟩
  unfold Edge.start arm
  ring

theorem step_even (x : ℕ) : shortcutStep (2*x) = x := by
  rw [shortcutStep, ite_eq_left (by simp : Even (2*x))]
  omega

theorem step_odd (x : ℕ) : shortcutStep (2*x+1) = 3*x+2 := by
  rw [shortcutStep, ite_eq_right (by simp : ¬Even (2*x+1))]
  omega

/-- These two equalities give the three prescribed trial states at
the first date where the unprescribed quotient has odd slope. -/
theorem prescribed (k : Kind) (x : ℕ) :
    let a := k.bits
    let z := 2^a*x
    let q := if k = .free then 0 else 1
    let c := if k = .even then 2 else 1
    shortcutStep^[a] z = x ∧ shortcutOddCount a z = 0 ∧
    shortcutStep^[a] (z+1) = 3^q*x+c ∧ shortcutOddCount a (z+1) = q := by
  have h4 : 4*x = 2*(2*x) := by ring
  have h4' : 3*(2*x)+2 = 2*(3*x+1) := by ring
  cases k <;> simp [Kind.bits, Function.iterate_succ_apply, shortcutOddCount,
    h4, h4', step_even, step_odd]

/-- The exact identities used by a ternary descent at w. -/
def Good (f : ℕ → ℤ) (w : ℕ) : Prop :=
  f (2*w) = f w ∧ f (2*w+1) = f (3*w+2) ∧
  f (4*w) = f w ∧ f (4*w+1) = f (3*w+1)

theorem inside (query : Query) {L x : ℕ} (hl : 2 ≤ L) (hx : x ≤ L) :
    label query L x = label query L (shortcutStep x) := by
  by_cases h : x = 1
  · subst x
    have he := ATGDigitColumn.internal query hl (by decide)
    rw [show shortcutStep 1 = 2 by decide, show shortcutStep 2 = 1 by decide] at *
    exact he.symm
  · exact ATGDigitColumn.internal query hx h

theorem label_good (query : Query) {L w : ℕ} (room : 6*w+2 ≤ L) :
    Good (label query L) w := by
  have hl : 2 ≤ L := by omega
  have a := inside query hl (x := 2*w) (by omega)
  have b := inside query hl (x := 2*w+1) (by omega)
  have c := inside query hl (x := 2*(2*w)) (by omega)
  have d := inside query hl (x := 2*(2*w)+1) (by omega)
  have e := inside query hl (x := 2*(3*w+1)) (by omega)
  rw [step_even] at a c e
  rw [step_odd] at b d
  rw [show 3*(2*w)+2 = 2*(3*w+1) by ring, e] at d
  unfold Good
  rw [show 4*w = 2*(2*w) by ring]
  exact ⟨a, b, c.trans a, d⟩

def drop (g x : ℕ) : List Edge :=
  let w := x/3
  if x%3 = 2 then [⟨.even, w, g, false⟩]
  else if x%3 = 1 then [⟨.four, w, g, false⟩]
  else [⟨.four, w, g, false⟩, ⟨.free, 3*w, g+1, true⟩]

theorem drop_length (g x : ℕ) :
    (drop g x).length = 1 + if x%3 = 0 then 1 else 0 := by
  unfold drop
  dsimp only
  split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem arm_div (g x u : ℕ) :
    arm (g+1) x u / 3 = arm g (x/3) u := by
  unfold arm
  rw [pow_succ', mul_assoc]
  omega

theorem drop_bill (f : ℕ → ℤ) (g x u : ℕ) (h : Good f (arm g (x/3) u)) :
    bill f u (drop g x) = f (arm (g+1) x u) - f (arm g (x/3) u) := by
  let w := arm g (x/3) u
  have hx : arm (g+1) x u = 3*w+x%3 := by
    unfold w arm
    rw [pow_succ', mul_assoc]
    omega
  have he : arm (g+1) (3*(x/3)) u = 3*w := by unfold w arm; ring
  rcases h with ⟨e,o,a,b⟩
  rw [hx]
  by_cases h2 : x%3 = 2
  · simp only [drop, h2, ite_true, bill, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Edge.value, Edge.start,
      Kind.bits, Bool.false_eq_true, ite_false, diff, pow_one, e, o, w]
  by_cases h1 : x%3 = 1
  · simp [drop, h1, bill, Edge.value, Edge.start, Kind.bits, diff, a, b, w]
  have h0 : x%3 = 0 := by omega
  simp [drop, h0, bill, Edge.value, Edge.start, Kind.bits, diff, he]
  unfold w
  rw [a,b]
  ring

/-- g is the remaining grade after n ternary reductions. -/
def descend (g : ℕ) : ℕ → ℕ → List Edge
  | 0, _ => []
  | n+1, x => drop (g+n) x ++ descend g n (x/3)

def Fits (f : ℕ → ℤ) (g u : ℕ) : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, x => Good f (arm (g+n) (x/3) u) ∧ Fits f g u n (x/3)

theorem descend_fits (query : Query) (g u n x : ℕ) {L : ℕ}
    (h : 2*arm (g+n) x u + 2 ≤ L) :
    Fits (label query L) g u n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [← Nat.add_assoc] at h
    have hh := arm_div (g+n) x u
    exact ⟨label_good query (by omega), ih _ (by omega)⟩

theorem descend_bill (f : ℕ → ℤ) (g u n x : ℕ) (h : Fits f g u n x) :
    bill f u (descend g n x) = f (arm (g+n) x u) - f (arm g (x/3^n) u) := by
  induction n generalizing x with
  | zero => simp [descend, bill]
  | succ n ih =>
    rw [Fits] at h
    rw [descend, bill_append, drop_bill f _ _ _ h.1, ih _ h.2, Nat.div_div_eq_div_mul,
      pow_succ', ← Nat.add_assoc]
    ring

theorem descend_length (g n x : ℕ) : (descend g n x).length ≤ 2*n := by
  induction n generalizing x with
  | zero => simp [descend]
  | succ n ih =>
    rw [descend, List.length_append, drop_length]
    have := ih (x/3)
    split <;> omega

def march (g x : ℕ) : ℕ → List Edge
  | 0 => []
  | d+1 => ⟨.free, x+d, g, false⟩ :: march g x d

theorem march_length (g x d : ℕ) : (march g x d).length = d := by
  induction d <;> simp_all [march]

theorem march_bill (f : ℕ → ℤ) (g x d u : ℕ) :
    bill f u (march g x d) = f (arm g (x+d) u) - f (arm g x u) := by
  induction d with
  | zero => simp [march, bill]
  | succ d ih =>
    rw [march]
    change Edge.value f u ⟨.free, x+d, g, false⟩ + bill f u (march g x d) = _
    rw [ih]
    have he : arm g (x+d.succ) u = arm g (x+d) u + 1 := by unfold arm; omega
    simp [he, Edge.value, Edge.start, Kind.bits, diff]

def slide (g a b : ℕ) : List Edge :=
  if a ≤ b then march g a (b-a) else (march g b (a-b)).map Edge.flip

theorem slide_length (g a b : ℕ) : (slide g a b).length = (b-a)+(a-b) := by
  unfold slide
  split <;> simp only [List.length_map, march_length] <;> omega

theorem slide_bill (f : ℕ → ℤ) (g a b u : ℕ) :
    bill f u (slide g a b) = f (arm g b u) - f (arm g a u) := by
  unfold slide
  split
  · rename_i h
    rw [march_bill, Nat.add_sub_of_le h]
  · rename_i h
    rw [bill_flip, march_bill, Nat.add_sub_of_le (by omega : b ≤ a)]
    ring

/-- A common remaining grade g and a free choice of number of drops
on each side. All edges still use the very same variable u. -/
def resolve (g d e a b : ℕ) : List Edge :=
  descend g e b ++ (descend g d a).map Edge.flip ++ slide g (a/3^d) (b/3^e)

theorem resolve_bill (f : ℕ → ℤ) (g d e a b u : ℕ)
    (ha : Fits f g u d a) (hb : Fits f g u e b) :
    bill f u (resolve g d e a b) = f (arm (g+e) b u) - f (arm (g+d) a u) := by
  rw [resolve, bill_append, bill_append, bill_flip, slide_bill,
    descend_bill f _ _ _ _ hb, descend_bill f _ _ _ _ ha]
  ring

theorem resolve_label (query : Query) (g d e a b u : ℕ) {L : ℕ}
    (ha : 2*arm (g+d) a u + 2 ≤ L) (hb : 2*arm (g+e) b u + 2 ≤ L) :
    bill (label query L) u (resolve g d e a b) =
      label query L (arm (g+e) b u) - label query L (arm (g+d) a u) :=
  resolve_bill _ _ _ _ _ _ _ (descend_fits query _ _ _ _ ha)
    (descend_fits query _ _ _ _ hb)

theorem resolve_bound (g d e a b : ℕ) :
    (resolve g d e a b).length ≤ 2*(d+e) + (b/3^e-a/3^d) + (a/3^d-b/3^e) := by
  simp only [resolve, List.length_append, List.length_map, slide_length]
  have := descend_length g d a
  have := descend_length g e b
  omega

/-- A different pair of endpoint labels forces some genuine disagreement
on the list. Repeated and oppositely signed occurrences are allowed. -/
theorem resolve_disagreement (f : ℕ → ℤ) (g d e a b u : ℕ)
    (ha : Fits f g u d a) (hb : Fits f g u e b)
    (hne : f (arm (g+e) b u) ≠ f (arm (g+d) a u)) :
    ∃ l ∈ resolve g d e a b, f (l.start u+1) ≠ f (l.start u) := by
  by_contra! h
  have z : bill f u (resolve g d e a b) = 0 := by
    unfold bill
    apply List.sum_eq_zero
    intro y hy
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hy
    simp [Edge.value, diff, h l hl]
  rw [resolve_bill f _ _ _ _ _ _ ha hb, sub_eq_zero] at z
  exact hne z

end CollatzConjecture.ATGExcursionEdges

#print axioms CollatzConjecture.ATGExcursionEdges.bill_append
#print axioms CollatzConjecture.ATGExcursionEdges.bill_flip
#print axioms CollatzConjecture.ATGExcursionEdges.child_prefix
#print axioms CollatzConjecture.ATGExcursionEdges.step_even
#print axioms CollatzConjecture.ATGExcursionEdges.step_odd
#print axioms CollatzConjecture.ATGExcursionEdges.prescribed
#print axioms CollatzConjecture.ATGExcursionEdges.inside
#print axioms CollatzConjecture.ATGExcursionEdges.label_good
#print axioms CollatzConjecture.ATGExcursionEdges.drop_length
#print axioms CollatzConjecture.ATGExcursionEdges.arm_div
#print axioms CollatzConjecture.ATGExcursionEdges.drop_bill
#print axioms CollatzConjecture.ATGExcursionEdges.descend_fits
#print axioms CollatzConjecture.ATGExcursionEdges.descend_bill
#print axioms CollatzConjecture.ATGExcursionEdges.descend_length
#print axioms CollatzConjecture.ATGExcursionEdges.march_length
#print axioms CollatzConjecture.ATGExcursionEdges.march_bill
#print axioms CollatzConjecture.ATGExcursionEdges.slide_length
#print axioms CollatzConjecture.ATGExcursionEdges.slide_bill
#print axioms CollatzConjecture.ATGExcursionEdges.resolve_bill
#print axioms CollatzConjecture.ATGExcursionEdges.resolve_label
#print axioms CollatzConjecture.ATGExcursionEdges.resolve_bound
#print axioms CollatzConjecture.ATGExcursionEdges.resolve_disagreement
