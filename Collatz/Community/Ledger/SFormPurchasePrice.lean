namespace CollatzConjecture
namespace SFormPurchasePrice

/-- Comparison at buyer `B`. -/
def Q (P : Nat → Prop) (B : Nat) : Prop := P B ↔ P (9 * B - 1)

def iter (T : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter T n (T x)

def Reach (T : Nat → Nat) (x y : Nat) : Prop := ∃ n : Nat, iter T n x = y

def Invariant (P : Nat → Prop) (T : Nat → Nat) : Prop :=
  ∀ x : Nat, P x ↔ P (T x)

/-- Below at `B`: every admissible cheaper helper already satisfies Q.
Explicit input, not proved here. -/
def Below (W : Nat → Nat) (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ c : Nat, c % 9 = 1 → W c < W B → Q P c

/-- S-form price discharge (n-ab74bee2d6): if `W` is the identity on
S-form values `c` and `B` (i.e. `W c = c`, `W B = B`) and `c < B`,
then the Below price hypothesis `W c < W B` holds with no further
verification. Non-S purchases are not covered. -/
theorem sform_price {W : Nat → Nat} {c B : Nat}
    (hWc : W c = c) (hWB : W B = B) (hcB : c < B) :
    W c < W B := by
  rw [hWc, hWB]; exact hcB

/-- Admissibility package for an S-form purchase. -/
theorem sform_admissible {W : Nat → Nat} {c B : Nat}
    (hcpos : 0 < c) (hc9 : c % 9 = 1)
    (hWc : W c = c) (hWB : W B = B) (hcB : c < B) :
    0 < c ∧ c % 9 = 1 ∧ W c < W B :=
  ⟨hcpos, hc9, sform_price hWc hWB hcB⟩

theorem invariant_iterate {P : Nat → Prop} {T : Nat → Nat}
    (hinv : Invariant P T) (n x : Nat) : P x ↔ P (iter T n x) := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih => exact (hinv x).trans (ih (x := T x))

theorem invariant_reach {P : Nat → Prop} {T : Nat → Nat}
    (hinv : Invariant P T) {x y : Nat} (h : Reach T x y) :
    P x ↔ P y := by
  obtain ⟨n, hn⟩ := h
  rw [← hn]; exact invariant_iterate hinv n x

/-- Straight S-form purchase: arms meet helper arms straight, helper
admissible S-form with `c < B`, Below at `B` — price discharged by
`sform_price`, giving `Q P B`. -/
theorem q_of_sform_straight {P : Nat → Prop} {T W : Nat → Nat} {B c : Nat}
    (hinv : Invariant P T) (hbelow : Below W P B)
    (hc9 : c % 9 = 1) (hWc : W c = c) (hWB : W B = B) (hcB : c < B)
    (hB : Reach T B c) (hB' : Reach T (9 * B - 1) (9 * c - 1)) :
    Q P B :=
  (invariant_reach hinv hB).trans
    ((hbelow c hc9 (sform_price hWc hWB hcB)).trans
      (invariant_reach hinv hB').symm)

/-- Crossed S-form purchase, same price discharge. -/
theorem q_of_sform_crossed {P : Nat → Prop} {T W : Nat → Nat} {B c : Nat}
    (hinv : Invariant P T) (hbelow : Below W P B)
    (hc9 : c % 9 = 1) (hWc : W c = c) (hWB : W B = B) (hcB : c < B)
    (hB : Reach T B (9 * c - 1)) (hB' : Reach T (9 * B - 1) c) :
    Q P B :=
  (invariant_reach hinv hB).trans
    ((hbelow c hc9 (sform_price hWc hWB hcB)).symm.trans
      (invariant_reach hinv hB').symm)

/-- Clean-segment form: either direct merger at `y`, or an S-form
purchase (straight or crossed). All price hypotheses discharged. -/
theorem q_of_clean_segment_sform {P : Nat → Prop} {T W : Nat → Nat} {B : Nat}
    (hinv : Invariant P T) (hbelow : Below W P B)
    (h : (∃ y : Nat, Reach T B y ∧ Reach T (9 * B - 1) y) ∨
      ∃ c : Nat, 0 < c ∧ c % 9 = 1 ∧ W c = c ∧ W B = B ∧ c < B ∧
        ((Reach T B c ∧ Reach T (9 * B - 1) (9 * c - 1)) ∨
         (Reach T B (9 * c - 1) ∧ Reach T (9 * B - 1) c))) :
    Q P B := by
  rcases h with ⟨y, hB, hB'⟩ | ⟨c, _, hc9, hWc, hWB, hcB, h | h⟩
  · exact (invariant_reach hinv hB).trans (invariant_reach hinv hB').symm
  · exact q_of_sform_straight hinv hbelow hc9 hWc hWB hcB h.1 h.2
  · exact q_of_sform_crossed hinv hbelow hc9 hWc hWB hcB h.1 h.2

/-- Necessity boundary: without `c < B` (or identity prices) the price
conclusion can fail — explicit countermodel data. -/
theorem price_needs_lt : ∃ W : Nat → Nat, ∃ c B : Nat,
    W c = c ∧ W B = B ∧ ¬ W c < W B :=
  ⟨fun x => x, 10, 10, rfl, rfl, by decide⟩

end SFormPurchasePrice
end CollatzConjecture
