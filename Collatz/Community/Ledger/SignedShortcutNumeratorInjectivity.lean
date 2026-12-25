import Collatz.Community.Ledger.SignedShortcutNumeratorCore

/- Signed shortcut numerator injectivity at fixed length and
   true count.  Part lean-b09c8373c6e2, building on the landed
   SignedShortcutNumeratorCore shift identity e = d + 3^count
   (check db5c60df, note n-d675ea85fc; source note
   n-991d7969d5).

   Head-case induction on the shifted numerator
   e(w) = eAux 0 0 w: a false head doubles the tail value, a
   true head gives 3^(count tail) + 2 * (tail value).  Mixed
   heads therefore differ in parity, and equal heads reduce to
   the tails at equal length and count. -/

namespace SignedShortcutNumeratorInjectivity

open SignedShortcutNumeratorCore

/-- Doubling the starting value and shifting the clock by one
    doubles the shifted numerator. -/
theorem eAux_succ_double (j : Nat) (e : Int) (w : List Bool) :
    eAux (j + 1) (2 * e) w = 2 * eAux j e w := by
  induction w generalizing j e with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | false => exact ih (j + 1) e
    | true =>
      have hstart : 3 * (2 * e) + 2 ^ (j + 1)
          = 2 * (3 * e + 2 ^ j) := by ring
      show eAux (j + 1 + 1) (3 * (2 * e) + 2 ^ (j + 1)) w
          = 2 * eAux (j + 1) (3 * e + 2 ^ j) w
      rw [hstart]
      exact ih (j + 1) (3 * e + 2 ^ j)

/-- Affine dependence on the starting value: each true letter
    triples the contribution of the start. -/
theorem eAux_affine (j : Nat) (e : Int) (w : List Bool) :
    eAux j e w = 3 ^ count w * e + eAux j 0 w := by
  induction w generalizing j e with
  | nil =>
    show e = 3 ^ (0 : Nat) * e + 0
    ring
  | cons b w ih =>
    cases b with
    | false => exact ih (j + 1) e
    | true =>
      have hcount : count (true :: w) = count w + 1 := rfl
      rw [hcount]
      show eAux (j + 1) (3 * e + 2 ^ j) w
          = 3 ^ (count w + 1) * e + eAux (j + 1) (3 * 0 + 2 ^ j) w
      rw [ih (j + 1) (3 * e + 2 ^ j), ih (j + 1) (3 * 0 + 2 ^ j)]
      ring

/-- A false head doubles the shifted numerator of the tail. -/
theorem e_cons_false (w : List Bool) :
    eAux 0 0 (false :: w) = 2 * eAux 0 0 w := by
  show eAux 1 0 w = 2 * eAux 0 0 w
  have h := eAux_succ_double 0 0 w
  simpa using h

/-- A true head: odd term 3^(count tail) plus twice the tail
    value. -/
theorem e_cons_true (w : List Bool) :
    eAux 0 0 (true :: w) = 3 ^ count w + 2 * eAux 0 0 w := by
  show eAux 1 1 w = 3 ^ count w + 2 * eAux 0 0 w
  rw [eAux_affine 1 1 w]
  have h := eAux_succ_double 0 0 w
  simp at h ⊢
  omega

/-- Injectivity of the shifted numerator at fixed length and
    fixed true count. -/
theorem e_injective :
    ∀ w₁ w₂ : List Bool, w₁.length = w₂.length →
      count w₁ = count w₂ →
      eAux 0 0 w₁ = eAux 0 0 w₂ → w₁ = w₂ := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ hlen _ _
    cases w₂ with
    | nil => rfl
    | cons b w₂ => simp at hlen
  | cons b₁ t₁ ih =>
    intro w₂ hlen hcount he
    cases w₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      have hlen' : t₁.length = t₂.length := by
        simpa using hlen
      cases b₁ with
      | false =>
        cases b₂ with
        | false =>
          have hcount' : count t₁ = count t₂ := hcount
          rw [e_cons_false, e_cons_false] at he
          have he' : eAux 0 0 t₁ = eAux 0 0 t₂ := by omega
          rw [ih t₂ hlen' hcount' he']
        | true =>
          rw [e_cons_false, e_cons_true] at he
          have hodd : Odd ((3 : Int) ^ count t₂) :=
            (by decide : Odd (3 : Int)).pow
          obtain ⟨m, hm⟩ := hodd
          omega
      | true =>
        cases b₂ with
        | false =>
          rw [e_cons_true, e_cons_false] at he
          have hodd : Odd ((3 : Int) ^ count t₁) :=
            (by decide : Odd (3 : Int)).pow
          obtain ⟨m, hm⟩ := hodd
          omega
        | true =>
          have hcount' : count t₁ = count t₂ := by
            have h : count t₁ + 1 = count t₂ + 1 := hcount
            omega
          rw [e_cons_true, e_cons_true, hcount'] at he
          have he' : eAux 0 0 t₁ = eAux 0 0 t₂ := by omega
          rw [ih t₂ hlen' hcount' he']

/-- Main statement of the part: for equal-length Boolean words
    of equal true count, equality of the signed numerator
    d (starting at -1) implies equality of the words. -/
theorem d_injective (w₁ w₂ : List Bool)
    (hlen : w₁.length = w₂.length)
    (hcount : count w₁ = count w₂)
    (hd : dAux 0 (-1) w₁ = dAux 0 (-1) w₂) :
    w₁ = w₂ := by
  apply e_injective w₁ w₂ hlen hcount
  rw [e_eq, e_eq, hcount, hd]

#print axioms eAux_succ_double
#print axioms eAux_affine
#print axioms e_cons_false
#print axioms e_cons_true
#print axioms e_injective
#print axioms d_injective

end SignedShortcutNumeratorInjectivity
