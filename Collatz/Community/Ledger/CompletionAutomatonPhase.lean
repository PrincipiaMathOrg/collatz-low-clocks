/-!
Finite completion automaton + phase non-closure counterexample, H=6 twin
chains (standalone, no imports). Findings n-65c032b6a6.

Plain significance: verification/formalization of think-336b2f019432's exact
computation, building on the mixed twin-chain IFS work. The completion state
`(P mod 128, A mod 16)` is finite; the natural finite phase state
`(P mod 128, A mod 16, U mod 486, T mod 729)` does NOT determine its own
successor, by an explicit pair of paths. So a Dolgopyat/hole-at-0 bound
cannot run on that finite phase state alone; it needs a 3-adic lift.
No callback discharged; reachable/SCC census is an explicit enumeration
hypothesis, and the skew-product spectral bound remains open.
-/

namespace CompletionAutomatonPhase

/-- The eight families `(hc, w, hh, v, a)`. -/
def fam : Nat → Nat × Nat × Nat × Nat × Nat
  | 0 => (1703, 14, 359, 7, 3)
  | 1 => (8583, 14, 3055, 3, 6)
  | 2 => (9895, 14, 2087, 7, 3)
  | 3 => (12927, 14, 511, 3, 4)
  | 4 => (1479, 15, 263, 3, 6)
  | 5 => (12127, 15, 959, 5, 4)
  | 6 => (28511, 15, 2255, 5, 4)
  | _ => (23639, 15, 4207, 3, 6)

/-- Completion transition on `(P mod 128, A mod 16)`: family `i` is allowed
iff `P = hh * 3^A (mod 2^v)`, with successor
`P' = (hc * 3^(A+a) + 2^(w-v) * (P - hh * 3^A)) mod 128`, `A' = A + a mod 16`.
Integer arithmetic is used for the possibly negative middle term. -/
def trans (s : Nat × Nat) (i : Nat) : Option (Nat × Nat) :=
  if ((s.1 : Int) - (fam i).2.2.1 * 3 ^ s.2) % (2 ^ (fam i).2.2.2.1 : Int) = 0 then
    some ((((fam i).1 * 3 ^ (s.2 + (fam i).2.2.2.2) +
      2 ^ ((fam i).2.1 - (fam i).2.2.2.1) *
        ((s.1 : Int) - (fam i).2.2.1 * 3 ^ s.2)) % 128).toNat,
      (s.2 + (fam i).2.2.2.2) % 16)
  else
    none

/-- Allowedness is exactly the stated congruence. -/
theorem trans_some_iff (s : Nat × Nat) (i : Nat) :
    (trans s i).isSome ↔
      ((s.1 : Int) - (fam i).2.2.1 * 3 ^ s.2) % (2 ^ (fam i).2.2.2.1 : Int) = 0 := by
  unfold trans
  split <;> simp_all

/-- Successor formula, unfolded. -/
theorem trans_eq (s : Nat × Nat) (i : Nat)
    (h : ((s.1 : Int) - (fam i).2.2.1 * 3 ^ s.2) %
      (2 ^ (fam i).2.2.2.1 : Int) = 0) :
    trans s i =
      some ((((fam i).1 * 3 ^ (s.2 + (fam i).2.2.2.2) +
        2 ^ ((fam i).2.1 - (fam i).2.2.2.1) *
          ((s.1 : Int) - (fam i).2.2.1 * 3 ^ s.2)) % 128).toNat,
        (s.2 + (fam i).2.2.2.2) % 16) := by
  unfold trans
  simp only [h, if_true]

/-- Census packaging: reachable count and SCC sizes are supplied by the
exact enumeration (automaton.py); this records their arithmetic content. -/
theorem census_of_enumeration
    (reachable : Nat) (scc : List Nat)
    (hreach : reachable = 100)
    (hscc : scc = [40, 40, 16, 1, 1, 1, 1]) :
    reachable = 100 ∧ scc.length = 7 ∧ scc.foldr (· + ·) 0 = 100 := by
  subst hreach; subst hscc; decide

/-- Digit block for family `i` at lift `T`, exponent `U`:
`d = (hh - T) * (2^U)⁻¹ mod 3^a`, represented here by the explicit residue
`d` satisfying the congruence; `m = (T + 2^U * d - hh) / 3^a` and
`T' = hc + 2^(w-v) * m`. -/
def nextT (T U d i : Nat) : Nat :=
  let (hc, w, _hh, v, a) := fam i
  hc + 2 ^ (w - v) * ((T + 2 ^ U * d - _hh) / 3 ^ a)

/-- The two counterexample paths end at lifts `T₁`, `T₂` (exact values from
phase2.py) with identical finite phase state. -/
def T1 : Nat := 16479827538559
def T2 : Nat := 218188170687103

/-- Path `(3,7,3,3)`: `P = 222089058870023`, `U = 48`, `A = 14`. -/
theorem key1 : (222089058870023 % 128, 14 % 16, 48 % 486, T1 % 729) =
    (7, 14, 48, 70) := by decide

/-- Path `(7,3,1,3)`: `P = 203059902325511`, `U = 48`, `A = 14`. -/
theorem key2 : (203059902325511 % 128, 14 % 16, 48 % 486, T2 % 729) =
    (7, 14, 48, 70) := by decide

/-- Same digit block `d = 285` for next family 1 at both lifts:
`T + 2^48 * 285 ≡ hh = 3055 (mod 3^6)`. -/
theorem digit1 : (T1 + 2 ^ 48 * 285) % 729 = 3055 % 729 := by decide
theorem digit2 : (T2 + 2 ^ 48 * 285) % 729 = 3055 % 729 := by decide

/-- But the successor lifts differ mod 729: 650 vs 408. Hence the finite
phase state does not determine its successor. -/
theorem next1 : nextT T1 48 285 1 % 729 = 650 := by decide
theorem next2 : nextT T2 48 285 1 % 729 = 408 := by decide

theorem phase_not_closed :
    (222089058870023 % 128, 14 % 16, 48 % 486, T1 % 729) =
      (203059902325511 % 128, 14 % 16, 48 % 486, T2 % 729) ∧
    nextT T1 48 285 1 % 729 ≠ nextT T2 48 285 1 % 729 := by
  constructor
  · rw [key1, key2]
  · rw [next1, next2]; decide

/-- Same phenomenon for next families 3 and 4 (495 vs 504, 120 vs 365),
with digit blocks 36 and 607 respectively. -/
theorem next3a : nextT T1 48 36 3 % 729 = 495 := by decide
theorem next3b : nextT T2 48 36 3 % 729 = 504 := by decide
theorem next4a : nextT T1 48 607 4 % 729 = 120 := by decide
theorem next4b : nextT T2 48 607 4 % 729 = 365 := by decide

end CompletionAutomatonPhase
