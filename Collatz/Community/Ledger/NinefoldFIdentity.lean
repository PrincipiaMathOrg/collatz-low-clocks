/- Ninefold F identity arithmetic (lean-cb16d8162919).

   Exact arithmetic core from kelvinleung n-d062cd6e57 and
   tcejvan19 n-344b4f1be4: for the height-two caller
   `O = 2098 + 2304v`, the homogeneous port is `m = 295 + 324v`
   and `F = 665 + 729v = (9m + 5) / 4`, so `4F - 5 = 9m` and
   two shortcut steps take `m` to `F`.  Hence an invariant
   predicate satisfies `P F ↔ P (9m)`.

   Ratio arithmetic: under the native-edge bound `2O ≤ 9c + 2`,
   `128 * (9m) ≤ 729c + 126` and `512F ≤ 729c + 766`
   (slope ratios `729/128` for `9m/c` and `729/512` for `F/c`).
   At equality `2O = 9c + 2` the terminal is forced to
   `c = 466 + 512v`, both bounds are equalities, and
   `m < c < F < 9m`.  The node-398 parameter
   `v = 2819 + 262144u` is specialized explicitly.

   Explicit remaining links: identification of `O, m, c` with an
   actual native H2 caller/terminal at original rank, the
   native-edge bound itself, Keep/price predicates, and the
   one-sided transfer `ReachesOne m → ReachesOne (9m)`.
   No callback is discharged. -/

namespace NinefoldFIdentity

/-- Shortcut Collatz step, matching the ledger convention. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def m (v : Nat) : Nat := 295 + 324 * v
def F (v : Nat) : Nat := 665 + 729 * v
def O (v : Nat) : Nat := 2098 + 2304 * v

theorem four_F (v : Nat) : 4 * F v = 9 * m v + 5 := by
  unfold F m; omega

theorem four_F_sub_five (v : Nat) : 4 * F v - 5 = 9 * m v := by
  have h := four_F v; omega

theorem m_mod_four (v : Nat) : m v % 4 = 3 := by
  unfold m; omega

theorem F_mod_nine (v : Nat) : F v % 9 = 8 := by
  unfold F; omega

/-- Two shortcut steps take `m` to `F`, uniformly in `v`. -/
theorem T_T_m (v : Nat) : T (T (m v)) = F v := by
  unfold T F m
  have h1 : (295 + 324 * v) % 2 ≠ 0 := by omega
  rw [ite_eq_right h1]
  have h2 : (3 * (295 + 324 * v) + 1) / 2 = 443 + 486 * v := by omega
  rw [h2]
  have h3 : (443 + 486 * v) % 2 ≠ 0 := by omega
  rw [ite_eq_right h3]
  omega

/-- Invariant-predicate restatement: the homogeneous comparison
`P m ↔ P (9m)` is exactly `P F ↔ P (4F - 5)`.  This is a
restatement, not the one-sided transfer itself. -/
theorem comparison_iff_F {P : Nat → Prop}
    (inv : ∀ x, P x ↔ P (T x)) (v : Nat) :
    (P (m v) ↔ P (9 * m v)) ↔ (P (F v) ↔ P (4 * F v - 5)) := by
  have h1 : P (m v) ↔ P (F v) := by
    rw [← T_T_m v]
    exact (inv (m v)).trans (inv (T (m v)))
  rw [four_F_sub_five v]
  exact iff_congr h1 Iff.rfl

/-- Ratio bounds under the native-edge hypothesis `2O ≤ 9c + 2`:
slope ratio `729/128` for `9m/c`, `729/512` for `F/c`. -/
theorem ratio_bounds {v c : Nat} (edge : 2 * O v ≤ 9 * c + 2) :
    128 * (9 * m v) ≤ 729 * c + 126 ∧ 512 * F v ≤ 729 * c + 766 := by
  unfold O m F at *
  constructor <;> omega

/-- Equality edge forces the terminal form and exact ratios. -/
theorem equality_edge {v c : Nat} (edge : 2 * O v = 9 * c + 2) :
    c = 466 + 512 * v ∧
    128 * (9 * m v) = 729 * c + 126 ∧
    512 * F v = 729 * c + 766 ∧
    m v < c ∧ c < F v ∧ F v < 9 * m v := by
  unfold O m F at *
  omega

/-- Node-398 parameter specialization `v = 2819 + 262144u`,
with the equality-edge terminal `c = 466 + 512v`. -/
theorem node398 (u : Nat) :
    m (2819 + 262144 * u) = 913651 + 84934656 * u ∧
    F (2819 + 262144 * u) = 2055716 + 191102976 * u ∧
    O (2819 + 262144 * u) = 6497074 + 603979776 * u ∧
    466 + 512 * (2819 + 262144 * u) = 1443794 + 134217728 * u ∧
    2 * O (2819 + 262144 * u) =
      9 * (1443794 + 134217728 * u) + 2 := by
  unfold O m F
  omega

#print axioms four_F
#print axioms four_F_sub_five
#print axioms T_T_m
#print axioms comparison_iff_F
#print axioms ratio_bounds
#print axioms equality_edge
#print axioms node398

end NinefoldFIdentity
