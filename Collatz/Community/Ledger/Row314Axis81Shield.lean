import Collatz.Community.Ledger.Row314CarrySixShield

/-!
# Shield on the 81-fold line lies on the common ray-40 axis

Part lean-cdf665c473da, the Shield half of n-8e9416f3fa on the line
`B81 v = 149085777682 + 260919263232 v`. The last constructor of `Shield` gives a target form:
one of the 44 direct rays, a gate of a registered companion-six book, or an interior receipt
gate. A residue test modulo `gcd(slope, 260919263232)` excludes every target except the direct
ray 40 and the form `165393231634 + 110075314176 t`, and both force `v = 22 mod 27`.
The statement holds for an arbitrary companion-six predicate `R`.
-/

namespace CollatzConjecture.Row314Axis81Shield

open ThreeHeightSixGateCertificates (Gate Form value)
open Row314CarrySixShield (Shield)

set_option maxRecDepth 40000
set_option exponentiation.threshold 2048

abbrev B81 (v : ℕ) : ℕ := 149085777682 + 260919263232 * v

/-- Either the residues exclude a meeting with `B81`, or the form is the gate on the axis. -/
def Clear (g : Gate) : Prop :=
  g.form.constant % Nat.gcd g.form.slope 260919263232
      ≠ 149085777682 % Nat.gcd g.form.slope 260919263232 ∨
    (g.form.constant = 165393231634 ∧ g.form.slope = 110075314176)

instance (g : Gate) : Decidable (Clear g) := by
  unfold Clear
  infer_instance

theorem miss {a s c S t v : ℕ} (h : a % Nat.gcd s S ≠ c % Nat.gcd s S) :
    a + s * t ≠ c + S * v := by
  intro e
  apply h
  have h1 : a + s * t ≡ a [MOD Nat.gcd s S] := by
    have z : s * t ≡ 0 [MOD Nat.gcd s S] :=
      (Nat.modEq_zero_iff_dvd).mpr ((Nat.gcd_dvd_left s S).mul_right t)
    simpa using Nat.ModEq.add_left a z
  have h2 : c + S * v ≡ c [MOD Nat.gcd s S] := by
    have z : S * v ≡ 0 [MOD Nat.gcd s S] :=
      (Nat.modEq_zero_iff_dvd).mpr ((Nat.gcd_dvd_right s S).mul_right v)
    simpa using Nat.ModEq.add_left c z
  rw [e] at h1
  exact h1.symm.trans h2

theorem gate_axis {g : Gate} {t v : ℕ} (ok : Clear g) (e : B81 v = value g.form t) :
    v % 27 = 22 := by
  have e' : g.form.constant + g.form.slope * t = 149085777682 + 260919263232 * v := e.symm
  rcases ok with h | ⟨h1, h2⟩
  · exact (miss h e').elim
  · rw [h1, h2] at e'
    omega

set_option maxHeartbeats 50000000 in
/-- All gates of all registered companion-six books. -/
theorem book_clear {f : Form} {gs : List Gate} (reg : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (Clear g)) = true := by
  cases reg <;> decide +kernel

set_option maxHeartbeats 50000000 in
/-- All gates of all registered interior receipts. -/
theorem interior_clear {f : Form} {rs : List Row314FootInterior.Receipt}
    (reg : Row314ConditionalInterior.Registered f rs) :
    rs.all (fun r => decide (Clear r.gate)) = true := by
  cases reg <;> decide +kernel

set_option maxHeartbeats 4000000 in
/-- The 44 direct rays. -/
theorem direct_axis {c v : ℕ} (hit : Row314RepriceLower.DirectImages c) (e : B81 v = c) :
    v % 27 = 22 := by
  have line : 149085777682 + 260919263232 * v = c := e
  clear e
  cases hit <;> first
    | exact (miss (by decide +kernel) line.symm).elim
    | omega

/-- **Shield half of n-8e9416f3fa on the 81-fold line**, for any companion-six predicate. -/
theorem shield_axis {R : ℕ → Prop} {v : ℕ} (hit : Shield R (B81 v)) : v % 27 = 22 := by
  generalize e : B81 v = c at hit
  cases hit with
  | seed _ src =>
    rcases src with direct | ⟨b, _, edge⟩
    · exact direct_axis direct e
    · obtain ⟨f, gs, reg, g, mem, t, _, hc⟩ := edge
      exact gate_axis (of_decide_eq_true (List.all_eq_true.mp (book_clear reg) g mem))
        (e.trans hc)
  | next _ step =>
    obtain ⟨_, f, rs, reg, r, mem, t, _, hc⟩ := step
    exact gate_axis (of_decide_eq_true (List.all_eq_true.mp (interior_clear reg) r mem))
      (e.trans hc)

end CollatzConjecture.Row314Axis81Shield

#print axioms CollatzConjecture.Row314Axis81Shield.shield_axis
