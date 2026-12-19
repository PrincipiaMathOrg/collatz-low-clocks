import Mathlib

/-!
# Incompatible-slope simultaneity boundary (abstract centre core)

Part `lean-ca80a7689a8a`. Centres only: an arm is abstracted by a
congruence class `x ≡ a [MOD m]`, and a simultaneous centre of two arms
is a common representative. The boundary is exact at this level:

* coprime moduli always have a simultaneous centre, and a positive one
  when both moduli are positive;
* a common divisor `d` of the two moduli is an obstruction whenever the
  residues disagree modulo `d` (in particular the parity/first-clock
  guard: two even moduli with residues of opposite parity never meet,
  which is the even-ratio incompatibility in centre terms);
* refining a congruence from modulus `m` to `m * L` splits it into the
  `L` distinct lifts `a + m * t` (`t < L`, `a < m`), and every
  `m * L`-congruence projects back to the `m`- and `L`-congruences.
  This is the `m ↦ m * L` accounting when a congruence condition modulo
  `L` is imposed on top of one modulo `m`.

No slope, price, rank, or Collatz kernel instantiation is claimed here;
those applications are separate, as the part states.
-/

namespace IncompatibleSlopeSimultaneity

/-- A simultaneous centre of the two arms `x ≡ a [MOD m]`, `x ≡ b [MOD n]`. -/
def SimultaneousCentre (a m b n x : ℕ) : Prop :=
  x ≡ a [MOD m] ∧ x ≡ b [MOD n]

/-- Coprime moduli always admit a simultaneous centre (CRT). -/
theorem exists_centre_of_coprime {a m b n : ℕ} (h : Nat.Coprime m n) :
    ∃ x, SimultaneousCentre a m b n x := by
  obtain ⟨x, hx⟩ := Nat.chineseRemainder h a b
  exact ⟨x, hx⟩

/-- With positive moduli the centre can be taken positive: adding the
period `m * n` preserves both congruences. -/
theorem exists_positive_centre_of_coprime {a m b n : ℕ}
    (h : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) :
    ∃ x, 0 < x ∧ SimultaneousCentre a m b n x := by
  obtain ⟨x, hx1, hx2⟩ := exists_centre_of_coprime (a := a) (b := b) h
  have hperiod_m : x + m * n ≡ x [MOD m] := by
    have h0 : m * n ≡ 0 [MOD m] :=
      Nat.modEq_zero_iff_dvd.mpr (Dvd.intro n rfl)
    simp [add_comm, h0.add_left x]
  have hperiod_n : x + m * n ≡ x [MOD n] := by
    have h0 : m * n ≡ 0 [MOD n] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨m, by ring⟩
    simp [add_comm, h0.add_left x]
  exact ⟨x + m * n, by positivity, hperiod_m.trans hx1, hperiod_n.trans hx2⟩

/-- General obstruction: if a common divisor `d` of both moduli sees
different residues, no simultaneous centre exists. -/
theorem no_centre_of_common_divisor {a m b n d : ℕ}
    (hdm : d ∣ m) (hdn : d ∣ n) (hres : ¬ a ≡ b [MOD d]) :
    ¬ ∃ x, SimultaneousCentre a m b n x := by
  rintro ⟨x, hx1, hx2⟩
  exact hres ((Nat.ModEq.of_dvd hdm hx1).symm.trans (Nat.ModEq.of_dvd hdn hx2))

/-- Parity / first-clock guard: two even moduli whose residues have
opposite parity never have a simultaneous centre. This is the
even-ratio incompatibility at centre level. -/
theorem no_centre_of_even_parity_mismatch {a m b n : ℕ}
    (hm : Even m) (hn : Even n) (hpar : a % 2 ≠ b % 2) :
    ¬ ∃ x, SimultaneousCentre a m b n x := by
  obtain ⟨m', rfl⟩ := hm
  obtain ⟨n', rfl⟩ := hn
  exact no_centre_of_common_divisor (d := 2) ⟨m', by ring⟩ ⟨n', by ring⟩
    (fun h => hpar h)

/-- Concrete first-clock counterexample guard: `x ≡ 0 [MOD 2]` and
`x ≡ 1 [MOD 4]` are incompatible. -/
theorem no_centre_zero_two_one_four :
    ¬ ∃ x, SimultaneousCentre 0 2 1 4 x :=
  no_centre_of_even_parity_mismatch ⟨1, rfl⟩ ⟨2, rfl⟩ (by decide)

/-- Divisor obstruction in ratio form: if `m ∣ n` (one slope's period
divides the other's) and the residues already disagree modulo `m`,
there is no simultaneous centre. -/
theorem no_centre_of_dvd_residue_mismatch {a m b n : ℕ}
    (hdiv : m ∣ n) (hres : ¬ a ≡ b [MOD m]) :
    ¬ ∃ x, SimultaneousCentre a m b n x :=
  no_centre_of_common_divisor dvd_rfl hdiv hres

/-- Projection: an `m * L` congruence projects to the `m` congruence. -/
theorem modEq_left_of_mul {x a m L : ℕ} (h : x ≡ a [MOD m * L]) :
    x ≡ a [MOD m] :=
  Nat.ModEq.of_dvd (Dvd.intro L rfl) h

/-- Projection: an `m * L` congruence projects to the `L` congruence. -/
theorem modEq_right_of_mul {x a m L : ℕ} (h : x ≡ a [MOD m * L]) :
    x ≡ a [MOD L] :=
  Nat.ModEq.of_dvd ⟨m, by ring⟩ h

/-- Each lift `a + m * t` really lies over the residue `a` modulo `m`. -/
theorem lift_projects {a m t : ℕ} : a + m * t ≡ a [MOD m] := by
  rw [Nat.ModEq, Nat.add_mul_mod_self_left]

/-- The lifts are distinct modulo `m * L`: for `a < m` and `t, u < L`,
`a + m * t ≡ a + m * u [MOD m * L]` forces `t = u`. So imposing a
mod-`L` condition refines one mod-`m` class into exactly the `L`
accounted lifts, no fewer. -/
theorem lift_injective {a m L t u : ℕ}
    (hm : 0 < m) (ha : a < m) (ht : t < L) (hu : u < L)
    (h : a + m * t ≡ a + m * u [MOD m * L]) : t = u := by
  have hbound1 : a + m * t < m * L := by
    calc a + m * t < m + m * t := by omega
      _ = m * (t + 1) := by ring
      _ ≤ m * L := Nat.mul_le_mul_left m ht
  have hbound2 : a + m * u < m * L := by
    calc a + m * u < m + m * u := by omega
      _ = m * (u + 1) := by ring
      _ ≤ m * L := Nat.mul_le_mul_left m hu
  have heq : a + m * t = a + m * u := by
    have h1 : (a + m * t) % (m * L) = a + m * t :=
      Nat.mod_eq_of_lt hbound1
    have h2 : (a + m * u) % (m * L) = a + m * u :=
      Nat.mod_eq_of_lt hbound2
    rw [Nat.ModEq, h1, h2] at h
    exact h
  have : m * t = m * u := by omega
  exact Nat.mul_left_cancel hm this

/-- Boundary summary: simultaneous centres exist for coprime periods,
are blocked by any common-divisor residue mismatch (parity included),
and `m ↦ m * L` refinement has exactly the distinct lifts above. -/
theorem boundary_summary {a m b n : ℕ} :
    (Nat.Coprime m n → ∃ x, SimultaneousCentre a m b n x) ∧
    (∀ d : ℕ, d ∣ m → d ∣ n → ¬ a ≡ b [MOD d] →
      ¬ ∃ x, SimultaneousCentre a m b n x) :=
  ⟨fun h => exists_centre_of_coprime h,
   fun _ hdm hdn hres => no_centre_of_common_divisor hdm hdn hres⟩

end IncompatibleSlopeSimultaneity
