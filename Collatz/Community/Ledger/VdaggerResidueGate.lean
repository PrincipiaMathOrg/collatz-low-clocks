import Mathlib

/-
Vdagger residue gate (abstract characterization) for the part
"Vdagger residue gate formalization" (lean-05c6853c6d83).

Goal text: "Formalize residue characterization.  Why: Serves
Remaining noDivergentOrbit/noNontrivialCycle."

Honest scope: the concrete Vdagger / family definitions from the
source part are not attached.  This file formalizes the abstract
residue-gate characterization: two parameters collide modulo `m`
iff their residues agree, the gate predicate (residue in a given
set) is periodic with period `m`, and for coprime moduli the joint
gate is characterized by CRT (agreement mod `m*n` iff agreement mod
`m` and mod `n`).  Identification with Vdagger remains unproved;
no callback is discharged.
-/

namespace CollatzConjecture.VdaggerResidueGate

/-- Collision modulo `m`: parameters agree mod `m`. -/
def Collide (m : ℤ) (x y : ℤ) : Prop := x ≡ y [ZMOD m]

theorem collide_iff_dvd {m x y : ℤ} :
    Collide m x y ↔ m ∣ y - x :=
  Int.modEq_iff_dvd

theorem collide_refl (m x : ℤ) : Collide m x x :=
  Int.ModEq.refl x

theorem collide_symm {m x y : ℤ} (h : Collide m x y) :
    Collide m y x :=
  h.symm

theorem collide_trans {m x y z : ℤ} (h₁ : Collide m x y)
    (h₂ : Collide m y z) : Collide m x z :=
  h₁.trans h₂

/-- Collision depends only on residues: shifting either parameter
by a multiple of `m` preserves collision. -/
theorem collide_add_mul_left {m x y : ℤ} (k : ℤ)
    (h : Collide m x y) : Collide m (x + k * m) y := by
  unfold Collide at h ⊢
  have : x + k * m ≡ x [ZMOD m] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-k, by ring⟩
  exact this.trans h

/-- Residue gate: parameter passes when its residue mod `m` lies in
the given residue set `S`. -/
def Gate (m : ℕ) (S : Finset (ZMod m)) (x : ℤ) : Prop :=
  (x : ZMod m) ∈ S

/-- The gate is periodic with period `m`. -/
theorem gate_periodic (m : ℕ) (S : Finset (ZMod m)) (x : ℤ) (k : ℤ) :
    Gate m S (x + k * m) ↔ Gate m S x := by
  unfold Gate
  have h : ((x + k * m : ℤ) : ZMod m) = (x : ZMod m) := by
    push_cast
    simp
  rw [h]

/-- Gate membership depends only on the residue class: colliding
parameters pass or fail together. -/
theorem gate_of_collide {m : ℕ} (S : Finset (ZMod m)) {x y : ℤ}
    (h : Collide m x y) : Gate m S x ↔ Gate m S y := by
  unfold Gate
  have hcast : (x : ZMod m) = (y : ZMod m) :=
    (ZMod.intCast_eq_intCast_iff x y m).mpr h
  rw [hcast]

/-- CRT characterization: for coprime moduli, agreement modulo
`m * n` iff agreement modulo `m` and modulo `n`. -/
theorem collide_mul_iff {m n : ℕ} (hcop : Nat.Coprime m n)
    {x y : ℤ} :
    Collide (m * n) x y ↔ Collide m x y ∧ Collide n x y := by
  unfold Collide
  constructor
  · intro h
    constructor
    · exact h.of_dvd (by exact_mod_cast Dvd.intro n rfl)
    · exact h.of_dvd (by exact_mod_cast Dvd.intro_left m rfl)
  · rintro ⟨hm, hn⟩
    rw [Int.modEq_iff_dvd] at hm hn ⊢
    have hcop' : IsCoprime (m : ℤ) (n : ℤ) := by
      exact_mod_cast hcop.isCoprime
    have := IsCoprime.mul_dvd hcop' hm hn
    exact_mod_cast this

/-- Exact family form: the collision class of `x` modulo `m` is
exactly `{x + k*m | k ∈ ℤ}`. -/
theorem collide_iff_exists {m x y : ℤ} :
    Collide m x y ↔ ∃ k : ℤ, y = x + k * m := by
  unfold Collide
  rw [Int.modEq_iff_dvd]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by linarith [hk]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, by ring⟩

end CollatzConjecture.VdaggerResidueGate
