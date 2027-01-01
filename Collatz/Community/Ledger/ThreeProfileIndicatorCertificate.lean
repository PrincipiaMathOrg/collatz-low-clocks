import Collatz.Community.Ledger.PhysicalColumnCriterion
import Collatz.Community.Ledger.KernelDepthIdentity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic

namespace CollatzConjecture.ThreeProfileIndicatorCertificate

open KernelSectionTransport KernelDepthIdentity

private noncomputable def bit (Q : Prop) : ZMod 2 := by
  classical
  exact if Q then 1 else 0

/-- The invariant label's indicator on positive integers, extended by zero. -/
noncomputable def indicator (P : ℕ → Prop) (n : ℕ) : ZMod 2 := bit (0 < n ∧ P n)

@[simp] theorem indicator_zero (P : ℕ → Prop) : indicator P 0 = 0 := by
  simp [indicator, bit]

private theorem bit_injective : Function.Injective bit := by
  intro Q R h
  by_cases hQ : Q <;> by_cases hR : R <;> simp [bit, hQ, hR] at h ⊢

/-- Each section at the next depth agrees at every index with a section
through depth `m`. -/
def DepthIdentity {α : Type*} (a : ℕ → α) : Prop :=
  ∃ m : ℕ, ∀ r : ℕ, r < 2^(m+1) →
    ∃ e : ℕ, e ≤ m ∧ ∃ s : ℕ, s < 2^e ∧
      ∀ n : ℕ, a (2^(m+1)*n+r) = a (2^e*n+s)

private theorem bit_kernel_iff (P : ℕ → Prop) :
    BinFinite (fun n => bit (P n)) ↔ BinFinite P := by
  rw [binFinite_iff_depthIdentity, binFinite_iff_depthIdentity]
  constructor <;> rintro ⟨m, h⟩ <;> refine ⟨m, fun r hr => ?_⟩
  · obtain ⟨e, he, s, hs, hval⟩ := h r hr
    exact ⟨e, he, s, hs, fun n => bit_injective (hval n)⟩
  · obtain ⟨e, he, s, hs, hval⟩ := h r hr
    exact ⟨e, he, s, hs, fun n => congrArg bit (hval n)⟩

/-- The physical column recovers the finite kernel of the exact indicator,
including its stipulated zero value at index zero. -/
theorem binFinite_iff_physical_indicator {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n)))
    (d j b : ℕ) (hb : ¬3 ∣ b) :
    BinFinite (indicator P) ↔ DepthIdentity (fun n => indicator P (2^d*3^j*n+b)) := by
  let positiveLabel (n : ℕ) := 0 < n ∧ P n
  have hpPos (n : ℕ) (hn : 0 < n) : positiveLabel n ↔ positiveLabel (shortcutStep n) := by
    have hs : 0 < shortcutStep n := by
      rw [shortcutStep]
      split <;> rename_i h
      · rw [Nat.even_iff] at h
        omega
      · omega
    simpa only [positiveLabel, hn, hs, true_and] using hp n hn
  exact (bit_kernel_iff positiveLabel).trans
    ((PhysicalColumnCriterion.binFinite_iff_physical_column hpPos d j b hb).trans
      ((bit_kernel_iff (fun n => positiveLabel (2^d*3^j*n+b))).symm.trans
        (binFinite_iff_depthIdentity _)))

theorem binFinite_iff_row303_identity {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n))) :
    BinFinite (indicator P) ↔ DepthIdentity (fun n => indicator P (144*n+91)) :=
  binFinite_iff_physical_indicator hp 4 2 91 (by decide)

/-- Actual sections, a root, and one total state selector for each binary digit. -/
structure Certificate (f : ℕ → ZMod 2) where
  size : ℕ
  rows : Fin size → ℕ → ZMod 2
  root : Fin size
  transition : Fin 2 → Fin size → Fin size
  actual : ∀ i, rows i ∈ binarySections f
  read : ∀ n, f n = rows root n
  digit : ∀ u i n, rows i (2*n+u.val) = rows (transition u i) n

private theorem section_digit {f : ℕ → ZMod 2} {g : ℕ → ZMod 2}
    (h : g ∈ binarySections f) (u : Fin 2) : (fun n => g (2*n+u.val)) ∈ binarySections f := by
  obtain ⟨e, r, hr, rfl⟩ := h
  refine ⟨e+1, 2^e*u.val+r, ?_, ?_⟩
  · rw [pow_succ]
    have hu : (2^e : ℕ)*u.val ≤ 2^e := by
      simpa using Nat.mul_le_mul_left (2^e) (show u.val ≤ 1 by omega)
    omega
  · funext n
    rw [pow_succ]
    exact congrArg f (show 2^e*(2*n+u.val)+r = 2^e*2*n+(2^e*u.val+r) by ring)

private theorem certificate_of_binFinite {f : ℕ → ZMod 2} (hf : BinFinite f) :
    Nonempty (Certificate f) := by
  classical
  let _ : Fintype (binarySections f) := Set.Finite.fintype hf
  let E := Fintype.equivFin (binarySections f)
  let start : binarySections f := ⟨f, 0, 0, by decide, by simp⟩
  let digit (u : Fin 2) (i : binarySections f) : binarySections f :=
    ⟨fun n => i.val (2*n+u.val), section_digit i.property u⟩
  refine ⟨⟨_, fun i => (E.symm i).val, E start, fun u i => E (digit u (E.symm i)),
    fun i => (E.symm i).property, ?_, ?_⟩⟩
  · intro n
    simp [start]
  · intro u i n
    simp [digit]

/-- A universally valid row-identity witness gives a finite certificate for
the full indicator, with transitions valid at every natural index. -/
theorem certificate_of_row303_identity {P : ℕ → Prop}
    (hp : ∀ n, 0 < n → (P n ↔ P (shortcutStep n)))
    (h : DepthIdentity (fun n => indicator P (144*n+91))) :
    Nonempty (Certificate (indicator P)) :=
  certificate_of_binFinite ((binFinite_iff_row303_identity hp).mpr h)

/-- Each transition selects a single row, with coefficient one on that row. -/
def Certificate.selector {f : ℕ → ZMod 2} (C : Certificate f)
    (u : Fin 2) (i j : Fin C.size) : ZMod 2 := if C.transition u i = j then 1 else 0

theorem Certificate.digit_sum {f : ℕ → ZMod 2} (C : Certificate f)
    (u : Fin 2) (i : Fin C.size) (n : ℕ) :
    C.rows i (2*n+u.val) = ∑ j : Fin C.size, C.selector u i j * C.rows j n := by
  rw [C.digit]
  simp [Certificate.selector, ite_mul]

end CollatzConjecture.ThreeProfileIndicatorCertificate
