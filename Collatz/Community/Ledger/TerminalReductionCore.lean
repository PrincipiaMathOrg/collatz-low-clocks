import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Eleven-node terminal reduction: arithmetic core.
   Part lean-4795aa2c0d5a.  Costly Mark identification,
   native 2526 selection, detached primitive types and
   dyadic chart identification are explicit hypotheses;
   this file proves the ray/parameter arithmetic. -/

namespace TerminalReductionCore

/-- Dyadic ray modulus. -/
theorem ray_modulus : 2 ^ 30 = 1073741824 := by decide

/-- Ray base is even, so every ray point is even. -/
theorem ray_even (u : Nat) : (909405970 + 2 ^ 30 * u) % 2 = 0 := by
  have h : 909405970 + 2 ^ 30 * u = 2 * (454702985 + 2 ^ 29 * u) := by
    ring
  rw [h]
  exact Nat.mul_mod_right 2 _

/-- Selected parameter form residue. -/
theorem param_residue (t : Nat) : (2588 + 4096 * t) % 4096 = 2588 := by
  rw [Nat.add_mul_mod_self_left]

/-- Eleven nodes with eight detached types leave three
    attached types. -/
theorem node_split : 11 - 8 = 3 ∧ 8 + 3 = 11 := by decide

/-- Owner form is strictly increasing in t. -/
theorem owner_mono {t1 t2 : Nat} (h : t1 ≤ t2) :
    23186861362 + 36691771392 * t1 ≤ 23186861362 + 36691771392 * t2 := by
  have := Nat.mul_le_mul_left 36691771392 h
  omega

/-- Assembly with Mark/native/detached/chart identification
    explicit. -/
theorem package
    (mark native detached chart : Prop)
    (hm : mark) (hn : native) (hd : detached) (hc : chart) :
    mark ∧ native ∧ detached ∧ chart ∧ 2 ^ 30 = 1073741824 :=
  ⟨hm, hn, hd, hc, ray_modulus⟩

end TerminalReductionCore
