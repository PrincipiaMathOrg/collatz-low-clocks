import Collatz.Ledger.MixedResiduesMore

/-! Four arithmetic progressions on the two possible triple intersections of the
Height 1 support screen. These unconditional orbit statements need no rank or
catalogue premise. The classification of intersections is external. -/
namespace CollatzConjecture.Axis36Contact
open Function
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

def Contact (b : ℕ) : Prop := ∃ h : ℕ, shortcutStep^[h] b = shortcutStep^[h] (9*b-1)

private theorem lift (h a m : ℕ) (pos : 0 < a) (v : 2^h ∣ m)
    (eq : shortcutStep^[h] a = shortcutStep^[h] (9*a-1))
    (rate : shortcutSlope h a = 9 * shortcutSlope h (9*a-1))
    (t : ℕ) : Contact (a + m*t) := by
  obtain ⟨k,rfl⟩ := v
  refine ⟨h, ?_⟩
  rw [Nat.mul_assoc, show 9 * (a + 2^h*(k*t)) - 1 = (9*a-1) + 2^h*(9*(k*t)) by
        rw [Nat.mul_add, ← Nat.sub_add_comm (show 1 ≤ 9*a by omega)]
        ring,
      shortcutIterate_add_pow,shortcutIterate_add_pow,eq,rate]
  ring

def B06 (j : ℕ) := 1810 + 36864*j
def B21 (j : ℕ) := 1110732562 + 1207959552*j

theorem b06 (j : ℕ) (hit : j%16777216 = 11609729 ∨ j%33554432 = 24192641 ∨
    j%67108864 = 66135681) : Contact (B06 j) := by
  unfold B06
  rcases hit with hp|hp|hp
  · rw [show j = 11609729+16777216*(j/16777216) by omega,Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc]
    exact lift 36 _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) _
  · rw [show j = 24192641+33554432*(j/33554432) by omega,Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc]
    exact lift 37 _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) _
  · rw [show j = 66135681+67108864*(j/67108864) by omega,Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc]
    exact lift 38 _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) _

theorem b21 (j : ℕ) (hit : j%68719476736 = 46572578433) : Contact (B21 j) := by
  unfold B21
  rw [show j = 46572578433+68719476736*(j/68719476736) by omega,Nat.mul_add,←Nat.add_assoc,←Nat.mul_assoc]
  exact lift 63 _ _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) _

theorem labels {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (paid : Contact b) : P b ↔ P (9*b-1) := by
  obtain ⟨h,e⟩ := paid
  have follow (t x : ℕ) : P x ↔ P (shortcutStep^[t] x) := by
    induction t with
    | zero => rfl
    | succ t ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  exact (follow h b).trans (e ▸ (follow h (9*b-1)).symm)

#print axioms b06
#print axioms b21
#print axioms labels
end CollatzConjecture.Axis36Contact
