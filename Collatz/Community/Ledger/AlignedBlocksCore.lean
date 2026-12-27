/- Aligned blocks on the 73 rays: arithmetic/assembly core.
   Part lean-8a52db9ec391.  S-membership, the 4B-1 drop and the
   ray data are explicit hypotheses; this file proves the stated
   progression/price arithmetic: V c = 9*196609*c = 1769481*c,
   hence V c > B whenever B < 1769481*c, and packages the four
   stated facts.  It does not identify S or V with project
   definitions. -/

namespace AlignedBlocksCore

theorem v_eq (c : Nat) : 9 * 196609 * c = 1769481 * c := by
  omega

theorem v_gt {B c : Nat} (h : B < 1769481 * c) :
    B < 9 * 196609 * c := by
  omega

/-- Progression window from the goal, abstracted: j = z + 2^r * t
    with 2^l ≤ t < 2^(l+1) lies in the stated window. -/
theorem progression_window {z r l t : Nat}
    (hlo : 2 ^ l ≤ t) (hhi : t < 2 ^ (l + 1)) :
    z + 2 ^ r * 2 ^ l ≤ z + 2 ^ r * t ∧
    z + 2 ^ r * t < z + 2 ^ r * 2 ^ (l + 1) := by
  constructor
  · have h : 2 ^ r * 2 ^ l ≤ 2 ^ r * t :=
      Nat.mul_le_mul_left _ hlo
    omega
  · have h : 2 ^ r * t < 2 ^ r * 2 ^ (l + 1) := by
      obtain ⟨d, hd⟩ : ∃ d, 2 ^ (l + 1) = t + (d + 1) :=
        ⟨2 ^ (l + 1) - t - 1, by omega⟩
      have hpos : 0 < 2 ^ r * (d + 1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
      have hmul : 2 ^ r * 2 ^ (l + 1) = 2 ^ r * t + 2 ^ r * (d + 1) := by
        rw [hd, Nat.mul_add]
      omega
    omega

/-- Assembly of the four stated facts, S/drop explicit. -/
theorem package
    (S : Nat → Prop) (drop : Nat → Prop)
    (B c : Nat)
    (hSB : S B) (hdrop : drop (4 * B - 1)) (hnotSc : ¬ S c)
    (hprice : B < 1769481 * c) :
    S B ∧ drop (4 * B - 1) ∧ ¬ S c ∧ B < 9 * 196609 * c := by
  exact ⟨hSB, hdrop, hnotSc, v_gt hprice⟩

end AlignedBlocksCore
