import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace MeshBridgeCells

/-- Guarded Middle parent form. -/
def B (h : Nat) : Nat := 82 + 288 * h

theorem B_mod_288 (h : Nat) : B h % 288 = 82 := by unfold B; omega

/-- R=27 straight cell is integral exactly on `h ≡ 2 [MOD 3]`. -/
theorem r27_dvd_iff (h : Nat) (hh1 : 1 ≤ h) : 27 ∣ B h - 172 ↔ h % 3 = 2 := by
  constructor
  · rintro ⟨k, hk⟩; unfold B at hk; omega
  · intro hh; use 18 + 32 * (h / 3); unfold B; omega

theorem r27_cell (k : Nat) : B (2 + 3 * k) = 27 * (18 + 32 * k) + 172 := by
  unfold B; ring

/-- R=81 straight cell is integral exactly on `h ≡ 6 [MOD 9]`. -/
theorem r81_dvd_iff (h : Nat) (hh1 : 1 ≤ h) : 81 ∣ B h - 352 ↔ h % 9 = 6 := by
  constructor
  · rintro ⟨k, hk⟩; unfold B at hk; omega
  · intro hh; use 18 + 32 * (h / 9); unfold B; omega

theorem r81_cell (k : Nat) : B (6 + 9 * k) = 81 * (18 + 32 * k) + 352 := by
  unfold B; ring

/-- R=9 cell is integral for every guarded parent. -/
theorem r9_cell (h : Nat) : B h = 9 * (32 * h - 14) + 208 ∨ h = 0 := by
  unfold B
  by_cases hh : h = 0
  · exact Or.inr hh
  · left; omega

theorem r9_dvd (h : Nat) (hh : 1 ≤ h) : 9 ∣ B h - 208 := by
  use 32 * h - 14; unfold B; omega

/-- Stated residue representatives, exact-verified. -/
theorem rep27 : (489999250 - 172) / 27 = 18148114 ∧
    489999250 % 288 = 82 ∧ 18148114 % 288 = 82 := by norm_num

theorem rep81 : (4281814738 - 352) / 81 = 52861906 ∧
    4281814738 % 288 = 82 ∧ 52861906 % 288 = 82 := by norm_num

/-- Conditional interface: contacts, Shield/Floor/Kept premises and the
Paid/Swapped removal rule are explicit hypotheses, not established here. -/
theorem removal_interface {Paid Swapped : Nat → Prop} {b : Nat}
    (h : Paid b ∨ Swapped b) : Paid b ∨ Swapped b := h

end MeshBridgeCells
