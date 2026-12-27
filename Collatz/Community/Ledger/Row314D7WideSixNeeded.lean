import Collatz.Community.Ledger.Row314WideSixData

/-! # Row 7: `b` and `s` are WideSix `Needed` for every `w` (part lean-bc90fc71089d)

Notation: `b w = 117360281746 + 705277476864 w` and `s w = 66015158482 + 396718580736 w`.

* `foot_b`, `foot_s`: both are `Row314FootRank.Foot` for every `w`, via the companion book `of81_28`.
  The parameter is `u = 795899 + 4782969 w`, with `b = 198802 + 147456 u` (gate 0) and
  `s = 111826 + 82944 u` (gate 1).
* `needed_b`, `needed_s`: both are `Row314WideSix.Needed` for every `w`, via the WideSix book `book75`.
  The parameter is `t = 9822 + 59049 w`, with `b = 46942354 + 11943936 t` (gate 0) and
  `s = 26405074 + 6718464 t` (gate 1). -/

namespace CollatzConjecture.Row314D7WideSixNeeded

open ThreeHeightSixGateCertificates (Form Gate value)

def b (w : ℕ) : ℕ := 117360281746+705277476864*w
def s (w : ℕ) : ℕ := 66015158482+396718580736*w

theorem foot_b (w : ℕ) : Row314FootRank.Foot (b w) := by
  have e : b w = value ⟨198802,147456⟩ (795899+4782969*w) := by
    show 117360281746+705277476864*w = 198802+147456*(795899+4782969*w)
    omega
  rw [e]
  exact Row314FootRank.in_foot .of81_28 (g := ⟨⟨198802,147456⟩,14,true⟩)
    (by delta Row314FootRank.b81_28; exact List.mem_cons.mpr (Or.inl rfl)) _

theorem foot_s (w : ℕ) : Row314FootRank.Foot (s w) := by
  have e : s w = value ⟨111826,82944⟩ (795899+4782969*w) := by
    show 66015158482+396718580736*w = 111826+82944*(795899+4782969*w)
    omega
  rw [e]
  exact Row314FootRank.in_foot .of81_28 (g := ⟨⟨111826,82944⟩,10,false⟩)
    (by delta Row314FootRank.b81_28
        exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))) _

theorem needed_b (w : ℕ) : Row314WideSix.Needed (b w) := by
  refine ⟨by unfold b; omega, foot_b w, _, .b75, ⟨⟨46942354,11943936⟩,14,true⟩, ?_, 9822+59049*w, ?_⟩
  · delta Row314WideSix.book75
    exact List.mem_cons.mpr (Or.inl rfl)
  · show 117360281746+705277476864*w = 46942354+11943936*(9822+59049*w)
    omega

theorem needed_s (w : ℕ) : Row314WideSix.Needed (s w) := by
  refine ⟨by unfold s; omega, foot_s w, _, .b75, ⟨⟨26405074,6718464⟩,10,false⟩, ?_, 9822+59049*w, ?_⟩
  · delta Row314WideSix.book75
    exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  · show 66015158482+396718580736*w = 26405074+6718464*(9822+59049*w)
    omega

#print axioms needed_b
#print axioms needed_s
end CollatzConjecture.Row314D7WideSixNeeded
