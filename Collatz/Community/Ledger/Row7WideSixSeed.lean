import Mathlib.Tactic

namespace Row7WideSixSeed

/-- Row7 donor lines from lean-bc90fc71089d (note n-9fcfa3f14d). -/
def b (w : Nat) : Nat := 117360281746 + 705277476864 * w
def s (w : Nat) : Nat := 66015158482 + 396718580736 * w
def c (w : Nat) : Nat := 66689657629138 + 400771988324352 * w
/-- book75 parameter t = 9822 + 59049 w. -/
def t (w : Nat) : Nat := 9822 + 59049 * w

theorem b_mod_288 (w : Nat) : b w % 288 = 82 := by unfold b; omega
theorem s_mod_288 (w : Nat) : s w % 288 = 82 := by unfold s; omega
theorem c_mod_288 (w : Nat) : c w % 288 = 82 := by unfold c; omega
theorem b_mod_9 (w : Nat) : b w % 9 = 1 := by unfold b; omega
theorem s_mod_9 (w : Nat) : s w % 9 = 1 := by unfold s; omega
theorem c_mod_9 (w : Nat) : c w % 9 = 1 := by unfold c; omega
theorem b_pos (w : Nat) : 0 < b w := by unfold b; omega
theorem s_pos (w : Nat) : 0 < s w := by unfold s; omega
theorem s_lt_b (w : Nat) : s w < b w := by unfold s b; omega
theorem b_lt_c (w : Nat) : b w < c w := by unfold b c; omega

/-- Gate forms in book75 parameter t. -/
theorem b_gate (w : Nat) : b w = 46942354 + 11943936 * t w := by
  unfold b t; ring
theorem s_gate (w : Nat) : s w = 26405074 + 6718464 * t w := by
  unfold s t; ring

/-- Slope ratio b:s = 16:9 exactly, so fee 2^30 donor s is
    affordable against fee 2^30 buyer b whenever s < b (above). -/
theorem slope_ratio : 9 * 705277476864 = 16 * 396718580736 := by decide
theorem fee30_s_lt_b (w : Nat) : 2 ^ 30 * s w < 2 ^ 30 * b w := by
  have h := s_lt_b w; nlinarith [h]

/-- Safe subclass w = 12 mod 16, parametrized: density 1/16 in w. -/
theorem s_safe_class (u : Nat) :
    s (12 + 16 * u) = 4826638127314 + 6347497291776 * u := by
  unfold s; ring
theorem b_safe_class (u : Nat) :
    b (12 + 16 * u) = 8580690004114 + 11284439629824 * u := by
  unfold b; ring
theorem safe_class_mod (u : Nat) : (12 + 16 * u) % 16 = 12 := by omega
theorem mod16_eq_twelve_iff (w : Nat) :
    w % 16 = 12 ↔ ∃ u, w = 12 + 16 * u := by
  constructor
  · intro h; exact ⟨w / 16, by omega⟩
  · rintro ⟨u, rfl⟩; omega

/-- Catalogue classification interface: WideSix/Safe/Splus membership
    is NOT proved here (definitions/catalogues absent from source note
    n-9fcfa3f14d); these are explicit hypotheses. Given them, the
    positive-density donor conclusion follows with fee affordability. -/
theorem donor_of_catalogue
    (Safe Splus : Nat → Prop) (w : Nat)
    (hsafe : Safe (s w)) (hw : w % 16 = 12) :
    Safe (s w) ∧ s w < b w ∧ 2 ^ 30 * s w < 2 ^ 30 * b w :=
  ⟨hsafe, s_lt_b w, fee30_s_lt_b w⟩

theorem c_never_splus_of_catalogue
    (Splus : Nat → Prop) (h : ∀ w, ¬ Splus (c w)) (w : Nat) :
    ¬ Splus (c w) := h w

#print axioms b_gate
#print axioms s_gate
#print axioms s_safe_class
#print axioms mod16_eq_twelve_iff
#print axioms donor_of_catalogue

end Row7WideSixSeed
