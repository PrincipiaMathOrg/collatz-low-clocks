import Collatz.Community.Ledger.EPeakDcThresholdsExt238

/- Original-rank m > 1 application: arithmetic core.
   Part lean-fb91985a65e4.  Identification of a native row-314
   family presenting odd m > 1, the simultaneous-centres input,
   actual buyer rank and helper side conditions are explicit
   hypotheses; this file proves the slope-comparison,
   price-interpolation and tail-excision arithmetic used by
   such an application. -/

namespace OriginalRankMCore

/-- An odd scale strictly above the normalised m = 1 case is at least 3. -/
theorem odd_gt_one_ge_three {m : Nat} (hodd : m % 2 = 1) (hm : 1 < m) :
    3 ≤ m := by omega

/-- Cross-multiplied slope comparison is monotone in the numerator. -/
theorem slope_cross_mono {a a' b d : Nat} (h : a ≤ a') :
    a * d ≤ a' * d ∧ a * b ≤ a' * b :=
  ⟨Nat.mul_le_mul_right d h, Nat.mul_le_mul_right b h⟩

/-- Price interpolation: a weighted combination of two prices
    lies between the corresponding weighted endpoint bounds. -/
theorem interp_between {x y w v : Nat} (h : x ≤ y) :
    w * x + v * x ≤ w * x + v * y ∧ w * x + v * y ≤ w * y + v * y :=
  ⟨Nat.add_le_add_left (Nat.mul_le_mul_left v h) _,
   Nat.add_le_add_right (Nat.mul_le_mul_left w h) _⟩

/-- Tail excision: a property proved for all u ≥ U0 leaves only
    the finitely many exceptions u < U0. -/
theorem tail_excision {P : Nat → Prop} {U0 : Nat}
    (h : ∀ u, U0 ≤ u → P u) (u : Nat) : P u ∨ u < U0 := by
  by_cases hu : U0 ≤ u
  · exact Or.inl (h u hu)
  · exact Or.inr (by omega)

/-- The exception range below U0 has exactly U0 elements. -/
theorem exceptions_count (U0 : Nat) : (List.range U0).length = U0 := by
  simp

/-- Assembly with native-family identification, simultaneous
    centres, buyer-rank application and helper side conditions
    explicit. -/
theorem package
    (nativeFamily centres buyerRank helpers : Prop)
    (hn : nativeFamily) (hc : centres) (hb : buyerRank) (hh : helpers)
    {m : Nat} (hodd : m % 2 = 1) (hm : 1 < m) :
    nativeFamily ∧ centres ∧ buyerRank ∧ helpers ∧ 3 ≤ m :=
  ⟨hn, hc, hb, hh, odd_gt_one_ge_three hodd hm⟩

end OriginalRankMCore
