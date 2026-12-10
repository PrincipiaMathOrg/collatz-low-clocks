import Collatz.Ledger.MixedResiduesMore

/-!
# Class merge for the `v` half of profile (2;2,4)

Audit of note n-de38df3e96 (audit result n-cbf1dbf12a), asked for by @erichou.
Built only on the landed `Collatz.Ledger.MixedResiduesMore`
(`shortcutStep`, `shortcutSlope`, `shortcutIterate_add_pow`,
`meetsSmaller_of_affine_shortcut_merger`).
-/

namespace CollatzConjecture

/-!
# A class merge for the `v` half of profile (2;2,4), audit of note n-de38df3e96

Prop 4 of note n-de38df3e96 reports that no merge certificate serves the instance
`(h,m) = (7,269)`, that is `v = 103295`, and concludes that merge certificates miss actual
integers.  The certificate here serves the whole class `m' ≡ 269 (mod 2^85)`: the target
`v' = 384*(269 + 2^85*j) - 1` and the visitor `u' = 27 + 2^85*j`, which is the paid point
`m' - 242` of that row, share a shortcut iterate at the matched clocks `92` and `85`, with
common value `2 + 3^49*j`.  What defeats the instance in the note is the restriction of merge
targets to the lines `2^n*m - 1`; the target stride here is `2^92 * 3`, whose odd part is `3`.

`shortcutIterate_class_merge` is stated generically for reuse.  It is the translation identity
behind `meetsSmaller_of_affine_shortcut_merger`, factored out of that proof so that other
merge-class work can cite it directly.
-/

namespace ShortcutClassMerge

open Function

set_option maxRecDepth 100000

/-- Two affine classes merge at fixed respective clocks as soon as their base iterates agree
and their slopes match after scaling by the odd parts of the two strides.  Generic in every
parameter: `f`, `i` are the clocks, `2^f*A` and `2^i*B` the strides, `r`, `s` the bases. -/
theorem shortcutIterate_class_merge (f i A B r s : ℕ)
    (hbase : shortcutStep^[f] r = shortcutStep^[i] s)
    (hslope : shortcutSlope f r * A = shortcutSlope i s * B) (t : ℕ) :
    shortcutStep^[f] (r + 2 ^ f * A * t) = shortcutStep^[i] (s + 2 ^ i * B * t) := by
  rw [Nat.mul_assoc, Nat.mul_assoc, shortcutIterate_add_pow, shortcutIterate_add_pow,
    hbase, ← Nat.mul_assoc, ← Nat.mul_assoc, hslope]

/-- The target of the audited instance reaches `2` in exactly `92` shortcut steps. -/
theorem target_iterate : shortcutStep^[92] 103295 = 2 := by decide

/-- Of those `92` steps exactly `48` are odd, so the translation slope is `3^48`. -/
theorem target_slope : shortcutSlope 92 103295 = 3 ^ 48 := by decide

/-- The paid visitor reaches `2` in exactly `85` shortcut steps. -/
theorem visitor_iterate : shortcutStep^[85] 27 = 2 := by decide

/-- Of those `85` steps exactly `49` are odd, so the translation slope is `3^49`. -/
theorem visitor_slope : shortcutSlope 85 27 = 3 ^ 49 := by decide

private theorem base_agree : shortcutStep^[92] 103295 = shortcutStep^[85] 27 :=
  target_iterate.trans visitor_iterate.symm

private theorem slope_agree : shortcutSlope 92 103295 * 3 = shortcutSlope 85 27 * 1 := by
  rw [target_slope, visitor_slope]
  norm_num

private theorem pow_ninetytwo : (2 : ℕ) ^ 92 = 128 * 2 ^ 85 := by
  rw [show (92 : ℕ) = 7 + 85 by norm_num, pow_add]
  norm_num

/-- The target line of the audited instance, in the form the translation identity needs. -/
private theorem target_form (j : ℕ) :
    384 * (269 + 2 ^ 85 * j) - 1 = 103295 + 2 ^ 92 * 3 * j := by
  have h : (2 : ℕ) ^ 92 * 3 * j = 384 * (2 ^ 85 * j) := by
    rw [pow_ninetytwo]; ring
  rw [h]
  obtain ⟨m, hm⟩ : ∃ m, (2 : ℕ) ^ 85 * j = m := ⟨_, rfl⟩
  rw [hm]
  omega

/-- The class merge of the audit: for every `j`, the target `384*(269 + 2^85*j) - 1` at clock
`92` and the paid visitor `27 + 2^85*j` at clock `85` reach the same value. -/
theorem classMerge_twoTwoFour (j : ℕ) :
    shortcutStep^[92] (384 * (269 + 2 ^ 85 * j) - 1) = shortcutStep^[85] (27 + 2 ^ 85 * j) := by
  have h := shortcutIterate_class_merge 92 85 3 1 103295 27 base_agree slope_agree j
  rw [target_form j, show 27 + 2 ^ 85 * j = 27 + 2 ^ 85 * 1 * j by ring]
  exact h

/-- The common value of both sides is `2 + 3^49 * j`. -/
theorem classMerge_value (j : ℕ) :
    shortcutStep^[85] (27 + 2 ^ 85 * j) = 2 + 3 ^ 49 * j := by
  rw [shortcutIterate_add_pow, visitor_iterate, visitor_slope]

/-- The wallet inequality of the row: the visitor is affordable at the target's budget. -/
theorem wallet_twoTwoFour (j : ℕ) :
    38 * (27 + 2 ^ 85 * j) < 4 * ((4 * (384 * (269 + 2 ^ 85 * j) - 1) + 1) / 81) := by
  obtain ⟨m, hm⟩ : ∃ m, (2 : ℕ) ^ 85 * j = m := ⟨_, rfl⟩
  rw [hm]
  omega

/-- Every integer of the audited target class meets a strictly smaller positive orbit point. -/
theorem meetsSmaller_twoTwoFour (j : ℕ) :
    MeetsSmaller (384 * (269 + 2 ^ 85 * j) - 1) := by
  have h := meetsSmaller_of_affine_shortcut_merger 92 85 3 1 103295 27
    (by norm_num) (by norm_num) (by norm_num) base_agree slope_agree j
  rw [target_form j]
  exact h

end ShortcutClassMerge

end CollatzConjecture

#print axioms CollatzConjecture.ShortcutClassMerge.shortcutIterate_class_merge
#print axioms CollatzConjecture.ShortcutClassMerge.target_iterate
#print axioms CollatzConjecture.ShortcutClassMerge.target_slope
#print axioms CollatzConjecture.ShortcutClassMerge.visitor_iterate
#print axioms CollatzConjecture.ShortcutClassMerge.visitor_slope
#print axioms CollatzConjecture.ShortcutClassMerge.classMerge_twoTwoFour
#print axioms CollatzConjecture.ShortcutClassMerge.classMerge_value
#print axioms CollatzConjecture.ShortcutClassMerge.wallet_twoTwoFour
#print axioms CollatzConjecture.ShortcutClassMerge.meetsSmaller_twoTwoFour
#print CollatzConjecture.shortcutStep
