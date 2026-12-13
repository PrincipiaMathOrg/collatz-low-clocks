import Collatz.Ledger.MixedResiduesMore

/-!
# Ordinary crest merges on u ≡ −1 mod 2^b at the active-range exponents

Part lean-1044c61322f6 (source: n-2aff6c30f1). For
(i,b) ∈ {(53,14), (61,9), (73,13), (93,10)} and every w ≥ 1,

  T^b (3^i (2^b w − 1) − 1) = T^b (3^(i+1) (2^b w − 1) − 1),

with T = `shortcutStep`. Consequently every shortcut-invariant P satisfies
P(3^i u − 1) ↔ P(3^(i+1) u − 1) for all u > 0 with 2^b ∣ u + 1.

Proof. 3^i(2^b(v+1) − 1) − 1 = X + 2^b·(3^i v) with X = 3^i(2^b − 1) − 1, so
the ledger's affine prefix identity `shortcutIterate_add_pow` gives
T^b(X + 2^b t) = T^b X + shortcutSlope b X · t. Hence the identity holds for all
w as soon as T^b X = T^b Y and shortcutSlope b X · 3^i = shortcutSlope b Y · 3^(i+1)
(Y the same with i+1). Both are finite kernel evaluations at w = 1.
-/

namespace CollatzConjecture.CrestMergeActive

open Function

/-- 3^i(2^b(v+1) − 1) − 1 is the w = 1 value shifted by 2^b · 3^i v. -/
theorem crest_shape (i b v : ℕ) (hb : 1 ≤ b) :
    3^i*(2^b*(v+1)-1)-1 = (3^i*(2^b-1)-1) + 2^b*(3^i*v) := by
  have h2 : 2 ≤ 2^b := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^b := Nat.pow_le_pow_right (by norm_num) hb
  have h3 : 1 ≤ 3^i := Nat.one_le_pow _ _ (by norm_num)
  generalize 2^b = B at h2 ⊢
  generalize 3^i = A at h3 ⊢
  obtain ⟨B', rfl⟩ : ∃ B', B = B'+2 := ⟨B-2, by omega⟩
  obtain ⟨A', rfl⟩ : ∃ A', A = A'+1 := ⟨A-1, by omega⟩
  have e1 : (B'+2)*(v+1)-1 = (B'+2)*v + (B'+1) := by
    have : (B'+2)*(v+1) = (B'+2)*v + (B'+1) + 1 := by ring
    omega
  have e2 : B'+2-1 = B'+1 := by omega
  rw [e1, e2]
  have e3 : (A'+1)*((B'+2)*v + (B'+1)) = (B'+2)*((A'+1)*v) + (A'+1)*(B'+1) := by ring
  rw [e3]
  have e4 : 1 ≤ (A'+1)*(B'+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

/-- The crest merge for all w ≥ 1 follows from its two finite checks at w = 1. -/
theorem crest_merge_of {i b : ℕ} (hb : 1 ≤ b)
    (he : shortcutStep^[b] (3^i*(2^b-1)-1) = shortcutStep^[b] (3^(i+1)*(2^b-1)-1))
    (hs : shortcutSlope b (3^i*(2^b-1)-1) * 3^i =
      shortcutSlope b (3^(i+1)*(2^b-1)-1) * 3^(i+1))
    (w : ℕ) (hw : 1 ≤ w) :
    shortcutStep^[b] (3^i*(2^b*w-1)-1) = shortcutStep^[b] (3^(i+1)*(2^b*w-1)-1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v+1 := ⟨w-1, by omega⟩
  rw [crest_shape i b v hb, crest_shape (i+1) b v hb, shortcutIterate_add_pow,
    shortcutIterate_add_pow, he]
  congr 1
  calc shortcutSlope b (3^i*(2^b-1)-1) * (3^i*v)
      = (shortcutSlope b (3^i*(2^b-1)-1) * 3^i) * v := by ring
    _ = (shortcutSlope b (3^(i+1)*(2^b-1)-1) * 3^(i+1)) * v := by rw [hs]
    _ = shortcutSlope b (3^(i+1)*(2^b-1)-1) * (3^(i+1)*v) := by ring

/-- A shortcut-invariant predicate is constant along forward orbits. -/
theorem iterate_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k n : ℕ) :
    P n ↔ P (shortcutStep^[k] n) := by
  induction k generalizing n with
  | zero => exact Iff.rfl
  | succ k ih => rw [iterate_succ_apply]; exact (hp n).trans (ih _)

/-- Label form: P(3^i u − 1) ↔ P(3^(i+1) u − 1) on u ≡ −1 mod 2^b. -/
theorem crest_label_of {i b : ℕ} (hb : 1 ≤ b)
    (he : shortcutStep^[b] (3^i*(2^b-1)-1) = shortcutStep^[b] (3^(i+1)*(2^b-1)-1))
    (hs : shortcutSlope b (3^i*(2^b-1)-1) * 3^i =
      shortcutSlope b (3^(i+1)*(2^b-1)-1) * 3^(i+1))
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u : ℕ} (hu : 0 < u) (hdiv : 2^b ∣ u+1) :
    P (3^i*u-1) ↔ P (3^(i+1)*u-1) := by
  obtain ⟨w, hw⟩ := hdiv
  have w1 : 1 ≤ w := Nat.pos_of_ne_zero (by rintro rfl; simp at hw)
  have hu' : u = 2^b*w-1 := by omega
  calc P (3^i*u-1) ↔ P (shortcutStep^[b] (3^i*u-1)) := iterate_label hp b _
    _ ↔ P (shortcutStep^[b] (3^(i+1)*u-1)) := by
        rw [hu', crest_merge_of hb he hs w w1]
    _ ↔ P (3^(i+1)*u-1) := (iterate_label hp b _).symm

/-! The four active-range rows. Each finite check is a kernel evaluation of
b shortcut steps at w = 1 (odd-step counts 6/5, 4/3, 6/5, 5/4). -/

theorem merge_53 (w : ℕ) (hw : 1 ≤ w) :
    shortcutStep^[14] (3^53*(2^14*w-1)-1) = shortcutStep^[14] (3^54*(2^14*w-1)-1) :=
  crest_merge_of (i := 53) (b := 14) (by norm_num) (by decide +kernel) (by decide +kernel) w hw

theorem merge_61 (w : ℕ) (hw : 1 ≤ w) :
    shortcutStep^[9] (3^61*(2^9*w-1)-1) = shortcutStep^[9] (3^62*(2^9*w-1)-1) :=
  crest_merge_of (i := 61) (b := 9) (by norm_num) (by decide +kernel) (by decide +kernel) w hw

theorem merge_73 (w : ℕ) (hw : 1 ≤ w) :
    shortcutStep^[13] (3^73*(2^13*w-1)-1) = shortcutStep^[13] (3^74*(2^13*w-1)-1) :=
  crest_merge_of (i := 73) (b := 13) (by norm_num) (by decide +kernel) (by decide +kernel) w hw

theorem merge_93 (w : ℕ) (hw : 1 ≤ w) :
    shortcutStep^[10] (3^93*(2^10*w-1)-1) = shortcutStep^[10] (3^94*(2^10*w-1)-1) :=
  crest_merge_of (i := 93) (b := 10) (by norm_num) (by decide +kernel) (by decide +kernel) w hw

/-- The part's statement: all four rows at once. -/
theorem crest_merges :
    (∀ w : ℕ, 1 ≤ w → shortcutStep^[14] (3^53*(2^14*w-1)-1) = shortcutStep^[14] (3^(53+1)*(2^14*w-1)-1)) ∧
    (∀ w : ℕ, 1 ≤ w → shortcutStep^[9] (3^61*(2^9*w-1)-1) = shortcutStep^[9] (3^(61+1)*(2^9*w-1)-1)) ∧
    (∀ w : ℕ, 1 ≤ w → shortcutStep^[13] (3^73*(2^13*w-1)-1) = shortcutStep^[13] (3^(73+1)*(2^13*w-1)-1)) ∧
    (∀ w : ℕ, 1 ≤ w → shortcutStep^[10] (3^93*(2^10*w-1)-1) = shortcutStep^[10] (3^(93+1)*(2^10*w-1)-1)) :=
  ⟨merge_53, merge_61, merge_73, merge_93⟩

/-- Corollary: for every shortcut-invariant P, P(3^i u − 1) ↔ P(3^(i+1) u − 1)
for all u > 0 with u ≡ −1 mod 2^b, at each of the four rows. -/
theorem crest_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u : ℕ} (hu : 0 < u) :
    (2^14 ∣ u+1 → (P (3^53*u-1) ↔ P (3^(53+1)*u-1))) ∧
    (2^9 ∣ u+1 → (P (3^61*u-1) ↔ P (3^(61+1)*u-1))) ∧
    (2^13 ∣ u+1 → (P (3^73*u-1) ↔ P (3^(73+1)*u-1))) ∧
    (2^10 ∣ u+1 → (P (3^93*u-1) ↔ P (3^(93+1)*u-1))) :=
  ⟨fun h => crest_label_of (i := 53) (b := 14) (by norm_num) (by decide +kernel) (by decide +kernel) hp hu h,
   fun h => crest_label_of (i := 61) (b := 9) (by norm_num) (by decide +kernel) (by decide +kernel) hp hu h,
   fun h => crest_label_of (i := 73) (b := 13) (by norm_num) (by decide +kernel) (by decide +kernel) hp hu h,
   fun h => crest_label_of (i := 93) (b := 10) (by norm_num) (by decide +kernel) (by decide +kernel) hp hu h⟩

#print axioms crest_merges
#print axioms crest_labels

end CollatzConjecture.CrestMergeActive
