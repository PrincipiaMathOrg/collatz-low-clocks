import Collatz.Ledger.ShortcutRecordBridgeWords
import Collatz.Ledger.ShortcutEndpointCommonHit

/-! # Offset separation for genuine mixed record bridges -/

namespace CollatzConjecture

open Function

/-- An actual sequence of the five- and six-step record blocks. -/
inductive ShortcutABBlockPath : ℕ → ℕ → Prop
  | nil (n : ℕ) : ShortcutABBlockPath 0 n
  | five (h q : ℕ)
      (tail : ShortcutABBlockPath h (shortcutStep^[5] (27+2^5*q))) :
      ShortcutABBlockPath (5+h) (27+2^5*q)
  | six (h q : ℕ)
      (tail : ShortcutABBlockPath h (shortcutStep^[6] (27+2^6*q))) :
      ShortcutABBlockPath (6+h) (27+2^6*q)

/-- The terminal affine intercept pulled back through the homogeneous slope. -/
noncomputable def shortcutRecordBridgeOffset (h n : ℕ) : ℝ :=
  shortcutEndpointScore h n - n

private theorem shortcutRecordBridgeOffset_add (h j n : ℕ) :
    shortcutRecordBridgeOffset (h+j) n =
      shortcutRecordBridgeOffset h n +
        ((2:ℝ)^h/(3:ℝ)^shortcutOddCount h n) *
          shortcutRecordBridgeOffset j (shortcutStep^[h] n) := by
  unfold shortcutRecordBridgeOffset
  rw [shortcutEndpointScore_add]
  simp only [shortcutEndpointScore]
  ring

private theorem shortcutRecordBridgeOffset_five (q : ℕ) :
    shortcutRecordBridgeOffset 5 (27+2^5*q) = 85/81 := by
  unfold shortcutRecordBridgeOffset shortcutEndpointScore
  rw [(shortcutStrictRecordBridge_five q).2, shortcutIterate_add_pow,
    shortcutSlope_eq_three_pow, show shortcutOddCount 5 27 = 4 by decide,
    show shortcutStep^[5] 27 = 71 by decide]
  push_cast
  norm_num
  ring

private theorem shortcutRecordBridgeOffset_six (q : ℕ) :
    shortcutRecordBridgeOffset 6 (27+2^6*q) = 287/243 := by
  unfold shortcutRecordBridgeOffset shortcutEndpointScore
  rw [(shortcutStrictRecordBridge_six q).2, shortcutIterate_add_pow,
    shortcutSlope_eq_three_pow, show shortcutOddCount 6 27 = 5 by decide,
    show shortcutStep^[6] 27 = 107 by decide]
  push_cast
  norm_num
  ring

/-- The offsets of all nonempty genuine block paths share the same
interval of width less than three quarters. -/
theorem shortcutRecordBridgeOffset_interval {h n : ℕ} (hp : ShortcutABBlockPath h n) :
    0 ≤ shortcutRecordBridgeOffset h n ∧ shortcutRecordBridgeOffset h n ≤ 85/49 ∧
      (0 < h → (85/81 : ℝ) ≤ shortcutRecordBridgeOffset h n) := by
  induction hp with
  | nil n =>
    norm_num [shortcutRecordBridgeOffset, shortcutEndpointScore, shortcutOddCount]
  | five h q tail ih =>
    rw [shortcutRecordBridgeOffset_add, shortcutRecordBridgeOffset_five,
      (shortcutStrictRecordBridge_five q).2]
    obtain ⟨hl,hu,_⟩ := ih
    simp only [show (2:ℕ)^5 = 32 by decide, show (2:ℝ)^5 = 32 by norm_num,
      show (3:ℝ)^4 = 81 by norm_num] at hl hu ⊢
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩
  | six h q tail ih =>
    rw [shortcutRecordBridgeOffset_add, shortcutRecordBridgeOffset_six,
      (shortcutStrictRecordBridge_six q).2]
    obtain ⟨hl,hu,_⟩ := ih
    simp only [show (2:ℕ)^6 = 64 by decide, show (2:ℝ)^6 = 64 by norm_num,
      show (3:ℝ)^5 = 243 by norm_num] at hl hu ⊢
    exact ⟨by linarith, by linarith, fun _ => by linarith⟩

/-- Different occupied integer origins at the same clock and grade
give terminal values separated by one quarter of their homogeneous slope. -/
theorem shortcutRecordBridge_terminal_separation {h k n m : ℕ}
    (hh : 0 < h) (hn : ShortcutABBlockPath h n) (hm : ShortcutABBlockPath h m)
    (hkn : shortcutOddCount h n = k) (hkm : shortcutOddCount h m = k) (hne : n ≠ m) :
    (1/4 : ℝ) < ((2:ℝ)^h/(3:ℝ)^k) *
      |(shortcutStep^[h] n : ℝ)-(shortcutStep^[h] m : ℝ)| := by
  obtain ⟨_,hnup,hnlo⟩ := shortcutRecordBridgeOffset_interval hn
  obtain ⟨_,hmup,hmlo⟩ := shortcutRecordBridgeOffset_interval hm
  let dn := shortcutRecordBridgeOffset h n - shortcutRecordBridgeOffset h m
  have hd : |dn| < 3/4 := by
    apply abs_lt.mpr
    dsimp only [dn]
    exact ⟨by linarith only [hnlo hh,hmup], by linarith only [hmlo hh,hnup]⟩
  have hdist : (1:ℝ) ≤ |(n:ℝ)-(m:ℝ)| := by
    rcases lt_or_gt_of_ne hne with ht | ht
    · have hcast : (n:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast (show n+1 ≤ m by omega)
      rw [abs_of_nonpos (by linarith only [hcast])]
      linarith only [hcast]
    · have hcast : (m:ℝ)+1 ≤ (n:ℝ) := by exact_mod_cast (show m+1 ≤ n by omega)
      rw [abs_of_nonneg (by linarith only [hcast])]
      linarith only [hcast]
  have htri := abs_add_le (((n:ℝ)-(m:ℝ))+dn) (-dn)
  rw [show ((n:ℝ)-(m:ℝ))+dn+(-dn) = (n:ℝ)-(m:ℝ) by ring, abs_neg] at htri
  have hr : ((2:ℝ)^h/(3:ℝ)^k) *
      ((shortcutStep^[h] n:ℝ)-(shortcutStep^[h] m:ℝ)) = ((n:ℝ)-(m:ℝ))+dn := by
    dsimp only [dn, shortcutRecordBridgeOffset, shortcutEndpointScore]
    rw [hkn,hkm]
    ring
  rw [← hr, abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (2:ℝ)^h/(3:ℝ)^k)] at htri
  linarith only [hdist,htri,hd]

/-- A narrow terminal interval contains at most one occupied integer origin
among genuine block paths of a fixed clock and grade. -/
theorem shortcutRecordBridge_origin_eq_of_terminal_interval {h k n m : ℕ} {L R : ℝ}
    (hh : 0 < h) (hn : ShortcutABBlockPath h n) (hm : ShortcutABBlockPath h m)
    (hkn : shortcutOddCount h n = k) (hkm : shortcutOddCount h m = k)
    (hnL : L ≤ shortcutStep^[h] n) (hnR : (shortcutStep^[h] n : ℝ) ≤ R)
    (hmL : L ≤ shortcutStep^[h] m) (hmR : (shortcutStep^[h] m : ℝ) ≤ R)
    (hspan : ((2:ℝ)^h/(3:ℝ)^k)*(R-L) ≤ 1/4) : n = m := by
  by_contra hne
  have hsep := shortcutRecordBridge_terminal_separation hh hn hm hkn hkm hne
  have habs : |(shortcutStep^[h] n:ℝ)-(shortcutStep^[h] m:ℝ)| ≤ R-L :=
    abs_le.mpr ⟨by linarith only [hnL,hmR], by linarith only [hnR,hmL]⟩
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left habs (by positivity)).trans hspan)) hsep

#print axioms shortcutRecordBridgeOffset_interval
#print axioms shortcutRecordBridge_terminal_separation
#print axioms shortcutRecordBridge_origin_eq_of_terminal_interval

end CollatzConjecture
