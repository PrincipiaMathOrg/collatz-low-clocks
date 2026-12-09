import Collatz.Community.Routes.GrowingMergerDepth

namespace CollatzConjecture.GrowingMergerDepth

open Function

/-- One and the same residual candidate has both a forced clock delay and an
explicit smaller-start merger, at logarithmic height scales. -/
theorem exists_quantitative_merger_family (L : ℕ) (hL : 12 ≤ L) :
    ∃ n b, 4 ^ L ≤ n ∧ n < 8 * 12 ^ L ∧ MixedShortcutCandidate n ∧
      0 < b ∧ b < n ∧
      shortcutStep^[2 * L + 3] n = shortcutStep^[2 * L + 2] b ∧
      collatzStep^[4 * L + 4] n = collatzStep^[4 * L + 3] b ∧
      ∀ f i z, z < n → shortcutStep^[i] z = shortcutStep^[f] n →
        L < max f i := by
  obtain ⟨n, hnpos, hnM, hfamily⟩ :=
    ProtectedWindowMergers.exists_protected_merger_progression L L
  have hf := hfamily 0
  have hL7 : 7 ≤ L := by omega
  simp only [max_eq_left hL, max_eq_left hL7, Nat.mul_zero, Nat.add_zero] at hnM hf
  obtain ⟨hn, hc, hp, hbpos, hbsmall, hshortcut, hord, hpower, _⟩ := hf
  have hpow : 2 ^ (2 * L + 3) = 8 * 4 ^ L := by
    rw [pow_add, pow_mul]
    norm_num
    ring
  have hmodulus : 2 ^ (2 * L + 3) * 3 ^ L = 8 * 12 ^ L := by
    rw [hpow, mul_assoc, ← mul_pow]
    rfl
  rw [hpow] at hpower
  have hpositive : 0 < (4 : ℕ) ^ L := by positivity
  have hlo : 4 ^ L ≤ n := by omega
  have hprotected : ShortcutClockProtected L L n := by
    intro f hfl i z hz he
    exact hp f (by omega) i z hz he
  refine ⟨n, (n - 1) / 2, hlo, ?_, hc, hbpos, hbsmall, hshortcut, ?_, ?_⟩
  · simpa only [hmodulus] using hnM
  · convert hord using 1 <;> congr 2 <;> omega
  · intro f i z hz he
    exact ProtectedWindowClocks.max_clock_gt hprotected hz he

theorem mergerBy_mono {C D n : ℕ} (hCD : C ≤ D) (h : MergerBy C n) :
    MergerBy D n := by
  obtain ⟨b, f, i, hb, hbn, hf, hi, he⟩ := h
  exact ⟨b, f, i, hb, hbn, hf.trans hCD, hi.trans hCD, he⟩

/-- Every finite merger certificate has a least joint clock bound. -/
theorem exists_least_mergerBy {C n : ℕ} (h : MergerBy C n) :
    ∃ D, D ≤ C ∧ MergerBy D n ∧ ∀ E < D, ¬ MergerBy E n := by
  classical
  have hex : ∃ D, MergerBy D n := ⟨C, h⟩
  refine ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex, ?_⟩
  intro E hE
  exact Nat.find_min hex hE

/-- A lower bound for every smaller-visitor meeting bounds every joint certificate. -/
theorem mergerBy_gt_of_all_mergers {L C n : ℕ}
    (hlower : ∀ b f i, 0 < b → b < n →
      shortcutStep^[f] n = shortcutStep^[i] b → L < max f i)
    (h : MergerBy C n) : L < C := by
  obtain ⟨b, f, i, hb, hbn, hf, hi, he⟩ := h
  have hlo := hlower b f i hb hbn he
  have hmax : max f i ≤ C := max_le hf hi
  exact hlo.trans_le hmax

/-- Combine a finite upper certificate and an all-merger lower bound at one actual start. -/
theorem least_mergerBy_between {L C n : ℕ}
    (hlower : ∀ b f i, 0 < b → b < n →
      shortcutStep^[f] n = shortcutStep^[i] b → L < max f i)
    (hupper : MergerBy C n) :
    ∃ D, L < D ∧ D ≤ C ∧ MergerBy D n ∧ ∀ E < D, ¬ MergerBy E n := by
  obtain ⟨D, hDC, hD, hmin⟩ := exists_least_mergerBy hupper
  exact ⟨D, mergerBy_gt_of_all_mergers hlower hD, hDC, hD, hmin⟩

/-- Exact clocks from a constructed family locate its least joint merger depth. -/
theorem least_mergerBy_of_explicit_clocks {L n b : ℕ} (hb : 0 < b) (hbn : b < n)
    (hmeet : shortcutStep^[2 * L + 3] n = shortcutStep^[2 * L + 2] b)
    (hlower : ∀ z f i, 0 < z → z < n →
      shortcutStep^[f] n = shortcutStep^[i] z → L < max f i) :
    ∃ D, L < D ∧ D ≤ 2 * L + 3 ∧ MergerBy D n ∧
      ∀ E < D, ¬ MergerBy E n := by
  apply least_mergerBy_between hlower
  exact ⟨b, 2 * L + 3, 2 * L + 2, hb, hbn, le_rfl, by omega, hmeet⟩

/-- The exact route target, proved without using the route's open proof. -/
theorem exists_logarithmic_joint_depth_proved (L : ℕ) (hL : 12 ≤ L) :
    ∃ n b D : ℕ, 4 ^ L ≤ n ∧ n < 8 * 12 ^ L ∧ MixedShortcutCandidate n ∧
      0 < b ∧ b < n ∧
      shortcutStep^[2 * L + 3] n = shortcutStep^[2 * L + 2] b ∧
      collatzStep^[4 * L + 4] n = collatzStep^[4 * L + 3] b ∧
      L < D ∧ D ≤ 2 * L + 3 ∧ MergerBy D n ∧ ∀ E < D, ¬ MergerBy E n := by
  obtain ⟨n, b, hlo, hhi, hc, hb, hbn, hs, ho, hlower⟩ :=
    exists_quantitative_merger_family L hL
  obtain ⟨D, hLD, hDU, hD, hmin⟩ :=
    least_mergerBy_of_explicit_clocks hb hbn hs
      (fun z f i _ hz he => hlower f i z hz he.symm)
  exact ⟨n, b, D, hlo, hhi, hc, hb, hbn, hs, ho, hLD, hDU, hD, hmin⟩

end CollatzConjecture.GrowingMergerDepth
