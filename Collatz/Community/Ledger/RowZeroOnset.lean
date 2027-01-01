import Collatz.Community.Ledger.RowZeroLiveResidual4
import Collatz.Community.Ledger.RegistryRowZeroWordCount
import Collatz.Community.Ledger.RegistryCensusBelowTwentyCount

/-! Row-zero onset lemmas (part lean-b7855460a1d6): below `2^35` the two upper
searches of `RowZeroLiveResidual4.residual_of_upper_misses` miss, so every live
row-zero parent of band `L ≤ 34` is in `Residual4`; and for every band the row-zero
parents outside `Residual4` are bank-buyers or have a short paid ancestor route. -/
namespace CollatzConjecture.RowZeroOnset

open Finset

theorem step_bound (x : ℕ) : 2 * (shortcutStep x + 1) ≤ 3 * (x + 1) := by
  unfold shortcutStep
  split_ifs with h
  · rw [Nat.even_iff] at h; omega
  · rw [Nat.not_even_iff_odd, Nat.odd_iff] at h; omega

/-- `T^j y + 1 ≤ (3/2)^j (y+1)`. -/
theorem iter_bound (j y : ℕ) : (shortcutStep^[j] y + 1) * 2^j ≤ 3^j * (y + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_succ]
    have h := step_bound (shortcutStep^[j] y)
    nlinarith [Nat.zero_le (2^j), Nat.zero_le (3^j)]

/-- (a) No paid ancestor route to `9B-1` within the literal clock below `2^35`. -/
theorem search_miss_small {B : ℕ} (hB : B < 2^35) :
    TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1) = false := by
  cases h : TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨y, j, hy, hyB, hj, hT⟩ := (TriplingShortAncestorResidual.search_iff _ _ _).mp h
    have key := iter_bound j y
    rw [hT] at key
    have hB1 : 1 ≤ B := by omega
    have e : 9*B-1+1 = 9*B := by omega
    rw [e] at key
    have hBne : B ≠ 0 := by omega
    have hlog : B.log2 < 35 := (Nat.log2_lt hBne).mpr hB
    have big : 21 ≤ j → 2^20 ≤ B := fun hj21 => (Nat.le_log2 hBne).mp (by omega)
    have hj35 : j ≤ 35 := by omega
    interval_cases j <;> norm_num at key big <;> omega

/-- (b) No bank purchase of `6B-1` below `196609·(2^35-1)`. -/
theorem bank_miss_small {B : ℕ} (hB : B < 196609*(2^35-1)) :
    TriplingExactWordDecision.bank B (6*B-1) = false := by
  cases hb : TriplingExactWordDecision.bank B (6*B-1) with
  | false => rfl
  | true =>
    exfalso
    have hBZ : B ≤ 6*B-1 := by omega
    obtain ⟨d, h, u, y, hu, hy, hyu, hpow, hyB⟩ :=
      (TriplingExactWordDecision.bank_iff hBZ).mp hb
    have hB1 : 1 ≤ B := by omega
    have hd : 6*B-1 ≤ 2^d*(6*B-1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos d)
    have h6 : 6*B ≤ 3^h*u := by omega
    have hmain : 6*B*2^h ≤ 3^h*(y+1) := by
      rw [hyu]
      calc 6*B*2^h ≤ 3^h*u*2^h := Nat.mul_le_mul_right _ h6
        _ = 3^h*(2^h*u) := by ring
    have hp : 2^h ≤ y+1 := by
      rw [hyu]; exact Nat.le_mul_of_pos_right _ hu
    have hy35 : y + 1 < 2^35 := by
      have : (2:ℕ)^35 = 34359738368 := by norm_num
      omega
    have hh : h < 35 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hp hy35)
    interval_cases h <;> norm_num at hmain hp <;> omega

open Classical in
/-- (d) Every live row-zero parent of band `L` outside `Residual4` is a bank buyer
or has a paid ancestor route of clock at most `L+1`. -/
theorem exceptions_le (L : ℕ) :
    (RegistryRowZeroWordCount.rowZeroBand L).card ≤
      ((RegistryRowZeroWordCount.rowZeroBand L).filter TriplingFullHorizonResidual.Residual4).card +
      ((RegistryRowZeroWordCount.rowZeroBand L).filter
        (fun B => TriplingExactWordDecision.bank B (6*B-1) = true)).card +
      ((RegistryRowZeroWordCount.rowZeroBand L).filter (fun B => ∃ y j, 0 < y ∧ 196609*y ≤ B ∧
        j ≤ L+1 ∧ shortcutStep^[j] y = 9*B-1)).card := by
  calc (RegistryRowZeroWordCount.rowZeroBand L).card ≤
      ((RegistryRowZeroWordCount.rowZeroBand L).filter TriplingFullHorizonResidual.Residual4 ∪
        (RegistryRowZeroWordCount.rowZeroBand L).filter
          (fun B => TriplingExactWordDecision.bank B (6*B-1) = true) ∪
        (RegistryRowZeroWordCount.rowZeroBand L).filter (fun B => ∃ y j, 0 < y ∧ 196609*y ≤ B ∧ j ≤ L+1 ∧
          shortcutStep^[j] y = 9*B-1)).card := by
        apply card_le_card
        intro B hB
        obtain ⟨hIco, h154, hmod, -, hlive⟩ := Finset.mem_filter.mp hB
        obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hIco
        simp only [mem_union, mem_filter]
        by_cases hR : TriplingFullHorizonResidual.Residual4 B
        · exact Or.inl (Or.inl ⟨hB, hR⟩)
        by_cases hbank : TriplingExactWordDecision.bank B (6*B-1) = true
        · exact Or.inl (Or.inr ⟨hB, hbank⟩)
        right
        refine ⟨hB, ?_⟩
        have hbank' : TriplingExactWordDecision.bank B (6*B-1) = false := by
          simpa using hbank
        have hlog : B.log2 = L :=
          RegistryCensusBelowTwenty.log2_eq lo (by simpa using hi)
        cases hs : TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1) with
        | true =>
          obtain ⟨y, j, hy, hyB, hj, hT⟩ := (TriplingShortAncestorResidual.search_iff _ _ _).mp hs
          exact ⟨y, j, hy, hyB, by omega, hT⟩
        | false =>
          exfalso
          apply hR
          have hpos : 0 < 4*B-1 := by omega
          refine RowZeroLiveResidual4.residual_of_upper_misses (t := (B-154)/144) (by omega) ?_ hbank' hs
          intro i hi'
          rw [RegistryCensusBelowTwenty.size_eq_log2_succ hpos] at hi'
          exact hlive i hi'
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

open Classical in
/-- (e) Every live row-zero parent of a band `L ≤ 34` is in `Residual4`. -/
theorem residual4_of_small_band {L B : ℕ} (hL : L ≤ 34)
    (hB : B ∈ RegistryRowZeroWordCount.rowZeroBand L) : TriplingFullHorizonResidual.Residual4 B := by
  obtain ⟨hIco, h154, hmod, -, hlive⟩ := Finset.mem_filter.mp hB
  obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hIco
  have h35 : B < 2^35 :=
    lt_of_lt_of_le hi (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpos : 0 < 4*B-1 := by omega
  refine RowZeroLiveResidual4.residual_of_upper_misses (t := (B-154)/144) (by omega) ?_
    (bank_miss_small (lt_of_lt_of_le h35 (by norm_num)))
    (search_miss_small h35)
  intro i hi'
  rw [RegistryCensusBelowTwenty.size_eq_log2_succ hpos] at hi'
  exact hlive i hi'

#print axioms search_miss_small
#print axioms bank_miss_small
#print axioms exceptions_le
#print axioms residual4_of_small_band

end CollatzConjecture.RowZeroOnset
