import Collatz.Community.Ledger.RowZeroOnset

/-! Residual row-zero bank exceptions (part lean-fd595d04d394). A bank purchase of
`6B-1` that does not already give a paid ancestor route of clock at most `L+1` has
exact clock `d+h > L`; its 2-adic address then pins `3^h·u ≡ 1 mod 2^(L-16-h)` with
`u < 2^(L-16-h)`, so `h` determines `B`. Hence at most `L-16` such parents per band
(proof of n-f2d9eb9796 §2, final paragraph). We also refine
`RowZeroOnset.exceptions_le` to count only the bank buyers disjoint from `Paid`. -/
namespace CollatzConjecture.RowZeroBankResidual

open Finset

/-- A paid ancestor route of clock at most `L+1` to `9B-1`. -/
def Paid (L B : ℕ) : Prop :=
  ∃ y j : ℕ, 0 < y ∧ 196609 * y ≤ B ∧ j ≤ L+1 ∧ shortcutStep^[j] y = 9*B-1

theorem step_even' (x : ℕ) : shortcutStep (2*x) = x := by
  unfold shortcutStep
  split_ifs with h
  · omega
  · exact absurd (even_two_mul x) h

theorem step_odd' (B : ℕ) (hB : 1 ≤ B) : shortcutStep (6*B-1) = 9*B-1 := by
  unfold shortcutStep
  split_ifs with h
  · rw [Nat.even_iff] at h; omega
  · omega

theorem halves' (d Z : ℕ) : shortcutStep^[d] (2^d*Z) = Z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Function.iterate_succ_apply, show 2^d*2*Z = 2*(2^d*Z) by ring, step_even']
    exact ih

theorem odd_cancel : ∀ (d d' a a' : ℕ), a % 2 = 1 → a' % 2 = 1 → 2^d*a = 2^d'*a' → a = a'
  | 0, 0, a, a', _, _, e => by rw [pow_zero, one_mul, one_mul] at e; exact e
  | 0, d'+1, a, a', ha, _, e => by
      rw [pow_zero, one_mul] at e
      have h2 : 2 ∣ a := by
        rw [e]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero d')) a'
      omega
  | d+1, 0, a, a', _, ha', e => by
      rw [pow_zero, one_mul] at e
      have h2 : 2 ∣ a' := by
        rw [← e]; exact dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.succ_ne_zero d)) a
      omega
  | d+1, d'+1, a, a', ha, ha', e => by
      refine odd_cancel d d' a a' ha ha' ?_
      have e2 : 2*(2^d*a) = 2*(2^d'*a') := by
        calc 2*(2^d*a) = 2^(d+1)*a := by ring
          _ = 2^(d'+1)*a' := e
          _ = 2*(2^d'*a') := by ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) e2

/-- The 2-adic address left by an unpaid bank purchase in band `L`. -/
def Spec (L B h : ℕ) : Prop :=
  h < L-16 ∧ ∃ u d : ℕ, 0 < u ∧ u < 2^(L-16-h) ∧ L-16-h ≤ d ∧ 3^h*u = 2^d*(6*B-1)+1

theorem price_lt {y B P : ℕ} (hyB : 196609*y ≤ B) (hB : B < 131072*P) (hP : 4 ≤ P) :
    y+1 < P := by omega

theorem spec_of_unpaid {L B : ℕ} (hL : 40 ≤ L) (hlo : 2^L ≤ B) (hhi : B < 2^(L+1))
    (hbank : TriplingExactWordDecision.bank B (6*B-1) = true) (hP : ¬ Paid L B) :
    ∃ h, Spec L B h := by
  have hB1 : 1 ≤ B := le_trans Nat.one_le_two_pow hlo
  obtain ⟨d, h, u, y, hu, hy, hyu, hpow, hyB⟩ :=
    (TriplingExactWordDecision.bank_iff (by omega : B ≤ 6*B-1)).mp hbank
  have hclock : L+1 ≤ d+h := by
    by_contra hc
    apply hP
    refine ⟨y, d+h+1, hy, hyB, by omega, ?_⟩
    have run := (ResistantTwoBlockNative.Price.odd_run_exact h u hu).2
    have yi : 2^h*u-1 = y := by omega
    rw [yi, hpow, Nat.add_sub_cancel] at run
    rw [Function.iterate_succ_apply', Function.iterate_add_apply, run, halves', step_odd' B hB1]
  have hsplit : 2^(L+1) = 131072 * 2^(L-16) := by
    rw [show L+1 = 17 + (L-16) by omega, pow_add]; norm_num
  have hP4 : 4 ≤ 2^(L-16) := by
    calc 4 = 2^2 := by norm_num
      _ ≤ 2^(L-16) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hhi' : B < 131072 * 2^(L-16) := by rw [← hsplit]; exact hhi
  have hy1 : y+1 < 2^(L-16) := price_lt hyB hhi' hP4
  have h2h : 2^h ≤ y+1 := by rw [hyu]; exact Nat.le_mul_of_pos_right _ hu
  have hhm : h < L-16 :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt h2h hy1)
  have hult : u < 2^(L-16-h) := by
    have e2 : 2^(L-16) = 2^h * 2^(L-16-h) := by rw [← pow_add, Nat.add_sub_cancel' hhm.le]
    rw [hyu, e2] at hy1
    exact Nat.lt_of_mul_lt_mul_left hy1
  exact ⟨h, hhm, u, d, hu, hult, by omega, hpow⟩

theorem addr_eq {h k u u' d d' a a' : ℕ} (hu' : u' < 2^k) (hd : k ≤ d) (hd' : k ≤ d')
    (hle : u ≤ u') (e : 3^h*u = 2^d*a+1) (e' : 3^h*u' = 2^d'*a'+1) : u = u' := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hm := mul_add (3^h) u w
  have hdiff : 2^d'*a' = 2^d*a + 3^h*w := by omega
  have h1 : 2^k ∣ 2^d*a := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hd) a
  have h2 : 2^k ∣ 2^d'*a' := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 hd') a'
  have h3 : 2^k ∣ 3^h*w := (Nat.dvd_add_right h1).mp (by rw [← hdiff]; exact h2)
  have h4 : 2^k ∣ w := (Nat.Coprime.dvd_mul_left (Nat.Coprime.pow k h (by norm_num))).mp h3
  have h5 : w = 0 := Nat.eq_zero_of_dvd_of_lt h4 (by omega)
  omega

theorem spec_unique {L B B' h : ℕ} (hB : 1 ≤ B) (hB' : 1 ≤ B')
    (s : Spec L B h) (s' : Spec L B' h) : B = B' := by
  obtain ⟨-, u, d, -, hu, hd, e⟩ := s
  obtain ⟨-, u', d', -, hu', hd', e'⟩ := s'
  have huu : u = u' := by
    rcases le_total u u' with hle | hle
    · exact addr_eq hu' hd hd' hle e e'
    · exact (addr_eq hu hd' hd hle e' e).symm
  subst huu
  have hodd := odd_cancel d d' (6*B-1) (6*B'-1) (by omega) (by omega)
    (Nat.add_right_cancel (e.symm.trans e'))
  omega

open Classical in
/-- At most `L-16` row-zero parents of band `L ≥ 40` are bank buyers without a paid
ancestor route of clock at most `L+1`. -/
theorem bank_unpaid_le (L : ℕ) (hL : 40 ≤ L) :
    ((RegistryRowZeroWordCount.rowZeroBand L).filter
      (fun B => TriplingExactWordDecision.bank B (6*B-1) = true ∧ ¬ Paid L B)).card ≤ L-16 := by
  set s := (RegistryRowZeroWordCount.rowZeroBand L).filter
      (fun B => TriplingExactWordDecision.bank B (6*B-1) = true ∧ ¬ Paid L B) with hs
  have pos : ∀ B ∈ s, 1 ≤ B := by
    intro B hB
    obtain ⟨hband, -⟩ := Finset.mem_filter.mp hB
    obtain ⟨-, h154, -⟩ := Finset.mem_filter.mp hband
    omega
  have ex : ∀ B ∈ s, ∃ h, Spec L B h := by
    intro B hB
    obtain ⟨hband, hbank, hP⟩ := Finset.mem_filter.mp hB
    obtain ⟨hIco, -⟩ := Finset.mem_filter.mp hband
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hIco
    exact spec_of_unpaid hL lo hi hbank hP
  let f : ℕ → ℕ := fun B => if hB : ∃ h, Spec L B h then Nat.find hB else 0
  have hf : ∀ B ∈ s, Spec L B (f B) := by
    intro B hB
    have e := ex B hB
    show Spec L B (if hB : ∃ h, Spec L B h then Nat.find hB else 0)
    rw [dif_pos e]
    exact Nat.find_spec e
  calc s.card ≤ (Finset.range (L-16)).card := by
        apply Finset.card_le_card_of_injOn f
        · intro B hB
          exact Finset.mem_range.mpr (hf B hB).1
        · intro B hB B' hB' hfe
          have h2 := hf B' hB'
          rw [← hfe] at h2
          exact spec_unique (pos B hB) (pos B' hB') (hf B hB) h2
    _ = L-16 := Finset.card_range _

open Classical in
/-- Refinement of `RowZeroOnset.exceptions_le`: the bank term only counts bank buyers
that are not already `Paid`. -/
theorem exceptions_le_unpaid (L : ℕ) :
    (RegistryRowZeroWordCount.rowZeroBand L).card ≤
      ((RegistryRowZeroWordCount.rowZeroBand L).filter TriplingFullHorizonResidual.Residual4).card +
      ((RegistryRowZeroWordCount.rowZeroBand L).filter
        (fun B => TriplingExactWordDecision.bank B (6*B-1) = true ∧ ¬ Paid L B)).card +
      ((RegistryRowZeroWordCount.rowZeroBand L).filter (fun B => Paid L B)).card := by
  calc (RegistryRowZeroWordCount.rowZeroBand L).card ≤
      ((RegistryRowZeroWordCount.rowZeroBand L).filter TriplingFullHorizonResidual.Residual4 ∪
        (RegistryRowZeroWordCount.rowZeroBand L).filter
          (fun B => TriplingExactWordDecision.bank B (6*B-1) = true ∧ ¬ Paid L B) ∪
        (RegistryRowZeroWordCount.rowZeroBand L).filter (fun B => Paid L B)).card := by
        apply card_le_card
        intro B hB
        obtain ⟨hIco, h154, hmod, -, hlive⟩ := Finset.mem_filter.mp hB
        obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hIco
        simp only [mem_union, mem_filter]
        by_cases hR : TriplingFullHorizonResidual.Residual4 B
        · exact Or.inl (Or.inl ⟨hB, hR⟩)
        by_cases hPd : Paid L B
        · exact Or.inr ⟨hB, hPd⟩
        by_cases hbank : TriplingExactWordDecision.bank B (6*B-1) = true
        · exact Or.inl (Or.inr ⟨hB, hbank, hPd⟩)
        exfalso
        have hbank' : TriplingExactWordDecision.bank B (6*B-1) = false := by
          simpa using hbank
        have hlog : B.log2 = L :=
          RegistryCensusBelowTwenty.log2_eq lo (by simpa using hi)
        cases hs : TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1) with
        | true =>
          obtain ⟨y, j, hy, hyB, hj, hT⟩ := (TriplingShortAncestorResidual.search_iff _ _ _).mp hs
          exact hPd ⟨y, j, hy, hyB, by omega, hT⟩
        | false =>
          apply hR
          have hpos : 0 < 4*B-1 := by omega
          refine RowZeroLiveResidual4.residual_of_upper_misses (t := (B-154)/144) (by omega) ?_ hbank' hs
          intro i hi'
          rw [RegistryCensusBelowTwenty.size_eq_log2_succ hpos] at hi'
          exact hlive i hi'
    _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)

open Classical in
/-- Combined: for `L ≥ 40`, `#rowZeroBand L ≤ #(Residual4) + (L-16) + #Paid`. -/
theorem exceptions_le_bound (L : ℕ) (hL : 40 ≤ L) :
    (RegistryRowZeroWordCount.rowZeroBand L).card ≤
      ((RegistryRowZeroWordCount.rowZeroBand L).filter TriplingFullHorizonResidual.Residual4).card +
      (L-16) +
      ((RegistryRowZeroWordCount.rowZeroBand L).filter (fun B => Paid L B)).card :=
  (exceptions_le_unpaid L).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (bank_unpaid_le L hL) _) _)

#print axioms bank_unpaid_le
#print axioms exceptions_le_unpaid
#print axioms exceptions_le_bound

end CollatzConjecture.RowZeroBankResidual
