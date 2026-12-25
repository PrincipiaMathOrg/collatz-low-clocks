import Collatz.Community.Ledger.ThreeUniformLadderRank
import Collatz.Community.Ledger.ThreeSaturated303ResidueRank

/-! # Rank transfers into `ThreeUniformLadderRank.W`

Part lean-b78714379010 (source n-f7556e211f). A general ratio lemma moves a
`TriplingAgreementBelowWith` hypothesis from one rank to another. Instances:
the residue rank, the original Three rank (rows 224 and 303 at multiplier 81), and the
saturated `W303` rank on high row-303 parents. Payments proved at the older ranks thereby
count at the uniform rank. No callback is closed here. -/

namespace CollatzConjecture.ThreeRankTransfers

open TriplingNineStackedThree ThreeOriginalPrices

/-- Ratio transfer: if `p W b ≤ q W' b` and `q W' c ≤ p W c` everywhere, then
`Below W'` at `b` gives `Below W` at `b`. -/
theorem below_of_ratio {W W' : ℕ → ℕ} {P : ℕ → Prop} {b p q : ℕ} (hp : 0 < p)
    (hb : p * W b ≤ q * W' b)
    (hc : ∀ c, 0 < c → c % 9 = 1 → q * W' c ≤ p * W c)
    (below : TriplingAgreementBelowWith W' P b) : TriplingAgreementBelowWith W P b := by
  intro c pc ac lt
  apply below c pc ac
  have h1 : p * W c < p * W b := Nat.mul_lt_mul_of_pos_left lt hp
  have h2 : q * W' c < q * W' b := lt_of_le_of_lt (hc c pc ac) (lt_of_lt_of_le h1 hb)
  exact Nat.lt_of_mul_lt_mul_left h2

theorem residue_le_uniform (c : ℕ) : residueRank c ≤ ThreeUniformLadderRank.W c := by
  have cap := residueRank_cap c
  unfold ThreeUniformLadderRank.W
  split
  · exact cap.trans (Nat.mul_le_mul_right _ (by norm_num))
  · split
    · exact cap.trans (Nat.mul_le_mul_right _ (by norm_num))
    · exact le_rfl

theorem rank81_le_residue (c : ℕ) : 81 * rank c ≤ residueRank c := by
  unfold residueRank
  apply Nat.mul_le_mul_right
  unfold residueMultiplier weight224
  split_ifs <;> norm_num

theorem rank81_le_uniform (c : ℕ) : 81 * rank c ≤ ThreeUniformLadderRank.W c :=
  (rank81_le_residue c).trans (residue_le_uniform c)

/-- (2) Residue rank to the uniform rank, where the two agree at the caller. -/
theorem uniform_to_residue {P : ℕ → Prop} {b : ℕ} (h : ThreeUniformLadderRank.W b = residueRank b)
    (below : TriplingAgreementBelowWith residueRank P b) :
    TriplingAgreementBelowWith ThreeUniformLadderRank.W P b :=
  below_of_ratio (p := 1) (q := 1) one_pos (le_of_eq (by rw [h]))
    (fun c _ _ => by simpa using residue_le_uniform c) below

theorem uniform_224 (k : ℕ) (lo : ¬2^19 ∣ 56+72*k) :
    ThreeUniformLadderRank.W (244+288*k) = residueRank (244+288*k) := by
  have q : (244+288*k)/288 = k := by omega
  unfold ThreeUniformLadderRank.W
  rw [q, ite_eq_right (by
    rintro (off | ⟨_,bad,_⟩ | ⟨bad,_⟩ | ⟨bad,_⟩)
    · exact off (Or.inl (by omega))
    · exact lo bad
    · omega
    · omega), ite_eq_right (by rintro ⟨bad,_,_⟩; omega)]

theorem uniform_303 (i : ℕ) (h5 : i % 8 ≠ 5) :
    ThreeUniformLadderRank.W (91+144*i) = residueRank (91+144*i) := by
  unfold ThreeUniformLadderRank.W
  rw [ite_eq_right (by
    rintro (off | ⟨bad,_,_⟩ | ⟨_,bad⟩ | ⟨bad,_⟩)
    · exact off (Or.inr (Or.inl (by omega)))
    · omega
    · exact absurd (Nat.dvd_trans (⟨2^20, by norm_num⟩ : (128:ℕ) ∣ 2^27) bad) (by omega)
    · omega), ite_eq_right (by rintro ⟨bad,_,_⟩; omega)]

/-- (3) Original Three rank to the uniform rank, row 224 (`k % 12 ≠ 9`, below height 19). -/
theorem uniform_to_original_224 {P : ℕ → Prop} (k : ℕ) (lo : ¬2^19 ∣ 56+72*k)
    (h9 : k % 12 ≠ 9)
    (below : TriplingAgreementBelowWith rank P (244+288*k)) :
    TriplingAgreementBelowWith ThreeUniformLadderRank.W P (244+288*k) := by
  refine below_of_ratio (p := 1) (q := 81) one_pos ?_
    (fun c _ _ => by simpa using rank81_le_uniform c) below
  rw [uniform_224 k lo, residueRank_224, if_neg h9, rank_bottom _ (Or.inl (by omega))]
  omega

/-- (3) Original Three rank to the uniform rank, row 303 (`i % 8 ≠ 5`). -/
theorem uniform_to_original_303 {P : ℕ → Prop} (i : ℕ) (h5 : i % 8 ≠ 5)
    (below : TriplingAgreementBelowWith rank P (91+144*i)) :
    TriplingAgreementBelowWith ThreeUniformLadderRank.W P (91+144*i) := by
  refine below_of_ratio (p := 1) (q := 81) one_pos ?_
    (fun c _ _ => by simpa using rank81_le_uniform c) below
  rw [uniform_303 i h5, residueRank_303, if_neg h5, rank_bottom _ (Or.inr (Or.inl (by omega)))]
  omega

/-- (3) Combined form. -/
theorem uniform_to_original {P : ℕ → Prop} {b : ℕ}
    (hb : (∃ k, b = 244+288*k ∧ ¬2^19 ∣ 56+72*k ∧ k % 12 ≠ 9) ∨
      (∃ i, b = 91+144*i ∧ i % 8 ≠ 5))
    (below : TriplingAgreementBelowWith rank P b) : TriplingAgreementBelowWith ThreeUniformLadderRank.W P b := by
  rcases hb with ⟨k, rfl, lo, h9⟩ | ⟨i, rfl, h5⟩
  · exact uniform_to_original_224 k lo h9 below
  · exact uniform_to_original_303 i h5 below

theorem saturated_le_uniform (c : ℕ) : 122 * ThreeSaturated303ResidueRank.W303 c ≤ 384 * ThreeUniformLadderRank.W c := by
  unfold ThreeSaturated303ResidueRank.W303
  split
  · rename_i hcond
    suffices key : 122 * rank c ≤ ThreeUniformLadderRank.W c by omega
    rcases hcond with ⟨row, h⟩ | ⟨row, h8⟩
    · have marks : 2^19 ∣ 56+72*(c/288) ∧ ¬2^27 ∣ 56+72*(c/288) := by
        rcases h with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨Nat.dvd_trans ⟨2, by norm_num⟩ a,
            fun h27 => b (Nat.dvd_trans ⟨2^6, by norm_num⟩ h27)⟩
        · exact ⟨Nat.dvd_trans ⟨2^3, by norm_num⟩ a, b⟩
      have full : ThreeUniformLadderRank.W c = 131072 * rank c := by
        unfold ThreeUniformLadderRank.W
        rw [if_pos]
        exact Or.inr (Or.inl ⟨row, marks.1, marks.2⟩)
      omega
    · have h256 : 256 ∣ 3*c-1 := by norm_num at h8; exact h8
      have h224 : c % 288 ≠ 244 := by omega
      have h5 : (c/144) % 8 = 5 := by omega
      have hm : residueMultiplier c = 122 := by
        unfold residueMultiplier
        rw [if_neg h224, if_pos row, if_pos h5]
      have le := residue_le_uniform c
      unfold residueRank at le
      rw [hm] at le
      exact le
  · have le := residue_le_uniform c
    omega

/-- (4) Saturated `W303` to the uniform rank on high row-303 parents below height 27. -/
theorem uniform_to_W303 {P : ℕ → Prop} (i : ℕ) (h8 : 2^8 ∣ 272+432*i)
    (h27 : ¬2^27 ∣ 272+432*i)
    (below : TriplingAgreementBelowWith ThreeSaturated303ResidueRank.W303 P (91+144*i)) :
    TriplingAgreementBelowWith ThreeUniformLadderRank.W P (91+144*i) := by
  have h5 : i % 8 = 5 := by
    have := Nat.dvd_trans (⟨2, by norm_num⟩ : (128:ℕ) ∣ 2^8) h8
    omega
  have sat : ThreeSaturated303ResidueRank.W303 (91+144*i) = 384 * rank (91+144*i) := by
    unfold ThreeSaturated303ResidueRank.W303
    rw [if_pos]
    exact Or.inr ⟨by omega, by rwa [show 3*(91+144*i)-1 = 272+432*i by omega]⟩
  have uni : ThreeUniformLadderRank.W (91+144*i) = residueRank (91+144*i) := by
    unfold ThreeUniformLadderRank.W
    rw [ite_eq_right (by
      rintro (off | ⟨bad,_,_⟩ | ⟨_,bad⟩ | ⟨bad,_⟩)
      · exact off (Or.inr (Or.inl (by omega)))
      · omega
      · rw [show 3*(91+144*i)-1 = 272+432*i by omega] at bad
        exact h27 bad
      · omega), ite_eq_right (by rintro ⟨bad,_,_⟩; omega)]
  refine below_of_ratio (p := 384) (q := 122) (by norm_num) ?_
    (fun c _ _ => saturated_le_uniform c) below
  rw [uni, sat, residueRank_303, if_pos h5, rank_bottom _ (Or.inr (Or.inl (by omega)))]
  omega

#print axioms below_of_ratio
#print axioms uniform_to_residue
#print axioms uniform_to_original
#print axioms uniform_to_W303

end CollatzConjecture.ThreeRankTransfers
