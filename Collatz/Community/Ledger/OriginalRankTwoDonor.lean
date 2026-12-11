import Collatz.Community.Ledger.OriginalTwoDonorRaw303
import Collatz.Community.Ledger.ThreeOriginalPrices

namespace CollatzConjecture.OriginalRankTwoDonor303

open OriginalSignedWallExitIteration (Run grade)
open OriginalSinglePairReduction (Invariant upper)
open OriginalTwoDonorUniformBridge (Bridge)
open TriplingNineStackedThree (rank weight tier)
open private paid from Collatz.Community.Ledger.OriginalTwoDonorRaw303

private theorem take_run {d r B Y : ℕ} (h : d ≤ r) (run : Run r B Y) :
    ∃ Z, Run d B Z ∧ Y ≤ Z := by
  induction d generalizing r B Y with
  | zero => exact ⟨B, .zero B, run.le⟩
  | succ d ih =>
    cases run with
    | zero => omega
    | succ first rest =>
      obtain ⟨Z, hz, le⟩ := ih (Nat.le_of_succ_le_succ h) rest
      exact ⟨Z, .succ first hz, le⟩

private theorem original_cap (x : ℕ) :
    rank x ≤ 134911638267629915467776*x := by
  have level : weight (tier x) ≤ weight 5 := by
    unfold tier
    split_ifs <;> decide
  unfold rank
  split
  · exact Nat.mul_le_mul_right _ (level.trans (by decide))
  · rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)

/-- A raw G-run of any depth from 512 pays both terminal donors at the
original Three rank. -/
theorem close_run {B Y U D H r : ℕ} (row : B % 144 = 91) (long : 512 ≤ r)
    (run : Run r B Y) (bridge : Bridge Y U D H) {P : ℕ → Prop}
    (hp : Invariant P) (below : TriplingAgreementBelowWith rank P B) :
    P B ↔ P (upper B) := by
  obtain ⟨Z, start, descend⟩ := take_run long run
  have caller : rank B = B := ThreeOriginalPrices.rank_bottom B (Or.inr (Or.inl row))
  have priceU : rank U < rank B := by
    rw [caller]
    exact (original_cap U).trans_lt
      (paid start start.last.1 (bridge.lower.lower_price.trans_le descend))
  have priceH : rank H < rank B := by
    rw [caller]
    exact (original_cap H).trans_lt
      (paid start start.last.1 (bridge.price.trans_le descend))
  exact OriginalTwoDonorRaw303.close (run.coupled (Or.inr (by omega))) bridge priceU priceH hp below

/-- At every depth from 512 there is one ternary class paid on all its
physical row-303 parents. The terminal grade records the actual run depth. -/
theorem original_address (n : ℕ) (long : 512 ≤ n+1) :
    ∃ b < 3^(19*(n+1)+146), b%27=10 ∧
      ∀ B, B%144=91 → B ≡ b [MOD 3^(19*(n+1)+146)] →
        grade B = 19*(n+1)+2 ∧
        ∀ P : ℕ → Prop, Invariant P → TriplingAgreementBelowWith rank P B →
          (P B ↔ P (upper B)) := by
  obtain ⟨b, bound, phase, select⟩ := OriginalTwoDonorRaw303.address n
  refine ⟨b, bound, phase, ?_⟩
  intro B row hb
  obtain ⟨Y, U, D, H, run, _, terminal, bridge⟩ := select B hb
  exact ⟨by simpa only [terminal] using run.grade_balance.symm,
    fun _ hp below => close_run row long run bridge hp below⟩

/-- Arbitrarily far along every dyadic prefix, one can prescribe any run
depth from 512 within the paid physical family. -/
theorem cofinal_original (n f i₀ L : ℕ) (long : 512 ≤ n+1) :
    ∃ i > L, i ≡ i₀ [MOD 2^f] ∧ grade (91+144*i) = 19*(n+1)+2 ∧
      ∀ P : ℕ → Prop, Invariant P → TriplingAgreementBelowWith rank P (91+144*i) →
        (P (91+144*i) ↔ P (upper (91+144*i))) := by
  obtain ⟨b, _, phase, pay⟩ := original_address n long
  obtain ⟨i, big, binary, ternary⟩ :=
    OriginalTwoDonorRaw303.cofinal_index (s:=19*(n+1)+146) (b:=b) (by omega) f i₀ L
  exact ⟨i, big, binary, pay (91+144*i) (by omega) ternary⟩

#print axioms original_address
#print axioms cofinal_original

end CollatzConjecture.OriginalRankTwoDonor303
