import Collatz.Community.Ledger.Row314TariffBottom
namespace CollatzConjecture.WalletProtectedMinimum
open Row314TariffBottom (Protected)
open Row314CommonRank (Guard parent Paid)
open OriginalPaidRayResidual (Merged)
open private price_pos from Collatz.Community.Ledger.Row314CompSixCuts
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

theorem physical {L b : ℕ} (lp : 0<L) (bp : 0<b) : 0<Row224FourHeights.weight L b :=by
  classical
  have wp (t : ℕ) : 0<TriplingNineStackedThree.weight t :=by unfold TriplingNineStackedThree.weight;split <;> decide
  have base : 0<TriplingNineStackedThree.rank b :=by
    unfold TriplingNineStackedThree.rank;split
    · exact Nat.mul_pos (wp _) bp
    · exact Nat.mul_pos (wp _) (Nat.mul_pos (by decide) bp)
  have mul : 0<TriplingNineStackedThree.residueMultiplier b :=by
    unfold TriplingNineStackedThree.residueMultiplier TriplingNineStackedThree.weight224;split_ifs <;> decide
  have res : 0<TriplingNineStackedThree.residueRank b := Nat.mul_pos mul base
  have sh : 0<ThreeSharedEndpointRank.W b :=by unfold ThreeSharedEndpointRank.W;split_ifs <;> positivity
  have tr : 0<ThreeHeightFourTransferRank.W b :=by unfold ThreeHeightFourTransferRank.W;split_ifs <;> positivity
  have ni : 0<ThreeHeightFourNineRank.W b :=by unfold ThreeHeightFourNineRank.W;split_ifs <;> positivity
  have al : 0<ThreeAllRowsDropRank.W b :=by unfold ThreeAllRowsDropRank.W;split_ifs <;> positivity
  have kp : 0<ThreeDeepShiftRank.K := by decide
  have dr : 0<ThreeDeepShiftRank.W b :=by unfold ThreeDeepShiftRank.W;split_ifs <;> positivity
  have kq : 0<ThreeCompanionSevenRank.K := by decide
  have co : 0<ThreeCompanionSevenRank.W b :=by unfold ThreeCompanionSevenRank.W;split_ifs <;> positivity
  have si : 0<ThreeHeightSixRank.W b :=by unfold ThreeHeightSixRank.W;split_ifs <;> positivity
  have f : 0<ThreeLowPairRank.factor ThreeRow303Closed.budget b :=by
    unfold ThreeLowPairRank.factor
    have st : 0<ThreeLowPairRank.step ThreeRow303Closed.budget :=Nat.succ_pos _
    split_ifs <;> positivity
  have old : 0<ThreeRow303Closed.weight b := Nat.mul_pos f si
  unfold Row224FourHeights.weight ThreeRow224Price.W
  split_ifs <;> positivity

def fee (O c : ℕ) : ℕ := if c=O then 1 else (O+1)*Row314CompSixRank.price c

theorem positive (O c : ℕ) : 0<fee O c :=by
  unfold fee;split_ifs <;> first | decide | exact Nat.mul_pos (Nat.succ_pos _) (price_pos _)

theorem not_raised {h : ℕ} (branch : h%8=7) (ex : h%32768≠20871) :
    ¬Row314OwnThreeFourFive.Raised (parent h) :=by
  unfold Row314OwnThreeFourFive.Raised parent;omega

theorem tariff (O : ℕ) (free : ¬Row314OwnThreeFourFive.Raised O) : Protected (O+1) (fee O) :=by
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · intro b;unfold fee;split_ifs
    · exact Nat.mul_pos (Nat.succ_pos _) (price_pos _)
    · rfl
  · intro b t
    have ne : b≠O :=fun eq=>free (eq ▸ t)
    simp [fee,ne]

theorem at_owner (h L : ℕ) (guard : Guard h) :
    Row314TariffBottom.weight (parent h+1) (fee (parent h)) L (parent h)=parent h :=by
  rw [Row314TariffBottom.weight,ThreeRow314Price.at_open314 (live_of_guard guard) (by unfold parent;omega)]
  simp [fee]

theorem minimal {L b : ℕ} (lp : 0<L) (O : ℕ) (bp : 0<b) :
    O ≤ Row314TariffBottom.weight (O+1) (fee O) L b :=by
  classical
  by_cases live : ThreeRow224Price.Live b ∧ b%288=82
  · rw [Row314TariffBottom.weight,ThreeRow314Price.at_open314 live.1 live.2]
    by_cases same : b=O
    · simp [fee,same]
    · rw [fee,if_neg same]
      exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (price_pos _)).trans (Nat.le_mul_of_pos_right _ bp))
  · rw [Row314TariffBottom.weight,ThreeRow314Price.at_protected live]
    have cap : 0<Row314CompSixRank.ceiling := by decide
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ cap).trans (Nat.le_mul_of_pos_right _ (physical lp bp)))

theorem paid_iff {L h : ℕ} (lp : 0<L) (pos : 0<h) (guard : Guard h) :
    Paid (Row314TariffBottom.weight (parent h+1) (fee (parent h)) L) h ↔ Merged (parent h) :=by
  have same := at_owner h L guard
  let W:=Row314TariffBottom.weight (parent h+1) (fee (parent h)) L
  have low {c : ℕ} (cp : 0<c) : ¬W c < W (parent h) :=by
    change ¬_ < Row314TariffBottom.weight (parent h+1) (fee (parent h)) L (parent h)
    rw [same];exact Nat.not_lt_of_ge (minimal lp _ cp)
  constructor
  · rintro (hit|⟨a,j,k,o,t,_,_,_,cost⟩|⟨c,cp,_,cost,_,_⟩|⟨_,all⟩)
    · exact hit
    · exact False.elim (low (by unfold Row314SeedContraction.parent;omega) cost)
    · exact False.elim (low cp cost)
    · have g : Guard 0 :=by
        intro bad
        rcases bad with a|b|⟨i,w,eq,_⟩
        · norm_num at a
        · norm_num at b
        · change 3*82=278+4^(i+11)*w at eq;omega
      exact False.elim (low (by decide : 0<82) (all 82 (live_of_guard g) rfl (by unfold parent;omega)))
  · exact Or.inl

#print axioms tariff
#print axioms paid_iff
end CollatzConjecture.WalletProtectedMinimum
