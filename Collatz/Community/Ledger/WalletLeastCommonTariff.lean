import Collatz.Community.Ledger.WalletProtectedMinimum
namespace CollatzConjecture.WalletLeastCommonTariff
open WalletProtectedMinimum (not_raised physical)
open Row314TariffBottom (Protected)
open Row314CommonRank (parent Guard Paid)
open OriginalPaidRayResidual (Merged)
open private price_pos from Collatz.Community.Ledger.Row314CompSixCuts
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

def plateau (M b : ℕ) : Prop := 82≤b ∧ b∣M ∧ ¬Row314OwnThreeFourFive.Raised b
instance (M b : ℕ) : Decidable (plateau M b) :=by unfold plateau;infer_instance
def fee (s M b : ℕ) := if plateau M b then M/b else s*Row314CompSixRank.price b

theorem positive {s M : ℕ} (mp : 0<M) (room : M≤82*s) (b : ℕ) : 0<fee s M b :=by
  unfold fee;split
  · rename_i ok
    exact Nat.div_pos (Nat.le_of_dvd mp ok.2.1) (by have := ok.1;omega)
  · exact Nat.mul_pos (by omega) (price_pos _)

theorem tariff {s M : ℕ} (mp : 0<M) (room : M≤82*s) : Protected s (fee s M) :=by
  refine ⟨by omega,?_,?_⟩
  · intro b;unfold fee;split
    · rename_i ok
      have prod : M/b*b ≤ s*b :=by
        rw [Nat.div_mul_cancel ok.2.1]
        exact room.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left s ok.1)
      exact (Nat.le_of_mul_le_mul_right prod (by have := ok.1;omega)).trans (Nat.le_mul_of_pos_right _ (price_pos _))
    · rfl
  · intro b raised
    have no : ¬plateau M b :=fun h=>h.2.2 raised
    simp [fee,no]

theorem at_owner {s M h : ℕ} (L : ℕ) (guard : Guard h) (branch : h%8=7)
    (ex : h%32768≠20871) (div : parent h ∣ M) :
    Row314TariffBottom.weight s (fee s M) L (parent h)=M :=by
  have yes : plateau M (parent h) :=⟨by unfold parent;omega,div,not_raised branch ex⟩
  rw [Row314TariffBottom.weight,ThreeRow314Price.at_open314 (live_of_guard guard) (by unfold parent;omega),fee,if_pos yes]
  exact Nat.div_mul_cancel div

theorem minimum {s M L b : ℕ} (room : M≤82*s) (lp : 0<L) (bp : 0<b) :
    M≤Row314TariffBottom.weight s (fee s M) L b :=by
  classical
  by_cases live : ThreeRow224Price.Live b ∧ b%288=82
  · rw [Row314TariffBottom.weight,ThreeRow314Price.at_open314 live.1 live.2,fee]
    split
    · rename_i yes;exact (Nat.div_mul_cancel yes.2.1).ge
    · have bound : 82≤b :=by have :=live.2;omega
      calc
        M ≤ 82*s := room
        _ ≤ s*b := by simpa [Nat.mul_comm] using Nat.mul_le_mul_left s bound
        _ ≤ s*Row314CompSixRank.price b*b := Nat.mul_le_mul_right b (Nat.le_mul_of_pos_right _ (price_pos _))
  · rw [Row314TariffBottom.weight,ThreeRow314Price.at_protected live]
    have big : 82≤Row314CompSixRank.ceiling :=by decide
    calc
      M ≤ 82*s := room
      _ ≤ s*Row314CompSixRank.ceiling :=by simpa [Nat.mul_comm] using Nat.mul_le_mul_left s big
      _ ≤ _ := Nat.le_mul_of_pos_right _ (physical lp bp)

theorem paid_iff {s M L h : ℕ} (room : M≤82*s) (lp : 0<L) (guard : Guard h)
    (branch : h%8=7) (ex : h%32768≠20871) (div : parent h∣M) :
    Paid (Row314TariffBottom.weight s (fee s M) L) h ↔ Merged (parent h) :=by
  let W:=Row314TariffBottom.weight s (fee s M) L
  have lowrank {c : ℕ} (cp : 0<c) : ¬W c < W (parent h) :=by
    change ¬_ < Row314TariffBottom.weight s (fee s M) L (parent h)
    rw [at_owner L guard branch ex div];exact Nat.not_lt_of_ge (minimum room lp cp)
  constructor
  · rintro (hit|⟨a,j,k,o,t,_,_,_,cost⟩|⟨c,cp,_,cost,_,_⟩|⟨_,all⟩)
    · exact hit
    · exact False.elim (lowrank (by unfold Row314SeedContraction.parent;omega) cost)
    · exact False.elim (lowrank cp cost)
    · have g : Guard 0 :=by
        intro bad
        rcases bad with a|b|⟨i,w,eq,_⟩
        · norm_num at a
        · norm_num at b
        · change 3*82=278+4^(i+11)*w at eq;omega
      exact False.elim (lowrank (by decide : 0<82) (all 82 (live_of_guard g) rfl (by unfold parent;omega)))
  · exact Or.inl
#print axioms tariff
#print axioms minimum
#print axioms paid_iff
end CollatzConjecture.WalletLeastCommonTariff
