import Collatz.Community.Ledger.WalletProtectedMinimum
import Mathlib.Data.Nat.Factorial.Basic
namespace CollatzConjecture.WalletProtectedSequence
open WalletProtectedMinimum (not_raised physical)
open Row314TariffBottom (Protected)
open Row314CommonRank (Guard parent Paid)
open OriginalPaidRayResidual (Merged)
open private price_pos from Collatz.Community.Ledger.Row314CompSixCuts
open private live_of_guard from Collatz.Community.Ledger.Row314CommonRank

def low (n b : ℕ) : Prop := 0<b ∧ b≤n ∧ ¬Row314OwnThreeFourFive.Raised b
instance (n b : ℕ) : Decidable (low n b) :=by unfold low;infer_instance

def fee (n b : ℕ) := if low n b then n.factorial/b else (n.factorial+1)*Row314CompSixRank.price b
abbrev scale (n : ℕ) := n.factorial+1

theorem positive (n b : ℕ) : 0<fee n b :=by
  unfold fee;split
  · rename_i yes
    exact Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n) (Nat.dvd_factorial yes.1 yes.2.1)) yes.1
  · exact Nat.mul_pos (Nat.succ_pos _) (price_pos _)

theorem tariff (n : ℕ) : Protected (scale n) (fee n) :=by
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · intro b;unfold fee;split
    · exact ((Nat.div_le_self ..).trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right _ (price_pos _))
    · rfl
  · intro b raised
    have no : ¬low n b :=fun h=>h.2.2 raised
    simp [fee,no,scale]

theorem at_owner {h n : ℕ} (L : ℕ) (guard : Guard h) (branch : h%8=7) (ex : h%32768≠20871)
    (within : parent h≤n) : Row314TariffBottom.weight (scale n) (fee n) L (parent h)=n.factorial :=by
  have pp : 0<parent h :=by unfold parent;omega
  have yes : low n (parent h) := ⟨pp,within,not_raised branch ex⟩
  rw [Row314TariffBottom.weight,ThreeRow314Price.at_open314 (live_of_guard guard) (by unfold parent;omega),fee,if_pos yes]
  exact Nat.div_mul_cancel (Nat.dvd_factorial pp within)

theorem minimum {L b : ℕ} (n : ℕ) (lp : 0<L) (bp : 0<b) :
    n.factorial≤Row314TariffBottom.weight (scale n) (fee n) L b :=by
  classical
  by_cases live : ThreeRow224Price.Live b ∧ b%288=82
  · rw [Row314TariffBottom.weight,ThreeRow314Price.at_open314 live.1 live.2,fee]
    split
    · rename_i yes
      exact (Nat.div_mul_cancel (Nat.dvd_factorial bp yes.2.1)).ge
    · exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (price_pos _)).trans (Nat.le_mul_of_pos_right _ bp))
  · rw [Row314TariffBottom.weight,ThreeRow314Price.at_protected live]
    have cp : 0<Row314CompSixRank.ceiling :=by decide
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ cp).trans (Nat.le_mul_of_pos_right _ (physical lp bp)))

theorem paid_iff {L n h : ℕ} (lp : 0<L) (guard : Guard h) (branch : h%8=7) (ex : h%32768≠20871)
    (within : parent h≤n) : Paid (Row314TariffBottom.weight (scale n) (fee n) L) h ↔ Merged (parent h) :=by
  let W:=Row314TariffBottom.weight (scale n) (fee n) L
  have lowrank {c : ℕ} (cp : 0<c) : ¬W c < W (parent h) :=by
    change ¬_ < Row314TariffBottom.weight (scale n) (fee n) L (parent h)
    rw [at_owner L guard branch ex within];exact Nat.not_lt_of_ge (minimum n lp cp)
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
#print axioms paid_iff
end CollatzConjecture.WalletProtectedSequence
