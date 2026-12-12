import Collatz.Community.Ledger.Row314FootCallerCheapCatalog
import Collatz.Community.Ledger.Row314FlexiblePrice

namespace CollatzConjecture.Row314CheapFlex
open Row314FootCallerCheap (Called Paired)
open Row314JointCheap
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootRank (low)
open Row314StratifiedPrice (weight)
open private Legal replay low_at from Collatz.Community.Ledger.Row314FootCore
open private floor_price from Collatz.Community.Ledger.Row314CheapOneCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

structure Menu (W : ℕ → ℕ) : Prop where
  buy : ∀ b c, b%576=82 → Live b → Called c → Live c → c%2304=2098 → ¬Row314OwnThreeFourFive.Raised c →
    c<low*b → W c<W b

theorem joint_leaf {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (menu : Menu W)
    {f : Form} {clock : ℕ} {gs : List Gate} (known : Paired f gs) (book : Row314CheapOne.Book f clock gs) (t : ℕ)
    (foot : Row314FootRank.Foot (value f t)) (live : Live (value f t)) (below : TriplingAgreementBelowWith W P (value f t)) : Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,legal,allowed⟩ := book
  have br := mod_val f t _ _ own stride
  apply replay inv legal t
  intro g hg
  obtain ⟨safe,comp,flat,lo,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
  have gc := mod_val g.form t _ _ comp flat
  have gr : value g.form t%288=82 := by omega
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have size : value g.form t < low*value f t := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  exact below _ (by omega) (by omega) (menu.buy _ _ br live ⟨f,gs,known,g,hg,t,foot,rfl⟩ gl gc (low_at lo t) size)

theorem flexible_menu {S A X : ℕ → Prop} (G : ℕ → ℕ) (L : ℕ) (shield : ∀ b, Called b → A b) :
    Menu (Row314FlexiblePrice.weight S A X G L) := by
  constructor
  intro b c own liveB hit liveC gc safe smaller
  have source : low ≤ Row314FlexiblePrice.price S A X G b := by
    classical
    by_cases h : S b
    · exact (Row314FlexiblePrice.at_low G own h).ge
    rw [Row314FlexiblePrice.at_grade G own h]
    exact (Nat.le_mul_of_pos_right low (by decide : 0<Row314CompSixRank.scale)).trans (Row314FootRank.factor_ge _)
  rw [Row314FlexiblePrice.weight,Row314TariffBottom.weight,ThreeRow314Price.at_open314 liveC (by omega),ThreeRow314Price.at_open314 liveB (by omega),
    Row314FlexiblePrice.at_not_one G (by omega),Row314StratifiedPrice.of_A G gc safe (shield _ hit),Nat.one_mul]
  exact smaller.trans_le (Nat.mul_le_mul_right _ source)
#print axioms joint_leaf
end CollatzConjecture.Row314CheapFlex
