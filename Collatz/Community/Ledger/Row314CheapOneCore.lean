import Collatz.Community.Ledger.Row314FootCore

namespace CollatzConjecture.Row314CheapOne
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootRank (weight low)
open private Legal replay LowForm low_at from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

private def Ticket (f : Form) (g : Gate) : Prop :=
  Safe g.form ∧ g.form.constant%2304=2098 ∧ g.form.slope%2304=0 ∧ LowForm g.form ∧
  g.form.constant < low*f.constant ∧ g.form.slope ≤ low*f.slope
private instance (f : Form) (g : Gate) : Decidable (Ticket f g) := by unfold Ticket; infer_instance

def Book (f : Form) (clock : ℕ) (gs : List Gate) : Prop :=
  (f.constant%576=82 ∧ f.slope%576=0) ∧ Legal f clock gs ∧ gs.all (fun g => decide (Ticket f g))=true
instance (f : Form) (clock : ℕ) (gs : List Gate) : Decidable (Book f clock gs) := by unfold Book; infer_instance

private theorem floor_price (G : ℕ → ℕ) {b : ℕ} (one : b%576=82) : low ≤ Row314FootRank.price G b := by
  classical
  have shield : ¬Row314OwnThreeFourFive.Raised b := by unfold Row314OwnThreeFourFive.Raised; omega
  simp only [Row314FootRank.price,if_neg shield,if_neg (show b%4608≠946 by omega),if_pos one]
  split
  · exact Nat.le_refl _
  · exact (by decide : low ≤ low*Row314CompSixRank.scale).trans (Row314FootRank.factor_ge _)

theorem cheap_leaf {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock : ℕ} {gs : List Gate} (book : Book f clock gs) (t : ℕ)
    (live : Live (value f t)) (below : TriplingAgreementBelowWith (weight G L) P (value f t)) : Q P (value f t) := by
  obtain ⟨⟨own,stride⟩,legal,allowed⟩ := book
  have br := mod_val f t _ _ own stride
  apply replay inv legal t
  intro g hg
  obtain ⟨safe,comp,flat,lo,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
  have gc := mod_val g.form t _ _ comp flat
  have gr : value g.form t%288=82 := by omega
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have paid : Row314FootRank.price G (value g.form t)=1 := by
    simp [Row314FootRank.price,low_at lo t,show value g.form t%4608 ≠ 946 by omega,
      show value g.form t%576 ≠ 82 by omega]
  have size : value g.form t < low*value f t := by
    unfold value
    rw [Nat.mul_add,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  rw [weight,ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega),paid,Nat.one_mul]
  exact size.trans_le (Nat.mul_le_mul_right _ (floor_price G br))

#print axioms cheap_leaf
end CollatzConjecture.Row314CheapOne
