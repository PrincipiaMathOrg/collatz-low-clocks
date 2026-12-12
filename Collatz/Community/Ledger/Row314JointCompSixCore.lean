import Collatz.Community.Ledger.Row314JointPrice

namespace CollatzConjecture.Row314JointPrice
open ThreeLowPairRank (Q)
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open private Allowed lower upperPrice lower_ok upper_ok live from Collatz.Community.Ledger.Row314CompSixCore
open private replay low_at comp6price donorprice from Collatz.Community.Ledger.Row314FootCore
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 40000
set_option exponentiation.threshold 2048
theorem c6leaf {E : ℕ → Prop} {G : ℕ → ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ}
    {f : Form} {clock : ℕ} {gs : List Gate} (known : Row314FootRank.CompanionBook gs) (ok : Row314FootRank.Book f clock gs) (t : ℕ)
    (sourceLive : Live (value f t)) (below : TriplingAgreementBelowWith (weight E G L) P (value f t)) : Q P (value f t) := by
  obtain ⟨rf,six,prec,allowed,links⟩ := ok
  have pos : 0<f.constant := by have := rf.1; omega
  have basic : gs.all (fun g => decide (0<g.form.constant ∧ 2^g.clocks∣g.form.slope))=true := by
    apply List.all_eq_true.mpr
    intro g hg
    obtain ⟨⟨rg,j,_,_⟩,_⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
    exact decide_eq_true (And.intro (by have := rg.2.1; omega) j)
  apply replay inv (f:=f) (clock:=clock) (gs:=gs) ⟨pos,prec,basic,links⟩ t
  intro g hg
  obtain ⟨⟨rg,j,small,slope⟩,lo⟩ := of_decide_eq_true (List.all_eq_true.mp allowed g hg)
  obtain ⟨cl,cr⟩ := live rg t
  have br := mod_val f t _ _ rf.1 rf.2
  have b6 := mod_val f t _ _ six.1 six.2
  have size : upperPrice g.form * value g.form t < lower f * value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  have old : Row314CompSixRank.price (value g.form t)*value g.form t <
      Row314CompSixRank.price (value f t)*value f t :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (upper_ok _ _)) (lt_of_lt_of_le size (Nat.mul_le_mul_right _ (lower_ok _ _)))
  apply below _ (by omega) (by omega)
  rw [weight,ThreeRow314Price.at_open314 cl cr,ThreeRow314Price.at_open314 sourceLive br,at_noncomp5 G (by omega : value f t%2304≠2098),comp6price G b6,Nat.mul_assoc]
  rw [at_keep G (keep_of_foot (Row314FootRank.in_foot known hg t))]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (donorprice G (low_at lo t) (Row314FootRank.in_foot known hg t)))
    (by rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left old (by decide : 0<Row314FootRank.low))
#print axioms c6leaf
end CollatzConjecture.Row314JointPrice
