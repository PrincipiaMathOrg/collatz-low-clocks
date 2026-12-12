import Collatz.Community.Ledger.Row314TwoFamilyPrice
import Collatz.Community.Ledger.Row314FootCore

namespace CollatzConjecture.Row314SixWithoutFive
open ThreeHeightSixGateCertificates
open ThreeRow224Price (Live)
open ThreeLowPairRank (Q)
open private Legal LowForm low_at replay from Collatz.Community.Ledger.Row314FootCore
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option exponentiation.threshold 2048

structure Tariff (fee : ℕ → ℕ) : Prop where
  six : ∀ b, b%4608=946 → fee b ≤ 2^600
  other : ∀ b, ¬Row314OwnThreeFourFive.Raised b → b%2304≠2098 → b%4608≠946 → fee b ≤ 2^352

private def capped (g : Form) : ℕ :=
  if Avoids g.constant g.slope 4608 946 then 2^352 else 2^600

private def affordable (f : Form) (g : Gate) : Prop :=
  Safe g.form ∧ g.form.constant%288=82 ∧ g.form.slope%288=0 ∧
  LowForm g.form ∧ Avoids g.form.constant g.form.slope 2304 2098 ∧
  capped g.form * g.form.constant < 2^600*f.constant ∧
  capped g.form * g.form.slope ≤ 2^600*f.slope

private instance (f : Form) (g : Gate) : Decidable (affordable f g) := by
  unfold affordable; infer_instance

def Book (f : Form) (clock : ℕ) (gs : List Gate) : Prop :=
  f.constant%4608=946 ∧ f.slope%4608=0 ∧ Legal f clock gs ∧
  gs.all (fun g => decide (affordable f g))=true

instance (f : Form) (clock : ℕ) (gs : List Gate) : Decidable (Book f clock gs) := by
  unfold Book; infer_instance

theorem leaf {fee : ℕ → ℕ} (tar : Tariff fee) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L ceiling : ℕ} {f : Form} {clock : ℕ}
    {gs : List Gate} (cert : Book f clock gs) (t : ℕ) (live : Live (value f t))
    (large : 2^600≤fee (value f t))
    (below : TriplingAgreementBelowWith (ThreeRow314Price.weight L fee ceiling) P (value f t)) :
    Q P (value f t) := by
  obtain ⟨row,flat,legal,all⟩ := cert
  have src := mod_val f t _ _ row flat
  apply replay inv legal t
  intro g hg
  obtain ⟨safe,cres,sres,lo,noFive,constant,slope⟩ := of_decide_eq_true (List.all_eq_true.mp all g hg)
  have gr := mod_val g.form t _ _ cres sres
  have gl := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr gr)
  have cost : fee (value g.form t) ≤ capped g.form := by
    have small (off : value g.form t%4608≠946) := tar.other _ (low_at lo t) (avoids_at noFive t) off
    by_cases avoid : Avoids g.form.constant g.form.slope 4608 946
    · rw [capped,if_pos avoid]; exact small (avoids_at avoid t)
    rw [capped,if_neg avoid]
    by_cases six : value g.form t%4608=946
    · exact tar.six _ six
    exact (small six).trans (by decide)
  have fits : capped g.form*value g.form t < 2^600*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le constant (Nat.mul_le_mul_right _ slope)
  apply below _ (by omega) (by omega)
  rw [ThreeRow314Price.at_open314 gl gr,ThreeRow314Price.at_open314 live (by omega)]
  exact (Nat.mul_le_mul_right _ cost).trans_lt (fits.trans_le (Nat.mul_le_mul_right _ large))

#print axioms leaf
end CollatzConjecture.Row314SixWithoutFive
