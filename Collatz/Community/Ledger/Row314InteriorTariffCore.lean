import Collatz.Community.Ledger.Row314JointInteriorCore

namespace CollatzConjecture.Row314InteriorTariff
open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open ThreeHeightSixGateCertificates
open Row314FootInterior (Receipt)
open Row314JointInterior (Donors PathData)
open Row314FootRank (Foot low)
open private Legal replay low_at from Collatz.Community.Ledger.Row314FootCore
open private Supports supported cap from Collatz.Community.Ledger.Row314FootInterior
open private mod_val avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private found from Collatz.Community.Ledger.Row314JointInteriorCore

def Caller (b : ℕ) : Prop := b%82944=28882 ∨ b%147456=51346
structure Menu (W : ℕ → ℕ) : Prop where
  smaller_one : ∀ b c, Caller b → Live b → Live c → Donors c → Foot c → c%82944=28882 → c<b → W c<W b
  bounded_other : ∀ b c, Caller b → Live b → Live c → Donors c → c%288=82 →
      ¬Row314OwnThreeFourFive.Raised c → c%4608≠946 → c%576≠82 → c<low*b → W c<W b

private def Shape (f : Form) (rs : List Receipt) : Prop :=
  ((f.constant%82944=28882 ∧ f.slope%82944=0) ∨ (f.constant%147456=51346 ∧ f.slope%147456=0)) ∧
  rs.all (fun r => decide (Avoids r.gate.form.constant r.gate.form.slope 576 82 ∨ Supports ⟨28882,82944⟩ r.gate.form))=true
private instance (f : Form) (rs : List Receipt) : Decidable (Shape f rs) := by unfold Shape; infer_instance
set_option maxRecDepth 40000
set_option exponentiation.threshold 2048
theorem leaf {W : ℕ → ℕ} (menu : Menu W) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {f : Form} {clock : ℕ} {rs : List Receipt} (tag : PathData rs) (check : Row314FootInterior.Book f clock rs)
    (shape : Shape f rs) (t : ℕ) (live : Live (value f t))
    (below : TriplingAgreementBelowWith W P (value f t)) : Q P (value f t) := by
  obtain ⟨⟨row,flat⟩,legal,good⟩ := check
  obtain ⟨src,control⟩ := shape
  have source : Caller (value f t) := by
    rcases src with a|a
    · exact Or.inl (mod_val f t _ _ a.1 a.2)
    · exact Or.inr (mod_val f t _ _ a.1 a.2)
  apply replay inv legal t
  intro k hk
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
  obtain ⟨safe,gr,gflat,glo,six,witness,small,slope⟩ := of_decide_eq_true (List.all_eq_true.mp good r hr)
  have row_g := mod_val r.gate.form t _ _ gr gflat
  have act := ThreeRow224Price.live_of_cheap (safe_at safe t).1 (Or.inr row_g)
  have reg := found tag hr t
  have good_shape := of_decide_eq_true (List.all_eq_true.mp control r hr)
  have size : cap r*value r.gate.form t < low*value f t := by
    unfold value
    rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc,←Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le small (Nat.mul_le_mul_right t slope)
  apply below _ (by omega) (by omega)
  by_cases own : value r.gate.form t%576=82
  · have yes := good_shape.resolve_left (fun disjoint => avoids_at disjoint t own)
    have q50 := supported yes gflat t own
    cases h : r.witness with
    | none =>
      rw [h] at witness
      exact (avoids_at witness t own).elim
    | some s =>
      rw [h] at witness
      have onFoot := s.applies _ (supported witness gflat t own)
      have eq : cap r=low := by simp [cap,h]
      rw [eq] at size
      exact menu.smaller_one _ _ source live act reg onFoot (by simpa using q50)
        (by by_contra! fail; exact (not_lt_of_ge (Nat.mul_le_mul_left low fail)) size)
  · have one : 0<cap r := by unfold cap; split <;> decide
    exact menu.bounded_other _ _ source live act reg row_g (low_at glo t) (avoids_at six t) own
      ((Nat.le_mul_of_pos_left _ one).trans_lt size)
#print axioms leaf
end CollatzConjecture.Row314InteriorTariff
