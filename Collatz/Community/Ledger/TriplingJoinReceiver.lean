import Collatz.Community.Ledger.TriplingAffinePriceBank

namespace CollatzConjecture.TriplingJoinReceiver
open TriplingAffinePriceBank TriplingAffineRoute
open private walk walk_label from Collatz.Ledger.TriplingIntervalRoute
open private labels from Collatz.Community.Ledger.TriplingDyadicRankInterval

private def afford (r : Rule) (b c : Form) :=
  r.permit c && decide (r.fee c*c.1 < b.1 ∧ r.fee c*c.2 ≤ b.2)

/-- The join branch of TriplingAffinePairRoute.accepts (manifest 73). -/
def acceptsJoin (r : Rule) (l u : List ℕ) (b x y : Form) : Bool :=
  match walk (afford r b) x l, walk (afford r b) y u with
  | some a, some c => decide (a=c)
  | _, _ => false

theorem join_sound {P : ℕ → Prop} {V : ℕ → ℕ} {r : Rule}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (prices : Prices r V) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (l u : List ℕ) (b x y : Form) (k : ℕ) (budget : value b k ≤ V B)
    (pass : acceptsJoin r l u b x y=true) : P (value x k) ↔ P (value y k) := by
  have gate (c : Form) (p : 0<value c k) (adm : value c k%9=1) (ok : afford r b c=true) :
      P (value c k) ↔ P (9*value c k-1) := by
    obtain ⟨allowed, price⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨start, slope⟩ := of_decide_eq_true price
    have bound : r.fee c * value c k < value b k := by
      simpa only [value,Nat.mul_add,Nat.mul_assoc] using
        Nat.add_lt_add_of_lt_of_le start (Nat.mul_le_mul_right k slope)
    exact below _ p adm ((prices c k allowed).trans_lt (bound.trans_le budget))
  cases hl : walk (afford r b) x l with
  | none => simp [acceptsJoin,hl] at pass
  | some a =>
    cases hu : walk (afford r b) y u with
    | none => simp [acceptsJoin,hl,hu] at pass
    | some c =>
      have eq : a=c := by simpa [acceptsJoin,hl,hu] using pass
      subst c
      exact (walk_label hp gate l x a hl).trans (walk_label hp gate u y a hu).symm

/-- Each of the nine positive small inputs has an explicit shortcut path to one. -/
theorem small_paths : ∀ n : Fin 10, 0 < n.val →
    (shortcutStep^[([0,0,1,5,2,4,6,11,3,13] : List ℕ).getD n.val 0]) n.val = 1 := by decide

theorem pay38_of_receiver36 {P : ℕ → Prop} {V : ℕ → ℕ} {B : ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n))
    (receiver : ∀ n, 0<n → 36*n+19 ≤ V B → (P n ↔ P 1))
    (n : ℕ) (pos : 0<n) (fee : 38*n < V B) : P n ↔ P 1 := by
  by_cases h : n < 10
  · exact labels hp (small_paths ⟨n,h⟩ pos)
  · exact receiver n pos (by omega)
end CollatzConjecture.TriplingJoinReceiver
