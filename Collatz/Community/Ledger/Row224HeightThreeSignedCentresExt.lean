import Collatz.Community.Ledger.Row224HeightThreeSignedTransfer

/-! # Nine further signed centres for the height-three fibre (part lean-0c9e596a37e7)

Extends `Row224HeightThreeSignedTransfer.centres` (78 centres) by nine centres with `e ≤ 4`
(depths 27–32 of the signed-centre extension). Each new receipt satisfies `Receipt.Valid`
(kernel computation), so `current_paid`/`original_paid` apply to it. With the old branch, the
extended list covers 516 of the 729 cofactor classes (previously 501). `Remaining'` is the
correspondingly smaller callback, and `open_steps_iff_remaining'` keeps the exact equivalence with
the two open steps. -/

namespace CollatzConjecture.Row224HeightThreeSignedCentresExt
open Row224HeightThreeSignedTransfer
open ThreeLowPairRank (Q)
open CollatzSingleHeightReduction (SingleHeight weight)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxHeartbeats 1200000

/-- The nine new centres `(magnitude, depth, residue, clock)`. -/
def newCentres : List Centre := [
  ⟨21676, 2, 68, 57⟩, ⟨29252, 3, 134, 58⟩, ⟨29444, 3, 146, 58⟩, ⟨391948, 4, 277, 60⟩,
  ⟨393100, 4, 295, 60⟩, ⟨117772, 4, 367, 60⟩, ⟨389132, 4, 395, 60⟩, ⟨261772, 4, 430, 60⟩,
  ⟨194572, 4, 461, 59⟩]

theorem newCentres_valid : newCentres.all (fun c => decide c.receipt.Valid) = true := by
  decide +kernel

/-- The extended centre list. -/
def centres' : List Centre := centres ++ newCentres

theorem centres'_length : centres'.length = 87 := by decide

theorem valid' {c : Centre} (h : c ∈ centres') : c.receipt.Valid := by
  rcases List.mem_append.mp h with h | h
  · exact Centre.valid h
  · exact of_decide_eq_true (List.all_eq_true.mp newCentres_valid c h)

def covered' (t : ℕ) : Bool := old.matches t || centres'.any (fun c => c.receipt.matches t)

theorem covered_le (t : ℕ) (h : covered t = true) : covered' t = true := by
  unfold covered at h
  unfold covered'
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Bool.or_eq_true_iff.mpr (Or.inl h)
  · obtain ⟨c, mem, hit⟩ := List.any_eq_true.mp h
    exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
      ⟨c, List.mem_append_left _ mem, hit⟩))

/-- 516 of the 729 cofactor classes are covered (previously 501). -/
theorem cofactor_count' :
    ((List.range 729).filter (fun y => covered' (2^45 * (y + 1) - 2))).length = 516 := by
  decide +kernel

theorem covered_pay_of' {P : ℕ → Prop} {W : ℕ → ℕ}
    (payReceipt : ∀ {r : Receipt}, r.Valid → ∀ u,
      TriplingAgreementBelowWith W P (caller (r.seed + r.period * u)) →
        Q P (caller (r.seed + r.period * u)))
    (t : ℕ) (hit : covered' t = true)
    (below : TriplingAgreementBelowWith W P (caller t)) : Q P (caller t) := by
  have pay {r : Receipt} (valid : r.Valid) (hr : t % r.period = r.seed) : Q P (caller t) := by
    have eq : r.seed + r.period * (t / r.period) = t := by
      rw [← hr, Nat.mod_add_div]
    rw [← eq] at below ⊢
    exact payReceipt valid _ below
  rcases Bool.or_eq_true_iff.mp hit with h | h
  · exact pay old_valid (of_decide_eq_true h)
  · obtain ⟨c, mem, matchHit⟩ := List.any_eq_true.mp h
    exact pay (valid' mem) (of_decide_eq_true matchHit)

theorem original_covered_paid' {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t : ℕ) (hit : covered' t = true)
    (below : TriplingAgreementBelowWith EvenCoverActualParent.W P (caller t)) :
    Q P (caller t) :=
  covered_pay_of' (fun valid u below => original_paid inv valid u below) t hit below

/-- The remaining callback after the extended certificate. -/
def Remaining' (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ t, covered' t = false → TriplingAgreementBelowWith (weight L) P (caller t) → Q P (caller t)

theorem single_height_iff_remaining' {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) : SingleHeight L P ↔ Remaining' L P := by
  constructor
  · intro all t _ below
    exact all t below
  · intro remaining t below
    change Q P (caller t)
    cases hit : covered' t with
    | false => exact remaining t hit below
    | true => exact covered_pay_of' (fun valid u below => current_paid inv valid L u below) t hit below

theorem open_steps_iff_remaining' {L : ℕ} (big : 2^31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining' L ReachesOne :=
  (CollatzSingleHeightReduction.open_steps_iff_single_height big).trans
    (single_height_iff_remaining' invariant L)

#print axioms cofactor_count'
#print axioms original_covered_paid'
#print axioms open_steps_iff_remaining'

end CollatzConjecture.Row224HeightThreeSignedCentresExt
