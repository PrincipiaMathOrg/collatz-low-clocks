import Collatz.Community.Ledger.HeightTwoChainKernel

/-! # Dyadic split books for whole classes `q mod 2187` at row-314 height two

Each page `(r, leaves)` partitions the class `q % 2187 = r` of the literal row-314 height-two
caller `HeightTwoLiteralPrice.parent q = 946 + 1152 q` into leaves of period `2187 * 2^m`
(`m ≤ 12`); every leaf is a `HeightTwoChainKernel` chain of ordinary donors priced termwise
below the caller, so `HeightTwoChainKernel.pay` buys `Q P (parent q)` at the original price.
-/

namespace CollatzConjecture.HeightTwoDyadicSweepKernel
open Finset TriplingNineStackedThree EvenCoverActualParent
open IndependentParentFrontier (Q)
open ThreeHeightSixGateCertificates (Leaf value)
open HeightTwoChainKernel (valid source source_at)

/-- `hit page seed P`: one leaf of the page contains the whole cell `q % P = seed`. -/
def hit (page : List Leaf) (seed P : ℕ) : Bool :=
  page.any fun l => decide (l.period ∣ P ∧ seed % l.period = l.seed)

/-- The cell `q % P = seed` is covered by one leaf, or (dyadic split) both of its halves are. -/
def cell (page : List Leaf) : ℕ → ℕ → ℕ → Bool
  | 0, seed, P => hit page seed P
  | fuel + 1, seed, P =>
    hit page seed P || (cell page fuel seed (P * 2) && cell page fuel (seed + P) (P * 2))

theorem hit_sound {page : List Leaf} {seed P : ℕ} (h : hit page seed P = true) {q : ℕ}
    (hq : q % P = seed) : ∃ l ∈ page, q % l.period = l.seed := by
  obtain ⟨l, mem, e⟩ := List.any_eq_true.mp h
  obtain ⟨dv, e⟩ := of_decide_eq_true e
  refine ⟨l, mem, ?_⟩
  calc q % l.period = q % P % l.period := (Nat.mod_mod_of_dvd q dv).symm
    _ = seed % l.period := by rw [hq]
    _ = l.seed := e

theorem cell_sound (page : List Leaf) : ∀ (fuel seed P : ℕ), cell page fuel seed P = true →
    ∀ q, q % P = seed → ∃ l ∈ page, q % l.period = l.seed := by
  intro fuel
  induction fuel with
  | zero =>
    intro seed P h q hq
    have h' : hit page seed P = true := h
    exact hit_sound h' hq
  | succ fuel ih =>
    intro seed P h q hq
    have h' : (hit page seed P ||
        (cell page fuel seed (P * 2) && cell page fuel (seed + P) (P * 2))) = true := h
    rcases Bool.or_eq_true_iff.mp h' with h1 | h2
    · exact hit_sound h1 hq
    · obtain ⟨lo, hi⟩ := Bool.and_eq_true_iff.mp h2
      have split : q % (P * 2) = q % P + P * (q / P % 2) := by rw [Nat.mod_mul]
      rw [hq] at split
      rcases Nat.mod_two_eq_zero_or_one (q / P) with par | par
      · rw [par, Nat.mul_zero, Nat.add_zero] at split
        exact ih seed (P * 2) lo q split
      · rw [par, Nat.mul_one] at split
        exact ih (seed + P) (P * 2) hi q split

/-- A page `(r, leaves)` is good when every leaf is a valid chain and the leaves cover the whole
class `q % 2187 = r` (checked through dyadic splits down to period `2187 * 2^12`). -/
def good (p : ℕ × List Leaf) : Bool :=
  p.2.all (fun l => decide (valid l)) && cell p.2 12 p.1 2187

def acceptsIn (pages : List (ℕ × List Leaf)) (q : ℕ) : Bool :=
  pages.any fun p => decide (q % 2187 = p.1)

theorem leaf_of {pages : List (ℕ × List Leaf)} (ok : pages.all good = true) {q : ℕ}
    (hitq : acceptsIn pages q = true) : ∃ l : Leaf, valid l ∧ q % l.period = l.seed := by
  obtain ⟨p, mem, e⟩ := List.any_eq_true.mp hitq
  have phase : q % 2187 = p.1 := of_decide_eq_true e
  have g : (p.2.all (fun l => decide (valid l)) && cell p.2 12 p.1 2187) = true :=
    List.all_eq_true.mp ok p mem
  obtain ⟨allv, tab⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨l, lmem, e⟩ := cell_sound p.2 12 p.1 2187 tab q phase
  exact ⟨l, of_decide_eq_true (List.all_eq_true.mp allv l lmem), e⟩

/-- Every caller `parent q` whose class `q % 2187` has a good page is bought at the original
price by one `HeightTwoChainKernel` chain. -/
theorem pay_pages {pages : List (ℕ × List Leaf)} (ok : pages.all good = true)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {q : ℕ}
    (hitq : acceptsIn pages q = true)
    (below : TriplingAgreementBelowWith W P (HeightTwoLiteralPrice.parent q)) :
    Q P (HeightTwoLiteralPrice.parent q) := by
  obtain ⟨l, v, phase⟩ := leaf_of ok hitq
  have addr : HeightTwoLiteralPrice.parent q = value (source l) (q / l.period) := by
    rw [source_at]
    have h := Nat.mod_add_div q l.period
    rw [phase] at h
    rw [h]
  rw [addr] at below ⊢
  exact HeightTwoChainKernel.pay v (q / l.period) inv below

#print axioms cell_sound
#print axioms pay_pages
end CollatzConjecture.HeightTwoDyadicSweepKernel
