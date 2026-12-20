-- Community port of Collatz/Ledger/Row314FundedBasin.lean (core file by anton): only `Collatz.Ledger` imports switched to their Community copies.
import Collatz.Community.Ledger.Row314BudgetBasin
import Collatz.Community.Ledger.TriplingReceiverUnionGraph

namespace CollatzConjecture.Row314FundedBasin

open Row314SmallerTransfers (Meets)
open Row314CertifiedBudgetRank (Supports)
open ThreeLowPairRank (Q)
open TriplingReceiverUnionGraph (Edge BelowOn)
open Relation

/-- Index zero supplies the absolute budget. Every permissible helper is positive. -/
private def price (W : ℕ → ℕ) (B n : ℕ) := if n=0 then B else W n
def Path (W : ℕ → ℕ) (B x y : ℕ) : Prop :=
  EqvGen (Edge (price W B) 0 (fun _ => True)) x y

theorem label {W : ℕ → ℕ} {B x y : ℕ} {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (below : ∀ c, 0<c → c%9=1 → W c<B → Q P c) (path : Path W B x y) : P x ↔ P y := by
  apply TriplingReceiverUnionGraph.label_of_eqvGen inv _ path
  intro c _ cp cu lt
  exact below c cp cu (by simpa [price,cp.ne'] using lt)

theorem supports_iff_path (W : ℕ → ℕ) (x B : ℕ) : Supports W x B ↔ Path W B x (9*x-1) := by
  constructor
  · intro proof
    let E := Edge (price W B) 0 (fun _ => True)
    have move {a b : ℕ} (edge : E a b) : EqvGen E x a ↔ EqvGen E x b := by
      have go := EqvGen.rel _ _ edge
      exact ⟨fun p => EqvGen.trans _ _ _ p go,fun p => EqvGen.trans _ _ _ p (EqvGen.symm _ _ go)⟩
    apply (proof (EqvGen E x) (fun n => move (Or.inl rfl)) ?_).mp (EqvGen.refl x)
    intro c cp cu lt
    exact move (Or.inr ⟨trivial,cp,cu,by simpa [price,cp.ne'] using lt,rfl⟩)
  · intro path P inv below
    exact label inv below path

theorem of_meets {W : ℕ → ℕ} {B x y : ℕ} (meet : Meets x y) : Path W B x y := by
  have raw := (TriplingReceiverUnionGraph.eqvGen_iff_meet shortcutStep x y).mpr meet
  clear meet
  induction raw with
  | rel a b e => exact EqvGen.rel _ _ (.inl e)
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact EqvGen.symm _ _ ih
  | trans a b c _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2

/-- The two paths may cross any number of previously paid doors on their
    way to different small endpoints, all paid by the one absolute budget. -/
def Covered (W : ℕ → ℕ) (x B : ℕ) : Prop :=
  ∃ a b, Path W B x a ∧ Path W B (9*x-1) b ∧ 0<a ∧ 0<b ∧
    2^4096*(196609*max a b)≤B

theorem of_inside {W : ℕ → ℕ} {x B : ℕ} (inside : Row314BudgetBasin.Inside x B) :
    Covered W x B := by
  obtain ⟨a,b,lo,hi,ap,bp,fit⟩ := inside
  exact ⟨a,b,of_meets lo,of_meets hi,ap,bp,fit⟩

theorem support {W : ℕ → ℕ} {x B : ℕ} (fee : ∀ c, W c≤2^4096*c)
    (hit : Covered W x B) : Supports W x B := by
  obtain ⟨a,b,lo,hi,ap,bp,room⟩ := hit
  intro P inv below
  have bridge := Row314GlobalLinearPrice.compare inv (fun k => fee (10+288*k))
    (Nat.two_pow_pos _) room below ap (le_max_left a b) bp (le_max_right a b)
  exact (label inv below lo).trans (bridge.trans (label inv below hi).symm)

theorem misses_interval {W : ℕ → ℕ} {x B N : ℕ} (fail : ¬Covered W x B)
    (room : 2^4096*(196609*N)≤B) : (∀ a, 0<a → a≤N → ¬Path W B x a) ∨
      (∀ b, 0<b → b≤N → ¬Path W B (9*x-1) b) := by
  classical
  by_cases left : ∃ a, 0<a ∧ a≤N ∧ Path W B x a
  · obtain ⟨a,ap,an,lo⟩ := left
    exact Or.inr (fun b bp bn hi => fail ⟨a,b,lo,hi,ap,bp,
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (max_le an bn))).trans room⟩)
  exact Or.inl (fun a ap le hit => left ⟨a,ap,le,hit⟩)

#print axioms supports_iff_path
#print axioms of_inside
#print axioms support
#print axioms misses_interval
end CollatzConjecture.Row314FundedBasin
