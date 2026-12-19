import Collatz.Community.Ledger.Axis36ReturnPrice

/- The b729_521 source uses a single ticket throughout w=35+64v.
   This supplies all three Axis36OddGate helper labels under the original
   induction and unmarked-buyer premises. No exclusion of marks is assumed
   for the helpers. Source observation by kolpakovalexander and Chat 4. -/
namespace CollatzConjecture.Axis36GateHelpers
open Axis36OddGate
open Axis36ReturnPrice (buyer buyer_mod Matching row)
open Axis36ShortReturn (Unmarked cheaper Lane index)
open Row314TwoFamilyIndependentFootprints (Shield CheapSix)
open ThreeHeightSixGateCertificates (Gate value)
open Row314FootRank (b729_521)
open Row314IndependentOwnOne (replace729_713)
open Row314CrossedFloorBatchCriterion (weight)
open Row314CommonRank (Below)
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 2048

def source (v : ℕ) := 5760946+3359232*(35+64*v)

theorem ticket (v : ℕ) : CheapSix (source v) := by
  left
  refine ⟨by unfold source; omega, replace729_713, .breplace729_713, _,
    List.getElem_mem (l:=replace729_713) (n:=0) (by decide), 29+54*v, ?_⟩
  change source v=7876018+3981312*(29+54*v)
  unfold source
  omega

/-- This applies to any gate on this source whose value is on row 82. -/
theorem from_source {v c : ℕ} {g : Gate} (member : g ∈ b729_521)
    (eqn : c=value g.form (35+64*v)) (one : c%576=82) : Shield c := by
  have old : Row314RebookCompSix.LegacyH1 c := by
    refine ⟨one,b729_521,.of729_521,?_,g,member,?_⟩
    · intro same
      have head := congrArg List.head? same
      change some (33145618834 : ℕ) = some 198802 at head
      exact (by decide : some (33145618834 : ℕ) ≠ some 198802) head
    · rw [eqn]
      exact Nat.add_mul_mod_self_left _ _ _
  have edge : Row314CarrySix.Edge (source v) c :=
    ⟨⟨5760946,3359232⟩,b729_521,.b729_521,g,member,35+64*v,rfl,eqn⟩
  exact Row314CarrySixShield.Shield.seed
    (Row314RebookedFootprints.Shield.seed (.inl old)) (.inr ⟨source v,ticket v,edge⟩)

theorem protected_buyer (v : ℕ) : Shield (buyer v) :=
  from_source (v:=v) (List.getElem_mem (l:=b729_521) (n:=4) (by decide))
    rfl (buyer_mod v)

variable {P : ℕ → Prop}

/-- No auxiliary label or Shield premises remain. -/
theorem helpers {v : ℕ} (ub : Unmarked (buyer v))
    (below : Below weight P (buyer v)) : Helpers P (35+64*v) := by
  have useGate (c : ℕ) {g : Gate} (mem : g ∈ b729_521)
      (eqn : c=value g.form (35+64*v)) (one : c%576=82) (lt : c<buyer v) :
      Agree P c :=
    below c (by omega) (by omega)
      (cheaper one (buyer_mod v) (from_source (v:=v) mem eqn one) ub lt)
  constructor
  · exact useGate (8848812754+5159780352*(35+64*v))
      (List.getElem_mem (l:=b729_521) (n:=3) (by decide)) rfl (by omega)
      (by unfold buyer B; omega)
  · exact useGate (6991654546+4076863488*(35+64*v))
      (List.getElem_mem (l:=b729_521) (n:=5) (by decide)) rfl (by omega)
      (by unfold buyer B; omega)
  · exact useGate (55933236370+32614907904*(35+64*v))
      (List.getElem_mem (l:=b729_521) (n:=6) (by decide)) rfl (by omega)
      (by unfold buyer B; omega)

theorem reduce {v : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (ub : Unmarked (buyer v)) (below : Below weight P (buyer v)) :
    Agree P (buyer v) ↔ (P (N v) ↔ P (9*N v+2)) :=
  gate35 inv v (helpers ub below)

theorem compare {c v : ℕ} (rowC : c%576=82) (ub : Unmarked (buyer v))
    (range : buyer v ≤ 2^98*c) :
    weight c < weight (buyer v) ↔ (Shield c ∧ c < buyer v) ∨
      (Axis36ReturnPrice.Marked c ∧ c < Row314CostedPointed.K*2^30*buyer v) :=
  Axis36ReturnPrice.price_iff rowC (buyer_mod v) (protected_buyer v) ub range

theorem meet {c v : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (ub : Unmarked (buyer v)) (below : Below weight P (buyer v)) (hit : Matching v c)
    (hc : c%576=82) (lt : c < buyer v) (flag : Shield c ∨ Axis36ReturnPrice.Marked c) :
    Agree P (buyer v) :=
  Axis36ReturnPrice.buy inv (helpers ub below) ub below hit hc lt flag

theorem nine {t : ℕ} (inv : ∀ n, P n ↔ P (shortcutStep n)) (h : Lane t)
    (ub : Unmarked (buyer (index t))) (below : Below weight P (buyer (index t))) :
    Agree P (buyer (index t)) :=
  Axis36ShortReturn.pay_nine inv h (helpers ub below) ub below

theorem third_ray (t : ℕ) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (ub : Unmarked (buyer (row t))) (below : Below weight P (buyer (row t))) :
    Agree P (buyer (row t)) :=
  Axis36ReturnPrice.pay_ray3 t inv (helpers ub below) ub below

#print axioms ticket
#print axioms protected_buyer
#print axioms helpers
#print axioms reduce
#print axioms compare
#print axioms meet
#print axioms nine
#print axioms third_ray
end CollatzConjecture.Axis36GateHelpers
