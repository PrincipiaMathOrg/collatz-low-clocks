import Collatz.Community.Ledger.Row314D7Rank
import Collatz.Community.Ledger.Row314ShieldFloorDiscount

/-!
# Exact affordability on both callbacks of the row 7 successor

All 46 checked TwoHelperBook paths have helpers on the height-one phase
with helper < buyer < 2048 * helper. On a nonspecial tight caller, the fee
is 1 or between 2^30 and 2^65. A helper costs 2^30 per unit in Splus and at
least 2^96 otherwise. Thus the exact condition for this particular path is
a non-unit caller with both helpers in Splus. It is independent of L and
uses the enlarged Shield from @ryansandford's Row314D7Shield. No conclusion
about paths outside the book is intended.
-/
set_option maxHeartbeats 15000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

namespace CollatzConjecture.Row314D7Book

open TwoHelperBook (B D E row)
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem book_bounds (v : Fin 46) (t : ℕ) :
    (D v t % 576 = 82 ∧ D v t < B v t ∧ B v t < 2048 * D v t) ∧
    (E v t % 576 = 82 ∧ E v t < B v t ∧ B v t < 2048 * E v t) := by
  obtain ⟨dPhase, dFlat, ePhase, eFlat, dLt, dsLe, eLt, esLe, bdLt, bdsLe,
      beLt, besLe⟩ := (by decide +kernel : ∀ i : Fin 46, let r := row i
    r.d % 576 = 82 ∧ r.ds % 576 = 0 ∧ r.e % 576 = 82 ∧ r.es % 576 = 0 ∧
    r.d < r.b ∧ r.ds ≤ r.bs ∧ r.e < r.b ∧ r.es ≤ r.bs ∧
    r.b < 2048 * r.d ∧ r.bs ≤ 2048 * r.ds ∧
    r.b < 2048 * r.e ∧ r.bs ≤ 2048 * r.es) v
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · exact mod_val ⟨(row v).d, (row v).ds⟩ t 576 82 dPhase dFlat
  · exact (TwoHelperPath.affine_lt_iff _ _ _ _).2 ⟨dLt, dsLe⟩ t
  · unfold B D
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact (TwoHelperPath.affine_lt_iff _ _ _ _).2 ⟨bdLt, bdsLe⟩ t
  · exact mod_val ⟨(row v).e, (row v).es⟩ t 576 82 ePhase eFlat
  · exact (TwoHelperPath.affine_lt_iff _ _ _ _).2 ⟨eLt, esLe⟩ t
  · unfold B E
    rw [Nat.mul_add, ← Nat.mul_assoc]
    exact (TwoHelperPath.affine_lt_iff _ _ _ _).2 ⟨beLt, besLe⟩ t

end CollatzConjecture.Row314D7Book

namespace CollatzConjecture.Row314D7Book

open Row314TariffBottom (Tight parent)
open Row314D7Shield (Splus Added)
open Row314ShieldFloor (Kept')
open Row314LocalizedFootprints (LowDonors)
open Row314StratifiedPrice (Floor)
open Row314MiddleFootprints (Allowed)
open Row314OwnOneFullGradeTable (grade)
open Row314TwoFamilyIndependentFootprints (Donors)

set_option maxRecDepth 15000
set_option exponentiation.threshold 2048

def Budget (h : ℕ) : Prop := h % 2 = 0 ∨ ¬Floor LowDonors (parent h)

/-- The caller is charged the low Shield fee or a companion-five Floor or Middle fee. -/
theorem caller_price {h : ℕ} (tight : Tight Splus Kept' h) (sp : h % 32768 ≠ 20871)
    (L : ℕ) :
    (Budget h →
      2^30 * parent h ≤ Row314ShieldFloorDiscount.weight Added L (parent h) ∧
      Row314ShieldFloorDiscount.weight Added L (parent h) ≤ 2^65 * parent h) ∧
    (¬Budget h → Row314ShieldFloorDiscount.weight Added L (parent h) = parent h) := by
  classical
  rcases tight with ⟨even, held⟩ | ⟨fiveIndex, kept⟩
  · have one : parent h % 576 = 82 := by unfold parent; omega
    rw [Row314ShieldFloorDiscount.one_weight (A := Added) L one held]
    refine ⟨fun _ => ⟨Nat.le_refl _, ?_⟩, fun noBudget => (noBudget (Or.inl even)).elim⟩
    exact Nat.mul_le_mul_right _ (by decide : Row314FootRank.low ≤ 2^65)
  · have odd : h % 2 ≠ 0 := by omega
    have five : parent h % 2304 = 2098 := by unfold parent; omega
    have notOne : parent h % 576 ≠ 82 := by omega
    have notSix : parent h % 4608 ≠ 946 := by omega
    have ordinary : ¬Row314OwnThreeFourFive.Raised (parent h) := by
      rintro (raised | raised | raised | raised)
      · omega
      · omega
      · omega
      · apply sp
        unfold parent at raised
        omega
    have live : ThreeRow224Price.Live (parent h) := by
      have eq : parent h = 2098 + 2304 * (h / 8) := by unfold parent; omega
      rw [eq]
      exact Original54CrossedRank.h2live _
    have outside : ¬Added (parent h) := fun hit => notOne (Row314D7Shield.added_phase hit)
    have charge :
        Row314ShieldFloorDiscount.weight Added L (parent h) =
          Row314StratifiedPrice.price LowDonors Donors grade (parent h) * parent h := by
      rw [Row314ShieldFloorDiscount.weight_eq_of_out L outside]
      change ThreeRow314Price.weight L (Row314ShieldFloor.price' Allowed) _ (parent h) = _
      rw [ThreeRow314Price.at_open314 live (by unfold parent; omega),
        Row314ShieldFloor.off kept.2, Row314MiddleRaise.old,
        Row314TwoFamilyPrice.off_six grade notSix, Row314FlexiblePrice.at_not_one grade notOne]
    rw [charge]
    constructor
    · intro budget
      have noFloor : ¬Floor LowDonors (parent h) := Or.resolve_left budget odd
      have middle := ((Row314TwoFamilyIndependentFootprints.protected_five_iff _).mp
        kept.1).resolve_left noFloor
      have minimum : 2^65 ≤ Row314StratifiedPrice.price LowDonors Donors grade (parent h) :=
        Row314RebookedCrossedCells1533Fees.stratified_ge grade five ordinary noFloor
      have maximum := Row314StratifiedPrice.at_middle grade five ordinary kept.1 middle
      exact ⟨Nat.mul_le_mul_right _ (Nat.le_trans (by decide : (2 : ℕ)^30 ≤ 2^65) minimum),
        Nat.mul_le_mul_right _ maximum⟩
    · intro noBudget
      have floor : Floor LowDonors (parent h) :=
        Classical.byContradiction (fun noFloor => noBudget (Or.inr noFloor))
      rw [Row314StratifiedPrice.at_floor grade five ordinary kept.1 floor, Nat.one_mul]

end CollatzConjecture.Row314D7Book

namespace CollatzConjecture.Row314D7Book

open Row314D7Shield (Splus Added)
open Row314FootRank (low factor)
open Row314OwnOneFullGradeTable (grade)
open Row314ShieldFloorDiscount (weight)
open Row314MiddleFootprints (Allowed)
open Row314TariffBottom (Tight parent Goal)
open Row314ShieldFloor (Kept')
open TwoHelperBook (B D E)

set_option maxRecDepth 40000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 4096

noncomputable abbrev W (L : ℕ) := weight Added L

theorem on_shield {c : ℕ} (L : ℕ) (one : c%576=82) (hit : Splus c) :
    W L c = low*c :=
  Row314ShieldFloorDiscount.one_weight (A:=Added) L one hit

theorem outside_shield {c : ℕ} (L : ℕ) (one : c%576=82) (miss : ¬Splus c) :
    2^96*c ≤ W L c := by
  have base : ¬Row314TwoFamilyIndependentFootprints.Shield c :=
    fun h => miss (Or.inl h)
  have off : ¬Added c := fun h => miss (Or.inr h)
  have lc : ThreeRow224Price.Live c := by
    have eq : c=82+576*(c/576) := by omega
    rw [eq]
    exact Original54HeightOneRank.live _
  unfold W
  rw [Row314ShieldFloorDiscount.weight_eq_of_out L off]
  change _ ≤ ThreeRow314Price.weight L (Row314ShieldFloor.price' Allowed)
    (Row314TariffBottom.ceiling Row314FootRank.high) c
  rw [ThreeRow314Price.at_open314 lc (by omega),Row314ShieldFloor.non_five (by omega),
    Row314MiddleRaise.old,Row314TwoFamilyPrice.off_six grade (by omega),
    Row314FlexiblePrice.at_grade grade one base]
  apply Nat.mul_le_mul_right
  unfold factor
  exact Nat.pow_le_pow_right (by decide) (by omega)

private theorem too_expensive {b c : ℕ} (small : b < 2048*c) : 2^65*b < 2^96*c := by
  calc
    _ < 2^65*(2048*c) := Nat.mul_lt_mul_of_pos_left small (by decide)
    _ = (2^65*2048)*c := (Nat.mul_assoc _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

/-- At any eligible buyer on either open branch, a book helper fits
precisely when the buyer is not unit-priced and the helper is in Splus. -/
theorem edge_iff {L h c : ℕ} (tight : Tight Splus Kept' h) (sp : h%32768≠20871)
    (one : c%576=82) (smaller : c<parent h) (close : parent h < 2048*c) :
    W L c < W L (parent h) ↔ Budget h ∧ Splus c := by
  have price := caller_price tight sp L
  constructor
  · intro lt
    have floor : low*c ≤ W L c := by
      by_cases on : Splus c
      · exact (on_shield L one on).ge
      exact (Nat.mul_le_mul_right c (by decide : low ≤ 2^96)).trans (outside_shield L one on)
    have good : Budget h := by
      by_contra off
      have zeroFee : W L (parent h) = parent h := price.2 off
      rw [zeroFee] at lt
      have le : 2048*c ≤ low*c := Nat.mul_le_mul_right c (by decide)
      exact (Nat.not_lt_of_ge (le.trans floor)) (lt.trans close)
    refine ⟨good,?_⟩
    by_contra miss
    exact (Nat.not_lt_of_ge (outside_shield L one miss))
      ((lt.trans_le (price.1 good).2).trans (too_expensive close))
  · rintro ⟨good,on⟩
    rw [on_shield L one on]
    exact (Nat.mul_lt_mul_of_pos_left smaller (by decide : 0<low)).trans_le (price.1 good).1

theorem book_iff {L h : ℕ} (tight : Tight Splus Kept' h) (sp : h%32768≠20871)
    (v : Fin 46) (t : ℕ) (buyer : parent h = B v t) :
    max (W L (D v t)) (W L (E v t)) < W L (parent h) ↔
      Budget h ∧ Splus (D v t) ∧ Splus (E v t) := by
  obtain ⟨⟨d,ds,dc⟩,⟨e,es,ec⟩⟩ := book_bounds v t
  rw [←buyer] at ds dc es ec
  rw [max_lt_iff,edge_iff tight sp d ds dc,edge_iff tight sp e es ec]
  exact ⟨fun x => ⟨x.1.1,x.1.2,x.2.2⟩,fun x => ⟨⟨x.1,x.2.1⟩,x.1,x.2.2⟩⟩

def Cut (h : ℕ) : Prop :=
  Budget h ∧ ∃ v t, parent h = B v t ∧ Splus (D v t) ∧ Splus (E v t)

theorem book_goal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ)
    {h : ℕ} (tight : Tight Splus Kept' h) (sp : h%32768≠20871) (hit : Cut h) :
    Goal (W L) P h := by
  obtain ⟨eligible,v,t,buyer,hd,he⟩ := hit
  have cost := (book_iff (L:=L) tight sp v t buyer).mpr ⟨eligible,hd,he⟩
  obtain ⟨⟨d,_,_⟩,⟨e,_,_⟩⟩ := book_bounds v t
  unfold Goal
  rw [buyer] at cost ⊢
  exact TwoHelperPath.buy inv (TwoHelperBook.contacts v t)
    (by omega) (by omega) (by omega) (by omega) cost

#print axioms edge_iff
#print axioms book_iff
#print axioms book_goal
end CollatzConjecture.Row314D7Book

namespace CollatzConjecture.Row314D7Book
open Row314TariffBottom (Goal parent Sparse Tight)
open Row314ShieldFloor (Kept')
open Row314D7Shield (Added Splus d e)
open TwoHelperBook (B D E)
set_option maxHeartbeats 10000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 4096

/-- The entire discount phase of row 7 is included, without requiring
that the original buyer was already in the Shield. -/
theorem row7_cut {h t : ℕ} (phase : t%256=156) (large : 412≤t)
    (eq : parent h = B 7 t) : Cut h := by
  have aligned : t = 412+256*((t-412)/256) := by omega
  have even : h%2=0 := by
    change 82+288*h=12283282+18874368*t at eq
    omega
  refine ⟨Or.inl even,7,t,eq,Or.inr (Or.inr ⟨(t-412)/256,Or.inl ?_⟩),
    Or.inr (Or.inr ⟨(t-412)/256,Or.inr ?_⟩)⟩
  · change 161938+248832*t = 102680722+63700992*((t-412)/256)
    omega
  · change 91090+139968*t = 57757906+35831808*((t-412)/256)
    omega

/-- Drop exactly the affordable book entries from any residual on this
rank. The reverse implication is a concrete two-helper purchase. -/
theorem sparse_iff {P Extra : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Sparse (W L) Splus Kept' Extra P ↔
      Sparse (W L) Splus Kept' (fun h => Extra h ∨ Cut h) P := by
  constructor
  · intro all h tight sp six unpaid missing
    exact all h tight sp six unpaid (fun hit => missing (Or.inl hit))
  intro rest h tight sp six unpaid missing
  by_cases hit : Cut h
  · exact book_goal inv L tight sp hit
  exact rest h tight sp six unpaid (fun found => found.elim missing hit)

open private invariant from Collatz.Community.Ledger.ThreeRow303Closed
theorem open_steps_iff_book {L : ℕ} (big : 2^77 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
      Sparse (W L) Splus Kept' (fun h => Row314TwoFamilyIndependentFootprints.Checked h ∨ Cut h)
        ReachesOne :=
  (Row314ShieldFloorDiscount.open_steps_iff_remaining (A:=Added) big
    (fun _ hit => Row314D7Shield.added_phase hit)
    (fun _ hit => Row314D7Shield.interior_of_added hit)
    (fun _ _ hit step => Row314D7Shield.closed hit step)).trans (sparse_iff invariant L)

#print axioms row7_cut
#print axioms sparse_iff
#print axioms open_steps_iff_book
end CollatzConjecture.Row314D7Book
