import Collatz.Community.Ledger.Ray40SourceAudit

/- Transfer on h = 8 (1276097646401 + 2^43 t).
   Source is a hypothesis at the actual index. The original wallet and the
   final residual rank enter at separate stages, as in Ray40IntervalPayment. -/
namespace CollatzConjecture.Thin43Transport
open ThreeHeightSixGateCertificates (value)
open Row314CommonRank (Below parent)
open Row314ResidualBuyerRank (Source Purchased rank)
open Row314Ray40Expanded (caller)
open Row314Ray40ThreeGates (Funded)
open Row314PrepaidFrontier (old)
open Row314CertifiedBudgetRank (Supports)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BatchRetainedShield (stock)
open Row314LocalizedFootprints (LowDonors)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private shield_stock from Collatz.Community.Ledger.Row314BatchCrossedShield
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

abbrev B (t : ℕ) := 2940128977307986 + 20266198323167232*t
abbrev idx (t : ℕ) := 8*(1276097646401 + 2^43*t)
abbrev Mark := Ray40AuditDoors.Mark Extra

theorem address (t : ℕ) : parent (idx t) = B t := by
  unfold parent idx B
  omega

theorem address_iff {h t : ℕ} : parent h = B t ↔ h = idx t := by
  rw [← address t]
  unfold parent
  omega

theorem marked {b : ℕ} (hit : Mark b) : old b = b := by
  classical
  exact Row314CostlyTerminalLift.at_discount hit

private theorem retained {b : ℕ} (off : ¬ Mark b) : old b = K*stock b := by
  classical
  exact Row314CostlyTerminalLift.at_retained off

/-- The unmarked arm of Stalled supplies the shield. No shield membership
    computation or uniform Source assertion on the progression is needed. -/
theorem source_price {h : ℕ} (src : Source h) (off : ¬ Mark (parent h)) :
    Shield (parent h) ∧ stock (parent h) = 2^30*parent h ∧
      old (parent h) = K*(2^30*parent h) := by
  have shield : Shield (parent h) := by
    rcases src.stalled with ⟨_,s⟩ | ⟨tag,_⟩
    · exact s
    · exact (off tag).elim
  have phase : parent h % 576 = 82 := (Row314CostedPointed.only_height_one src.callback).1
  have rate : stock (parent h) = 2^30*parent h := shield_stock phase shield
  exact ⟨shield,rate,(retained off).trans (congrArg (K * ·) rate)⟩

theorem buyer_price {t : ℕ} (src : Source (idx t)) (off : ¬ Mark (B t)) :
    Shield (B t) ∧ stock (B t) = 2^30*B t ∧ old (B t) = K*(2^30*B t) := by
  rw [← address] at off ⊢
  exact source_price src off

def FloorInput (c : ℕ) : Prop :=
  0 < c ∧ c % 2304 = 2098 ∧ ¬ Row314OwnThreeFourFive.Raised c ∧
    Row314StratifiedPrice.Floor LowDonors c

theorem floor_unmarked {c : ℕ} (row : c % 2304 = 2098) : ¬ Mark c := by
  intro hit
  have phase : c % 576 = 82 := hit.1.1
  omega

theorem floor_price {c : ℕ} (ok : FloorInput c) : old c = K*c := by
  obtain ⟨_,row,nr,floor⟩ := ok
  rw [retained (floor_unmarked row),Ray40AuditFloor.floor_stock row nr floor]

/-- On the marked branch even a physically smaller Floor helper can fail
    the old strict price test. The product test avoids rounding B/K down. -/
theorem marked_test {b c : ℕ} (hit : Mark b) (ok : FloorInput c) :
    old c < old b ↔ K*c < b := by
  rw [floor_price ok,marked hit]

theorem marked_denied {b c : ℕ} (hit : Mark b) (ok : FloorInput c)
    (large : b ≤ K*c) : ¬ old c < old b :=
  fun cheap => (not_lt_of_ge large) ((marked_test hit ok).mp cheap)

/-- Every positive-intercept positive-slope natural affine family fails
    the marked buyer test if its fee comes from FloorInput. This does
    not require checking a lower ratio bound for any particular list. -/
theorem marked_affine {a s t : ℕ} (hit : Mark (B t)) (ha : 0 < a) (hs : 0 < s)
    (ok : FloorInput (a+s*t)) : ¬ old (a+s*t) < old (B t) := by
  apply marked_denied hit ok
  have hk : 20266198323167232 ≤ K := by decide +kernel
  have mono : 1 + t ≤ a + s*t := by
    have st := Nat.mul_le_mul_right t (show 1 ≤ s from hs)
    omega
  calc
    B t ≤ 20266198323167232 * (1 + t) := by unfold B; omega
    _ ≤ K * (a+s*t) := Nat.mul_le_mul hk mono

theorem unmarked_test {t c : ℕ} (src : Source (idx t)) (off : ¬ Mark (B t))
    (ok : FloorInput c) : old c < old (B t) ↔ c < 2^30*B t := by
  rw [floor_price ok,(buyer_price src off).2.2]
  constructor
  · intro cheap
    by_contra! denied
    exact (not_lt_of_ge (Nat.mul_le_mul_left K denied)) cheap
  · exact fun small => Nat.mul_lt_mul_of_pos_left small (Nat.succ_pos _)

/-- Exact availability of each receipt in the positive affine pool.
    This only decides the original strict-price edge, not all support. -/
theorem price_iff {a s t : ℕ} (src : Source (idx t)) (ha : 0 < a) (hs : 0 < s)
    (ok : FloorInput (a+s*t)) (ca : a < 2^30*2940128977307986)
    (cs : s ≤ 2^30*20266198323167232) :
    old (a+s*t) < old (B t) ↔ ¬ Mark (B t) := by
  refine ⟨fun cheap hit => marked_affine hit ha hs ok cheap, fun off => ?_⟩
  apply (unmarked_test src off ok).mpr
  have st := Nat.mul_le_mul_right t cs
  unfold B
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_lt_add_of_lt_of_le ca st

/-- The geometric certificate can use different pointwise Floor proofs
    at different parameters. All requests are compared with the same buyer. -/
def Certificate (b : ℕ) : Prop :=
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    (∀ c, FloorInput c → c < 2^30*b → Q P c) → Q P b

theorem of_chain {b : ℕ} (C : AffineHelperChain.Chain) (u : ℕ)
    (atBuyer : b = value C.caller u) (valid : C.Valid)
    (inputs : ∀ g ∈ C.hops,
      FloorInput (value g.form u) ∧ value g.form u < 2^30*b) :
    Certificate b := by
  intro P inv ask
  rw [atBuyer]
  apply AffineHelperChain.Chain.sound inv valid u
  intro g mem
  exact ask _ (inputs g mem).1 (inputs g mem).2

theorem support {t : ℕ} (src : Source (idx t)) (off : ¬ Mark (B t))
    (cert : Certificate (B t)) : Supports old (B t) (old (B t)) := by
  intro P inv below
  apply cert P inv
  intro c ok small
  have row := ok.2.1
  exact below c ok.1 (by omega) ((unmarked_test src off ok).mpr small)

/-- Inline an original-wallet proof in the two later budget steps. -/
theorem transfer {b : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (cert : Supports old b (old b)) : Below rank P b → Q P b := by
  apply Row314OriginalWallet.pay_if_original inv
  intro same below
  apply (Row314CertifiedBudgetRank.step_iff inv b).mp _ below
  intro prior
  exact cert P inv (fun c cp cu fee => prior c cp cu
    ((Row314PrepaidRank.le_old old c).trans_lt (fee.trans_eq same.symm)))

theorem pay {t : ℕ} {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (src : Source (idx t)) (off : ¬ Mark (B t)) (cert : Certificate (B t)) :
    Below rank P (B t) → Q P (B t) :=
  transfer inv (support src off cert)

/-- Select any certified subfamily. Keep the original three guards and
    the original rank. Marked buyers remain in the obligation. -/
def Leftover (selected P : ℕ → Prop) : Prop :=
  ∀ h, Source h → ¬ Purchased (parent h) →
    (∀ s, parent h = value caller s → ¬ Funded s) →
    ((¬ ∃ t, h = idx t ∧ selected t) ∨ Mark (parent h)) →
    Below rank P (parent h) → Q P (parent h)

def Supply (selected : ℕ → Prop) : Prop :=
  ∀ t, selected t → Source (idx t) → ¬ Purchased (B t) →
    (∀ s, B t = value caller s → ¬ Funded s) →
    ¬ Mark (B t) → Certificate (B t)

theorem remaining_iff {selected P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (supply : Supply selected) :
    Row314Ray40ThreeGates.Remaining P ↔ Leftover selected P := by
  constructor
  · intro prior h src outside miss _
    exact prior h src outside miss
  intro rest h src outside miss
  by_cases tag : Mark (parent h)
  · exact rest h src outside miss (.inr tag)
  by_cases matched : ∃ t, h = idx t ∧ selected t
  · obtain ⟨t,rfl,sel⟩ := matched
    rw [address] at outside miss tag ⊢
    exact pay inv src tag (supply t sel src outside miss tag)
  exact rest h src outside miss (.inl matched)

theorem certified_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Row314Ray40ThreeGates.Remaining P ↔ Leftover (fun t => Certificate (B t)) P :=
  remaining_iff inv (fun _ cert _ _ _ _ => cert)

theorem open_steps_iff {selected : ℕ → Prop} (supply : Supply selected) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Leftover selected ReachesOne :=
  Row314Ray40ThreeGates.open_steps_iff.trans (remaining_iff invariant supply)

#print axioms address_iff
#print axioms buyer_price
#print axioms marked_denied
#print axioms unmarked_test
#print axioms price_iff
#print axioms of_chain
#print axioms support
#print axioms transfer
#print axioms remaining_iff
#print axioms certified_iff
#print axioms open_steps_iff
end CollatzConjecture.Thin43Transport
