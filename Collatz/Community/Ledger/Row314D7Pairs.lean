import Collatz.Community.Ledger.Row314D7Unified
import Collatz.Community.Ledger.Row314D7Cascade
import Collatz.Community.Ledger.Row314D7Kernel

/-!
# Two families of actual row 7 purchases

The first uses two ordinary Shield helpers supported by one companion-six buyer.
The second is a genuinely nested comparison. The outer E comparison is too
expensive for this direct path even at the greatest Interior discount.
The inner two-helper path and the 62-step D meeting pay the outer comparison
with the original caller's induction hypothesis.
-/

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 4096
namespace CollatzConjecture.Row314D7OldShieldPair

open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314TariffBottom (parent Goal)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open TwoHelperBook (B D E)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheapCells spliceCells from Collatz.Community.Ledger.Row314ShieldOutsideAtMiddle

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

/-- Row 7 with both raw helpers funded by the same old companion-six purchase. -/
def parameter (z : ℕ) : ℕ := 2542075554 + 6115295232*z

theorem outside_full (z : ℕ) : parameter z % 16 = 2 := by
  unfold parameter
  omega

abbrev index (z : ℕ) : ℕ := Row314D7Explicit.index (parameter z)

theorem caller_eq (z : ℕ) : parent (index z) = B 7 (parameter z) :=
  Row314D7Explicit.caller_eq (parameter z)

private theorem phases (t : ℕ) :
    B 7 t % 576 = 82 ∧ D 7 t % 576 = 82 ∧ E 7 t % 576 = 82 := by
  change (12283282+18874368*t)%576=82 ∧
    (161938+248832*t)%576=82 ∧ (91090+139968*t)%576=82
  omega

private theorem funded_legacy {n b : ℕ} {f : Form} {gs : List Gate}
    (one : n % 576 = 82) (cheap : CheapSix b)
    (legacy : Row314FootRank.CompanionBook gs)
    (used : Row314CarrySix.Book f gs)
    (different : Row314RebookCompSix.seeds gs ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28)
    {g : Gate} (mem : g ∈ gs) (u : ℕ)
    (buyer : b = value f u) (helper : n = value g.form u) : Shield n := by
  have res : n % g.form.slope = g.form.constant % g.form.slope := by
    rw [helper]
    simp only [value,Nat.add_mul_mod_self_left]
  exact .seed (.seed (.inl ⟨one,gs,legacy,different,g,mem,res⟩))
    (.inr ⟨b,cheap,f,gs,used,g,mem,u,buyer,helper⟩)

private def helperBuyer (z : ℕ) : ℕ := 9381688714162 + 22568879259648*z
private def helperParameter (z : ℕ) : ℕ := 8378421 + 20155392*z
private def helperTicket : Row314FootOne.Ticket :=
  Row314IndependentOwnOne.replace243_117[6]'(by decide +kernel)

private theorem helper_buyer_cheap (z : ℕ) : CheapSix (helperBuyer z) := by
  apply Or.inl
  refine ⟨by unfold helperBuyer; omega, _, .breplace243_117, helperTicket,
    List.getElem_mem (by decide +kernel), 73637+177147*z, ?_⟩
  change 9381688714162+22568879259648*z=188818354+127401984*(73637+177147*z)
  omega

theorem helper_shields (z : ℕ) : Shield (D 7 (parameter z)) ∧ Shield (E 7 (parameter z)) := by
  have buyer : helperBuyer z = value ⟨2069938,1119744⟩ (helperParameter z) := by
    dsimp [helperBuyer,helperParameter,value]
    omega
  have different : Row314RebookCompSix.seeds Row314FootRank.b243_206 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  let first := Row314FootRank.b243_206[11]'(by decide +kernel)
  let second := Row314FootRank.b243_206[10]'(by decide +kernel)
  have dEq : D 7 (parameter z) = value first.form (helperParameter z) := by
    change 161938+248832*parameter z = 139563154+75497472*helperParameter z
    unfold parameter helperParameter
    omega
  have eEq : E 7 (parameter z) = value second.form (helperParameter z) := by
    change 91090+139968*parameter z = 78504274+42467328*helperParameter z
    unfold parameter helperParameter
    omega
  exact ⟨funded_legacy (phases _).2.1 (helper_buyer_cheap z) .of243_206 .b243_206 different
      (List.getElem_mem (by decide +kernel)) _ buyer dEq,
    funded_legacy (phases _).2.2 (helper_buyer_cheap z) .of243_206 .b243_206 different
      (List.getElem_mem (by decide +kernel)) _ buyer eEq⟩

private def callerBuyer (z : ℕ) : ℕ := 5997508687785394 + 14427791579676672*z
private def callerParameter (z : ℕ) : ℕ := 1785380909 + 4294967296*z
private def callerTicket : Row314FootOne.Ticket :=
  Row314IndependentOwnOne.replace243_119[0]'(by decide +kernel)

private theorem caller_buyer_cheap (z : ℕ) : CheapSix (callerBuyer z) := by
  apply Or.inl
  refine ⟨by unfold callerBuyer; omega, _, .breplace243_119, callerTicket,
    List.getElem_mem (by decide +kernel), 4519245429+10871635968*z, ?_⟩
  change 5997508687785394+14427791579676672*z=1977778+1327104*(4519245429+10871635968*z)
  omega

theorem caller_shield (z : ℕ) : Shield (B 7 (parameter z)) := by
  have buyer : callerBuyer z = value ⟨6083506,3359232⟩ (callerParameter z) := by
    dsimp [callerBuyer,callerParameter,value]
    omega
  have different : Row314RebookCompSix.seeds Row314FootRank.b729_591 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  let gate := Row314FootRank.b729_591[4]'(by decide +kernel)
  have bEq : B 7 (parameter z) = value gate.form (callerParameter z) := by
    change 12283282+18874368*parameter z = 48668050+26873856*callerParameter z
    unfold parameter callerParameter
    omega
  exact funded_legacy (phases _).1 (caller_buyer_cheap z) .of729_591 .b729_591 different
    (List.getElem_mem (by decide +kernel)) _ buyer bEq

theorem guard (z : ℕ) : Row314D7Explicit.Guard (parameter z) := by
  have ok : (cheapCells ++ spliceCells).all
      (fun c => decide (Avoids 166597463549594 400771988324352 c.2 c.1)) = true := by decide +kernel
  apply List.all_eq_true.mpr
  intro c mem
  have off := of_decide_eq_true (List.all_eq_true.mp ok c mem)
  have eq : index z = 166597463549594 + 400771988324352*z := by
    unfold index Row314D7Explicit.index parameter
    omega
  apply decide_eq_true
  change index z % c.2 ≠ c.1
  rw [eq]
  exact avoids_at off z

theorem explicit (z : ℕ) : Row314ShieldFloor.Explicit' (index z) :=
  (Row314D7Explicit.explicit_iff _).mpr ⟨caller_shield z,guard z⟩

/-- At any ShieldFloor Interior discount, the old Shield membership already gives
each of the three values the same low fee. -/
theorem pay {P A : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L z : ℕ) :
    Goal (Row314ShieldFloorDiscount.weight A L) P (index z) := by
  intro below
  rw [caller_eq] at below ⊢
  let t := parameter z
  obtain ⟨bOne,dOne,eOne⟩ := phases t
  obtain ⟨dHeld,eHeld⟩ := helper_shields z
  have dSmall : D 7 t < B 7 t := by
    change 161938+248832*t < 12283282+18874368*t
    omega
  have eSmall : E 7 t < B 7 t := by
    change 91090+139968*t < 12283282+18874368*t
    omega
  have dWeight := Row314ShieldFloorDiscount.one_weight (A := A) L dOne (Or.inl dHeld)
  have eWeight := Row314ShieldFloorDiscount.one_weight (A := A) L eOne (Or.inl eHeld)
  have bWeight := Row314ShieldFloorDiscount.one_weight (A := A) L bOne (Or.inl (caller_shield z))
  have fund : max (Row314ShieldFloorDiscount.weight A L (D 7 t))
      (Row314ShieldFloorDiscount.weight A L (E 7 t)) <
      Row314ShieldFloorDiscount.weight A L (B 7 t) := by
    rw [dWeight,eWeight,bWeight]
    apply Nat.max_lt.mpr
    have pos : 0 < Row314FootRank.low := by decide
    exact ⟨Nat.mul_lt_mul_of_pos_left dSmall pos, Nat.mul_lt_mul_of_pos_left eSmall pos⟩
  exact TwoHelperPath.buy inv (TwoHelperBook.contacts 7 t) (by omega) (by omega)
    (by omega) (by omega) fund below

/-- The purchase also works at the unmodified ShieldFloor weight. -/
theorem joint_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L z : ℕ) :
    Goal (Row314ShieldFloor.joint L) P (index z) := by
  have eq : Row314ShieldFloorDiscount.weight (fun _ => False) L = Row314ShieldFloor.joint L := by
    funext b
    exact Row314ShieldFloorDiscount.weight_eq_of_out L (by intro h; exact h)
  simpa only [eq] using (pay (A := fun _ => False) inv L z)

#print axioms helper_shields
#print axioms caller_shield
#print axioms explicit
#print axioms pay
#print axioms joint_pay
end CollatzConjecture.Row314D7OldShieldPair
namespace CollatzConjecture.Row314D7CascadeExample

open Function
open ThreeHeightSixGateCertificates (Form Gate endpoint upper value)
open Row314TariffBottom (Goal Tight parent)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314ShieldFloor (Kept')
open Row314D7Cascade (Cut Derived)
open Row314SmallerTransfers (Meets)
open TwoHelperBook (B D E)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

def outer (z : ℕ) : ℕ := 1823110741 + 3283124128353091584 * z

def inner (z : ℕ) : ℕ := 13519772 + 24346898290704384 * z

def index (z : ℕ) : ℕ := 42650 + 65536 * outer z

theorem outside_full_chart (z : ℕ) : outer z % 16 = 5 := by
  unfold outer
  omega

theorem caller_eq (z : ℕ) : parent (index z) = B 7 (outer z) := by
  change 82 + 288 * (42650 + 65536 * outer z) = 12283282 + 18874368 * outer z
  omega

theorem inner_eq (z : ℕ) : E 7 (outer z) = B 7 (inner z) := by
  change 91090 + 139968 * outer z = 12283282 + 18874368 * inner z
  unfold outer inner
  omega

private def mergedForm : Form := ⟨453648292066450, 816946343106356485029888⟩

private theorem d_eq (z : ℕ) : D 7 (outer z) = value mergedForm z := by
  change 161938 + 248832 * outer z = 453648292066450 + 816946343106356485029888 * z
  unfold outer
  omega

theorem d_meets (z : ℕ) : Meets (D 7 (outer z)) (9 * D 7 (outer z) - 1) := by
  rw [d_eq]
  refine ⟨62, 62, ?_⟩
  rw [← upper_value mergedForm z (by decide +kernel)]
  rw [endpoint_value mergedForm 62 z (by decide +kernel),
    endpoint_value (upper mergedForm) 62 z (by decide +kernel)]
  rw [show endpoint mergedForm 62 = endpoint (upper mergedForm) 62 by decide +kernel]

private def innerParam (z : ℕ) := 52810 + 95105071448064 * z

private theorem inner_d (z : ℕ) : D 7 (inner z) = Row314D7Shield.d (innerParam z) := by
  change 161938 + 248832 * inner z = 102680722 + 63700992 * innerParam z
  unfold inner innerParam
  omega

private theorem inner_e (z : ℕ) : E 7 (inner z) = Row314D7Shield.e (innerParam z) := by
  change 91090 + 139968 * inner z = 57757906 + 35831808 * innerParam z
  unfold inner innerParam
  omega

theorem inner_derived {A : ℕ → Prop}
    (contains : ∀ ⦃n⦄, Row314D7Shield.Added n → A n) (z : ℕ) :
    Derived A (E 7 (outer z)) := by
  rw [inner_eq]
  apply Derived.book 7 (inner z)
  · rw [inner_d]
    exact .leaf (Row314D7Shield.d_phase _) (Or.inr (contains (Or.inr ⟨_, Or.inl rfl⟩)))
  · rw [inner_e]
    exact .leaf (Row314D7Shield.e_phase _) (Or.inr (contains (Or.inr ⟨_, Or.inr rfl⟩)))

theorem derived {A : ℕ → Prop} (contains : ∀ ⦃n⦄, Row314D7Shield.Added n → A n) (z : ℕ) :
    Derived A (B 7 (outer z)) :=
  .book 7 (outer z) (.merge (d_meets z)) (inner_derived contains z)

theorem cut {A : ℕ → Prop} (contains : ∀ ⦃n⦄, Row314D7Shield.Added n → A n) (z : ℕ) :
    Cut A (index z) :=
  ⟨Or.inl (by unfold index; omega), 7, outer z, caller_eq z, .merge (d_meets z),
    inner_derived contains z⟩

private def buyerForm : Form := ⟨4301257880333746, 7745861623526935561764864⟩

private def callerForm : Form := ⟨34410063042669970, 61966892988215484494118912⟩

private def gateParam (z : ℕ) := 1280428942 + 2305843009213693952 * z

private def ticketParam (z : ℕ) := 1080361919 + 1945555039024054272 * z

private def callerGate : Gate := Row314FootRank.b729_278[8]'(by decide +kernel)

private def buyerTicket : Row314FootOne.Ticket :=
  Row314IndependentOwnOne.replace729_713[0]'(by decide +kernel)

private theorem caller_value (z : ℕ) : B 7 (outer z) = value callerForm z := by
  change 12283282 + 18874368 * outer z = 34410063042669970 + 61966892988215484494118912 * z
  unfold outer
  omega

private theorem caller_gate_form : callerGate.form = (⟨37129618, 26873856⟩ : Form) := by
  decide +kernel

private theorem buyer_cheap (z : ℕ) : CheapSix (value buyerForm z) := by
  apply Or.inl
  have phase : value buyerForm z % 4608 = 946 := mod_val buyerForm z 4608 946 (by decide) (by decide)
  refine ⟨phase, _, .breplace729_713, buyerTicket, List.getElem_mem (by decide +kernel), ticketParam z, ?_⟩
  rw [show buyerTicket.gate.form = (⟨7876018, 3981312⟩ : Form) by decide +kernel]
  unfold value buyerForm ticketParam
  dsimp only
  omega

theorem caller_shield (z : ℕ) : Shield (B 7 (outer z)) := by
  rw [caller_value]
  have different : Row314RebookCompSix.seeds Row314FootRank.b729_278 ≠
      Row314RebookCompSix.seeds Row314FootRank.b81_28 := by decide +kernel
  have member : callerGate ∈ Row314FootRank.b729_278 := List.getElem_mem (by decide +kernel)
  have phase : value callerForm z % 576 = 82 := mod_val callerForm z 576 82 (by decide) (by decide)
  have residue : value callerForm z % callerGate.form.slope = callerGate.form.constant % callerGate.form.slope := by
    rw [caller_gate_form]
    exact mod_val callerForm z 26873856 _ (by decide) (by decide)
  apply Row314CarrySixShield.Shield.seed (.seed (Or.inl ⟨phase, _, .of729_278, different, callerGate, member, residue⟩))
  refine Or.inr ⟨value buyerForm z, buyer_cheap z, ⟨4641202, 3359232⟩, _, .b729_278,
    callerGate, member, gateParam z, ?_, ?_⟩
  · unfold value buyerForm gateParam
    dsimp only
    omega
  · rw [caller_gate_form]
    unfold value callerForm gateParam
    dsimp only
    omega

theorem goal {A P : ℕ → Prop} (phase : ∀ ⦃n⦄, A n → n % 576 = 82)
    (contains : ∀ ⦃n⦄, Row314D7Shield.Added n → A n)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (L z : ℕ) :
    Goal (Row314ShieldFloorDiscount.weight A L) P (index z) := by
  have even : index z % 2 = 0 := by unfold index; omega
  have held : Shield (parent (index z)) := by rw [caller_eq]; exact caller_shield z
  have tight : Tight (Row314ShieldFloorDiscount.ShieldPlus A) Kept' (index z) :=
    Or.inl ⟨even, Or.inl held⟩
  exact Row314D7Cascade.cut_goal phase inv L tight (by omega) (cut contains z)

#print axioms d_meets
#print axioms cut
#print axioms caller_shield
#print axioms goal

end CollatzConjecture.Row314D7CascadeExample

namespace CollatzConjecture.Row314D7CascadeExample

open ThreeHeightSixGateCertificates (Avoids)
open Row314D7Kernel (Safe Splus weight)
open Row314TariffBottom (Tight parent)
open Row314ShieldFloor (Kept')
open TwoHelperBook (B D E)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private cheapCells spliceCells from Collatz.Community.Ledger.Row314ShieldOutsideAtMiddle

set_option maxHeartbeats 150000000
set_option maxRecDepth 50000

theorem guard (z : ℕ) : Row314D7Explicit.Guard (outer z) := by
  have ok : (cheapCells ++ spliceCells).all
      (fun c => decide (Avoids 119479385564826 215162822875748210049024 c.2 c.1)) = true :=
    by decide +kernel
  apply List.all_eq_true.mpr
  intro c mem
  have off := of_decide_eq_true (List.all_eq_true.mp ok c mem)
  have eq : index z = 119479385564826 + 215162822875748210049024*z := by
    unfold index outer
    omega
  apply decide_eq_true
  change index z % c.2 ≠ c.1
  rw [eq]
  exact avoids_at off z

theorem explicit (z : ℕ) : Row314ShieldFloor.Explicit' (index z) :=
  (Row314D7Explicit.explicit_iff (outer z)).mpr ⟨caller_shield z,guard z⟩

theorem tight (z : ℕ) : Tight Splus Kept' (index z) := by
  refine Or.inl ⟨by unfold index; omega,Or.inl ?_⟩
  rw [caller_eq]
  exact caller_shield z

open ThreeHeightSixGateCertificates (Gate Avoids)
private def outsideTicket (g : Gate) : Bool :=
  decide (Avoids 255177164287378 459532317997325522829312 g.form.slope
    (g.form.constant % g.form.slope))

private theorem price_test {gs : List Gate} (book : Row314FootRank.CompanionBook gs) :
    gs.all outsideTicket = true := by
  cases book <;> decide +kernel

private theorem external_child (z : ℕ) :
    ¬Row314FootRank.Foot (255177164287378 + 459532317997325522829312 * z) := by
  rintro ⟨gs,book,g,mem,hit⟩
  have test := List.all_eq_true.mp (price_test book) g mem
  unfold outsideTicket at test
  exact avoids_at (of_decide_eq_true test) z hit

private theorem outside (z : ℕ) : ¬Splus (E 7 (outer z)) := by
  rw [inner_eq]
  rintro (shield|added)
  · have foot := Row314RebookedFootprints.shield_foot (Row314CarrySixShield.subset shield)
    have eq : B 7 (inner z) = 255177164287378 + 459532317997325522829312 * z := by
      change 12283282+18874368*inner z = _
      unfold inner
      omega
    rw [eq] at foot
    exact external_child z foot
  · have eq : parent (Row314D7Explicit.index (inner z)) = B 7 (inner z) :=
      Row314D7Explicit.caller_eq _
    rw [←eq] at added
    exact Row314D7Explicit.not_interior _ (Row314D7Kernel.safe_inside added)

/-- This is a strict gap for one specified pair of raw helpers at the
actual parent, with no claim concerning other purchase paths. -/
theorem old_price (L z : ℕ) :
    weight L (parent (index z)) < weight L (E 7 (outer z)) := by
  have no := outside z
  have noS : ¬Safe (E 7 (outer z)) := fun inc => no (Or.inr inc)
  have noD : ¬Row314D7Shield.Splus (E 7 (outer z)) := by
    rintro (shield|d)
    · exact no (Or.inl shield)
    · exact noS (Row314D7Kernel.added_subset_safe d)
  have same : weight L (E 7 (outer z)) = Row314D7Book.W L (E 7 (outer z)) :=
    Row314D7Kernel.discount_weight_eq_of_out
      (A:=Row314D7Shield.Added) (C:=Safe) (fun _ hit => Row314D7Kernel.added_subset_safe hit) L noS
  have bPhase : B 7 (outer z)%576=82 := by
    change (12283282+18874368*outer z)%576=82
    omega
  have price : weight L (B 7 (outer z)) = Row314FootRank.low * B 7 (outer z) :=
    Row314ShieldFloorDiscount.one_weight L bPhase (Or.inl (caller_shield z))
  obtain ⟨_,one,_,close⟩ := Row314D7Book.book_bounds 7 (outer z)
  rw [caller_eq,price,same]
  refine Nat.lt_of_lt_of_le ?_ (Row314D7Book.outside_shield L one noD)
  refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left close (by decide : 0 < Row314FootRank.low)) ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by decide)

#print axioms explicit
#print axioms old_price
end CollatzConjecture.Row314D7CascadeExample

namespace CollatzConjecture.Row314D7CascadeExample
open Row314D7Kernel (Safe Splus)
open Row314D7Unified (V U Bought)
open Row314TariffBottom (Goal parent)
open TwoHelperBook (B D E)

theorem new_price (L z : ℕ) :
    max (U L (D 7 (outer z))) (U L (E 7 (outer z))) < U L (parent (index z)) := by
  obtain ⟨⟨d,ds,_⟩,⟨e,es,_⟩⟩ := Row314D7Book.book_bounds 7 (outer z)
  rw [←caller_eq] at ds es
  have even : index z % 2 = 0 := by unfold index; omega
  have sp : index z % 32768 ≠ 20871 := by omega
  have rich : Row314D7Book.Budget (index z) := Or.inl even
  exact max_lt_iff.mpr
    ⟨Row314D7Unified.derived_order (tight z) sp rich d ds (.merge (d_meets z)),
     Row314D7Unified.derived_order (tight z) sp rich e es
       (inner_derived (fun _ inc => Row314D7Kernel.added_subset_safe inc) z)⟩

/-- A strict gain in the raw pair test on an unbounded family of explicit
callers outside both the old row 7 discount and the five-helper chart. -/
theorem strict_pair (L z : ℕ) :
    Row314ShieldFloor.Explicit' (index z) ∧ ¬Row314D7Full.Cut (index z) ∧
    ¬Row314D7Rank.Cut (index z) ∧
    V L (parent (index z)) < V L (E 7 (outer z)) ∧
    max (U L (D 7 (outer z))) (U L (E 7 (outer z))) < U L (parent (index z)) := by
  have phase := outside_full_chart z
  have out := Row314D7Extended.outside (t:=outer z) (by omega)
  exact ⟨explicit z,out.1,out.2,old_price L z,new_price L z⟩

theorem bought (L z : ℕ) : Bought L (index z) :=
  ⟨7,outer z,caller_eq z,new_price L z⟩

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L z : ℕ) :
    Goal (U L) P (index z) := Row314D7Unified.buy inv (bought L z)

theorem cofinal (L bound : ℕ) :
    ∃ h, bound < h ∧ Row314ShieldFloor.Explicit' h ∧ ¬Row314D7Full.Cut h ∧
      ¬Row314D7Rank.Cut h ∧ Bought L h := by
  have hit := strict_pair L bound
  exact ⟨index bound, by unfold index outer; omega, hit.1,hit.2.1,hit.2.2.1,bought L bound⟩

#print axioms strict_pair
#print axioms pay
#print axioms cofinal
end CollatzConjecture.Row314D7CascadeExample

namespace CollatzConjecture.Row314D7Pencil

open Row314D7Unified (U V Bought)
open Row314D7Kernel (Splus)
open Row314TariffBottom (Tight parent Goal)
open Row314ShieldFloor (Kept')
open Row314TwoFamilyIndependentFootprints (Shield)
open ThreeHeightSixGateCertificates (value)
open TwoHelperBook (B D E)
open Row314D7Cost (Path)

set_option maxHeartbeats 16000000
set_option maxRecDepth 40000

/-- The old Shield buyer stays in the catalogue and the outer E comparison
is always on the five-unit family. The free 39-step instance is w=246+1024z. -/
def t (w : ℕ) := 63600213+382205952*w
def k (w : ℕ) := 1395889+8388608*w
def h (w : ℕ) := Row314D7Explicit.index (t w)
def child (w : ℕ) := 29477+177147*w

theorem buyer (w : ℕ) : parent (h w) = B 7 (t w) :=
  Row314D7Explicit.caller_eq (t w)

theorem catalogue (w : ℕ) :
    value Row314ShieldCatalogueCoverage.caller (k w) = parent (h w) := by
  rw [buyer,Row314ShieldCatalogueCoverage.row_seven]
  unfold t k
  omega

theorem held (w : ℕ) : Shield (parent (h w)) := by
  rw [←catalogue]
  exact Row314ShieldOutsideAtMiddle.caller_shield _

theorem explicit (w : ℕ) : Row314ShieldFloor.Explicit' (h w) := by
  have eq : Row314ShieldCatalogueCoverage.index (k w) = h w := by
    unfold Row314ShieldCatalogueCoverage.index k h Row314D7Explicit.index t
    omega
  have prev := Row314ShieldOutsideAtMiddle.explicit_location (k w)
  rw [eq] at prev
  exact ⟨Or.inl ⟨Row314D7Explicit.index_even (t w),held w⟩,prev.2⟩

theorem unique {v : Fin 46} {r w : ℕ} (same : parent (h w) = B v r) :
    v = 7 ∧ r=t w := by
  have only : v=7 := Row314ShieldCatalogueCoverage.raw_rows _ _ _ ((catalogue w).trans same)
  refine ⟨only,?_⟩
  rw [only,buyer] at same
  change 12283282+18874368*t w=12283282+18874368*r at same
  omega

theorem child_eq (w : ℕ) : E 7 (t w)=Row314D7Full.b (child w) := by
  change 91090+139968*t w = 238775698+301989888*child w
  unfold t child
  omega

theorem tight (w : ℕ) : Tight Splus Kept' (h w) :=
  Or.inl ⟨Row314D7Explicit.index_even (t w),Or.inl (held w)⟩

theorem second (L w : ℕ) : U L (E 7 (t w)) < U L (parent (h w)) := by
  obtain ⟨_,one,small,_⟩ := Row314D7Book.book_bounds 7 (t w)
  rw [←buyer] at small
  apply Row314D7Unified.derived_order (tight w) (Row314D7Explicit.no_special (t w))
    (Or.inl (Row314D7Explicit.index_even (t w))) one small
  rw [child_eq]
  exact .full (child w)

/-- Exact reduction of the whole 46-row direct book test here. It does not
characterize all possible ways of discharging a callback. -/
theorem bought_iff (L w : ℕ) : Bought L (h w) ↔
    Path (V L) (V L (parent (h w))) (D 7 (t w)) (9*D 7 (t w)-1) := by
  obtain ⟨⟨one,small,_⟩,_⟩ := Row314D7Book.book_bounds 7 (t w)
  rw [←buyer] at small
  have test := Row314D7Unified.one_order_iff (L:=L) (tight w) (Row314D7Explicit.no_special (t w))
    (Or.inl (Row314D7Explicit.index_even (t w))) one small
  constructor
  · rintro ⟨v,r,eq,cost⟩
    obtain ⟨rfl,rfl⟩ := unique eq
    exact test.mp (max_lt_iff.mp cost).1
  intro path
  exact ⟨7,t w,buyer w,max_lt_iff.mpr ⟨test.mpr path,second L w⟩⟩

theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L w : ℕ)
    (path : Path (V L) (V L (parent (h w))) (D 7 (t w)) (9*D 7 (t w)-1)) :
    Goal (U L) P (h w) := Row314D7Unified.buy inv ((bought_iff L w).mpr path)

theorem free (L z : ℕ) : Bought L (h (246+1024*z)) := by
  apply (bought_iff _ _).mpr
  apply Row314D7Cost.of_meets
  have eq : t (246+1024*z) = Row314D7Floor.NestedWitness.outerT z := by
    unfold t Row314D7Floor.NestedWitness.outerT
    omega
  rw [eq]
  exact Row314D7Floor.NestedWitness.d_meets z

#print axioms explicit
#print axioms bought_iff
#print axioms pay
#print axioms free
end CollatzConjecture.Row314D7Pencil

namespace CollatzConjecture.Row314D7Factor

open TwoHelperPath (limb)
open ThreeLowPairRank (Q)
open Row314D7Cost (Supports)
open Row314D7Cost (Path)
open private labels from Collatz.Community.Ledger.TwoHelperPath

private theorem agree_iff {P : ℕ → Prop} (x : ℕ) (s : Bool) :
    Q P x ↔ (P (limb x s) ↔ P (limb x (!s))) := by
  cases s
  · exact Iff.rfl
  · exact ⟨Iff.symm,Iff.symm⟩

/-- Cancel a paid second comparison, in either orientation and without
changing the absolute budget. The reverse direction works for any proof
of the buyer's comparison, including proofs unrelated to this book. -/
theorem cancel_second {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b d e : ℕ} {a c : Bool} (route : TwoHelperPath.Path b d e a c)
    (paid : Q P e) : Q P b ↔ Q P d := by
  obtain ⟨left,mid,right⟩ := route
  have l := labels inv left
  have r := (labels inv mid).trans (((agree_iff e c).mp paid).symm.trans (labels inv right))
  exact ⟨fun full => (agree_iff d a).mpr (l.symm.trans (full.trans r.symm)),
    fun first => l.trans (((agree_iff d a).mp first).trans r)⟩

theorem cancel_first {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {b d e : ℕ} {a c : Bool} (route : TwoHelperPath.Path b d e a c)
    (paid : Q P d) : Q P b ↔ Q P e := by
  obtain ⟨left,mid,right⟩ := route
  have l := (labels inv left).trans (((agree_iff d a).mp paid).trans (labels inv mid))
  have r := labels inv right
  exact ⟨fun full => (agree_iff e c).mpr (r.trans (full.symm.trans l)),
    fun last => l.trans (((agree_iff e c).mp last).symm.trans r)⟩

theorem path_iff_first {W : ℕ → ℕ} {k b d e : ℕ} {a c : Bool}
    (route : TwoHelperPath.Path b d e a c) (paid : Path W k e (9*e-1)) :
    Path W k b (9*b-1) ↔ Path W k d (9*d-1) := by
  have pe := (Row314D7Cost.supports_iff_path _ _ _).mpr paid
  rw [← Row314D7Cost.supports_iff_path, ← Row314D7Cost.supports_iff_path]
  exact ⟨fun h P inv below => (cancel_second inv route (pe P inv below)).mp (h P inv below),
    fun h P inv below => (cancel_second inv route (pe P inv below)).mpr (h P inv below)⟩

theorem path_iff_second {W : ℕ → ℕ} {k b d e : ℕ} {a c : Bool}
    (route : TwoHelperPath.Path b d e a c) (paid : Path W k d (9*d-1)) :
    Path W k b (9*b-1) ↔ Path W k e (9*e-1) := by
  have pd := (Row314D7Cost.supports_iff_path _ _ _).mpr paid
  rw [← Row314D7Cost.supports_iff_path, ← Row314D7Cost.supports_iff_path]
  exact ⟨fun h P inv below => (cancel_first inv route (pd P inv below)).mp (h P inv below),
    fun h P inv below => (cancel_first inv route (pd P inv below)).mpr (h P inv below)⟩

end CollatzConjecture.Row314D7Factor

namespace CollatzConjecture.Row314D7Pencil
open Row314D7Unified (V U Bought)
open Row314TariffBottom (parent)
open Row314D7Cost (Path)
open TwoHelperBook (B D E)

/-- On the whole pencil, the one two-helper test at U detects *any*
funded path from the caller to its upper arm at V. -/
theorem exact_test (L w : ℕ) :
    Bought L (h w) ↔
      Path (V L) (V L (parent (h w))) (parent (h w)) (9*parent (h w)-1) := by
  obtain ⟨_,one,small,_⟩ := Row314D7Book.book_bounds 7 (t w)
  rw [←buyer] at small
  have paid := (Row314D7Unified.one_order_iff (tight w) (Row314D7Explicit.no_special (t w))
    (Or.inl (Row314D7Explicit.index_even (t w))) one small).mp (second L w)
  have equivalence := Row314D7Factor.path_iff_first (TwoHelperBook.contacts 7 (t w)) paid
  rw [←buyer] at equivalence
  exact (bought_iff L w).trans equivalence.symm

/-- The path test is equally exact at the certified rank itself. -/
theorem exact_certified (L w : ℕ) :
    Bought L (h w) ↔
      Path (U L) (U L (parent (h w))) (parent (h w)) (9*parent (h w)-1) := by
  rw [exact_test,←Row314D7Cost.supports_iff_path,←Row314D7Cost.supports_iff_path]
  exact ⟨fun certificate P inv => (Row314D7Unified.replay inv L (h w)).mp (certificate P inv),
    fun certificate P inv => (Row314D7Unified.replay inv L (h w)).mpr (certificate P inv)⟩

#print axioms exact_test
#print axioms exact_certified
end CollatzConjecture.Row314D7Pencil
