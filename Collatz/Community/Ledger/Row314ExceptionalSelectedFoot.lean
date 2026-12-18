import Collatz.Community.Ledger.Row314BatchPointed
import Collatz.Community.Ledger.Row314PublicPairedContacts

/-! A selected Foot owner for the crossed 48/67 helper on the broad
exceptional menu. This proves the Keep and terminal conditions. The
residual and old-weight comparisons are deliberately left separate. -/
namespace CollatzConjecture.Row314ExceptionalSelectedFoot
open Row314CommonRank (Guard parent)
open Row314CompFiveGraph (book Used)
open Row314CompFiveLocate (pick take45 take37)
open Row314EnvelopePaths (Claim)
open Row314EnvelopeLocate (Contact)
open Row314FootRank (Foot b243_44)
open Row314TwoFamilyIndependentPointed (Keep)
open ThreeHeightSixGateCertificates (value)
open private join_eq from Collatz.Community.Ledger.Row314PublicPairedContacts
open private upper_value from Collatz.Ledger.TriplingLowerPositiveAffine
set_option maxRecDepth 50000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

def buyer : TriplingLowerAffineForm := ⟨16126576134864274,16231265527136256⟩
def helper : TriplingLowerAffineForm := ⟨7037861819407215174034,7083549724304467820544⟩
def w (t : ℕ) := 804104 + 1594323*t
def h (t : ℕ) := 2472186504068549999820263 + 4901678058638138910179328*t
def u (t : ℕ) := 635850438289236111064 + 1260719665287587168256*t
def claim : Claim := ⟨⟨988210,1119744⟩,5981906280265614369758987641524901539⟩

theorem contacts (v : ℕ) :
    shortcutStep^[15] (9 * buyer.value v - 1) = shortcutStep^[48] (helper.value v) ∧
    shortcutStep^[34] (buyer.value v) = shortcutStep^[67] (9 * helper.value v - 1) := by
  have hi := join_eq (show buyer.upper.Joins helper 15 48 by decide +kernel) v
  have lo := join_eq (show buyer.Joins helper.upper 34 67 by decide +kernel) v
  rw [upper_value (show 0 < buyer.seed by decide)] at hi
  rw [upper_value (show 0 < helper.seed by decide)] at lo
  exact ⟨hi,lo⟩

theorem physical (t : ℕ) : helper.value (w t) = 8 * parent (h t) + 2 := by
  simp only [helper, TriplingLowerAffineForm.value,w,parent,h]
  omega

theorem own (t : ℕ) : Row314OwnTwoLift.OwnOne (helper.value (w t)) := by
  rw [physical]
  unfold Row314OwnTwoLift.OwnOne parent h
  constructor <;> omega

theorem guard (t : ℕ) : Guard (h t) := by
  unfold Guard Row314SeedContraction.Live314 Row314SeedContraction.parent h
  rintro (a|b|⟨g,x,eq,_⟩)
  · omega
  · omega
  · rw [Nat.add_comm g 11, pow_add, Nat.mul_assoc] at eq
    change 3 * (82 + 288 * (2472186504068549999820263 + 4901678058638138910179328*t)) =
      278 + 4194304 * (4^g*x) at eq
    omega

theorem foot (t : ℕ) : Foot (parent (h t)) := by
  refine ⟨b243_44,.of243_44,⟨⟨740957987890,626913312768⟩,17,true⟩,
    List.mem_of_getElem? (show b243_44[5]? = some ⟨⟨740957987890,626913312768⟩,17,true⟩ from rfl), ?_⟩
  change parent (h t) % 626913312768 = 740957987890 % 626913312768
  unfold parent h
  omega

theorem kept (t : ℕ) : Keep (parent (h t)) := Or.inl (Or.inl (foot t))

private theorem selected (p : ℕ) : pick (428+486*p) = some ⟨2145,claim,p⟩ := by
  let x := 428 + 486*p
  change (if x%3=0 then _ else if x%3=1 then _ else _) = _
  rw [if_neg (show x%3≠0 by unfold x; omega), if_neg (show x%3≠1 by unfold x; omega)]
  change take45 (0 + 1*(x/3)) = _
  let y := 142+162*p
  rw [show 0 + 1*(x/3) = y by unfold x y; omega]
  change (if y%3=0 then _ else if y%3=1 then _ else _) = _
  rw [if_neg (show y%3≠0 by unfold y; omega), if_pos (show y%3=1 by unfold y; omega)]
  change (if y/3%3=0 then _ else if y/3%3=1 then _ else _) = _
  rw [if_neg (show y/3%3≠0 by unfold y; omega), if_neg (show y/3%3≠1 by unfold y; omega)]
  change take37 (0 + 1*(y/3/3)) = _
  let z := 15+18*p
  rw [show 0 + 1*(y/3/3) = z by unfold y z; omega]
  change (if z%3=0 then _ else if z%3=1 then _ else _) = _
  rw [if_pos (show z%3=0 by unfold z; omega)]
  change (if z/3%3=0 then _ else if z/3%3=1 then _ else _) = _
  rw [if_neg (show z/3%3≠0 by unfold z; omega), if_neg (show z/3%3≠1 by unfold z; omega)]
  change (if z/3/3%2=0 then _ else _) = _
  rw [if_neg (show z/3/3%2≠0 by unfold z; omega)]
  change some (⟨2145,claim,0 + 1*(z/3/3/2)⟩ : Contact) = _
  rw [show 0 + 1*(z/3/3/2) = p by unfold z; omega]

theorem chosen (t : ℕ) : pick (h t/8) = some ⟨2145,claim,u t⟩ := by
  rw [show h t/8 = 428+486*(u t) by unfold h u; omega]
  exact selected _

private def hasEdge : Bool :=
  match book.get 2145 with
  | none => false
  | some n => n.edges.any (fun e =>
      decide (e.prior = none ∧ e.gate.form = ⟨7905682,8957952⟩))

private theorem primitive (p : ℕ) : Used 2145 p (7905682 + 8957952*p) := by
  have ok : hasEdge = true := by decide +kernel
  unfold hasEdge at ok
  split at ok
  · contradiction
  · rename_i n found
    obtain ⟨e,mem,tag⟩ := List.any_eq_true.mp ok
    obtain ⟨bare,form⟩ : e.prior = none ∧ e.gate.form = ⟨7905682,8957952⟩ :=
      of_decide_eq_true tag
    have viaEdge : Used 2145 p (value e.gate.form p) := .primitive found mem bare
    rw [form] at viaEdge
    exact viaEdge

theorem terminal (t : ℕ) : Row314CostedPointed.terminal (h t) (helper.value (w t)) := by
  refine ⟨⟨2145,claim,u t⟩,chosen t,?_,?_⟩
  · rw [physical,show 8 * parent (h t) + 2 = 7905682 + 8957952*u t by unfold parent h u; omega]
    exact primitive (u t)
  · rw [physical]
    change 8 * parent (h t) + 2 ≤ 5981906280265614369758987641524901539 * parent (h t)
    unfold parent
    omega

theorem selected_foot (t : ℕ) :
    Row314OwnTwoLift.OwnOne (helper.value (w t)) ∧ Guard (h t) ∧ h t % 8 = 7 ∧
    Row314CostedPointed.terminal (h t) (helper.value (w t)) ∧ Keep (parent (h t)) :=
  ⟨own t,guard t,by unfold h; omega,terminal t,kept t⟩

#print axioms contacts
#print axioms selected_foot
end CollatzConjecture.Row314ExceptionalSelectedFoot
