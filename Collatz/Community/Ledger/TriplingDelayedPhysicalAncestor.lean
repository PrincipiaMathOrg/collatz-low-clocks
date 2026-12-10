import Collatz.Community.Ledger.TriplingDelayedPhysicalBankShare

/-! A whole affine column has a 77-step upper ancestor. At the explicit row-zero
parent below it pays after the full one-block bank has failed. -/
namespace CollatzConjecture.DelayedPhysicalAncestor
open Function FullHorizonOccupancy TriplingForwardEndpointResidual
open DelayedPhysicalBankShare
open private J N M row paid_ray from Collatz.Community.Ledger.TriplingDelayedVisitorShare
open private excludes_two from Collatz.Community.Ledger.TriplingDelayedTwentyOneVisitor
open private bank_charges word_charges from Collatz.Community.Ledger.TriplingDelayedPhysicalBankShare
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option exponentiation.threshold 512

def index (v : ℕ) := 2*(J+2^180*(1355016459755523363016882396+3^58*v))
def parent (v : ℕ) := 10+144*index v
def visitor (v : ℕ) := 2131918807810408148256635133179748009793944010521439034817157851318547543752703+2^262*v

/-- The two affine slopes agree after 77 steps, 62 of them odd.
Every visitor costs less than the original wallet. -/
theorem column (v : ℕ) : shortcutStep^[77] (visitor v)=9*parent v-1 ∧
    0<visitor v ∧ 196609*visitor v≤parent v := by
  let a : ℕ := 2131918807810408148256635133179748009793944010521439034817157851318547543752703
  let u : ℕ := 9*parent 0-1
  have val : shortcutStep^[77] a=u := by decide +kernel
  have sl : shortcutSlope 77 a=3^62 := by decide +kernel
  have base : 0<a := by decide +kernel
  have gain : 196609*a≤parent 0 := by decide +kernel
  have slope : 196609*2^262 ≤ 288*2^180*3^58 := by decide +kernel
  have lin : parent v=parent 0+(288*2^180*3^58)*v := by unfold parent index; ring
  have diff : 9*parent v-1=u+3^62*(2^185*v) := by
    have pos : 0<9*parent 0 := by decide +kernel
    rw [lin]; dsimp only [u]; omega
  have rep : visitor v=a+2^77*(2^185*v) := by dsimp [visitor,a]; ring
  constructor
  · rw [rep,shortcutIterate_add_pow,val,sl,diff]
  · have sv := Nat.mul_le_mul_right v slope
    change 0<a+2^262*v ∧ 196609*(a+2^262*v)≤parent v
    rw [lin]; omega

theorem short_on_column (v : ℕ) :
    TriplingShortAncestorResidual.shortAncestor (parent v) (9*parent v-1)=true := by
  obtain ⟨hit,yp,price⟩ := column v
  have bp : 0<parent v := by unfold parent; omega
  have low : 2^76≤parent v := by unfold parent index; norm_num [J]; omega
  have big := (Nat.le_log2 bp.ne').mpr low
  exact (TriplingShortAncestorResidual.shortAncestor_iff ..).mpr ⟨visitor v,77,yp,price,by omega,hit⟩

/-- A certified sparse input where the complete one-block bank misses, yet R4
accepts through the explicitly supplied mixed 77-step ancestor. -/
theorem sparse_witness : TriplingMersenneSupport.S (parent 172) ∧
    TwentyOneVisitor.Remaining (index 172) ∧ DelayedTwentyOneVisitor.Paid (index 172) ∧
    TriplingExactWordDecision.improved (index 172)=false ∧
    TriplingFullHorizonResidual.test4 (index 172)=true := by
  let k := index 172
  let B := parent 172
  let n := 4*B-1
  let x := 6*B-1
  let y := 1355016459755523363016882396+3^58*172
  have base : n=N+M*y := by decide +kernel
  have live : Live n := (live_iff_drops (by decide +kernel : 0<n)).mpr (by decide +kernel)
  have rr := row base live
  have sparse : TriplingMersenneSupport.S B := rr.1
  have miss : ¬forwardTest B (9*B-1) := rr.2
  have pay : DelayedTwentyOneVisitor.Paid k := paid_ray y
  have earlier := excludes_two (J+2^180*y)
  have shape : 2*x=3*n+1 := by decide +kernel
  have phase : x ≡ 32 [MOD 3^9] := by decide +kernel
  have noCharge : ¬Charged n := by
    rintro ⟨z,d,eq,late,clock,_⟩
    have same : z=x := by omega
    rw [same] at clock
    have bits : (x+1).log2=290 := by decide +kernel
    omega
  have old : ¬good k := by
    rintro ⟨_,f|w⟩
    · exact miss f
    · exact noCharge (word_charges shape phase w)
  have noBank : TriplingExactWordDecision.improved k=false := by
    cases e : TriplingExactWordDecision.improved k with
    | false => rfl
    | true =>
      change (_ && (ResistantTwoBlockNative.forwardCheck B (9*B-1) ||
        TriplingExactWordDecision.bank B x))=true at e
      obtain f|b := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).2
      · exact False.elim (miss ((ResistantTwoBlockNative.forwardCheck_true ..).mp f))
      · have bank := (@TriplingExactWordDecision.bank_iff B x (by decide +kernel)).mp b
        exact False.elim (noCharge (bank_charges (B:=B) (by decide +kernel) rfl shape phase bank))
  have r4 := (remaining_recognizers pay noBank).2.2
  exact ⟨sparse,⟨⟨old,earlier.2⟩,earlier.1⟩,pay,noBank,r4.trans (short_on_column 172)⟩

#print axioms column
#print axioms sparse_witness
end CollatzConjecture.DelayedPhysicalAncestor
