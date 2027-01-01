import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.OneFamilyRetainedSource
import Collatz.Community.Ledger.TriplingSparseLowerLabel
import Mathlib.Order.InitialSeg
import Mathlib.Tactic.Ring

namespace CollatzConjecture.OneFamilyLateSignedUpper
open Function
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- A binary address with an odd opening, a run of halvings and a fixed signed tail.
All operands in the test are natural numbers. -/
def Address (B : ℕ) : Prop :=
  ∃ v e d t w : ℕ, B = 10 + 144*v ∧ 77 ≤ e ∧ 17 + 243*v = 2^e*t ∧
    3^e*(9*t) = 2^d*(2^76-6329+2^76*w)+1 ∧ 3^40*(w+1) ≤ 16*B+4

private theorem odd_run (e t : ℕ) (hp : 0 < t) :
    shortcutStep^[e] (2^e*t-1) = 3^e*t-1 := by
  induction e generalizing t with
  | zero => simp
  | succ e ih =>
    have pos : 0 < 2^e*t := Nat.mul_pos (Nat.pow_pos (by decide)) hp
    have arg : 2^(e+1)*t = 2*(2^e*t) := by rw [pow_succ']; ring
    have one : shortcutStep (2*(2^e*t)-1) = 3*(2^e*t)-1 := by
      change (if Even (2*(2^e*t)-1) then _ else _) = _
      rw [ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    rw [iterate_succ_apply, arg, one, show 3*(2^e*t)-1 = 2^e*(3*t)-1 by ring_nf, ih _ (by omega)]
    rw [pow_succ']; ring_nf

private theorem halves (d n : ℕ) : shortcutStep^[d] (2^d*n) = n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', iterate_succ_apply, Nat.mul_assoc]
    have step : shortcutStep (2*(2^d*n)) = 2^d*n := by
      change (if Even (2*(2^d*n)) then _ else _) = _
      rw [ite_eq_left (by exact ⟨2^d*n, by omega⟩)]
      omega
    rwa [step]

/-- Every natural lift of the 76-step word meets the same 40-odd donor family. -/
theorem signed_tail (w : ℕ) :
    shortcutStep^[76] (2^76-6329+2^76*w) = shortcutStep^[40] (2^40*(w+1)-1) := by
  rw [shortcutIterate_add_pow, odd_run 40 (w+1) (by omega)]
  have a : shortcutStep^[76] (2^76-6329) = 3^40-1 := by decide +kernel
  have b : shortcutSlope 76 (2^76-6329) = 3^40 := by decide +kernel
  rw [a,b]
  omega

/-- The fixed signed tail can be attached after any certified upper prefix. -/
theorem frontier_meeting {U h e d t w : ℕ}
    (head : shortcutStep^[h] U + 1 = 2^e*t)
    (tail : 3^e*t = 2^d*(2^76-6329+2^76*w)+1) :
    shortcutStep^[76 + (d + (e + h))] U = shortcutStep^[40] (2^40*(w+1)-1) := by
  have tpos : 0 < t := by
    cases t with
    | zero => simp at head
    | succ t => exact Nat.succ_pos t
  have input : shortcutStep^[h] U = 2^e*t-1 := (Nat.eq_sub_of_add_eq head)
  rw [iterate_add_apply, iterate_add_apply, iterate_add_apply, input,
    odd_run e _ tpos, tail, Nat.add_sub_cancel, halves, signed_tail]

theorem upper_meeting {v e d t w : ℕ} (head : 17+243*v = 2^e*t)
    (tail : 3^e*(9*t) = 2^d*(2^76-6329+2^76*w)+1) :
    shortcutStep^[76 + (d + (e + 4))] (9*(10+144*v)-1) =
      shortcutStep^[40] (2^40*(w+1)-1) := by
  have tpos : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega, Nat.mul_zero] at head
    omega
  have upper : 9*(10+144*v)-1 = 89+16*(81*v) := by omega
  have first : shortcutStep^[4] (9*(10+144*v)-1) = 152+2187*v := by
    rw [upper, show 16 = (2:ℕ)^4 by decide, shortcutIterate_add_pow]
    rw [show shortcutStep^[4] 89 = 152 by decide +kernel, show shortcutSlope 4 89 = 27 by decide +kernel]
    omega
  have input : 152+2187*v = 2^e*(9*t)-1 := by
    have eq : 2^e*(9*t) = 9*(2^e*t) := by ring
    rw [eq,← head]
    omega
  apply frontier_meeting _ tail
  rw [first,input]
  exact Nat.sub_add_cancel (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))

private theorem iter_pos (i n : ℕ) (hp : 0 < n) : 0 < shortcutStep^[i] n := by
  induction i with
  | zero => exact hp
  | succ i ih =>
    rw [iterate_succ_apply']
    generalize shortcutStep^[i] n = y at *
    simp only [shortcutStep, Nat.even_iff]
    split <;> omega

private theorem donor_price (B w : ℕ) (room : 3^40*(w+1) ≤ 16*B+4) :
    196609*(2^40*(w+1)-1) ≤ B := by
  change 12157665459056928801*(w+1) ≤ 16*B+4 at room
  change 196609*(1099511627776*(w+1)-1) ≤ B
  omega

private theorem donor_pos (w : ℕ) : 0 < 2^40*(w+1)-1 := by
  change 0 < 1099511627776*(w+1)-1
  omega

/-- The original wallet admits any attachment of the signed word, including mixed binary prefixes. -/
theorem frontier_purchase {v h e d t w : ℕ} {P : ℕ → Prop}
    (tower : 2^77 ∣ 17+243*v)
    (head : shortcutStep^[h] (9*(10+144*v)-1)+1 = 2^e*t)
    (tail : 3^e*t = 2^d*(2^76-6329+2^76*w)+1)
    (room : 3^40*(w+1) ≤ 16*(10+144*v)+4)
    (hit : S (10+144*v)) (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (10+144*v)) : Q P (10+144*v) := by
  let B := 10+144*v
  have shape : 27*B+2=16*(17+243*v) := by dsimp [B]; ring
  have lo := (TriplingSparseLowerLabel.first_label B (17+243*v) shape tower).1
  have hi := frontier_meeting head tail
  have cheap : 196609*(2^40*(w+1)-1) ≤ B := donor_price _ w room
  have paid {z : ℕ} (pos : 0 < z) (cost : 196609*z ≤ B) : P z ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos
      (cost.trans_eq (TriplingOneFamilySparseRequests.rank_at_sparse (K := 196609) hit).symm)
  have a := (label_iterate inv 81 B).trans (paid (iter_pos _ _ (Nat.add_pos_left (by decide : 0 < 10) _)) lo.le)
  have b := (label_iterate inv (76+(d+(e+h))) (9*B-1)).trans
    ((Iff.of_eq (congrArg P hi)).trans ((label_iterate inv 40 (2^40*(w+1)-1)).symm.trans
      (paid (donor_pos w) cheap)))
  exact a.trans b.symm

theorem purchase {B : ℕ} {P : ℕ → Prop} (chart : Address B) (hit : S B)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P B) : Q P B := by
  obtain ⟨v,e,d,t,w,rfl,deep,head,tail,room⟩ := chart
  have upper : 9*(10+144*v)-1 = 89+2^4*(81*v) := by omega
  have start : shortcutStep^[4] (9*(10+144*v)-1)+1 = 2^e*(9*t) := by
    rw [upper, shortcutIterate_add_pow, show shortcutStep^[4] 89 = 152 by decide +kernel,
      show shortcutSlope 4 89 = 27 by decide +kernel, show 2^e*(9*t) = 9*(2^e*t) by ring, ←head]
    omega
  exact frontier_purchase ((pow_dvd_pow 2 deep).trans ⟨t,head⟩) start tail room hit inv below

theorem step_on : OneFamilyResidual.StepOn Address := by
  intro P inv B _ hit chart below
  exact purchase chart hit inv below

def buyer (n : ℕ) : ℕ := 203366464757560517272620081296148583745510378512105098202 + 14123478904620031718630526202217249436230299750044077654016*n

/-- A whole genuine 190/40 subfamily satisfies the test at every cofactor. -/
theorem address_190 (n : ℕ) : Address (buyer n) := by
  refine ⟨1412267116371948036615417231223254053788266517445174293+98079714615416886934934209737619787751599303819750539264*n, 77, 33, 2270980758027185416659974690747203+157716017077995389216613826000060416*n, 172394358597964826854847018422921287938+11972515182562019788602740026717047105681*n, ?_, by decide, ?_, ?_, ?_⟩ <;>
    (try unfold buyer) <;> omega

end CollatzConjecture.OneFamilyLateSignedUpper
