import Collatz.Community.Ledger.Zero81RankPurchases

namespace CollatzConjecture.Zero81LongReversalTariff
open Function TriplingNineStackedThree
open ThreeHeightSixGateCertificates (Form value endpoint upper Height6)
open ThreeHeightFourNineRank (Nine)
open private endpoint_value upper_value mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def start (i : Fin 4) : ℕ := ![850369015,5442019255,124538707,8870601025] i
def stride (i : Fin 4) : ℕ := ![1162261467,10460353203,10460353203,10460353203] i
def clock (i : Fin 4) : ℕ := ![30,33,33,33] i
def offset (i : Fin 4) : ℕ := ![14802422503,120098202143,120642397727,120460999199] i

def buyer (i : Fin 4) : Form := ⟨244+576*start i,576*stride i⟩
def donor (i : Fin 4) : Form :=
  ⟨((2^clock i)*(244+576*start i+12)-offset i)/stride i,576*2^clock i⟩
abbrev B (i : Fin 4) (n : ℕ) := value (buyer i) n
abbrev C (i : Fin 4) (n : ℕ) := value (donor i) n

def excluded (i : Fin 4) : List ℕ :=
  ![[3,5,6,8,10,15,17,19,24],[3,7,14,16,19,21,23,25,26],
    [6,8,11,13,15,17,18,22,26],[1,2,6,10,17,19,22,24,26]] i

def funded (i : Fin 4) (n : ℕ) : Prop := n%27 ∉ excluded i

theorem physical (i : Fin 4) (n : ℕ) : B i n = 244+576*(start i+stride i*n) := by
  change (244+576*start i)+(576*stride i)*n = 244+576*(start i+stride i*n)
  ring

theorem donor_formula (i : Fin 4) (n : ℕ) :
    C i n = (2^clock i*(B i n+12)-offset i)/stride i := by
  have head : 2^clock i*((buyer i).constant+12) =
      offset i+stride i*(donor i).constant := by fin_cases i <;> decide +kernel
  have slope : 2^clock i*(buyer i).slope =
      stride i*(donor i).slope := by fin_cases i <;> decide +kernel
  have h : 2^clock i*(B i n+12) = offset i+stride i*(C i n) := by
    change 2^clock i*((buyer i).constant+(buyer i).slope*n+12) =
      offset i+stride i*((donor i).constant+(donor i).slope*n)
    calc
      _ = 2^clock i*((buyer i).constant+12)+(2^clock i*(buyer i).slope)*n := by ring
      _ = _ := by rw [head,slope]; ring
  rw [h, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by fin_cases i <;> decide +kernel)]

private theorem cpos (i : Fin 4) (n : ℕ) : 0<C i n :=
  Nat.add_pos_left (by fin_cases i <;> decide +kernel) _

private theorem csmall (i : Fin 4) (n : ℕ) : C i n<B i n :=
  Nat.add_lt_add_of_lt_of_le (by fin_cases i <;> decide +kernel)
    (Nat.mul_le_mul_right _ (by fin_cases i <;> decide +kernel))

private theorem b_c_bound (i : Fin 4) (n : ℕ) : B i n ≤ 2*C i n := by
  change (buyer i).constant+(buyer i).slope*n ≤
    2*((donor i).constant+(donor i).slope*n)
  rw [Nat.mul_add,←Nat.mul_assoc]
  exact Nat.add_le_add (by fin_cases i <;> decide +kernel)
    (Nat.mul_le_mul_right _ (by fin_cases i <;> decide +kernel))

private theorem phase (i : Fin 4) (n : ℕ) : C i n%1152=667 :=
  mod_val _ n _ _ (by fin_cases i <;> decide +kernel) (by fin_cases i <;> decide +kernel)

private theorem c_mod_at (i : Fin 4) (n m : ℕ) (flat : ((donor i).slope*27)%m=0) :
    C i n%m = ((donor i).constant+(donor i).slope*(n%27))%m := by
  let f : Form := ⟨(donor i).constant+(donor i).slope*(n%27), (donor i).slope*27⟩
  have eq : C i n = value f (n/27) := by
    change (donor i).constant+(donor i).slope*n =
      (donor i).constant+(donor i).slope*(n%27)+((donor i).slope*27)*(n/27)
    conv_lhs => rw [← Nat.mod_add_div n 27]
    ring
  rw [eq]
  exact mod_val f _ _ _ rfl flat

private theorem residues (i : Fin 4) (r : Fin 27) :
    (((donor i).constant+(donor i).slope*r.val)%248832 ∈
      [1819,11035,57115,66331,93979,158491,167707,176923,241435] ↔ r.val ∈ excluded i) ∧
    (r.val ∉ excluded i → ((donor i).constant+(donor i).slope*r.val)%82944≠11035) := by
  fin_cases i <;> fin_cases r <;> decide +kernel

private theorem no_mark (i : Fin 4) (n : ℕ) (ok : funded i n) : C i n%82944≠11035 := by
  rw [c_mod_at i n _ (by fin_cases i <;> decide +kernel)]
  exact (residues i ⟨n%27,Nat.mod_lt n (by decide)⟩).2 ok

theorem nine_iff (i : Fin 4) (n : ℕ) : Nine (C i n) ↔ ¬funded i n := by
  have h := (residues i ⟨n%27,Nat.mod_lt n (by decide)⟩).1
  unfold Nine funded
  rw [c_mod_at i n _ (by fin_cases i <;> decide +kernel)]
  exact h.trans not_not.symm

private theorem buyer_bot (i : Fin 4) (n : ℕ) : Bottom (B i n) :=
  Or.inl (by rw [physical]; omega)

private theorem donor_bot (i : Fin 4) (n : ℕ) : Bottom (C i n) :=
  Or.inr (Or.inl (by have := phase i n; omega))

private theorem buyer_cap (i : Fin 4) (n : ℕ) :
    ThreeHeightSixRank.W (B i n) ≤ 2102928824402888884224*B i n := by
  have buyerRow : B i n%288=244 := by rw [physical]; omega
  have low : ¬2^8∣56+72*(B i n/288) := by
    rw [physical]
    obtain ⟨_,test⟩ := Zero81HeightThreeCells.height (start i+stride i*n)
    have e : (244+576*(start i+stride i*n))/288 = 2*(start i+stride i*n) := by omega
    rw [e]
    exact test
  have cheap : ThreeCompanionSevenRank.Cheap7 (B i n) := Or.inl ⟨buyerRow,low⟩
  have not6 : ¬Height6 (B i n) := fun h => by have := h.1; omega
  unfold ThreeHeightSixRank.W ThreeCompanionSevenRank.W
  rw [ite_eq_left ⟨cheap,not6⟩,ite_eq_left cheap]
  exact ThreeDeepShiftRank.w_cheap_le _ (Or.inl ⟨buyerRow,low⟩)

private theorem donor_nine_floor (i : Fin 4) (n : ℕ) (nine : Nine (C i n)) :
    81*ThreeDeepShiftRank.K*C i n ≤ ThreeHeightSixRank.W (C i n) := by
  have residue := phase i n
  have off : ¬ThreeDeepShiftRank.Cheap (C i n) := by
    rintro (⟨bad,_⟩|⟨_,_,_,absent⟩|⟨bad,_,_,_⟩)
    · omega
    · exact absent nine
    · omega
  have off7 : ¬ThreeCompanionSevenRank.Cheap7 (C i n) := by
    rintro (⟨bad,_⟩|⟨_,_,_,absent⟩|⟨bad,_,_,_⟩)
    · omega
    · exact absent nine
    · omega
  have lower := ThreeDeepShiftRank.w_caller_floor _ (donor_bot i n) off
  exact lower.trans ((show ThreeDeepShiftRank.W (C i n) ≤ ThreeCompanionSevenRank.W (C i n) by
    unfold ThreeCompanionSevenRank.W
    rw [ite_eq_right off7]
    exact Nat.le_mul_of_pos_left _ (by decide +kernel)).trans (by
      unfold ThreeHeightSixRank.W
      rw [ite_eq_right (fun hit => off7 hit.1)]
      exact Nat.le_mul_of_pos_left _ (by decide +kernel)))

theorem affordable_iff (i : Fin 4) (n : ℕ) :
    ThreeHeightSixRank.W (C i n)<ThreeHeightSixRank.W (B i n) ↔ funded i n := by
  constructor
  · intro cheaper
    by_contra no
    have nine := (nine_iff i n).mpr no
    have reverse : ThreeHeightSixRank.W (B i n) ≤ ThreeHeightSixRank.W (C i n) := by
      calc
        _ ≤ 2102928824402888884224*B i n := buyer_cap i n
        _ ≤ 2102928824402888884224*(2*C i n) := Nat.mul_le_mul_left _ (b_c_bound i n)
        _ = (2102928824402888884224*2)*C i n := by rw [Nat.mul_assoc]
        _ ≤ 81*ThreeDeepShiftRank.K*C i n := Nat.mul_le_mul_right _ (by decide +kernel)
        _ ≤ _ := donor_nine_floor i n nine
    exact (Nat.not_lt_of_ge reverse) cheaper
  · intro ok
    have safe : Zero81RankPurchases.Safe (C i n) :=
      ⟨no_mark i n ok, fun nine => (nine_iff i n).mp nine ok⟩
    rw [Zero81RankPurchases.successorPrice _ (Or.inr (phase i n)) safe]
    exact (Nat.mul_lt_mul_of_pos_left (csmall i n) (by decide : 0<81)).trans_le
      (Zero81RankPurchases.floor _ (buyer_bot i n))

theorem contacts (i : Fin 4) (n : ℕ) :
    shortcutStep^[clock i] (C i n) = 9*B i n-1 ∧
    shortcutStep^[clock i] (9*C i n-1) = B i n := by
  have dc : 2^clock i ∣ (donor i).slope := by fin_cases i <;> decide +kernel
  have dc' : 2^clock i ∣ (upper (donor i)).slope := by fin_cases i <;> decide +kernel
  have pC : 0<(donor i).constant := by fin_cases i <;> decide +kernel
  have pB : 0<(buyer i).constant := by fin_cases i <;> decide +kernel
  have first : endpoint (donor i) (clock i) = upper (buyer i) := by fin_cases i <;> decide +kernel
  have second : endpoint (upper (donor i)) (clock i) = buyer i := by fin_cases i <;> decide +kernel
  constructor
  · rw [endpoint_value _ _ _ dc,first,upper_value _ _ pB]
  · rw [←upper_value _ _ pC,endpoint_value _ _ _ dc',second]

private theorem label {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t x : ℕ) :
    P x↔P (shortcutStep^[t] x) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply'];exact ih.trans (inv _)

theorem paid {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (i : Fin 4) (n : ℕ)
    (ok : funded i n) (below : TriplingAgreementBelowWith ThreeHeightSixRank.W P (B i n)) :
    P (B i n)↔P (9*B i n-1) := by
  have unit : C i n%9=1 := by have := phase i n; omega
  have donorPaid := below (C i n) (cpos i n) unit ((affordable_iff i n).mpr ok)
  have left := label inv (clock i) (C i n)
  have right := label inv (clock i) (9*C i n-1)
  rw [(contacts i n).1] at left
  rw [(contacts i n).2] at right
  exact right.symm.trans (donorPaid.symm.trans left)

def Removed (b : ℕ) : Prop := ∃ (i : Fin 4) (n : ℕ), funded i n ∧ b=B i n

theorem row224 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ k, ¬2^8∣56+72*k →
      TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) ↔
    (∀ k, ¬2^8∣56+72*k → ¬Removed (244+288*k) →
      TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
      (P (244+288*k) ↔ P (9*(244+288*k)-1))) := by
  constructor
  · intro all k low _; exact all k low
  · intro narrow k low below
    by_cases cut : Removed (244+288*k)
    · obtain ⟨i,n,ok,eq⟩ := cut
      rw [eq] at below ⊢
      exact paid inv i n ok below
    · exact narrow k low cut below

theorem remaining {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) :
    (∀ n : ℕ,0<n → n%9=1 → (P n↔P (9*n-1))) ↔
    ((∀ k, ¬2^8∣56+72*k → ¬Removed (244+288*k) →
      TriplingAgreementBelowWith ThreeHeightSixRank.W P (244+288*k) →
       (P (244+288*k)↔P (9*(244+288*k)-1))) ∧
     (∀ i, ¬2^6∣272+432*i → i%576≠76 → ¬Nine (91+144*i) →
       TriplingAgreementBelowWith ThreeHeightSixRank.W P (91+144*i) →
       (P (91+144*i) ↔ P (9*(91+144*i)-1))) ∧
     (∀ h, ¬ (2^6∣46+162*h ∨ 2^7∣56+216*h ∨
       ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
       TriplingAgreementBelowWith ThreeHeightSixRank.W P (82+288*h) →
       (P (82+288*h) ↔ P (9*(82+288*h)-1)))) :=
  (ThreeHeightSixRank.residue_agreement_iff_remaining inv).trans
    (and_congr (row224 inv) Iff.rfl)

end CollatzConjecture.Zero81LongReversalTariff
