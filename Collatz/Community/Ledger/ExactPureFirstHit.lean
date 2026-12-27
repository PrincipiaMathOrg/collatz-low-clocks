import Collatz.Community.Ledger.CollatzFirstHitBound

namespace CollatzConjecture.ExactPureFirstHit
open Function PureExitOdds SuccessorExactEvenGate

set_option exponentiation.threshold 2200
set_option maxHeartbeats 1900000

/-- The largest affordable positive endpoint, with zero when none fits. -/
def limit (R w : ℕ) : ℕ :=
  (10 + 288 * (((w-1)/R + 278)/288)) / 196609

private theorem priceIndex (R w k : ℕ) (pr : 0 < R) (pw : 0 < w) :
    R*(10+288*k)<w ↔ k<((w-1)/R+278)/288 := by
  have idx : 10+288*k≤(w-1)/R ↔ k<((w-1)/R+278)/288 := by omega
  rw [←idx, Nat.le_div_iff_mul_le pr, Nat.mul_comm (10+288*k)]
  omega

theorem limit_iff {R w x : ℕ} (pr : 0 < R) (pw : 0 < w) :
    (∀ k, 10+288*k<196609*x → R*(10+288*k)<w) ↔ x≤limit R w := by
  let j := ((w-1)/R+278)/288
  unfold limit
  rw [Nat.le_div_iff_mul_le (by decide : 0<(196609:ℕ)), Nat.mul_comm x 196609]
  change _ ↔ 196609*x≤10+288*j
  constructor
  · intro h
    by_contra! miss
    exact (Nat.lt_irrefl j) ((priceIndex R w j pr pw).mp (h j miss))
  · intro bound k hk
    exact (priceIndex R w k pr pw).mpr (by omega : k<j)

theorem successor_iff {t x : ℕ} (pos : 0 < x) :
    rate*ExactEvenGatePrice.last x<ThreeHeightSixRank.W (MixedLateSquare.source t) ↔
      x≤limit rate (4617*MixedLateSquare.source t) := by
  have caller : ThreeHeightSixRank.W (MixedLateSquare.source t)=4617*MixedLateSquare.source t := by
    rw [PureCurrentIndices.shape t,callerPrice]
  have bp : 0<MixedLateSquare.source t := by rw [PureCurrentIndices.shape t];omega
  rw [←exactBudget pos]
  simp only [SuccessorExactEvenGate.price,caller]
  exact limit_iff (by decide +kernel) (by positivity)

theorem original_iff {t x : ℕ} (pos : 0 < x) :
    ExactEvenGatePrice.rate*ExactEvenGatePrice.last x<
      EvenCoverActualParent.W (MixedLateSquare.source t) ↔
      x≤limit ExactEvenGatePrice.rate (81000*MixedLateSquare.source t) := by
  have caller : EvenCoverActualParent.W (MixedLateSquare.source t)=81000*MixedLateSquare.source t := by
    rw [PureCurrentIndices.shape t]
    exact HeightThreeNormalForm.price (PureCurrentIndices.centre t)
  have bp : 0<MixedLateSquare.source t := by rw [PureCurrentIndices.shape t];omega
  rw [←ExactEvenGatePrice.exact pos]
  simp only [ExactEvenGatePrice.price,caller]
  exact limit_iff (by decide +kernel) (by positivity)

private theorem stepReserve (a x h : ℕ) (hx : h≤x)
    (room : a+(if Even x then 0 else 1)≤3*h+1) :
    a*(2*shortcutStep x)≤
      (a+(if Even x then 0 else 1))*(3^(if Even x then 0 else 1)*x) := by
  by_cases ev : Even x
  · have he := Nat.even_iff.mp ev
    have eq : 2*shortcutStep x=x := by
      unfold shortcutStep
      rw [ite_eq_left ev]
      omega
    rw [eq,ite_eq_left ev,Nat.add_zero,pow_zero,one_mul]
  · have ho : x%2=1 := by rw [Nat.even_iff] at ev;omega
    have eq : 2*shortcutStep x=3*x+1 := by
      unfold shortcutStep
      rw [ite_eq_right ev]
      omega
    rw [ite_eq_right ev] at room
    rw [eq,ite_eq_right ev,pow_one,Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_left (by omega) _

/-- Only odd steps spend one unit of the reserve. -/
theorem reserve (r s x h : ℕ) (room : s+odds r x≤3*h+1)
    (guard : ∀ i<r, h ≤ shortcutStep^[i] x) :
    s*(2^r*shortcutStep^[r] x)≤(s+odds r x)*(3^odds r x*x) := by
  induction r generalizing x with
  | zero => simp [odds]
  | succ r ih =>
    let y := shortcutStep x
    let z := shortcutStep^[r] y
    let o := odds r y
    let a := s+o
    let f := if Even x then 0 else 1
    let p := (3:ℕ)^o
    change s+(f+o)≤3*h+1 at room
    have g0 : h≤x := by simpa only [iterate_zero_apply] using guard 0 (by omega)
    have tail : ∀ i<r, h ≤ shortcutStep^[i] y := by
      intro i hi
      have g:=guard (i+1) (by omega)
      rwa [iterate_succ_apply] at g
    have he : a*(2*y)≤(a+f)*(3^f*x) :=
      stepReserve a x h g0 (by unfold a;omega)
    have tailRoom : s+odds r y≤3*h+1 := by change s+o≤3*h+1;omega
    have ht : s*(2^r*z)≤a*(p*y) := ih y tailRoom tail
    rw [iterate_succ_apply,pow_succ,odds,pow_add]
    change s*((2^r*2)*z)≤(s+(f+o))*((3^f*p)*x)
    calc
      _ = 2*(s*(2^r*z)) := by ring
      _ ≤ 2*(a*(p*y)) := Nat.mul_le_mul_left 2 ht
      _ = p*(a*(2*y)) := by ring
      _ ≤ p*((a+f)*(3^f*x)) := Nat.mul_le_mul_left p he
      _ = _ := by unfold a;ring

theorem firstSize (r x h : ℕ) (ph : 0 < h)
    (clock : 3^(odds r x+1)*x<(3*h-odds r x)*2^r) :
    ∃ i≤r, shortcutStep^[i] x<h := by
  by_contra miss
  have all (i : ℕ) (hi : i≤r) : h ≤ shortcutStep^[i] x :=
    Nat.le_of_not_gt (fun hit=>miss ⟨i,hi,hit⟩)
  let o := odds r x
  let a := 3*h-o
  change 3^(o+1)*x<a*2^r at clock
  have pa : 0<a := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.zero_mul] at clock
    exact (Nat.not_lt_zero _) clock
  have eq : a+o=3*h := by unfold a at pa ⊢;omega
  have rx : a*(2^r*shortcutStep^[r] x)≤(a+o)*(3^o*x) :=
    reserve r a x h (by change a+o≤3*h+1;rw [eq];omega) (fun i hi=>all i hi.le)
  have cx : h*(a*2^r)≤h*(3^(o+1)*x) := calc
    _ = (a*2^r)*h := Nat.mul_comm .. 
    _ ≤ (a*2^r)*shortcutStep^[r] x := Nat.mul_le_mul_left _ (all r le_rfl)
    _ = a*(2^r*shortcutStep^[r] x) := Nat.mul_assoc ..
    _ ≤ _ := rx
    _ = _ := by rw [eq,pow_succ];ring
  exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left cx ph)) clock

theorem firstUnder (r x H : ℕ)
    (clock : 3^(odds r x+1)*x < (3*(H+1)-odds r x)*2^r) :
    ∃ i≤r, shortcutStep^[i] x≤H := by
  obtain ⟨i,hi,y⟩:=firstSize r x (H+1) (by omega) clock
  exact ⟨i,hi,by omega⟩

open private positive from Collatz.Community.Ledger.HeightThreeCurrentWallet

theorem firstPay (t r x : ℕ) (px : 0 < x)
    (clock : 3^(odds r x+1)*x <
      (3*(limit rate (4617*MixedLateSquare.source t)+1)-odds r x)*2^r) :
    ∃ i≤r, rate*ExactEvenGatePrice.last (shortcutStep^[i] x)<
      ThreeHeightSixRank.W (MixedLateSquare.source t) := by
  obtain ⟨i,hi,hit⟩:=firstUnder r x _ clock
  exact ⟨i,hi,(successor_iff (positive i x px)).mpr hit⟩

theorem originalFirstPay (t r x : ℕ) (px : 0 < x)
    (clock : 3^(odds r x+1)*x <
      (3*(limit ExactEvenGatePrice.rate (81000*MixedLateSquare.source t)+1)-odds r x)*2^r) :
    ∃ i≤r, ExactEvenGatePrice.rate*ExactEvenGatePrice.last (shortcutStep^[i] x)<
      EvenCoverActualParent.W (MixedLateSquare.source t) := by
  obtain ⟨i,hi,hit⟩:=firstUnder r x _ clock
  exact ⟨i,hi,(original_iff (positive i x px)).mpr hit⟩

#print axioms limit_iff
#print axioms successor_iff
#print axioms original_iff
#print axioms reserve
#print axioms firstSize
#print axioms firstPay
#print axioms originalFirstPay
end CollatzConjecture.ExactPureFirstHit
