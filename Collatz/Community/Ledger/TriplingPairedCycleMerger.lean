import Collatz.Community.Ledger.TriplingChargedClassRank

/-! Three original-parent comparisons complete a square of ordinary mergers.
The concrete application lowers the ternary cofactor at the centre -8.
It is a finite family transfer, not a complete remaining-profile closure. -/
namespace CollatzConjecture.TriplingPairedCycleMerger
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- Four ordinary mergers and three comparisons, all paid from the same Below.
No induction hypothesis at any replacement parent is assumed. -/
theorem of_three_original_prices {P : ℕ → Prop} {V : ℕ → ℕ} {B C a b c : ℕ}
    (below : TriplingAgreementBelowWith V P B)
    (a_pos : 0<a) (a_adm : a%9=1) (a_paid : V a<V B)
    (b_pos : 0<b) (b_adm : b%9=1) (b_paid : V b<V B)
    (c_pos : 0<c) (c_adm : c%9=1) (c_paid : V c<V B)
    (lower_left : P C ↔ P a)
    (upper_left : P (9*a-1) ↔ P (9*c-1))
    (lower_right : P c ↔ P b)
    (upper_right : P (9*b-1) ↔ P (9*C-1)) :
    P C ↔ P (9*C-1) :=
  lower_left.trans ((below a a_pos a_adm a_paid).trans
    (upper_left.trans ((below c c_pos c_adm c_paid).symm.trans
      (lower_right.trans ((below b b_pos b_adm b_paid).trans upper_right)))))

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (x y : Form) (w : List ℕ) (ok : follow (fun _ => false) x w=some y) (k : ℕ) :
    P (value x k) ↔ P (value y k) := by
  apply walk_label hp (afford:=fun _ => false) _ w x y ok
  intro c _ _ impossible
  contradiction

private theorem lower_left_checked :
    follow (fun _ => false) (3779128,3779136) (digits "HHHIDDD") =
      some (2519416,2519424) := by decide +kernel

private theorem upper_left_checked :
    follow (fun _ => false) (22674743,22674816)
      (digits "OOOHHIDIIIIDDDIIDDIII") = some (21233591,21233664) := by
  decide +kernel

private theorem lower_right_checked :
    follow (fun _ => false) (2359288,2359296) (digits "HHHODDD") =
      some (3538936,3538944) := by decide +kernel

private theorem upper_right_checked :
    follow (fun _ => false) (31850423,31850496)
      (digits "OOOHHOOHHHOOOOHODDIII") = some (34012151,34012224) := by
  decide +kernel

/-- Every C+8 divisible by 2^6*3^10. The three actual prices are explicit.
The input k parametrizes every positive cofactor z=k+1. -/
theorem minus_eight_at_three_prices {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B) (k : ℕ)
    (a_paid : V (2519416+2519424*k)<V B)
    (b_paid : V (3538936+3538944*k)<V B)
    (c_paid : V (2359288+2359296*k)<V B) :
    P (3779128+3779136*k) ↔ P (9*(3779128+3779136*k)-1) := by
  apply of_three_original_prices below
    (by omega) (by omega) a_paid
    (by omega) (by omega) b_paid
    (by omega) (by omega) c_paid
  · exact plain hp _ _ _ lower_left_checked k
  · have ea : 9*(2519416+2519424*k)-1=22674743+22674816*k := by omega
    have ec : 9*(2359288+2359296*k)-1=21233591+21233664*k := by omega
    rw [ea,ec]
    exact plain hp _ _ _ upper_left_checked k
  · exact plain hp _ _ _ lower_right_checked k
  · have eb : 9*(3538936+3538944*k)-1=31850423+31850496*k := by omega
    have ep : 9*(3779128+3779136*k)-1=34012151+34012224*k := by omega
    rw [eb,ep]
    exact plain hp _ _ _ upper_right_checked k

/-- Any class list permitting these three smaller families supports the same
transfer at the original budget. This includes both the thirteen-cell core and
M9+flagship; callers supply their literal freeness certificates. -/
theorem minus_eight_of_permitted {bl : List (ℕ × ℕ)} {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (prices : Prices bl V)
    (a_free : permit bl (2519416,2519424)=true)
    (b_free : permit bl (3538936,3538944)=true)
    (c_free : permit bl (2359288,2359296)=true)
    {B : ℕ} (below : TriplingAgreementBelowWith V P B) (k : ℕ)
    (budget : 3779128+3779136*k≤V B) :
    P (3779128+3779136*k) ↔ P (9*(3779128+3779136*k)-1) := by
  apply minus_eight_at_three_prices hp below k
  · have h := prices _ k a_free
    change V (2519416+2519424*k)≤2519416+2519424*k at h
    omega
  · have h := prices _ k b_free
    change V (3538936+3538944*k)≤3538936+3538944*k at h
    omega
  · have h := prices _ k c_free
    change V (2359288+2359296*k)≤2359288+2359296*k at h
    omega

#print axioms minus_eight_at_three_prices
#print axioms minus_eight_of_permitted
end CollatzConjecture.TriplingPairedCycleMerger
