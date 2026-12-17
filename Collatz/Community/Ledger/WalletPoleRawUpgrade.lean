import Collatz.Community.Ledger.WalletPolePullback
import Collatz.Community.Ledger.Row314CommonRank
namespace CollatzConjecture.WalletPoleRawUpgrade
open Row314SmallerTransfers (Meets)
open private meet_labels from Collatz.Community.Ledger.Row314CommonRank
def port (upper : Bool) (x : ℕ) := if upper then 9*x-1 else x

def Sale (W : ℕ → ℕ) (K g m J : ℕ) : Prop :=
  ∃ a, a < m ∧ ∀ t, ∃ D, let X:=1+9*(a+m*t)
    0<D ∧ D%9=1 ∧ W D=K*D ∧ 2^g*D<X ∧
    shortcutStep^[J] D=X ∧ shortcutStep^[J] (9*D-1)=9*X-1

private theorem follow {B X D J : ℕ} (link : Meets B X) (back : shortcutStep^[J] D=X) : Meets B D := by
  obtain ⟨i,j,h⟩:=link
  exact ⟨i,j+J,by rw [Function.iterate_add_apply,back];exact h⟩

theorem upgrade {W : ℕ → ℕ} {K g m J : ℕ} (sales : Sale W K g m J) (kp : 0<K)
    (B : ℕ → ℕ) (x s : ℕ) (cop : s.Coprime m) (cross : Bool)
    (left : ∀ t, Meets (B t) (port cross (1+9*(x+s*t))))
    (right : ∀ t, Meets (9*B t-1) (port (!cross) (1+9*(x+s*t))))
    (budget : ∀ t, K*(1+9*(x+s*t))≤2^g*W (B t)) :
    ∃ r, r < m ∧ ∀ t, ∃ D, let b:=B (r+m*t)
      0<D ∧ D%9=1 ∧ W D<W b ∧ Meets b (port cross D) ∧ Meets (9*b-1) (port (!cross) D) := by
  obtain ⟨a,am,sale⟩:=sales
  obtain ⟨r,rm,all⟩:=WalletPolePullback.canonical x s a m cop am
  refine ⟨r,rm,?_⟩
  intro t
  obtain ⟨v,eq⟩:=all t
  obtain ⟨D,dp,dr,atD,gain,lo,hi⟩:=sale v
  rw [←eq] at gain lo hi
  refine ⟨D,dp,dr,?_,?_,?_⟩
  · rw [atD]
    exact WalletPolePullback.price kp (by positivity) gain (budget _)
  · apply follow (left _)
    cases cross <;> first | exact lo | exact hi
  · apply follow (right _)
    cases cross <;> first | exact lo | exact hi

theorem pay {W : ℕ→ℕ} {P : ℕ→Prop} {b D : ℕ} (cross : Bool)
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : Row314CommonRank.Below W P b)
    (dp : 0<D) (dr : D%9=1) (cheap : W D<W b)
    (left : Meets b (port cross D)) (right : Meets (9*b-1) (port (!cross) D)) :
    ThreeLowPairRank.Q P b := by
  have box:=below D dp dr cheap
  cases cross
  · exact (meet_labels inv left).trans (box.trans (meet_labels inv right).symm)
  · exact (meet_labels inv left).trans (box.symm.trans (meet_labels inv right).symm)
#print axioms upgrade
#print axioms pay
end CollatzConjecture.WalletPoleRawUpgrade
