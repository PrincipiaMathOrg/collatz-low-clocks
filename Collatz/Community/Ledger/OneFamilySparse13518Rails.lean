import Collatz.Community.Ledger.OneFamilySparse15063Direct
import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

namespace CollatzConjecture.OneFamilySparse13518Rails
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open private row move from Collatz.Community.Ledger.OneFamilySparse15063Direct
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

def buyer (t : ℕ) := 634290058+509607936*t
def donor (t : ℕ) := 367066+294912*t
def low (u : ℕ) := 15967+19683*u
def high (u : ℕ) := 11639342+14348907*u
def h0 (v : ℕ) := 12080507387903+29686813949952*v
def h1 (v : ℕ) := 14317638385663+35184372088832*v
def asked (u : ℕ) := 2+4*u
def slot (v : ℕ) := 1418883305+3486784401*v

theorem buyer_lower (u : ℕ) : shortcutStep^[23] (buyer (asked u)) = 104754080+129140163*u := by
  have eq : buyer (asked u) = 1653505930+2038431744*u := by dsimp [buyer,donor,h0,h1,asked,slot] <;> omega
  rw [eq]
  have path := row 1653505930 2038431744 23 104754080 129140163 u (by decide +kernel) (by decide +kernel)
  convert path using 1 <;> dsimp [low,high,slot] <;> omega

theorem buyer_upper (u : ℕ) : shortcutStep^[23] (9*buyer (asked u)-1) = high u := by
  have eq : 9*buyer (asked u)-1 = 14881553369+18345885696*u := by dsimp [buyer,donor,h0,h1,asked,slot] <;> omega
  rw [eq]
  have path := row 14881553369 18345885696 23 11639342 14348907 u (by decide +kernel) (by decide +kernel)
  convert path using 1 <;> dsimp [low,high,slot] <;> omega

theorem donor_lower (u : ℕ) : shortcutStep^[17] (donor (asked u)) = low u := by
  have eq : donor (asked u) = 956890+1179648*u := by dsimp [buyer,donor,h0,h1,asked,slot] <;> omega
  rw [eq]
  have path := row 956890 1179648 17 15967 19683 u (by decide +kernel) (by decide +kernel)
  convert path using 1 <;> dsimp [low,high,slot] <;> omega

theorem donor_upper (u : ℕ) : shortcutStep^[17] (9*donor (asked u)-1) = 104754080+129140163*u := by
  have eq : 9*donor (asked u)-1 = 8612009+10616832*u := by dsimp [buyer,donor,h0,h1,asked,slot] <;> omega
  rw [eq]
  have path := row 8612009 10616832 17 104754080 129140163 u (by decide +kernel) (by decide +kernel)
  convert path using 1 <;> dsimp [low,high,slot] <;> omega

theorem first_helper (v : ℕ) : shortcutStep^[40] (h0 v) = low (slot v) := by
  have eq : h0 v = 12080507387903+29686813949952*v := by dsimp [buyer,donor,h0,h1,asked,slot] <;> omega
  rw [eq]
  have path := row 12080507387903 29686813949952 40 27927880108282 68630377364883 v (by decide +kernel) (by decide +kernel)
  convert path using 1 <;> dsimp [low,high,slot] <;> omega

theorem second_helper (v : ℕ) : shortcutStep^[45] (h1 v) = high (slot v) := by
  have eq : h1 v = 14317638385663+35184372088832*v := by dsimp [buyer,donor,h0,h1,asked,slot] <;> omega
  rw [eq]
  have path := row 14317638385663 35184372088832 45 20359424598936977 50031545098999707 v (by decide +kernel) (by decide +kernel)
  convert path using 1 <;> dsimp [low,high,slot] <;> omega

theorem original_reduction {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (u : ℕ)
    (cheap : Q P (donor (asked u))) :
    Q P (buyer (asked u)) ↔ (P (low u) ↔ P (high u)) := by
  have same := move inv (h:=23) (j:=17) ((buyer_lower u).trans (donor_upper u).symm)
  have from_d := move inv (h:=17) (j:=0) (donor_lower u)
  have r := move inv (h:=23) (j:=0) (buyer_upper u)
  have l := same.trans (cheap.symm.trans from_d)
  constructor
  · intro q
    exact l.symm.trans (q.trans r)
  · intro q
    exact l.trans (q.trans r.symm)

theorem funded {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (v : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer (asked (slot v))))
    (cheap : Q P (donor (asked (slot v)))) : Q P (buyer (asked (slot v))) := by
  apply (original_reduction inv (slot v) cheap).mpr
  have price : buyer (asked (slot v)) ≤ V (buyer (asked (slot v))) := by unfold V rank; split <;> omega
  have cost0 : 196609*h0 v ≤ buyer (asked (slot v)) := by dsimp [h0,buyer,asked,slot]; omega
  have cost1 : 196609*h1 v ≤ buyer (asked (slot v)) := by dsimp [h1,buyer,asked,slot]; omega
  have p0 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds inv below
    (by dsimp [h0]; omega : 0<h0 v) (cost0.trans price)
  have p1 := interval OneFamilyPaperSourceRule.sourceRule_paperRequests OneFamilyPaperRequestBounds.paper_ray_bounds inv below
    (by dsimp [h1]; omega : 0<h1 v) (cost1.trans price)
  have l := move inv (h:=40) (j:=0) (first_helper v)
  have r := move inv (h:=45) (j:=0) (second_helper v)
  exact l.symm.trans (p0.trans (p1.symm.trans r))

#print axioms original_reduction
#print axioms funded
end CollatzConjecture.OneFamilySparse13518Rails
