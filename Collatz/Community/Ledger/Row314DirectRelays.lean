import Collatz.Community.Ledger.Row314DirectRank
import Collatz.Community.Ledger.Row314CycleBlock
import Collatz.Community.Ledger.Row314BasinMinimum
import Collatz.Community.Ledger.Row314PeriodCut
import Collatz.Community.Ledger.Row314PromotionFamilies

namespace CollatzConjecture.Row314DirectRelays
open Row314CriticalOriginal (old L lp cap_shield)
open Row314CriticalTransfer (Inv Valid Link Active)
open Row314CommonRank (Below)
open Row314RepriceLower (DirectImages)
open Row314BasinMinimum (Along)
open Row314CommonSparse (cost Paid Needed Moved)
open Row314PeriodCut (Short)
open Row314OrbitRank (Origin)
open Row314UnitContacts (Near fits room)
open Row314SparseIntersection (Block)
open Row314CycleBlock (Match labels)
open ThreeHeightSixGateCertificates (Form value upper)
open private upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 8192

variable {b g n d m c w t : ℕ} {T : ℕ → ℕ} {P : ℕ → Prop}

/-- Each intermediate direct comparison is purchased from the starting
buyer. A selected discount at the helper can only improve its price. -/
theorem edge (f : Form) (t : ℕ) (hit : DirectImages (value f t))
    (p : 0 < f.constant) (cash : old b=L*b) (lt : value f t < b) :
    Along old b (value f t) (value (upper f) t) := by
  intro P _ low
  have row := Row314DirectRank.one hit
  have ok := cap_shield row (Row314CarrySixShield.direct hit)
  have cost := ok.trans_lt ((Nat.mul_lt_mul_of_pos_left lt lp).trans_eq cash.symm)
  have q := low (value f t) (by omega) (by omega) cost
  unfold Q at q
  rw [upper_value f t p]
  exact q

theorem cross (x y : Form) (j k t : ℕ) (ok : Match x y j k) :
    Along old b (value x t) (value y t) := fun P i _ => labels i ok t

theorem tie (f x y : Form) (g t : ℕ) (p : 0 < f.constant)
    (l : fits f x g) (r : fits f y g)
    (u : Along old (value f t) (value f t) (value x t))
    (v : Along old (value f t) (value (upper f) t) (value y t)) :
    Near (value f t) g := by
  refine ⟨_,_,room l t,room r t,?_⟩
  intro P i low
  have e := v P i low
  rw [upper_value f t p] at e
  exact iff_congr (u P i low) e

theorem row15 (t : ℕ) (cash : old (357017716882+309237645312*t)=L*(357017716882+309237645312*t)) :
    Near (357017716882+309237645312*t) 319 := by
  have e13 := edge ⟨200822465746,173946175488⟩ t (.ray13 t) (by decide) cash (by simp only [value];omega)
  refine tie ⟨357017716882,309237645312⟩ ⟨1116940135,967458816⟩ ⟨5521982,4782969⟩ 319 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact (cross ⟨357017716882,309237645312⟩ ⟨200822465746,173946175488⟩ 35 31 t (by decide +kernel)).chain (
      (e13).chain (
      (cross (upper ⟨200822465746,173946175488⟩) ⟨1116940135,967458816⟩ 31 14 t (by decide +kernel))))
  · exact (cross (upper ⟨357017716882,309237645312⟩) ⟨5521982,4782969⟩ 35 0 t (by decide +kernel))

theorem row16 (t : ℕ) (cash : old (498764220562+309237645312*t)=L*(498764220562+309237645312*t)) :
    Near (498764220562+309237645312*t) 142 := by
  have e14 := edge ⟨280554874066,173946175488⟩ t (.ray14 t) (by decide) cash (by simp only [value];omega)
  refine tie ⟨498764220562,309237645312⟩ ⟨3510895783,2176782336⟩ ⟨20571655,12754584⟩ 142 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact (cross ⟨498764220562,309237645312⟩ ⟨280554874066,173946175488⟩ 35 31 t (by decide +kernel)).chain (
      (e14).chain (
      (cross (upper ⟨280554874066,173946175488⟩) ⟨3510895783,2176782336⟩ 31 12 t (by decide +kernel))))
  · exact (cross (upper ⟨498764220562,309237645312⟩) ⟨20571655,12754584⟩ 35 3 t (by decide +kernel))

theorem row37 (t : ℕ) (cash : old (8896099005586+5283615080448*t)=L*(8896099005586+5283615080448*t)) :
    Near (8896099005586+5283615080448*t) 12945 := by
  have e29 := edge ⟨5004055690642,2972033482752⟩ t (.ray29 t) (by decide) cash (by simp only [value];omega)
  have e17 := edge ⟨1112012375698,660451885056⟩ t (.ray17 t) (by decide) cash (by simp only [value];omega)
  refine tie ⟨8896099005586,5283615080448⟩ ⟨687202471,408146688⟩ ⟨120661063,71663616⟩ 12945 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact (cross ⟨8896099005586,5283615080448⟩ ⟨5004055690642,2972033482752⟩ 28 24 t (by decide +kernel)).chain (
      (e29).chain (
      (cross (upper ⟨5004055690642,2972033482752⟩) ⟨687202471,408146688⟩ 24 8 t (by decide +kernel))))
  · exact (cross (upper ⟨8896099005586,5283615080448⟩) (upper ⟨1112012375698,660451885056⟩) 28 25 t (by decide +kernel)).chain (
      (e17.rev).chain (
      (cross ⟨1112012375698,660451885056⟩ ⟨120661063,71663616⟩ 25 15 t (by decide +kernel))))

theorem row38 (t : ℕ) (cash : old (11101833147538+9393093476352*t)=L*(11101833147538+9393093476352*t)) :
    Near (11101833147538+9393093476352*t) 92056 := by
  have e31 := edge ⟨6244781145490,5283615080448⟩ t (.ray31 t) (by decide) cash (by simp only [value];omega)
  have e18 := edge ⟨1387729143442,1174136684544⟩ t (.ray18 t) (by decide) cash (by simp only [value];omega)
  refine tie ⟨11101833147538,9393093476352⟩ ⟨101755085,86093442⟩ ⟨120598619,102036672⟩ 92056 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact (cross ⟨11101833147538,9393093476352⟩ ⟨6244781145490,5283615080448⟩ 32 28 t (by decide +kernel)).chain (
      (e31).chain (
      (cross (upper ⟨6244781145490,5283615080448⟩) ⟨101755085,86093442⟩ 28 1 t (by decide +kernel))))
  · exact (cross (upper ⟨11101833147538,9393093476352⟩) (upper ⟨1387729143442,1174136684544⟩) 32 29 t (by decide +kernel)).chain (
      (e18.rev).chain (
      (cross ⟨1387729143442,1174136684544⟩ ⟨120598619,102036672⟩ 29 6 t (by decide +kernel))))

theorem row39 (t : ℕ) (cash : old (14232864306322+9393093476352*t)=L*(14232864306322+9393093476352*t)) :
    Near (14232864306322+9393093476352*t) 92056 := by
  have e35 := edge ⟨8005986172306,5283615080448⟩ t (.ray35 t) (by decide) cash (by simp only [value];omega)
  have e23 := edge ⟨1779108038290,1174136684544⟩ t (.ray23 t) (by decide) cash (by simp only [value];omega)
  refine tie ⟨14232864306322,9393093476352⟩ ⟨130452899,86093442⟩ ⟨154610843,102036672⟩ 92056 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact (cross ⟨14232864306322,9393093476352⟩ ⟨8005986172306,5283615080448⟩ 32 28 t (by decide +kernel)).chain (
      (e35).chain (
      (cross (upper ⟨8005986172306,5283615080448⟩) ⟨130452899,86093442⟩ 28 1 t (by decide +kernel))))
  · exact (cross (upper ⟨14232864306322,9393093476352⟩) (upper ⟨1779108038290,1174136684544⟩) 32 29 t (by decide +kernel)).chain (
      (e23.rev).chain (
      (cross ⟨1779108038290,1174136684544⟩ ⟨154610843,102036672⟩ 29 6 t (by decide +kernel))))

theorem row43 (t : ℕ) (cash : old (1517127820522642+760840571584512*t)=L*(1517127820522642+760840571584512*t)) :
    Near (1517127820522642+760840571584512*t) 786431 := by
  have e42 := edge ⟨853384399043986,427972821516288⟩ t (.ray42 t) (by decide) cash (by simp only [value];omega)
  have e6 := edge ⟨23149533394,11609505792⟩ t (.ray6 t) (by decide) cash (by simp only [value];omega)
  have e7 := edge ⟨41154726034,20639121408⟩ t (.ray7 t) (by decide) cash (by simp only [value];omega)
  have e41 := edge ⟨189640977565330,95105071448064⟩ t (.ray41 t) (by decide) cash (by simp only [value];omega)
  have e5 := edge ⟨5144340754,2579890176⟩ t (.ray5 t) (by decide) cash (by simp only [value];omega)
  refine tie ⟨1517127820522642,760840571584512⟩ ⟨160760647,80621568⟩ ⟨1929127783,967458816⟩ 786431 t (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · exact (cross ⟨1517127820522642,760840571584512⟩ ⟨853384399043986,427972821516288⟩ 32 28 t (by decide +kernel)).chain (
      (e42).chain (
      (cross (upper ⟨853384399043986,427972821516288⟩) (upper ⟨23149533394,11609505792⟩) 28 16 t (by decide +kernel)).chain (
      (e6.rev).chain (
      (cross ⟨23149533394,11609505792⟩ ⟨41154726034,20639121408⟩ 16 20 t (by decide +kernel)).chain (
      (e7).chain (
      (cross (upper ⟨41154726034,20639121408⟩) ⟨160760647,80621568⟩ 20 12 t (by decide +kernel))))))))
  · exact (cross (upper ⟨1517127820522642,760840571584512⟩) (upper ⟨189640977565330,95105071448064⟩) 32 29 t (by decide +kernel)).chain (
      (e41.rev).chain (
      (cross ⟨189640977565330,95105071448064⟩ (upper ⟨5144340754,2579890176⟩) 29 17 t (by decide +kernel)).chain (
      (e5.rev).chain (
      (cross ⟨5144340754,2579890176⟩ ⟨1929127783,967458816⟩ 17 14 t (by decide +kernel))))))


/-- On the last three progressions the actual price remains a hypothesis. -/
inductive Relay : ℕ → ℕ → Prop where
  | r37 (t : ℕ) : Relay (8896099005586+5283615080448*t) 12945
  | r38 (t : ℕ) (h : old (11101833147538+9393093476352*t)=L*(11101833147538+9393093476352*t)) :
      Relay (11101833147538+9393093476352*t) 92056
  | r39 (t : ℕ) (h : old (14232864306322+9393093476352*t)=L*(14232864306322+9393093476352*t)) :
      Relay (14232864306322+9393093476352*t) 92056
  | r43 (t : ℕ) (h : old (1517127820522642+760840571584512*t)=L*(1517127820522642+760840571584512*t)) :
      Relay (1517127820522642+760840571584512*t) 786431

theorem data (r : Relay b g) :
    b%144≠10 ∧ 1917≤g ∧ old b=L*b ∧ Near b g := by
  cases r with
  | r37 t =>
    have k := Row314PromotionFamilies.original (.d29_17 t)
    exact ⟨by omega,by decide,k,row37 t k⟩
  | r38 t h => exact ⟨by omega,by decide,h,row38 t h⟩
  | r39 t h => exact ⟨by omega,by decide,h,row39 t h⟩
  | r43 t h => exact ⟨by omega,by decide,h,row43 t h⟩

theorem old_bound (r : Relay b g) (o : Origin old b n) : g*n < b ∧ ¬Short n := by
  obtain ⟨_,floor,price,w⟩ := data r
  have lt := Row314JointUnit.near_bound o w
  have h := (Nat.mul_le_mul_right n (show 973≤g by omega)).trans lt.le
  exact ⟨lt,Row314PeriodCut.exclude o ((Nat.mul_le_mul_left L h).trans_eq price.symm)⟩

theorem block (witness : Near b g) (z : Block old b T w c m) :
    g*m < b ∧ g*c < 196609*b := by
  obtain ⟨i,l,_,_,bad,_⟩ := z.budgets
  obtain ⟨x,y,⟨p,_,u⟩,⟨q,_,v⟩,e⟩ := witness
  have k : g*m < b := by
    by_cases hit : Row314SparseIntersection.Member old b T w c m x
    · exact (Nat.mul_le_mul_left g (z.cut.least _ p hit)).trans_lt u
    have alt : Row314SparseIntersection.Member old b T w c m y := by
      by_contra no
      exact bad ((e _ i l).mpr (iff_of_false hit no))
    exact (Nat.mul_le_mul_left g (z.cut.least _ q alt)).trans_lt v
  refine ⟨k,?_⟩
  calc
    g*c ≤ g*(196609*m) := Nat.mul_le_mul_left _ z.bounds.2.2.2.1.le
    _ = 196609*(g*m) := mul_left_comm _ _ _
    _ < 196609*b := Nat.mul_lt_mul_of_pos_left k (by decide)

theorem at_interval (inv : Inv P) (l : Below cost P b) (price : cost b=1729*(L*b))
    (floor : 1917≤g) (pos : 0 < n) (h : g*n < b) : P n ↔ P 1 := by
  have le := (Nat.mul_le_mul_right n floor).trans h.le
  apply Row314CommonSparse.interval inv l pos
  rw [price]
  calc
    1917*(L*(1729*n)) = 1729*(L*(1917*n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)

theorem paid (r : Relay b g) : Paid b := by
  intro P i low
  obtain ⟨p,f,h,x,y,⟨xp,_,a⟩,⟨yp,_,z⟩,e⟩ := data r
  have k := Row314CommonSparse.protected_at p
  have v := k.trans (congrArg (1729*·) h)
  exact (e _ i (Row314CommonSparse.earlier k low)).mpr
    ((at_interval i low v f xp a).trans (at_interval i low v f yp z).symm)

/-- If the sparse replacement is the first comparison that separates the
old arms, their actual sizes bound the price of that comparison. -/
theorem replacement (witness : Near b g) (link : Link cost d old b) (mv : Moved d) :
    g*d < 1729*b := by
  obtain ⟨P,i,l,low,bad⟩ := link.flip.separated
  obtain ⟨x,y,⟨p,_,u⟩,⟨q,_,v⟩,e⟩ := witness
  by_contra! ge
  have agree (z : ℕ) (pos : 0 < z) (lt : g*z < b) : P z ↔ P 1 := by
    have a : 1729*z < d := by
      by_contra! le
      have bnd := ge.trans (Nat.mul_le_mul_left g le)
      rw [mul_left_comm g] at bnd
      exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left lt (by decide : (0:ℕ)<1729))) bnd
    apply Row314CommonSparse.interval i low pos
    rw [mv.exact_cost]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a.le)
  exact bad ((e P i l).mpr ((agree x p u).trans (agree y q v).symm))

theorem moved (r : Relay b g) (link : Link cost d old b) :
    Moved d ∧ g*d < 1729*b := by
  rcases Row314CommonSparse.shifted link with ⟨e,_⟩|⟨m,_⟩
  · subst d
    obtain ⟨_,P,i,l,bad⟩ := link.active
    exact (bad (paid r P i l)).elim
  exact ⟨m,replacement (data r).2.2.2 link m⟩

theorem first (r : Relay b g) (a : Active old b) :
    ∃! d, Link old b cost d ∧ Moved d ∧ g*d < 1729*b := by
  obtain ⟨d,l,u⟩ := Row314CommonSparse.forward a
  exact ⟨d,⟨l,moved r l.flip⟩,fun _ h => u _ h.1⟩

def Survives (d : ℕ) : Prop :=
  Needed d ∧ (∀ g, ¬Relay d g) ∧
    ∀ b g, Relay b g → Link cost d old b → g*d < 1729*b

theorem survives (a : Active cost d) : Survives d := by
  refine ⟨Row314CommonSparse.needed a,?_,fun _ _ r l => (moved r l).2⟩
  intro g r
  obtain ⟨_,P,i,l,bad⟩ := a
  exact bad (paid r P i l)

theorem open_steps_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d, Valid d → Survives d → Below cost ReachesOne d → Q ReachesOne d := by
  rw [Row314CommonSparse.open_steps_iff]
  refine ⟨fun h d v e => h d v e.1,?_⟩
  intro h d v _ l
  by_contra no
  exact no (h d v (survives ⟨v,ReachesOne,OneFamilyChainEndToEnd.reachesOne_shortcut_invariant,
    l,no⟩) l)

#print axioms edge
#print axioms cross
#print axioms tie
#print axioms row15
#print axioms row16
#print axioms row37
#print axioms row38
#print axioms row39
#print axioms row43
#print axioms data
#print axioms old_bound
#print axioms block
#print axioms paid
#print axioms replacement
#print axioms moved
#print axioms first
#print axioms survives
#print axioms open_steps_iff
end CollatzConjecture.Row314DirectRelays
