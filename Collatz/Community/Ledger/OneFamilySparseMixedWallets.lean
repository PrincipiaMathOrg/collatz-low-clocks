import Collatz.Community.Ledger.OneFamilySparseBinaryCharge
import Collatz.Community.Ledger.OneFamilySparseCofinal243Ports

namespace CollatzConjecture.OneFamilySparseMixedWallets
open TriplingOneFamilySparseRequests OneFamilyChainEndToEnd HeightOneSparseJacobiOriginal
open OneFamilySparseCofinal243Ports OneFamilySparseBinaryCharge
open private coeff from Collatz.Community.Ledger.OneFamilySparseTwoSiblings
open private row from Collatz.Community.Ledger.OneFamilySparse15063Direct
open private funded from Collatz.Community.Ledger.OneFamilySparseCofinal243Ports

def b (v : ℕ) := 10+144*v
def rail (upper : Bool) (B : ℕ) := if upper then 9*B-1 else B

structure Licence where
  r : ℕ
  depth : ℕ
  target : ℕ
  step : ℕ
  clock : ℕ
  input : Arm

def valid (upper : Bool) (c : Licence) : Bool :=
  let raw := rail upper (b c.r)
  let stride := (if upper then 9 else 1)*144*3^c.depth
  decide (2^c.clock∣stride ∧ coeff raw stride c.clock=(c.target,c.step)) &&
    armOK c.input (b c.r) (144*3^c.depth) c.target c.step

private theorem ternary {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (u : Bool) (c : Licence) (ok : valid u c=true) (B : ℕ)
    (below : TriplingAgreementBelowWith V P B)
    (readout : Accepts B (b c.r) (2^4*3^(c.depth+2))) : P (rail u B) ↔ P 1 := by
  obtain ⟨j,hj⟩ := (actual_membership B (b c.r) 4 (c.depth+2)).mp readout
  have form : B=b c.r+(144*3^c.depth)*j := by rw [hj,pow_add]; ring
  have price := below
  rw [form] at price
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have source := row _ _ c.clock _ _ j ok.1.1 ok.1.2
  have reach := label_iterate inv c.clock (rail u (b c.r)+(if u then 9 else 1)*144*3^c.depth*j)
  rw [source] at reach
  have budget := funded ok.2 j inv price
  have identity : rail u B=rail u (b c.r)+(if u then 9 else 1)*144*3^c.depth*j := by
    rw [form]
    cases u <;> simp [rail,b, Nat.mul_add, Nat.mul_assoc] <;> omega
  rw [identity]
  exact reach.trans budget

private theorem offlower {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h B r : ℕ) (large : 19660900≤B) (below : TriplingAgreementBelowWith V P B)
    (readout : Accepts B (b r) (2^(h+4)*3^2))
    (small : 196609*product h (2+27*r)≤5*200^h) : P B ↔ P 1 := by
  obtain ⟨j,hj⟩ := (actual_membership B (b r) (h+4) 2).mp readout
  let v:=r+2^h*j
  have form : B=b v := by rw [hj,pow_add]; dsimp [b,v]; ring
  have same : product h (2+27*v)=product h (2+27*r) := by
    rw [show 2+27*v=(2+27*r)+2^h*(27*j) by dsimp [v];ring,product_period]
  have bound : 196609*product h (2+27*v)*(2+27*v)≤B*200^h := by
    rw [same,form]
    calc
      _ ≤ (5*200^h)*(2+27*v) := Nat.mul_le_mul_right _ small
      _ = (5*(2+27*v))*200^h := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [b];omega)
  have paid := interval_of_product inv large below h _ (by omega) bound
  have phy := row 10 144 4 2 27 v (by decide) (by decide +kernel)
  have lbl := label_iterate inv 4 (10+144*v)
  rw [phy] at lbl
  rw [form]
  exact lbl.trans paid

private theorem offupper {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (h B r : ℕ) (large : 19660900≤B) (below : TriplingAgreementBelowWith V P B)
    (readout : Accepts B (b r) (2^(h+4)*3^2))
    (small : 16*196609*product h (152+2187*r)≤200^h) : P (9*B-1) ↔ P 1 := by
  obtain ⟨j,hj⟩ := (actual_membership B (b r) (h+4) 2).mp readout
  let v:=r+2^h*j
  have form : B=b v := by rw [hj,pow_add]; dsimp [b,v]; ring
  have same : product h (152+2187*v)=product h (152+2187*r) := by
    rw [show 152+2187*v=(152+2187*r)+2^h*(2187*j) by dsimp [v];ring,product_period]
  have bound : 196609*product h (152+2187*v)*(152+2187*v)≤B*200^h := by
    rw [same]
    calc
      _ ≤ (196609*product h (152+2187*r))*(16*B) := Nat.mul_le_mul_left _ (by rw [form];dsimp [b];omega)
      _ = B*(16*196609*product h (152+2187*r)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ small
  have paid := interval_of_product inv large below h _ (by omega) bound
  have phy := row 89 1296 4 152 2187 v (by decide) (by decide +kernel)
  have lbl := label_iterate inv 4 (89+1296*v)
  rw [phy] at lbl
  rw [form,show 9*b v-1=89+1296*v by dsimp [b];omega]
  exact lbl.trans paid

/-- At the actual buyer, a ternary licence prices the upper port and the dyadic reading prices the lower. -/
theorem lower_binary {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (B h r : ℕ) (c : Licence) (ok : valid true c=true)
    (large : 19660900≤B) (below : TriplingAgreementBelowWith V P B)
    (tri : Accepts B (b c.r) (2^4*3^(c.depth+2)))
    (dy : Accepts B (b r) (2^(h+4)*3^2))
    (small : 196609*product h (2+27*r)≤5*200^h) : Q P B :=
  (offlower inv h B r large below dy small).trans (ternary inv true c ok B below tri).symm

/-- The opposite choice of rails uses the identical original price and buyer. -/
theorem upper_binary {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (B h r : ℕ) (c : Licence) (ok : valid false c=true)
    (large : 19660900≤B) (below : TriplingAgreementBelowWith V P B)
    (tri : Accepts B (b c.r) (2^4*3^(c.depth+2)))
    (dy : Accepts B (b r) (2^(h+4)*3^2))
    (small : 16*196609*product h (152+2187*r)≤200^h) : Q P B :=
  (ternary inv false c ok B below tri).trans (offupper inv h B r large below dy small).symm

#print axioms lower_binary
#print axioms upper_binary
end CollatzConjecture.OneFamilySparseMixedWallets
