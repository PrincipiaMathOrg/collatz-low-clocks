import Collatz.Community.Ledger.WalletMixedPoleSheets
namespace CollatzConjecture.WalletPoleShortReceipts
open ThreeHeightSixGateCertificates (Form value upper)
open WalletMixedPoleSheets (ownerForm sub meetsWord chosen chosen_value word sub_value upper_eq)
structure Entry where
  owner : ℕ
  stock : ℕ
  flip : Bool
  bIndex : Form
  dIndex : Form
def stockForm : ℕ → Form
  | 5 => ⟨7892904754,14693280768⟩
  | 8 => ⟨31058500402,41278242816⟩
  | 16 => ⟨141632897842,417942208512⟩
  | 19 => ⟨785915642674,940369969152⟩
  | _ => ⟨0,0⟩
def buyer (s : Entry) := sub (ownerForm s.owner) s.bIndex
def donor (s : Entry) := sub (stockForm s.stock) s.dIndex
def test (s : Entry) : Bool :=
  let b:=buyer s
  let d:=donor s
  decide (s.owner∈[237093,1521168,17829888,114241740,846641625] ∧ s.stock∈[5, 8, 16, 19] ∧
    0 < d.constant ∧ 5*d.constant < b.constant ∧ 5*d.slope ≤ b.slope ∧
    999*b.constant < 5000*d.constant ∧ 999*b.slope ≤ 5000*d.slope) &&
   meetsWord b (chosen s.flip d) 14 83 && meetsWord (upper b) (chosen (!s.flip) d) 14 83

theorem receipt {s : Entry} (ok : test s=true) (k : ℕ) :
    let b:=value (buyer s) k;let d:=value (donor s) k
    s.owner∈[237093,1521168,17829888,114241740,846641625] ∧ s.stock∈[5, 8, 16, 19] ∧
    0 < d ∧ 5*d < b ∧ 999*b < 5000*d ∧
    shortcutStep^[14] b=shortcutStep^[83] (if s.flip then 9*d-1 else d) ∧
    shortcutStep^[14] (9*b-1)=shortcutStep^[83] (if !s.flip then 9*d-1 else d) := by
  intro b d
  unfold test at ok;simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨geometry,lo⟩,hi⟩:=ok
  obtain ⟨owner,stock,dp,ul,sl,uh,sh⟩:=of_decide_eq_true geometry
  have kpos : 0 < (buyer s).constant := by omega
  have le1:=word lo k
  have le2:=word hi k
  rw [chosen_value _ _ _ dp] at le1
  rw [chosen_value _ _ _ dp,upper_eq _ _ kpos] at le2
  refine ⟨owner,stock,dp.trans_le (Nat.le_add_right ..),?_,?_,le1,le2⟩
  · dsimp [b,d,value];nlinarith only [ul,Nat.mul_le_mul_right k sl]
  · dsimp [b,d,value];nlinarith only [uh,Nat.mul_le_mul_right k sh]
#print axioms receipt
end CollatzConjecture.WalletPoleShortReceipts
