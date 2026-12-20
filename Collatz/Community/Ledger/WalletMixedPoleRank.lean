import Collatz.Community.Ledger.WalletMixedPoleSheets
import Collatz.Community.Ledger.WalletPoleRawUpgrade
namespace CollatzConjecture.WalletMixedPoleRank
open ThreeHeightSixGateCertificates (Form value)
open WalletMixedPoleSheets
private theorem owners : book.all (fun s => [237093,1521168,17829888,114241740,846641625].contains s.owner)=true := by decide +kernel
theorem pay {old : ℕ→ℕ} {K : ℕ} (kp : 0<K)
    (native : ∀ o t : ℕ, o∈[237093,1521168,17829888,114241740,846641625] → old (value (ownerForm o) t)=K*value (ownerForm o) t) {s : Sheet} (mem : s∈book) (t : ℕ) {P : ℕ→Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Row314CommonRank.Below old P (value s.edge.b t)) :
    ThreeLowPairRank.Q P (value s.edge.b t) := by
  have hc:=List.all_eq_true.mp checked s mem
  unfold check at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨geo,l⟩,r⟩:=hc
  obtain ⟨be,de,dp,lt,le⟩:=of_decide_eq_true geo
  have om := List.all_eq_true.mp owners s mem
  have bp : 0<s.edge.b.constant := Nat.lt_trans dp lt
  have lnk:=word l t
  have rnk:=word r t
  rw [chosen_value _ _ _ dp] at lnk
  rw [chosen_value _ _ _ dp, upper_eq _ _ bp] at rnk
  have D : value s.edge.d t=value (ownerForm 237093) (value s.donorIndex t) := by rw [de,sub_value]
  have B : value s.edge.b t=value (ownerForm s.owner) (value s.buyerIndex t) := by rw [be,sub_value]
  apply WalletPoleRawUpgrade.pay (D:=value s.edge.d t) s.edge.cross inv below
  · exact Nat.lt_of_lt_of_le dp (Nat.le_add_right _ _)
  · rw [D];change (7892904754+14693280768*_ )%9=1;omega
  · have physical : value s.edge.d t<value s.edge.b t :=
      Nat.add_lt_add_of_lt_of_le lt (Nat.mul_le_mul_right t le)
    rw [D,B,native 237093 _ (by decide),native s.owner _ (by simpa using om)]
    rw [←D,←B]; exact Nat.mul_lt_mul_of_pos_left physical kp
  · exact ⟨s.edge.li,s.edge.lj,lnk⟩
  · exact ⟨s.edge.ui,s.edge.uj,rnk⟩
#print axioms pay
end CollatzConjecture.WalletMixedPoleRank
