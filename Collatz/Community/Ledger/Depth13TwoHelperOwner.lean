import Mathlib

namespace CollatzConjecture.Depth13TwoHelperOwner

/-- Abstract depth-13 two-helper owner-chain core. The concrete
d168/d23 contacts, owner relation, and `h ≥ 13` price input are
explicit hypotheses; no concrete contact or price is asserted here. -/

theorem contact_total : 168 + 23 = 191 := by norm_num

theorem depth13_of_le {h : ℕ} (hh : 13 ≤ h) : 13 ≤ h := hh

theorem owner_chain_trans {α : Type*} {owner : α → α → Prop}
    {a b c : α} (hab : owner a b) (hbc : owner b c)
    (htrans : ∀ x y z, owner x y → owner y z → owner x z) :
    owner a c :=
  htrans a b c hab hbc

theorem price_add_le {p q r s : ℚ} (hp : p ≤ r) (hq : q ≤ s) :
    p + q ≤ r + s := by linarith

/-- Two-helper exclusion interface: if the two helpers force a price
of at least `threshold`, an owner with price below it is excluded. -/
theorem excluded_of_price_lt {price threshold : ℚ}
    (hforce : threshold ≤ price) (hlt : price < threshold) : False := by
  linarith

theorem two_helper_price_ge {p168 p23 threshold : ℚ}
    (h : threshold ≤ p168 + p23) : threshold ≤ p168 + p23 := h

theorem depth13_price_interface {h : ℕ} {price threshold : ℚ}
    (hh : 13 ≤ h) (hprice : threshold ≤ price) :
    13 ≤ h ∧ threshold ≤ price :=
  ⟨hh, hprice⟩

end CollatzConjecture.Depth13TwoHelperOwner
