import Collatz.Community.Ledger.Universal101Prefix
import Collatz.Community.Ledger.FundedParentPadding
namespace CollatzConjecture.Universal101Geometry
open Function Universal101Prefix
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000

theorem inside (K h j : ℕ) (ph : 486≤h) (pk : 0<K) (wide : K<2^76)
    (lim : j≤ max 768 (D (K*2^h)).log2) :
    let b:=D (K*2^h)
    2<shortcutStep^[j] b ∧ b+288<128*shortcutStep^[j] b ∧ shortcutStep^[j] b≠shortcutStep^[j] (9*b-1) := by
  let v:=K*2^h
  let b:=D v
  have pv : 0<v := Nat.mul_pos pk (Nat.two_pow_pos _)
  change 2<shortcutStep^[j] b ∧ b+288<128*shortcutStep^[j] b ∧ shortcutStep^[j] b≠shortcutStep^[j] (9*b-1)
  by_cases early : j≤300
  · exact first v j pv early
  have form : b=2^300*v-101 := by unfold b D;rw [one_mul]
  have pos : 0<b := by rw [form];omega
  have length : b.log2<h+376 := by
    apply (Nat.log2_lt (by omega : b≠0)).mpr
    have L:=Nat.mul_lt_mul_of_pos_right wide (Nat.two_pow_pos h)
    change v<2^76*2^h at L
    have L2:=Nat.mul_lt_mul_of_pos_left L (by decide +kernel : 0<2^300)
    rw [pow_add,form];simp only [←Nat.mul_assoc] at L2
    rw [Nat.mul_comm (2^h) (2^376)]
    omega
  change j≤ max 768 b.log2 at lim
  let k:=j-300
  have eq : j=k+300 := by unfold k;omega
  have fit : k≤h+76 := by unfold k;omega
  obtain ⟨lo,up⟩:=exits v pv
  let u:=3^287*K
  let y:=3^195*(9*v)-10
  have el : 2^h*u=3^287*v := by unfold u v;ring
  have big : 2^76*(b+288)<2^h*u-1 := by rw [el,form];omega
  have gap : 3^76*(y+1)≤2^h*u-1 := by rw [el];unfold y;omega
  have pu : 0<u := Nat.mul_pos (pow_pos (by decide) _) pk
  have p:=FundedParentPadding.padded 76 b h u y k pu fit big gap
  have low : shortcutStep^[300] b=2^h*u-1 := by rw [el];simpa only [Nat.one_mul] using lo
  change shortcutStep^[300] (9*b-1)=y at up
  rw [eq];simp only [iterate_add_apply,low,up]
  have finish (b x y : ℕ) (a : b+288<x ∧ y<x) : 2<x ∧ b+288<128*x ∧ x≠y := by clear * - a;omega
  exact finish _ _ _ p
#print axioms inside
end CollatzConjecture.Universal101Geometry
