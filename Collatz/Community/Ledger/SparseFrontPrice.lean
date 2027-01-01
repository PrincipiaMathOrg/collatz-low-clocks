import Collatz.Community.Ledger.SparseActualBound
namespace CollatzConjecture.SparseFrontPrice
open Function SparseActualBound SparseAddressBound
open TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000

def price (L : ℕ) := 1966090*3^L/2^L

theorem ratio {o d : ℕ} (sm : o≤d) : 3^o*2^d ≤ 3^d*2^o := by
  calc
    _ = 3^o*(2^o*2^(d-o)) := by rw [←pow_add,Nat.add_sub_of_le sm]
    _ ≤ 3^o*(2^o*3^(d-o)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
    _ = _ := by rw [mul_comm (2^o) (3^(d-o)),←mul_assoc,←pow_add,Nat.add_sub_of_le sm]

theorem error {o m L q : ℕ} (l : o ≤ m) (s : o≤q+L) :
    2^L*(3^o*2^(m-o)) ≤ 2^m*(3^L*3^q) := by
  calc
    _ = 3^o*2^L*2^(m-o) := by ring
    _ ≤ 3^o*2^(q+L)*2^(m-o) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
    _ ≤ 3^(q+L)*2^o*2^(m-o) := Nat.mul_le_mul_right _ (ratio s)
    _ = _ := by rw [mul_assoc,←pow_add,Nat.add_sub_of_le l,pow_add];ring

theorem priced {y m L q B Z : ℕ} (zp : 0<Z) (yp : 0<y)
    (large : 3^L*(10*B+3^q) ≤ 2^L*(Z+1)) (cash : 196609*y≤B)
    (hit : shortcutStep^[m] y=Z) (sm : shortcutOddCount m y≤q+L) :
    Can (price L) (q+L) Z := by
  let o:=shortcutOddCount m y
  have f:=TriplingMixedInverseWalletSlope.mixed_affine_bound m y
  change 2^m*(shortcutStep^[m] y+1)≤3^o*y+3^o*2^(m-o) at f
  rw [hit] at f
  have cmp : 2^m*(3^L*(10*B+3^q))≤2^L*(3^o*y+3^o*2^(m-o)) := by
    apply (Nat.mul_le_mul_left _ large).trans
    rw [mul_left_comm];exact Nat.mul_le_mul_left _ f
  have err := error (shortcutOddCount_le m y) sm
  change 2^L*(3^o*2^(m-o)) ≤ _ at err
  rw [mul_add (3^L),mul_add (2^m),mul_add (2^L)] at cmp
  have core : 2^m*(3^L*(10*B)) ≤ 2^L*(3^o*y) := by omega
  have gain : price L*2^m≤3^o := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<2^L*y by positivity)
    calc
      _ = (2^L*price L)*(2^m*y) := by ring
      _ ≤ (1966090*3^L)*(2^m*y) := Nat.mul_le_mul_right _ (Nat.mul_div_le ..)
      _ = 2^m*(3^L*(10*(196609*y))) := by ring
      _ ≤ 2^m*(3^L*(10*B)) := by gcongr
      _ ≤ 2^L*(3^o*y) := core
      _ = _ := by ring
  obtain ⟨w,len,path⟩:=trail m y
  rw [hit] at path
  have e : odds w=o := by rw [←(itinerary path).2,len]
  refine ⟨w,by rw [e];exact sm,?_,(address_iff_source w zp).mpr ⟨y,yp,path⟩⟩
  unfold Good;rw [len,e];exact gain

theorem long (L : ℕ) (w : List Bool) (good : Good (price L) w) :
    L+35≤odds w := by
  by_contra! fail
  have lo : 1900000*3^L ≤ price L*2^L := by
    have cmp := Nat.div_add_mod (1966090*3^L) (2^L)
    have lt := Nat.mod_lt (1966090*3^L) (by positivity : 0<2^L)
    have le := Nat.pow_le_pow_left (by decide : 2≤3) L
    unfold price;rw [mul_comm _ (2^L)];omega
  have le : price L*2^(odds w)≤3^(odds w) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (odds_le w))).trans good
  have bound := ratio (show odds w ≤ L+34 by omega)
  have c : price L*2^(L+34)≤3^(L+34) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(odds w))
    rw [←mul_assoc,mul_comm (2^(odds w)),mul_comm (2^(odds w)) (3^(L+34))]
    exact (Nat.mul_le_mul_right _ le).trans bound
  rw [pow_add,pow_add,←mul_assoc] at c
  have impossible := (Nat.mul_le_mul_right _ lo).trans c
  norm_num at impossible
  have : 0<3^L := by positivity
  omega

#print axioms priced
#print axioms long
end CollatzConjecture.SparseFrontPrice
