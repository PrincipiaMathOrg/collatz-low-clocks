import Collatz.Community.Ledger.Ray40ElevenReturn
import Collatz.Community.Ledger.Row314OriginalAnchorGap

/- A full-phase improvement to the q=1 mod 8 strategy of n-ff3d6ffd32
by @kelvinleung. See n-5780f38053. One previous block costs less than
the row-10 interval on the original endpoints. Reduce q by factors of
three at this budget before calling the same interval theorem. -/
namespace CollatzConjecture.Ray40BackBlock
open Function
open Relation (EqvGen)
open Ray40IntervalGeometry (buyer terminal deep_endpoints terminal_arms)
open Ray40IntervalCorePrice (A old row_fee coefficient_pos buyer_fee)
open Row314CostedPointed (K)
open Ray40OddAbsoluteBudget (c prepaid_fixed)
open Row314FundedBasin (Path supports_iff_path)
open Row314CertifiedBudgetRank (Supports)
open Ray40PricedSelectorFork (old_le)
open ThreeLowPairRank (Q)
open private labels_of_meet buyer_chart_eq buyer_size_lt from Collatz.Community.Ledger.Ray40PricedSelectorFork
open private comparison_path path_labels from Collatz.Community.Ledger.Row314OriginalAnchorGap
open private support_bridge wallet_chart from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

abbrev price : ℕ := K*152*A

theorem pair {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (s : ℕ) (edge : Q P (1+4*s)) : P (1+3*s) ↔ P (2+9*s) := by
  obtain ⟨a,b⟩ := terminal_arms (by decide : 0<1) s
  have l : P (1+4*s) ↔ P (1+3*s) := labels_of_meet inv (j:=0) a
  have r : P (9*(1+4*s)-1) ↔ P (2+9*s) := labels_of_meet inv (j:=0) b
  exact l.symm.trans (edge.trans r)

theorem third {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (s : ℕ) (a : Q P (1+8*s)) (b : Q P (1+4*s)) :
    P (1+9*s) ↔ P (1+3*s) := by
  have lo : shortcutStep^[3] (1+8*s)=2+9*s := by
    rw [show 1+8*s=1+2^3*s by rfl,shortcutIterate_add_pow]
    rw [show shortcutStep^[3] 1=2 by decide,show shortcutSlope 3 1=9 by decide]
  have hi : shortcutStep^[3] (9*(1+8*s)-1)=1+9*s := by
    rw [show 9*(1+8*s)-1=8+2^3*(9*s) by omega,shortcutIterate_add_pow]
    rw [show shortcutStep^[3] 8=1 by decide,show shortcutSlope 3 8=1 by decide,one_mul]
  have l : P (1+8*s) ↔ P (2+9*s) := labels_of_meet inv (j:=0) lo
  have r : P (9*(1+8*s)-1) ↔ P (1+9*s) := labels_of_meet inv (j:=0) hi
  exact r.symm.trans (a.symm.trans (l.trans (pair inv s b).symm))

private theorem unit {j : ℕ} (hj : 2≤j) (w d : ℕ) : (1+d*(3^j*w))%9=1 := by
  have div : 9 ∣ 3^j := Nat.pow_dvd_pow 3 hj
  have z := Nat.mod_eq_zero_of_dvd
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left div w) d)
  omega

/-- Only request edges up to the original helper, including equality in
the physical size test. The actual old fees are strictly below budget. -/
theorem descend {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    {j w : ℕ} (hj : 2≤j)
    (allow : ∀ y, 0<y → y%9=1 → y≤1+4*(3^j*w) → Q P y) :
    P (1+3^(j+1)*w) ↔ P (1+27*w) := by
  induction j, hj using Nat.le_induction with
  | base => exact Iff.rfl
  | succ j hj ih =>
    have eq : 3^(j+1)*w=3*(3^j*w) := by rw [pow_succ' (3:ℕ) j,Nat.mul_assoc]
    have a := allow (1+8*(3^j*w)) (by omega) (unit hj w 8) (by omega)
    have b := allow (1+4*(3^j*w)) (by omega) (unit hj w 4) (by omega)
    have link := third inv (3^j*w) a b
    have head : 3^(j+1+1)*w=9*(3^j*w) := by
      rw [pow_succ' (3:ℕ) (j+1),Nat.mul_assoc,eq]
      omega
    rw [head]
    apply link.trans
    rw [←eq]
    exact ih (fun y pos yu small => allow y pos yu (by omega))

theorem paths {j v w L : ℕ} (hj : 9≤j) (wp : 0<w)
    (addr : terminal v=1+4^(j+1)*w) (fit : price*(1+4*(3^j*w))<L) :
    Path old L (buyer v) 1 ∧ Path old L (9*buyer v-1) 1 := by
  let P := Path old L 1
  have inv (n : ℕ) : P n ↔ P (shortcutStep n) :=
    path_labels (W:=old) (B:=L) (EqvGen.rel n (shortcutStep n) (.inl rfl))
  have below (d : ℕ) (pos : 0<d) (u : d%9=1) (paid : old d<L) : Q P d :=
    path_labels (comparison_path pos u paid)
  have allow (y : ℕ) (pos : 0<y) (yu : y%9=1) (small : y≤1+4*(3^j*w)) : Q P y :=
    below y pos yu ((old_le y).trans_lt ((Nat.mul_le_mul_left price small).trans_lt fit))
  have big : 19683*w≤3^j*w :=
    Nat.mul_le_mul_right w (show 3^9≤(3:ℕ)^j from Nat.pow_le_pow_right (by decide) hj)
  have room : K*A*(196609*(1+27*w))<L := calc
    _ ≤ K*A*(152*(1+4*(3^j*w))) := Nat.mul_le_mul_left _ (by omega)
    _ = price*(1+4*(3^j*w)) := by unfold price; ac_rfl
    _ < L := fit
  have all := EvenCoverCert.invariant_below_of_low0 inv (1+27*w) (fun i bound =>
    below _ (by omega) (by omega) (by
      rw [row_fee]
      exact (Nat.mul_lt_mul_of_pos_left bound coefficient_pos).trans room))
  have tip : P (1+27*w) := (all _ (by omega) le_rfl).mpr (EqvGen.refl 1)
  have first := (descend inv (j:=j) (w:=w) (by omega) allow).mpr tip
  have h := pair inv (3^j*w) (allow (1+4*(3^j*w)) (by omega) (unit (by omega : 2≤j) w 4) le_rfl)
  obtain ⟨lo,hi⟩ := deep_endpoints (by omega : 0<j+1) addr
  have y : P (buyer v) := (labels_of_meet inv (j:=0) lo).mpr first
  have right : 3^(j+1+1)*w=9*(3^j*w) := by
    rw [pow_succ' (3:ℕ) (j+1),pow_succ' (3:ℕ) j]
    ring
  rw [right] at hi
  rw [pow_succ' (3:ℕ) j,Nat.mul_assoc] at first
  have z : P (9*buyer v-1) := (labels_of_meet inv (j:=0) hi).mpr (h.mp first)
  exact ⟨EqvGen.symm _ _ y,EqvGen.symm _ _ z⟩

theorem original_cutoff :
    152*A*(1+4*3^4215)<2^30*5387*4^(4215+1) ∧
    2^30*5387*4^(4214+1)≤152*A*(1+4*3^4214) := ⟨by decide +kernel,by decide +kernel⟩

theorem fixed_cutoff :
    9*price*(1+4*3^5106)<32*4^(5106+1) ∧
    32*4^(5105+1)≤9*price*(1+4*3^5105) := ⟨by decide +kernel,by decide +kernel⟩

private theorem grow {M N j0 j w : ℕ} (start : M*(1+4*3^j0)<N*4^(j0+1))
    (hj : j0≤j) (wp : 0<w) : M*(1+4*(3^j*w))<N*4^(j+1)*w := by
  have bound : M*(1+4*3^j)<N*4^(j+1) := by
    induction j, hj using Nat.le_induction with
    | base => exact start
    | succ i _ ih =>
      calc
        M*(1+4*3^(i+1)) ≤ M*(4*(1+4*3^i)) := by
          apply Nat.mul_le_mul_left
          rw [pow_succ' (3:ℕ) i]
          omega
        _ = 4*(M*(1+4*3^i)) := by ac_rfl
        _ < 4*(N*4^(i+1)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = N*4^(i+1+1) := by rw [pow_succ' (4:ℕ) (i+1)]; ac_rfl
  calc
    _ ≤ M*((1+4*3^j)*w) := by
      apply Nat.mul_le_mul_left
      rw [Nat.add_mul,one_mul,Nat.mul_assoc]
      omega
    _ = M*(1+4*3^j)*w := by ac_rfl
    _ < _ := Nat.mul_lt_mul_of_pos_right bound wp

theorem original {k v w : ℕ} (hk : 4216≤k) (wp : 0<w)
    (addr : terminal v=1+4^k*w) :
    Path old (old (buyer v)) (buyer v) 1 ∧ Path old (old (buyer v)) (9*buyer v-1) 1 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  apply paths (by omega : 9≤j) wp addr
  have small := grow original_cutoff.1 (by omega : 4215≤j) wp
  have fee : old (buyer v)=K*(2^30*buyer v) := by rw [buyer_chart_eq,buyer_fee]
  have kp : 0<K := Nat.succ_pos _
  calc
    price*(1+4*(3^j*w)) = K*(152*A*(1+4*(3^j*w))) := by unfold price; ac_rfl
    _ < K*(2^30*5387*4^(j+1)*w) := Nat.mul_lt_mul_of_pos_left small kp
    _ = K*(2^30*(5387*4^(j+1)*w)) := by ac_rfl
    _ ≤ K*(2^30*buyer v) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (buyer_size_lt addr).le)
    _ = old (buyer v) := fee.symm

theorem fixed {k v w : ℕ} (hk : 5107≤k) (wp : 0<w)
    (addr : terminal v=1+4^k*w) :
    Supports old (c v) (c v) ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  have small := grow fixed_cutoff.1 (by omega : 5106≤j) wp
  have wallet := wallet_chart addr
  rw [Nat.mul_assoc 9,Nat.mul_assoc 32] at small
  have fit : price*(1+4*(3^j*w))<c v := by omega
  obtain ⟨l,r⟩ := paths (by omega : 9≤j) wp addr fit
  have cert := (support_bridge v (c v)).mp ((supports_iff_path old (buyer v) (c v)).mpr
    (EqvGen.trans _ _ _ l (EqvGen.symm _ _ r)))
  exact ⟨cert,(prepaid_fixed cert).2.2⟩

#print axioms pair
#print axioms third
#print axioms descend
#print axioms paths
#print axioms original_cutoff
#print axioms fixed_cutoff
#print axioms original
#print axioms fixed
end CollatzConjecture.Ray40BackBlock
