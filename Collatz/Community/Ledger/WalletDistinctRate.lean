import Collatz.Community.Ledger.WalletUnequalClocks
namespace CollatzConjecture.WalletDistinctRate
open WalletPairedWords (Arm val)
open WalletUnequalClocks (speed word Contact)
set_option maxHeartbeats 600000

private theorem gap_normal {a b u L : ℕ} (ha : a ≤ L) (hb : b ≤ L) (gt : a*3^u>b) :
    b ≤ L*(a*3^u-b) :=by
  have pos : 0<a*3^u-b := by omega
  exact hb.trans (Nat.le_mul_of_pos_right _ pos)

private theorem gap_inverse {a b u L : ℕ} (ha : a ≤ L) (gt : a>b*3^u) :
    b*3^u ≤ L*(a-b*3^u) := by
  have pos : 0<a-b*3^u := by omega
  exact (gt.le.trans ha).trans (Nat.le_mul_of_pos_right _ pos)

theorem gap {a b x y L : ℕ} (ha : a≤L) (hb : b≤L) (gt : a*3^x>b*3^y) :
    b*3^y ≤ L*(a*3^x-b*3^y) := by
  rcases Nat.le_total y x with ge|le
  · obtain ⟨u,eq⟩:=Nat.exists_eq_add_of_le ge
    have factor : a*3^x=(a*3^u)*3^y := by rw [eq,pow_add];ring
    rw [factor] at gt ⊢
    have lt:=Nat.lt_of_mul_lt_mul_right gt
    rw [←Nat.sub_mul];exact (Nat.mul_le_mul_right (3^y) (gap_normal ha hb lt)).trans_eq (by ring)
  · obtain ⟨u,eq⟩:=Nat.exists_eq_add_of_le le
    have factor : b*3^y=(b*3^u)*3^x := by rw [eq,pow_add];ring
    rw [factor] at gt ⊢
    have lt:=Nat.lt_of_mul_lt_mul_right gt
    rw [←Nat.sub_mul];exact (Nat.mul_le_mul_right (3^x) (gap_inverse ha lt)).trans_eq (by ring)

theorem head (p : Arm) {i H r : ℕ} (limit : i ≤ H) (rb : r<2^H) :
    shortcutStep^[i] (val p r) < speed p i H r*(p.base+1) := by
  let G:=p.slope*2^(H-i)*(p.base+1)
  have align : 2^i*G = p.slope*2^H*(p.base+1) := by
    rw [show 2^H=2^i*2^(H-i) by rw [←pow_add,show i+(H-i)=H by omega]]
    dsimp [G];ring
  have bg : p.base≤(p.slope*2^H)*p.base :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos p.odd.pos (Nat.two_pow_pos _))
  have prod := Nat.mul_lt_mul_of_pos_left rb p.odd.pos
  have room : val p r<2^i*G := by rw [align,Nat.mul_add,Nat.mul_one];dsimp [val];omega
  have small := (shortcutIterate_lt_slope_mul_iff i (val p r) G).mpr room
  exact small.trans_eq (by dsimp [G,speed];ring)

private theorem intercept {l h a b n M K : ℕ} (close : l+a*n=h+b*n) (higher : b<a)
    (cap : h<b*K) (gap : b ≤ M*(a-b)) : n<M*K := by
  by_contra! no
  have room :=Nat.mul_le_mul_right K gap
  have more :=Nat.mul_le_mul_left (a-b) no
  have times:=Nat.sub_add_cancel higher.le
  have split : (a-b)*n+b*n=a*n := by rw [←Nat.add_mul,times]
  have hgap : b*K ≤ (a-b)*n := room.trans ((by ring : M*(a-b)*K=(a-b)*(M*K)).le.trans more)
  omega

/-- Near-equal ternary slopes at a fixed pair of clocks have a quantitative
relative gap because their non-ternary factors are bounded. -/
theorem bound {p q : Arm} {i j t : ℕ} (order : i≤j) (meet : Contact p q i j t)
    (different : speed p i j (t%2^j)≠speed q j j (t%2^j)) :
    t < (max p.slope q.slope)*(max p.base q.base+1)*2^(j+(j-i)) := by
  let r:=t%2^j;let n:=t/2^j;let L:=max p.slope q.slope*2^(j-i);let K:=max p.base q.base+1
  have rb : r<2^j:=Nat.mod_lt _ (Nat.two_pow_pos _)
  have eq : r+2^j*n=t:=Nat.mod_add_div ..
  have h:=meet
  unfold Contact at h;rw [←eq,word p order,word q le_rfl] at h
  have l:=head p order rb;have u:=head q (i:=j) le_rfl rb
  have ll : shortcutStep^[i] (val p r)<speed p i j r*K := l.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_max_left ..) 1))
  have hh : shortcutStep^[j] (val q r)<speed q j j r*K := u.trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_max_right ..) 1))
  let a:=p.slope*2^(j-i)
  have lform : speed p i j r=a*3^(shortcutOddCount i (val p r)) := by dsimp [speed,a];rw [shortcutSlope_eq_three_pow];ring
  have hform : speed q j j r=q.slope*3^(shortcutOddCount j (val q r)) := by simp [speed,shortcutSlope_eq_three_pow,Nat.mul_comm]
  have lb : a≤L := Nat.mul_le_mul_right _ (Nat.le_max_left ..)
  have ub : q.slope≤L := (Nat.le_max_right ..).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  have near : n<L*K := by
    rcases Nat.lt_or_gt_of_ne different with lt|gt
    · apply intercept h.symm lt ll
      rw [lform,hform];apply gap ub lb;simpa only [←lform,←hform] using lt
    · apply intercept h gt hh
      rw [hform,lform];apply gap lb ub;simpa only [←lform,←hform] using gt
  have size : t<2^j*(L*K) := by
    calc
      t < 2^j*(n+1) := by rw [←eq,Nat.mul_add,Nat.mul_one];omega
      _ ≤ _ := Nat.mul_le_mul_left _ near
  apply size.trans_eq;dsimp [L,K];rw [pow_add];ring
#print axioms bound
end CollatzConjecture.WalletDistinctRate
