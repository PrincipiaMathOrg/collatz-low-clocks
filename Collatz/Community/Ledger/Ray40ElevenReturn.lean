import Collatz.Community.Ledger.Ray40OddAbsoluteBudget
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.Ray40ElevenReturn
open Function
open Ray40IntervalGeometry (buyer terminal)
open Ray40IntervalCorePrice (old A row_fee)
open Row314CostedPointed (K)
open Row314CertifiedBudgetRank (Supports)
open Ray40OddAbsoluteBudget (c)
open private labels_of_meet from Collatz.Community.Ledger.Ray40PricedSelectorFork
open private support_bridge wallet_chart from Collatz.Community.Ledger.Ray40OddAbsoluteBudget

set_option exponentiation.threshold 30000
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

def H (q : ℕ) : ℕ := 243*(q/2048)
def Z (q : ℕ) : ℕ := 1805*q+243

def Admissible : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, q => q%2048=1 ∧ Admissible n (H q)

private theorem gate_chart {q : ℕ} (gate : q%2048=1) : q = 1+2048*(q/2048) := by
  simpa only [gate] using (Nat.mod_add_div q 2048).symm

private theorem gate_iff {q : ℕ} : q%2048=1 ↔ 2048 ∣ Z q := by
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold Z
  omega

private theorem normalized {q : ℕ} (gate : q%2048=1) : 2048*Z (H q)=243*Z q := by
  unfold H Z
  have eq := gate_chart gate
  omega

theorem admissible_iff (n q : ℕ) : Admissible n q ↔ 2048^n ∣ Z q := by
  induction n generalizing q with
  | zero => simp only [Admissible,pow_zero,one_dvd]
  | succ n ih =>
    change (q%2048=1 ∧ Admissible n (H q)) ↔ 2048^(n+1) ∣ Z q
    rw [ih]
    constructor
    · rintro ⟨gate,rest⟩
      have fit : 2048^(n+1) ∣ 243*Z q := by
        rw [←normalized gate,pow_succ' (2048:ℕ) n]
        exact Nat.mul_dvd_mul_left 2048 rest
      exact ((by decide : Nat.Coprime 2048 243).pow_left _).dvd_of_dvd_mul_left fit
    · intro fit
      have first : 2048 ∣ 2048^(n+1) := by rw [pow_succ' (2048:ℕ) n]; exact dvd_mul_right _ _
      have gate : q%2048=1 := gate_iff.mpr (first.trans fit)
      have rest : 2048*2048^n ∣ 2048*Z (H q) := by
        rw [normalized gate,←pow_succ' (2048:ℕ) n]
        exact dvd_mul_of_dvd_right fit _
      exact ⟨gate,Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2048) rest⟩

theorem ordinary_return (u : ℕ) :
    shortcutStep^[11] (2+2048*u)=1+243*u ∧
    shortcutStep^[11] (5+6144*u)=2+729*u := by
  constructor
  · rw [show 2+2048*u=2+2^11*u by rfl,shortcutIterate_add_pow]
    rw [show shortcutStep^[11] 2=1 by decide +kernel,
      show shortcutSlope 11 2=243 by decide +kernel]
  · rw [show 5+6144*u=5+2^11*(3*u) by ring,shortcutIterate_add_pow]
    rw [show shortcutStep^[11] 5=2 by decide +kernel,
      show shortcutSlope 11 5=243 by decide +kernel]
    ring

theorem one_return {q : ℕ} (gate : q%2048=1) :
    shortcutStep^[11] (1+q)=1+H q ∧ shortcutStep^[11] (2+3*q)=2+3*H q := by
  have lo : 1+q=2+2048*(q/2048) := by have eq := gate_chart gate; omega
  have hi : 2+3*q=5+6144*(q/2048) := by have eq := gate_chart gate; omega
  obtain ⟨left,right⟩ := ordinary_return (q/2048)
  rw [lo,hi,left,right]
  unfold H
  exact ⟨rfl,by ring⟩

theorem iterate_returns {n q : ℕ} (ok : Admissible n q) :
    shortcutStep^[11*n] (1+q)=1+H^[n] q ∧
    shortcutStep^[11*n] (2+3*q)=2+3*(H^[n] q) := by
  induction n generalizing q with
  | zero => simp only [Nat.mul_zero,iterate_zero_apply,and_self]
  | succ n ih =>
    obtain ⟨gate,tail⟩ := ok
    obtain ⟨lo,hi⟩ := one_return gate
    obtain ⟨tl,th⟩ := ih tail
    rw [show 11*(n+1)=11*n+11 by omega]
    constructor
    · rw [iterate_add_apply shortcutStep (11*n) 11 (1+q),lo,tl,iterate_succ_apply H n q]
    · rw [iterate_add_apply shortcutStep (11*n) 11 (2+3*q),hi,th,iterate_succ_apply H n q]

private theorem shrink_step (q : ℕ) : 2048*H q ≤ 243*q := by
  unfold H
  calc
    2048*(243*(q/2048)) = 243*(2048*(q/2048)) := by ac_rfl
    _ ≤ 243*q := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem shrink (n q : ℕ) : 2048^n*(H^[n] q) ≤ 243^n*q := by
  induction n generalizing q with
  | zero => simp only [pow_zero,iterate_zero_apply,one_mul,le_refl]
  | succ n ih =>
      rw [pow_succ' (2048:ℕ) n,pow_succ (243:ℕ) n,iterate_succ_apply]
      calc
        (2048*2048^n)*(H^[n] (H q)) = 2048*(2048^n*(H^[n] (H q))) := by ac_rfl
        _ ≤ 2048*(243^n*H q) := Nat.mul_le_mul_left _ (ih (H q))
        _ = 243^n*(2048*H q) := by ac_rfl
        _ ≤ 243^n*(243*q) := Nat.mul_le_mul_left _ (shrink_step q)
        _ = (243^n*243)*q := by ac_rfl

private theorem next_pos {q : ℕ} (gate : q%2048=1) (unit : 9 ∣ q) : 0 < H q := by
  have old := Nat.mod_eq_zero_of_dvd unit
  have eq := gate_chart gate
  unfold H
  omega

private theorem next_unit (q : ℕ) : 9 ∣ H q := ⟨27*(q/2048),by unfold H; omega⟩

theorem iterate_pos {n q : ℕ} (ok : Admissible n q) (pos : 0 < q) (unit : 9 ∣ q) :
    0 < H^[n] q := by
  induction n generalizing q with
  | zero => exact pos
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih ok.2 (next_pos ok.1 unit) (next_unit q)

/-- The initial eleven-step gate is in selector three with dyadic order one. -/
theorem starting_selector {q : ℕ} (gate : q%2048=1) :
    ∃ m : ℕ, 0 < m ∧ 1+q=2*m ∧ (3*m)%4=3 := by
  have chart := gate_chart gate
  refine ⟨1+1024*(q/2048),by omega,by omega,by omega⟩

private theorem residue_solution {a m : ℕ} (coprime : Nat.Coprime a m) (mp : 0 < m)
    (r : ℕ) : ∃ w, Nat.ModEq m (a*w) r := by
  obtain ⟨inverse,inv⟩ := Int.mod_coprime coprime
  let z : ℤ := inverse*(r:ℤ)
  let w : ℕ := (z%(m:ℤ)).toNat
  have zw : (w:ℤ) = z%(m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast mp.ne'))
  have same : (w:ℤ) ≡ z [ZMOD m] := by rw [zw]; exact Int.mod_modEq _ _
  have target : (a:ℤ)*z ≡ (r:ℤ) [ZMOD m] := by
    simpa only [z,←mul_assoc,one_mul] using inv.mul_right (r:ℤ)
  have total : ((a*w:ℕ):ℤ) ≡ (r:ℤ) [ZMOD m] := by
    rw [Nat.cast_mul]
    exact (same.mul_left (a:ℤ)).trans target
  exact ⟨w,Int.natCast_modEq_iff.mp total⟩

private theorem odd_of_z_even {p w : ℕ} (even : (Z (p*w))%2=0) : w%2=1 := by
  by_contra off
  have div : 2 ∣ w := Nat.dvd_of_mod_eq_zero (by omega)
  have term : (p*w)%2=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right div _)
  unfold Z at even
  omega

private abbrev chartStep : ℕ := 31381059609
private abbrev chartStart : ℕ := 8938342108

theorem cofinal_chart {n : ℕ} (np : 0 < n) (k N : ℕ) :
    ∃ v w : ℕ, N≤v ∧ 0 < w ∧ terminal v=1+4^k*w ∧ w%2=1 ∧ 2048^n ∣ Z (3^k*w) := by
  let M : ℕ := 2048^n
  let A : ℕ := 1805*3^k
  have mp : 0 < M := by dsimp only [M]; positivity
  have sp : 0 < chartStep := by decide
  have fst : Nat.Coprime (4^k) chartStep := (by decide : Nat.Coprime 4 chartStep).pow_left k
  have snd : Nat.Coprime A M := by
    exact ((by decide : Nat.Coprime 1805 2048).mul_left
      ((by decide : Nat.Coprime 3 2048).pow_left k)).pow_right n
  have cp : Nat.Coprime chartStep M := (by decide : Nat.Coprime chartStep 2048).pow_right n
  obtain ⟨wa,ea⟩ := residue_solution fst sp 8938342107
  obtain ⟨wb,eb⟩ := residue_solution snd mp (243*(M-1))
  obtain ⟨w0,ca,cb⟩ := Nat.chineseRemainder cp wa wb
  let w : ℕ := w0+(chartStep*M)*(N+chartStart)
  have extra : Nat.ModEq (chartStep*M) ((chartStep*M)*(N+chartStart)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have congr : Nat.ModEq (chartStep*M) w w0 := by
    simpa only [w,Nat.add_zero] using (Nat.ModEq.refl w0).add extra
  have amod : Nat.ModEq chartStep (4^k*w) 8938342107 :=
    (((congr.of_dvd (dvd_mul_right chartStep M)).trans ca).mul_left (4^k)).trans ea
  have bmod : Nat.ModEq M (A*w) (243*(M-1)) :=
    (((congr.of_dvd (dvd_mul_left M chartStep)).trans cb).mul_left A).trans eb
  have zmod : Nat.ModEq M (Z (3^k*w)) (243*M) := by
    have right : 243*(M-1)+243=243*M := by
      calc
        243*(M-1)+243 = 243*((M-1)+1) := by ring
        _ = 243*M := by rw [Nat.sub_add_cancel (show 1 ≤ M from mp)]
    have link := bmod.add (Nat.ModEq.refl 243)
    rw [right] at link
    simpa only [Z,A,Nat.mul_assoc] using link
  have accepted : M ∣ Z (3^k*w) := Nat.modEq_zero_iff_dvd.mp
    (zmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M 243)))
  have growing : chartStep*(N+chartStart) ≤ w :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right chartStep mp)).trans (Nat.le_add_left _ _)
  have enough : chartStart+chartStep*N ≤ w := calc
    _ ≤ chartStep*chartStart+chartStep*N := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ sp) _
    _ = chartStep*(N+chartStart) := by ring
    _ ≤ w := growing
  have wp : 0 < w := (Nat.add_pos_left (by decide : 0 < chartStart) _).trans_le enough
  have chartPos : chartStart+chartStep*N ≤ 1+4^k*w :=
    enough.trans ((Nat.le_mul_of_pos_left w (by positivity)).trans (Nat.le_add_left _ _))
  have lower : chartStart ≤ 1+4^k*w := (Nat.le_add_right _ _).trans chartPos
  have xmod : Nat.ModEq chartStep (1+4^k*w) chartStart := (Nat.ModEq.refl 1).add amod
  obtain ⟨v,address⟩ := (Nat.modEq_iff_dvd' lower).mp xmod.symm
  have eq : terminal v=1+4^k*w := by
    change chartStart+chartStep*v = _
    rw [←address]
    exact Nat.add_sub_of_le lower
  have rank : chartStart+chartStep*N ≤ chartStart+chartStep*v := by
    change chartStart+chartStep*N ≤ terminal v
    rw [eq]
    exact chartPos
  have vn : N≤v := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left rank) sp
  have two : 2 ∣ M := (by decide : 2 ∣ 2048).trans (by
    simpa only [pow_one] using Nat.pow_dvd_pow 2048 (show 1≤n from np))
  have even : (Z (3^k*w))%2=0 := Nat.mod_eq_zero_of_dvd (two.trans accepted)
  have odd := odd_of_z_even even
  exact ⟨v,w,vn,wp,eq,odd,accepted⟩

private theorem q_unit {v k w : ℕ} (addr : terminal v=1+4^k*w) : 9 ∣ 3^k*w := by
  have phase : terminal v%9=1 := by unfold terminal; omega
  rw [addr] at phase
  have wprod : (4^k*w)%9=0 := by omega
  have wd := ((by decide : Nat.Coprime 9 4).pow_right k).dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero wprod)
  exact dvd_mul_of_dvd_right wd _

private theorem wallet_fit {D n k t w c : ℕ} (tp : 0 < t)
    (wallet : 9*c=27+32*(4^k*w))
    (shrink : 2048^n*t ≤ 243^n*(3^k*w))
    (bound : 45*D*243^n*3^k ≤ 32*4^k*2048^n) : D*(2+3*t)<c := by
  have dsmall : 2+3*t ≤ 5*t := by omega
  have expanded : 9*(D*(2+3*t))*2048^n ≤ 32*(4^k*w)*2048^n := calc
    _ ≤ 9*(D*(5*t))*2048^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dsmall))
    _ = (45*D)*(2048^n*t) := by rw [show (45:ℕ)=9*5 by decide]; ac_rfl
    _ ≤ (45*D)*(243^n*(3^k*w)) := Nat.mul_le_mul_left _ shrink
    _ = (45*D*243^n*3^k)*w := by ac_rfl
    _ ≤ (32*4^k*2048^n)*w := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl
  have small := Nat.le_of_mul_le_mul_right expanded (by positivity : 0 < (2048:ℕ)^n)
  omega

abbrev D : ℕ := K*A*196609

theorem bound_4240 : 45*D*243^121*3^4240 ≤ 32*4^4240*2048^121 := by decide +kernel

theorem prior_4240 : 32*4^4240*2048^120 < 45*D*243^120*3^4240 := by decide +kernel

theorem bound_1 : 45*D*243^693*3 ≤ 32*4*2048^693 := by decide +kernel

theorem prior_1 : 32*4*2048^692 < 45*D*243^692*3 := by decide +kernel

theorem bound_all_depths {k : ℕ} (hk : 1≤k) :
    45*D*243^693*3^k ≤ 32*4^k*2048^693 := by
  induction k, hk using Nat.le_induction with
  | base => exact bound_1
  | succ k _ ih =>
      calc
        45*D*243^693*3^(k+1) = 3*(45*D*243^693*3^k) := by rw [pow_succ (3:ℕ) k]; ac_rfl
        _ ≤ 3*(32*4^k*2048^693) := Nat.mul_le_mul_left _ ih
        _ ≤ 4*(32*4^k*2048^693) := Nat.mul_le_mul_right _ (by decide)
        _ = 32*4^(k+1)*2048^693 := by rw [pow_succ (4:ℕ) k]; ac_rfl

/-- Every row-10 request made for the final interval fits strictly inside the physical wallet. -/
theorem row_fee_fits {v j d : ℕ} (room : D*d<c v) (fit : 10+288*j<196609*d) :
    old (10+288*j)<c v := by
  rw [row_fee]
  have kp : 0 < K*A := Nat.mul_pos (Nat.succ_pos _) (by unfold A; positivity)
  have lt := Nat.mul_lt_mul_of_pos_left fit kp
  exact (lt.trans_eq (by ac_rfl : K*A*(196609*d)=D*d)).trans room

private theorem room_after_returns {n k v w : ℕ} (wp : 0 < w) (addr : terminal v=1+4^k*w)
    (ok : Admissible n (3^k*w)) (bound : 45*D*243^n*3^k ≤ 32*4^k*2048^n) :
    D*(2+3*(H^[n] (3^k*w)))<c v := by
  have pos : 0 < 3^k*w := by positivity
  have endPos := iterate_pos ok pos (q_unit addr)
  exact wallet_fit endPos (wallet_chart addr) (shrink n (3^k*w)) bound

/-- One synchronized ordinary return on each arm, repeated as permitted by
    `Admissible`, and then a final shared interval under the exact old tariff. -/
theorem absolute_certificate {n k v w : ℕ} (hk : 1≤k) (wp : 0 < w)
    (addr : terminal v=1+4^k*w) (ok : Admissible n (3^k*w))
    (bound : 45*D*243^n*3^k ≤ 32*4^k*2048^n) : Supports old (c v) (c v) := by
  have room := room_after_returns wp addr ok bound
  apply (support_bridge v (c v)).mp
  intro P inv below
  let q : ℕ := 3^k*w
  let stop : ℕ := H^[n] q
  let d : ℕ := 2+3*stop
  obtain ⟨left,right⟩ := Ray40IntervalGeometry.deep_endpoints (show 0 < k from hk) addr
  have rebase : 2+3^(k+1)*w=2+3*q := by dsimp only [q]; rw [pow_succ' (3:ℕ) k,Nat.mul_assoc]
  obtain ⟨left',right'⟩ := iterate_returns ok
  have a : P (buyer v) ↔ P (1+q) := labels_of_meet inv (j:=0) left
  have b : P (9*buyer v-1) ↔ P (2+3*q) := labels_of_meet inv (j:=0) (right.trans rebase)
  have a' : P (1+q) ↔ P (1+stop) := labels_of_meet inv (j:=0) left'
  have b' : P (2+3*q) ↔ P d := labels_of_meet inv (j:=0) right'
  have all := EvenCoverCert.invariant_below_of_low0 inv d (fun j address =>
    below _ (by omega) (by omega) (row_fee_fits room address))
  have aOne : P (1+stop) ↔ P 1 := all _ (by omega) (by dsimp only [d]; omega)
  have bOne : P d ↔ P 1 := all _ (by dsimp only [d]; omega) le_rfl
  exact (a.trans (a'.trans aOne)).trans (b.trans (b'.trans bOne)).symm

theorem cofinal_exact_8480 (N : ℕ) : ∃ v w : ℕ,
    N≤v ∧ 0 < w ∧ terminal v=1+4^4240*w ∧ w%2=1 ∧ Admissible 121 (3^4240*w) ∧
    Supports old (c v) (c v) ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨v,w,cofinal,wp,addr,odd,residue⟩ := cofinal_chart (by decide : 0 < 121) 4240 N
  have valid := (admissible_iff 121 (3^4240*w)).mpr residue
  have cert := absolute_certificate (by decide) wp addr valid bound_4240
  exact ⟨v,w,cofinal,wp,addr,odd,valid,cert,(Ray40OddAbsoluteBudget.prepaid_fixed cert).2.2⟩

theorem cofinal_at_each_depth {k : ℕ} (hk : 1≤k) (N : ℕ) : ∃ v w : ℕ,
    N≤v ∧ 0 < w ∧ terminal v=1+4^k*w ∧ w%2=1 ∧ Admissible 693 (3^k*w) ∧
    Supports old (c v) (c v) ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨v,w,cofinal,wp,addr,odd,residue⟩ := cofinal_chart (by decide : 0 < 693) k N
  have valid := (admissible_iff 693 (3^k*w)).mpr residue
  have cert := absolute_certificate hk wp addr valid (bound_all_depths hk)
  exact ⟨v,w,cofinal,wp,addr,odd,valid,cert,(Ray40OddAbsoluteBudget.prepaid_fixed cert).2.2⟩

#print axioms ordinary_return
#print axioms one_return
#print axioms starting_selector
#print axioms admissible_iff
#print axioms iterate_returns
#print axioms shrink
#print axioms iterate_pos
#print axioms cofinal_chart
#print axioms bound_4240
#print axioms prior_4240
#print axioms bound_1
#print axioms prior_1
#print axioms bound_all_depths
#print axioms row_fee_fits
#print axioms absolute_certificate
#print axioms cofinal_exact_8480
#print axioms cofinal_at_each_depth
end CollatzConjecture.Ray40ElevenReturn
