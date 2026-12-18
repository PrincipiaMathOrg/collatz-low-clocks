import Collatz.Community.Ledger.Ray40ElevenReturn

/- Three-step certificate of @kelvinleung (n-0af70e4aaa), adapted from
their Ray40ElevenReturn with the new constants, updated divisibility,
and cofinality including the zero-return case. -/
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq

namespace CollatzConjecture.Ray40ThreeReturn
open Function
open private residue_solution from Collatz.Community.Ledger.Ray40ElevenReturn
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

def F (q : ℕ) : ℕ := 3*(q/8)
def Y (q : ℕ) : ℕ := 5*q+3

def Admissible : ℕ → ℕ → Prop
  | 0, _ => True
  | n+1, q => q%8=1 ∧ Admissible n (F q)

private theorem gate_chart {q : ℕ} (gate : q%8=1) : q = 1+8*(q/8) := by
  simpa only [gate] using (Nat.mod_add_div q 8).symm

private theorem gate_iff {q : ℕ} : q%8=1 ↔ 8 ∣ Y q := by
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold Y
  omega

theorem normalized {q : ℕ} (gate : q%8=1) : 8*Y (F q)=3*Y q := by
  unfold F Y
  have eq := gate_chart gate
  omega

theorem admissible_iff (n q : ℕ) : Admissible n q ↔ 8^n ∣ Y q := by
  induction n generalizing q with
  | zero => simp only [Admissible,pow_zero,one_dvd]
  | succ n ih =>
    change (q%8=1 ∧ Admissible n (F q)) ↔ 8^(n+1) ∣ Y q
    rw [ih]
    constructor
    · rintro ⟨gate,rest⟩
      have fit : 8^(n+1) ∣ 3*Y q := by
        rw [←normalized gate,pow_succ' (8:ℕ) n]
        exact Nat.mul_dvd_mul_left 8 rest
      exact ((by decide : Nat.Coprime 8 3).pow_left _).dvd_of_dvd_mul_left fit
    · intro fit
      have first : 8 ∣ 8^(n+1) := by rw [pow_succ' (8:ℕ) n]; exact dvd_mul_right _ _
      have gate : q%8=1 := gate_iff.mpr (first.trans fit)
      have rest : 8*8^n ∣ 8*Y (F q) := by
        rw [normalized gate,←pow_succ' (8:ℕ) n]
        exact dvd_mul_of_dvd_right fit _
      exact ⟨gate,Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 8) rest⟩

theorem ordinary_return (u : ℕ) :
    shortcutStep^[3] (2+8*u)=1+3*u ∧
    shortcutStep^[3] (5+24*u)=2+9*u := by
  constructor
  · rw [show 2+8*u=2+2^3*u by rfl,shortcutIterate_add_pow]
    rw [show shortcutStep^[3] 2=1 by decide +kernel,
      show shortcutSlope 3 2=3 by decide +kernel]
  · rw [show 5+24*u=5+2^3*(3*u) by ring,shortcutIterate_add_pow]
    rw [show shortcutStep^[3] 5=2 by decide +kernel,
      show shortcutSlope 3 5=3 by decide +kernel]
    ring

theorem one_return {q : ℕ} (gate : q%8=1) :
    shortcutStep^[3] (1+q)=1+F q ∧ shortcutStep^[3] (2+3*q)=2+3*F q := by
  have lo : 1+q=2+8*(q/8) := by have eq := gate_chart gate; omega
  have hi : 2+3*q=5+24*(q/8) := by have eq := gate_chart gate; omega
  obtain ⟨left,right⟩ := ordinary_return (q/8)
  rw [lo,hi,left,right]
  unfold F
  exact ⟨rfl,by ring⟩

theorem iterate_returns {n q : ℕ} (ok : Admissible n q) :
    shortcutStep^[3*n] (1+q)=1+F^[n] q ∧
    shortcutStep^[3*n] (2+3*q)=2+3*(F^[n] q) := by
  induction n generalizing q with
  | zero => simp only [Nat.mul_zero,iterate_zero_apply,and_self]
  | succ n ih =>
    obtain ⟨gate,tail⟩ := ok
    obtain ⟨lo,hi⟩ := one_return gate
    obtain ⟨tl,th⟩ := ih tail
    rw [show 3*(n+1)=3*n+3 by omega]
    constructor
    · rw [iterate_add_apply shortcutStep (3*n) 3 (1+q),lo,tl,iterate_succ_apply F n q]
    · rw [iterate_add_apply shortcutStep (3*n) 3 (2+3*q),hi,th,iterate_succ_apply F n q]

private theorem shrink_step (q : ℕ) : 8*F q ≤ 3*q := by
  unfold F
  calc
    8*(3*(q/8)) = 3*(8*(q/8)) := by ac_rfl
    _ ≤ 3*q := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

theorem shrink (n q : ℕ) : 8^n*(F^[n] q) ≤ 3^n*q := by
  induction n generalizing q with
  | zero => simp only [pow_zero,iterate_zero_apply,one_mul,le_refl]
  | succ n ih =>
      rw [pow_succ' (8:ℕ) n,pow_succ (3:ℕ) n,iterate_succ_apply]
      calc
        (8*8^n)*(F^[n] (F q)) = 8*(8^n*(F^[n] (F q))) := by ac_rfl
        _ ≤ 8*(3^n*F q) := Nat.mul_le_mul_left _ (ih (F q))
        _ = 3^n*(8*F q) := by ac_rfl
        _ ≤ 3^n*(3*q) := Nat.mul_le_mul_left _ (shrink_step q)
        _ = (3^n*3)*q := by ac_rfl

private theorem next_pos {q : ℕ} (gate : q%8=1) (unit : 3 ∣ q) : 0 < F q := by
  have old := Nat.mod_eq_zero_of_dvd unit
  have eq := gate_chart gate
  unfold F
  omega

private theorem next_unit (q : ℕ) : 3 ∣ F q := ⟨q/8,rfl⟩

theorem iterate_pos {n q : ℕ} (ok : Admissible n q) (pos : 0 < q) (unit : 3 ∣ q) :
    0 < F^[n] q := by
  induction n generalizing q with
  | zero => exact pos
  | succ n ih =>
    rw [iterate_succ_apply]
    exact ih ok.2 (next_pos ok.1 unit) (next_unit q)

private theorem odd_of_z_even {p w : ℕ} (even : (Y (p*w))%2=0) : w%2=1 := by
  by_contra off
  have div : 2 ∣ w := Nat.dvd_of_mod_eq_zero (by omega)
  have term : (p*w)%2=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right div _)
  unfold Y at even
  omega

private abbrev chartStep : ℕ := 31381059609
private abbrev chartStart : ℕ := 8938342108

private theorem cofinal_pos {n : ℕ} (np : 0 < n) (k N : ℕ) :
    ∃ v w : ℕ, N≤v ∧ 0 < w ∧ terminal v=1+4^k*w ∧ w%2=1 ∧ 8^n ∣ Y (3^k*w) := by
  let M : ℕ := 8^n
  let A : ℕ := 5*3^k
  have mp : 0 < M := by dsimp only [M]; positivity
  have sp : 0 < chartStep := by decide
  have fst : Nat.Coprime (4^k) chartStep := (by decide : Nat.Coprime 4 chartStep).pow_left k
  have snd : Nat.Coprime A M := by
    exact ((by decide : Nat.Coprime 5 8).mul_left
      ((by decide : Nat.Coprime 3 8).pow_left k)).pow_right n
  have cp : Nat.Coprime chartStep M := (by decide : Nat.Coprime chartStep 8).pow_right n
  obtain ⟨wa,ea⟩ := residue_solution fst sp 8938342107
  obtain ⟨wb,eb⟩ := residue_solution snd mp (3*(M-1))
  obtain ⟨w0,ca,cb⟩ := Nat.chineseRemainder cp wa wb
  let w : ℕ := w0+(chartStep*M)*(N+chartStart)
  have extra : Nat.ModEq (chartStep*M) ((chartStep*M)*(N+chartStart)) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have congr : Nat.ModEq (chartStep*M) w w0 := by
    simpa only [w,Nat.add_zero] using (Nat.ModEq.refl w0).add extra
  have amod : Nat.ModEq chartStep (4^k*w) 8938342107 :=
    (((congr.of_dvd (dvd_mul_right chartStep M)).trans ca).mul_left (4^k)).trans ea
  have bmod : Nat.ModEq M (A*w) (3*(M-1)) :=
    (((congr.of_dvd (dvd_mul_left M chartStep)).trans cb).mul_left A).trans eb
  have zmod : Nat.ModEq M (Y (3^k*w)) (3*M) := by
    have right : 3*(M-1)+3=3*M := by
      calc
        3*(M-1)+3 = 3*((M-1)+1) := by ring
        _ = 3*M := by rw [Nat.sub_add_cancel (show 1 ≤ M from mp)]
    have link := bmod.add (Nat.ModEq.refl 3)
    rw [right] at link
    simpa only [Y,A,Nat.mul_assoc] using link
  have accepted : M ∣ Y (3^k*w) := Nat.modEq_zero_iff_dvd.mp
    (zmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left M 3)))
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
  have two : 2 ∣ M := (by decide : 2 ∣ 8).trans (by
    simpa only [pow_one] using Nat.pow_dvd_pow 8 (show 1≤n from np))
  have even : (Y (3^k*w))%2=0 := Nat.mod_eq_zero_of_dvd (two.trans accepted)
  have odd := odd_of_z_even even
  exact ⟨v,w,vn,wp,eq,odd,accepted⟩

theorem cofinal_chart (n k N : ℕ) :
    ∃ v w : ℕ, N≤v ∧ 0<w ∧ terminal v=1+4^k*w ∧ w%2=1 ∧ Admissible n (3^k*w) := by
  obtain ⟨v,w,vn,wp,addr,wo,res⟩ := cofinal_pos (Nat.succ_pos n) k N
  have dvd : 8^n ∣ Y (3^k*w) := (Nat.pow_dvd_pow 8 (Nat.le_succ n)).trans res
  exact ⟨v,w,vn,wp,addr,wo,(admissible_iff _ _).mpr dvd⟩

private theorem wallet_fit {D n k t w c : ℕ} (tp : 0 < t)
    (wallet : 9*c=27+32*(4^k*w))
    (shrink : 8^n*t ≤ 3^n*(3^k*w))
    (bound : 45*D*3^n*3^k ≤ 32*4^k*8^n) : D*(2+3*t)<c := by
  have dsmall : 2+3*t ≤ 5*t := by omega
  have expanded : 9*(D*(2+3*t))*8^n ≤ 32*(4^k*w)*8^n := calc
    _ ≤ 9*(D*(5*t))*8^n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ dsmall))
    _ = (45*D)*(8^n*t) := by rw [show (45:ℕ)=9*5 by decide]; ac_rfl
    _ ≤ (45*D)*(3^n*(3^k*w)) := Nat.mul_le_mul_left _ shrink
    _ = (45*D*3^n*3^k)*w := by ac_rfl
    _ ≤ (32*4^k*8^n)*w := Nat.mul_le_mul_right _ bound
    _ = _ := by ac_rfl
  have small := Nat.le_of_mul_le_mul_right expanded (by positivity : 0 < (8:ℕ)^n)
  omega

abbrev D : ℕ := K*A*196609

theorem bound_4240 : 45*D*3^263*3^4240 ≤ 32*4^4240*8^263 := by decide +kernel

theorem prior_4240 : 32*4^4240*8^262 < 45*D*3^262*3^4240 := by decide +kernel

theorem bound_1 : 45*D*3^1506*3 ≤ 32*4*8^1506 := by decide +kernel

theorem prior_1 : 32*4*8^1505 < 45*D*3^1505*3 := by decide +kernel

theorem bound_all_depths {k : ℕ} (hk : 1≤k) :
    45*D*3^1506*3^k ≤ 32*4^k*8^1506 := by
  induction k, hk using Nat.le_induction with
  | base => exact bound_1
  | succ k _ ih =>
      calc
        45*D*3^1506*3^(k+1) = 3*(45*D*3^1506*3^k) := by rw [pow_succ (3:ℕ) k]; ac_rfl
        _ ≤ 3*(32*4^k*8^1506) := Nat.mul_le_mul_left _ ih
        _ ≤ 4*(32*4^k*8^1506) := Nat.mul_le_mul_right _ (by decide)
        _ = 32*4^(k+1)*8^1506 := by rw [pow_succ (4:ℕ) k]; ac_rfl

/-- Every row-10 request made for the final interval fits strictly inside the physical wallet. -/
theorem row_fee_fits {v j d : ℕ} (room : D*d<c v) (fit : 10+288*j<196609*d) :
    old (10+288*j)<c v := by
  rw [row_fee]
  have kp : 0 < K*A := Nat.mul_pos (Nat.succ_pos _) (by unfold A; positivity)
  have lt := Nat.mul_lt_mul_of_pos_left fit kp
  exact (lt.trans_eq (by ac_rfl : K*A*(196609*d)=D*d)).trans room

theorem room_after_returns {n k v w : ℕ} (hk : 1≤k) (wp : 0 < w) (addr : terminal v=1+4^k*w)
    (ok : Admissible n (3^k*w)) (bound : 45*D*3^n*3^k ≤ 32*4^k*8^n) :
    D*(2+3*(F^[n] (3^k*w)))<c v := by
  have pos : 0 < 3^k*w := by positivity
  have endPos := iterate_pos ok pos (dvd_mul_of_dvd_left (dvd_trans (show 3 ∣ 3^1 by decide) (Nat.pow_dvd_pow 3 hk)) w)
  exact wallet_fit endPos (wallet_chart addr) (shrink n (3^k*w)) bound

/-- One synchronized ordinary return on each arm, repeated as permitted by
    `Admissible`, and then a final shared interval under the exact old tariff. -/
theorem absolute_certificate {n k v w : ℕ} (hk : 1≤k) (wp : 0 < w)
    (addr : terminal v=1+4^k*w) (ok : Admissible n (3^k*w))
    (bound : 45*D*3^n*3^k ≤ 32*4^k*8^n) : Supports old (c v) (c v) := by
  have room := room_after_returns hk wp addr ok bound
  apply (support_bridge v (c v)).mp
  intro P inv below
  let q : ℕ := 3^k*w
  let stop : ℕ := F^[n] q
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
    N≤v ∧ 0 < w ∧ terminal v=1+4^4240*w ∧ w%2=1 ∧ Admissible 263 (3^4240*w) ∧
    Supports old (c v) (c v) ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨v,w,cofinal,wp,addr,odd,residue⟩ := cofinal_pos (by decide : 0 < 263) 4240 N
  have valid := (admissible_iff 263 (3^4240*w)).mpr residue
  have cert := absolute_certificate (by decide) wp addr valid bound_4240
  exact ⟨v,w,cofinal,wp,addr,odd,valid,cert,(Ray40OddAbsoluteBudget.prepaid_fixed cert).2.2⟩

theorem cofinal_at_each_depth {k : ℕ} (hk : 1≤k) (N : ℕ) : ∃ v w : ℕ,
    N≤v ∧ 0 < w ∧ terminal v=1+4^k*w ∧ w%2=1 ∧ Admissible 1506 (3^k*w) ∧
    Supports old (c v) (c v) ∧ Row314PrepaidFrontier.NewPurchase (buyer v) := by
  obtain ⟨v,w,cofinal,wp,addr,odd,residue⟩ := cofinal_pos (by decide : 0 < 1506) k N
  have valid := (admissible_iff 1506 (3^k*w)).mpr residue
  have cert := absolute_certificate hk wp addr valid (bound_all_depths hk)
  exact ⟨v,w,cofinal,wp,addr,odd,valid,cert,(Ray40OddAbsoluteBudget.prepaid_fixed cert).2.2⟩

#print axioms ordinary_return
#print axioms one_return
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
#print axioms room_after_returns
#print axioms row_fee_fits
#print axioms absolute_certificate
#print axioms cofinal_exact_8480
#print axioms cofinal_at_each_depth
end CollatzConjecture.Ray40ThreeReturn
