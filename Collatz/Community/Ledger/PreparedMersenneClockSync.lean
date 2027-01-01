import Collatz.Community.Ledger.ShortcutBasics

namespace CollatzConjecture.PreparedMersenneClockSync
open Function
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

private theorem base_le {a b : ℕ} (h : a ≤ b) (q : ℕ) : a^q ≤ b^q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,pow_succ]; exact Nat.mul_le_mul ih h

private theorem exp_le (a m n : ℕ) (ha : 0<a) (h : m ≤ n) : a^m ≤ a^n := by
  rw [show n=m+(n-m) by omega,pow_add]
  have hp : 1 ≤ a^(n-m) := by
    have hh : 0<a^(n-m) := by positivity
    omega
  simpa only [mul_one] using Nat.mul_le_mul_left (a^m) hp

private theorem base_strict {a b : ℕ} (h : a<b) (q : ℕ) : a^(q+1)<b^(q+1) := by
  rw [pow_succ,pow_succ]
  have bpos : 0<b := by omega
  have bp : 0<b^q := by positivity
  exact (Nat.mul_le_mul_right a (base_le h.le q)).trans_lt (Nat.mul_lt_mul_of_pos_left h bp)

private theorem pow_cancel {a b q : ℕ} (hq : 0<q) (hh : a^q≤b^q) : a≤b := by
  by_contra! h
  have hs := base_strict h (q-1)
  rw [show q-1+1=q by omega] at hs
  omega

private theorem pow_scale (H M : ℕ) (hm : H≤M) :
    (2:ℕ)^(M-H)*2^H=2^M := by
  rw [←pow_add]
  congr 1
  omega

private theorem three_scale (H M : ℕ) (hm : H≤M) :
    (2:ℕ)^(M-H)*3^H≤3^M := calc
  _ ≤ (3:ℕ)^(M-H)*3^H := Nat.mul_le_mul_right _ (base_le (by decide) _)
  _ = _ := by rw [←pow_add,show M-H+H=M by omega]

/-- Carry sandwich at a common denominator. The leading term is the
actual odd-count coefficient; the fixed defect is kept on the other side. -/
theorem scaled_bounds (b d H M z : ℕ) (hd : d≤3^b) (hm : H≤M)
    (hit : shortcutStep^[H] (3^b-d)=z) :
    let o := shortcutOddCount H (3^b-d)
    let p := (2:ℕ)^(M-H)
    2^M*z≤p*3^(b+o)+3^M ∧ p*3^(b+o)≤2^M*z+d*3^M := by
  let x := (3:ℕ)^b-d
  let o := shortcutOddCount H x
  let p := (2:ℕ)^(M-H)
  have ho : o≤H := shortcutOddCount_le H x
  have hx : x+d=3^b := by dsimp [x];omega
  have lead : 3^o*x+3^o*d=(3:ℕ)^(b+o) := by
    rw [←Nat.mul_add,hx,pow_add]
    ring
  have lo := shortcutSlope_mul_le_shortcutIterate H x
  have hi := (shortcutIterate_add_one_bounds H x).2
  rw [shortcutSlope_eq_three_pow] at lo hi
  change shortcutStep^[H] x=z at hit
  rw [hit] at lo hi
  change (3:ℕ)^o*x≤2^H*z at lo
  change (2:ℕ)^H*(z+1)≤3^o*x+3^H at hi
  have hlead : (3:ℕ)^o*x≤3^(b+o) := by
    rw [←lead]
    exact Nat.le_add_right _ _
  have l1 : 2^H*z≤(3:ℕ)^(b+o)+3^H := calc
    _ ≤ 2^H*(z+1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 3^o*x+3^H := hi
    _ ≤ _ := Nat.add_le_add_right hlead _
  have l2 : (3:ℕ)^(b+o)≤2^H*z+d*3^o := by
    rw [←lead]
    calc
      _ ≤ 2^H*z+3^o*d := Nat.add_le_add_right lo _
      _ = _ := by ring
  have l2' : (3:ℕ)^(b+o)≤2^H*z+d*3^H :=
    l2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d (exp_le 3 _ _ (by decide) ho)) _)
  have ps : p*2^H=2^M := pow_scale H M hm
  have pt : p*3^H≤3^M := three_scale H M hm
  change 2^M*z≤p*3^(b+o)+3^M ∧ p*3^(b+o)≤2^M*z+d*3^M
  constructor
  · calc
      _ = p*(2^H*z) := by rw [←ps];ring
      _ ≤ p*(3^(b+o)+3^H) := Nat.mul_le_mul_left _ l1
      _ = p*3^(b+o)+p*3^H := by ring
      _ ≤ _ := Nat.add_le_add_left pt _
  · calc
      _ ≤ p*(2^H*z+d*3^H) := Nat.mul_le_mul_left _ l2'
      _ = (p*2^H)*z+d*(p*3^H) := by ring
      _ ≤ _ := by rw [ps];exact Nat.add_le_add_left (Nat.mul_le_mul_left d pt) _

/-- Distinct integer multiples of the smaller bare power of three
cannot have a gap less than that power. The coefficients need not be odd. -/
theorem close_powers (u v p q E : ℕ)
    (hu : E<3^u) (hv : E<3^v)
    (h1 : p*3^u≤q*3^v+E) (h2 : q*3^v≤p*3^u+E) :
    p*3^u=q*3^v := by
  have same (A Z c k : ℕ) (ha : E<A) (hz : Z=k*A)
      (l : c*A≤Z+E) (r : Z≤c*A+E) : c*A=Z := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · have hk : c<k := by
        by_contra! hh
        have hle : Z≤c*A := by rw [hz]; exact Nat.mul_le_mul_right A hh
        exact (not_lt_of_ge hle) h
      have hgap := Nat.mul_le_mul_right A (show c+1≤k by omega)
      rw [Nat.add_mul,one_mul,←hz] at hgap
      omega
    · have hk : k<c := by
        by_contra! hh
        have hle : c*A≤Z := by rw [hz]; exact Nat.mul_le_mul_right A hh
        exact (not_lt_of_ge hle) h
      have hgap := Nat.mul_le_mul_right A (show k+1≤c by omega)
      rw [Nat.add_mul,one_mul,←hz] at hgap
      omega
  rcases le_total u v with h|h
  · have eq : q*3^v=(q*3^(v-u))*(3:ℕ)^u := by
      have he : (3:ℕ)^v=3^u*3^(v-u) := by rw [←pow_add,show u+(v-u)=v by omega]
      rw [he]
      ring
    exact same (3^u) (q*3^v) p _ hu eq h1 h2
  · have eq : p*3^u=(p*3^(u-v))*(3:ℕ)^v := by
      have he : (3:ℕ)^u=3^v*3^(u-v) := by rw [←pow_add,show v+(u-v)=u by omega]
      rw [he]
      ring
    exact (same (3^v) (p*3^u) q _ hv eq h2 h1).symm

private theorem odd_pow (r : ℕ) : (3:ℕ)^r%2=1 :=
  Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))

private theorem even_scaled (r s : ℕ) (hr : 0<r) : (2:ℕ)^r*3^s%2=0 := by
  have er : r=r-1+1 := by omega
  have ee : (2:ℕ)^r=2*2^(r-1) := by
    calc
      _ = 2^(r-1+1) := congrArg (fun n => (2:ℕ)^n) er
      _ = _ := by rw [pow_succ];ring
  rw [ee,show 2*2^(r-1)*3^s=2*(2^(r-1)*3^s) by ring]
  omega

/-- Actual fixed-defect / Mersenne ordinary contacts, with independent
clocks. A single bound involving the first exponent suffices; no
a priori bound on the second exponent is required. -/
theorem sync (b h d H J : ℕ) (hd : 1≤d)
    (hit : shortcutStep^[H] (3^b-d)=shortcutStep^[J] (3^h-1))
    (head : d+(1+(d+1)*2^(max H J-J))*3^(max H J)<(3:ℕ)^b) :
    H=J ∧ b+shortcutOddCount H (3^b-d)=h+shortcutOddCount J (3^h-1) := by
  let M := max H J
  let p := (2:ℕ)^(M-H)
  let q := (2:ℕ)^(M-J)
  let z := shortcutStep^[J] (3^h-1)
  let u := b+shortcutOddCount H (3^b-d)
  let v := h+shortcutOddCount J (3^h-1)
  let E := (d+1)*(3:ℕ)^M
  have hH : H≤M := le_max_left _ _
  have hJ : J≤M := le_max_right _ _
  change d+(1+(d+1)*q)*3^M<3^b at head
  have hd' : d≤(3:ℕ)^b := by omega
  have hh : 1≤(3:ℕ)^h := by
    have : 0<(3:ℕ)^h := by positivity
    omega
  have hq : 1≤q := by
    dsimp [q]
    have : 0<(2:ℕ)^(M-J) := by positivity
    omega
  obtain ⟨ll,lu⟩ := scaled_bounds b d H M z hd' hH hit
  obtain ⟨rl,ru⟩ := scaled_bounds h 1 J M z hh hJ rfl
  change 2^M*z≤p*3^u+3^M at ll
  change p*3^u≤2^M*z+d*3^M at lu
  change 2^M*z≤q*3^v+3^M at rl
  change q*3^v≤2^M*z+1*3^M at ru
  have h1 : p*3^u≤q*3^v+E := by dsimp only [E];rw [Nat.add_mul,one_mul];omega
  have h2 : q*3^v≤p*3^u+E := by
    have hsmall : 3^M≤d*3^M := by simpa only [one_mul] using Nat.mul_le_mul_right (3^M) hd
    dsimp only [E];rw [Nat.add_mul,one_mul];omega
  have hh' : d+3^M+q*E<3^b := by
    calc
      _ = d+(1+(d+1)*q)*3^M := by dsimp only [E];ring
      _ < _ := head
  have hE : E≤q*E := by simpa only [one_mul] using Nat.mul_le_mul_right E hq
  have gu : E<3^u := by
    have hb : (3:ℕ)^b≤3^u := exp_le 3 _ _ (by decide) (by dsimp [u];omega)
    omega
  have xlo := le_two_pow_mul_shortcutIterate H ((3:ℕ)^b-d)
  rw [hit] at xlo
  change 3^b-d≤2^H*z at xlo
  have xlo' : 3^b-d≤2^M*z :=
    xlo.trans (Nat.mul_le_mul_right z (exp_le 2 _ _ (by decide) hH))
  have gq : q*E<q*3^v := by omega
  have gv : E<3^v := by
    by_contra! hv
    exact (not_lt_of_ge (Nat.mul_le_mul_left q hv)) gq
  have heq := close_powers u v p q E gu gv h1 h2
  have clocks : H=J := by
    rcases lt_trichotomy H J with hj|hj|hj
    · have pm : M=J := max_eq_right hj.le
      have pe : p*3^u%2=0 := by dsimp only [p];exact even_scaled _ _ (by omega)
      have qe : q=1 := by dsimp only [q];rw [pm,Nat.sub_self,pow_zero]
      rw [heq,qe,one_mul,odd_pow] at pe
      omega
    · exact hj
    · have pm : M=H := max_eq_left hj.le
      have pe : p=1 := by dsimp only [p];rw [pm,Nat.sub_self,pow_zero]
      have qe : q*3^v%2=0 := by dsimp only [q];exact even_scaled _ _ (by omega)
      rw [←heq,pe,one_mul,odd_pow] at qe
      omega
  have pm : M=H := max_eq_left (by omega)
  have p0 : p=1 := by dsimp only [p];rw [pm,Nat.sub_self,pow_zero]
  have q0 : q=1 := by dsimp only [q];rw [pm,clocks,Nat.sub_self,pow_zero]
  simp only [p0,q0,one_mul] at heq
  exact ⟨clocks,Nat.pow_right_injective (by decide : 2≤(3:ℕ)) heq⟩

/-- The signed carry means leading power minus the doubled-up actual
endpoint. No truncated subtraction is used here. -/
def signedCarry (b d H : ℕ) : ℤ :=
  (3:ℤ)^(b+shortcutOddCount H (3^b-d))-(2:ℤ)^H*(shortcutStep^[H] (3^b-d) : ℤ)

theorem sync_carry (b h d H J : ℕ) (hd : 1≤d)
    (hit : shortcutStep^[H] (3^b-d)=shortcutStep^[J] (3^h-1))
    (head : d+(1+(d+1)*2^(max H J-J))*3^(max H J)<(3:ℕ)^b) :
    H=J ∧ b+shortcutOddCount H (3^b-d)=h+shortcutOddCount J (3^h-1) ∧
    signedCarry b d H=signedCarry h 1 J ∧ h≤b+H ∧ b≤h+H := by
  obtain ⟨hc,ho⟩ := sync b h d H J hd hit head
  have hb := shortcutOddCount_le H (3^b-d)
  have hh := shortcutOddCount_le J (3^h-1)
  refine ⟨hc,ho,?_,by omega,by omega⟩
  unfold signedCarry
  rw [ho,hit,hc]

/-- Uniform, simpler headroom condition. -/
theorem uniform_head (b d H J : ℕ)
    (room : d+(d+2)*6^(max H J)<(3:ℕ)^b) :
    d+(1+(d+1)*2^(max H J-J))*3^(max H J)<(3:ℕ)^b := by
  let M := max H J
  have hm : (2:ℕ)^(M-J)≤2^M := exp_le 2 _ _ (by decide) (by omega)
  have hp : (1:ℕ)≤2^M := by
    have : 0<(2:ℕ)^M := by positivity
    omega
  have h1 : 1+(d+1)*2^(M-J)≤(d+2)*2^M := by
    have h2 := Nat.mul_le_mul_left (d+1) hm
    have he : (d+2)*2^M=(d+1)*2^M+2^M := by ring
    omega
  change d+(1+(d+1)*2^(M-J))*3^M<3^b
  calc
    _ ≤ d+((d+2)*2^M)*3^M := Nat.add_le_add_left (Nat.mul_le_mul_right _ h1) _
    _ = d+(d+2)*6^M := by rw [show (6:ℕ)=2*3 by decide,mul_pow];ring
    _ < _ := room

/-- Convert the rational cap into an integer headroom fact without logarithms. -/
theorem power_room (n M : ℕ) (wedge : 49*M≤30*n) : (6:ℕ)^M≤3^n := by
  have h : ((6:ℕ)^M)^30≤(3^n)^30 := calc
    _ = ((6:ℕ)^30)^M := by rw [←pow_mul,←pow_mul,Nat.mul_comm M 30]
    _ ≤ ((3:ℕ)^49)^M := base_le (by decide +kernel) _
    _ = (3:ℕ)^(49*M) := by rw [pow_mul]
    _ ≤ (3:ℕ)^(30*n) := exp_le 3 _ _ (by decide) wedge
    _ = (3^n)^30 := by rw [Nat.mul_comm 30 n,pow_mul]
  exact pow_cancel (by decide) h

theorem upper_head (t H J : ℕ) (wedge : 49*(max H J)≤15420+1260*t) :
    17+19*6^(max H J)<(3:ℕ)^(517+42*t) := by
  let M := max H J
  let n := 514+42*t
  have hr : (6:ℕ)^M≤3^n := power_room n M (by dsimp [n,M];omega)
  have hh : (3:ℕ)^(517+42*t)=27*3^n := by
    rw [show 517+42*t=3+n by dsimp [n];omega,pow_add]
    norm_num
  have six : 1≤(6:ℕ)^M := by
    have : 0<(6:ℕ)^M := by positivity
    omega
  by_cases hM : M=0
  · change 17+19*6^M<3^(517+42*t)
    rw [hM,pow_zero]
    have h := exp_le 3 4 (517+42*t) (by decide) (by omega)
    omega
  · have h6 : 6≤(6:ℕ)^M := by simpa only [pow_one] using exp_le 6 1 M (by decide) (by omega)
    change 17+19*6^M<3^(517+42*t)
    rw [hh]
    omega

theorem lower_head (t H J : ℕ) (wedge : 49*(max H J)≤24180+1980*t) :
    1+3*6^(max H J)<(3:ℕ)^(808+66*t) := by
  let M := max H J
  let n := 806+66*t
  have hr : (6:ℕ)^M≤3^n := power_room n M (by dsimp [n,M];omega)
  have hh : (3:ℕ)^(808+66*t)=9*3^n := by
    rw [show 808+66*t=2+n by dsimp [n];omega,pow_add]
    norm_num
  have six : 1≤(6:ℕ)^M := by
    have : 0<(6:ℕ)^M := by positivity
    omega
  change 1+3*6^M<3^(808+66*t)
  rw [hh]
  omega

theorem pure_upper (t h H J : ℕ) (wedge : 49*(max H J)≤15420+1260*t)
    (hit : shortcutStep^[H] (3^(517+42*t)-17)=shortcutStep^[J] (3^h-1)) :
    H=J ∧ 517+42*t+shortcutOddCount H (3^(517+42*t)-17)
      =h+shortcutOddCount J (3^h-1) ∧
    signedCarry (517+42*t) 17 H=signedCarry h 1 J ∧
    h≤517+42*t+H ∧ 517+42*t≤h+H :=
  sync_carry _ _ _ _ _ (by decide) hit (uniform_head _ _ _ _ (upper_head t H J wedge))

theorem pure_lower (t h H J : ℕ) (wedge : 49*(max H J)≤24180+1980*t)
    (hit : shortcutStep^[H] (3^(808+66*t)-1)=shortcutStep^[J] (3^h-1)) :
    H=J ∧ 808+66*t+shortcutOddCount H (3^(808+66*t)-1)
      =h+shortcutOddCount J (3^h-1) ∧
    signedCarry (808+66*t) 1 H=signedCarry h 1 J ∧
    h≤808+66*t+H ∧ 808+66*t≤h+H :=
  sync_carry _ _ _ _ _ (by decide) hit (uniform_head _ _ _ _ (lower_head t H J wedge))

#print axioms scaled_bounds
#print axioms close_powers
#print axioms sync
#print axioms sync_carry
#print axioms uniform_head
#print axioms power_room
#print axioms pure_upper
#print axioms pure_lower
end CollatzConjecture.PreparedMersenneClockSync
