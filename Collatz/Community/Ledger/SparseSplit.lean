import Collatz.Community.Ledger.ShortcutBasics

/- When two nearby paths stay between s and 16s/5, the places where
   their cumulative odd counts differ are at least eight apart.
   The two neighboring slopes 3/5 and 2/3 give the spacing algebraically. -/
namespace CollatzConjecture.SparseSplit
open Function
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Inside (s h x : ℕ) : Prop :=
  ∀ i, i≤ h → s ≤ shortcutStep^[i] x ∧ 5*shortcutStep^[i] x ≤ 16*s

theorem floor_power (i x : ℕ) :
    3^shortcutOddCount i x*x ≤ 2^i*shortcutStep^[i] x := by
  rw [←shortcutSlope_eq_three_pow]
  exact shortcutSlope_mul_le_shortcutIterate i x

theorem ceiling_power {s h x : ℕ} (hx : Inside s h x) (i : ℕ) (hi : i≤ h) :
    (s-i)*(2^i*shortcutStep^[i] x) ≤ s*(3^shortcutOddCount i x*x) := by
  induction i with
  | zero => simp [shortcutOddCount]
  | succ i ih =>
    let t := shortcutStep^[i] x
    have ht : s≤ t := (hx i (by omega)).1
    have hu := ih (by omega)
    have help : (s-(i+1))*(t+1) ≤ (s-i)*t := by
      by_cases a : s≤ i
      · simp [Nat.sub_eq_zero_of_le a,Nat.sub_eq_zero_of_le (by omega : s≤ i+1)]
      have he := congrArg (fun b => b*t) (show s-i=s-(i+1)+1 by omega)
      have hd : s-(i+1)≤ t := by omega
      linarith only [he,hd]
    have step : 2*shortcutStep t ≤ 3^(t%2)*(t+1) := by
      by_cases e : t%2=0
      · rw [shortcutStep_of_mod_two_eq_zero e,e,pow_zero];omega
      have e' : t%2=1 := by omega
      rw [shortcutStep_of_mod_two_eq_one e',e',pow_one]
      omega
    rw [iterate_succ_apply',shortcutOddCount_succ_last,pow_add (3:ℕ),pow_succ]
    change (s-(i+1))*(2^i*2*shortcutStep t) ≤ s*(3^shortcutOddCount i x*3^(t%2)*x)
    have h1 := Nat.mul_le_mul_left ((s-(i+1))*2^i) step
    have h2 := Nat.mul_le_mul_left (2^i*3^(t%2)) help
    have h3 := Nat.mul_le_mul_left (3^(t%2)) hu
    change 3^(t%2)*((s-i)*(2^i*t)) ≤ _ at h3
    linarith only [h1,h2,h3]

theorem narrow {s h x : ℕ} (hx : Inside s h x) (hs : 1001*h≤ s) {i : ℕ} (hi : i≤ h) :
    1000*2^i*s ≤ 1001*3^shortcutOddCount i x*x := by
  have h1 := Nat.mul_le_mul_left 1001 (ceiling_power hx i hi)
  have h2 := Nat.mul_le_mul_right (2^i*shortcutStep^[i] x)
    (show 1000*s≤1001*(s-i) by omega)
  have h3 := Nat.mul_le_mul_left (1000*s*2^i) (hx i hi).1
  by_cases hz : s=0
  · simp [hz]
  apply Nat.le_of_mul_le_mul_left _ (show 0<s by omega)
  linarith only [h1,h2,h3]

/-- An odd-count discrepancy at time i puts the lower slope in a
    narrow interval. A second discrepancy at j must be close to it. -/
theorem compare {s h x y i j a b : ℕ} (hs : 0<s) (hh : 1001*h≤ s)
    (hx : Inside s h x) (hy : Inside s h y) (hc : 20*x ≤ 21*y)
    (hi : i≤ h) (hj : j≤ h) (ha : shortcutOddCount i x=a)
    (hb : b<shortcutOddCount j y) :
    8*3^b*2^i < 9*3^a*2^j := by
  have lo := narrow hx hh hi
  rw [ha] at lo
  have hh' := floor_power j y
  have hu := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by decide : 0<3) hb)
  rw [pow_succ] at hu
  have u := Nat.mul_le_mul_left (2^j) (hy j hj).2
  have up : 15*3^b*y ≤ 16*2^j*s := by linarith only [hh',hu,u]
  have h1 := Nat.mul_le_mul_left (20*15*3^b) lo
  have h2 := Nat.mul_le_mul_left (1001*15*3^b*3^a) hc
  have h3 := Nat.mul_le_mul_left (1001*21*3^a) up
  apply Nat.lt_of_mul_lt_mul_right (a:=37500*s)
  have h4 : 0<3^a*2^j*s := by positivity
  linarith only [h1,h2,h3,h4]

/-- If the ratio of the two slopes lies strictly between 8/9 and
    9/8, a positive time difference must be at least eight. -/
theorem spacing {i j a b : ℕ} (hij : i<j)
    (lo : 8*3^a*2^j < 9*3^b*2^i) (up : 8*3^b*2^i < 9*3^a*2^j) : i+8≤ j := by
  by_contra! h
  by_cases he : 2*(j-i) ≤ 3*(b-a)
  · let A := 3*(b-a)-2*(j-i)
    let B := 5*(b-a)-3*(j-i)
    have h1 : j+5*A=i+3*B := by unfold A B;omega
    have h2 : b+3*A=a+2*B := by unfold A B;omega
    have hp : 0<B := by unfold B;omega
    have hl : 9*8^B ≤ 8*9^B := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [ht,pow_succ,pow_succ]
      linarith only [Nat.pow_le_pow_left (show 8≤9 by decide) t]
    have hu := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 27≤32) A) hl
    have id2 : 2^j*32^A=2^i*8^B := by
      rw [show (32:ℕ)=2^5 by decide,show (8:ℕ)=2^3 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add,h1]
    have id3 : 3^b*27^A=3^a*9^B := by
      rw [show (27:ℕ)=3^3 by decide,show (9:ℕ)=3^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add,h2]
    have ht := Nat.mul_lt_mul_of_pos_right up (by positivity : 0<27^A*32^A)
    have hj := congrArg (fun x => 9*3^a*27^A*x) id2
    have hb := congrArg (fun x => 8*2^i*32^A*x) id3
    linarith only [ht,hj,hb,Nat.mul_le_mul_left (3^a*2^i) hu]
  · let A := 2*j+3*a-(2*i+3*b)
    let B := 3*j+5*a-(3*i+5*b)
    have hp : 0<A := by unfold A;omega
    have h1 : j+3*B=i+5*A := by unfold A B;omega
    have h2 : b+2*B=a+3*A := by unfold A B;omega
    have hl : 9*27^A ≤ 8*32^A := by
      obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
      rw [ht,pow_succ,pow_succ]
      linarith only [Nat.pow_le_pow_left (show 27≤32 by decide) t,Nat.zero_le (27^t)]
    have hu := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 8≤9) B) hl
    have id2 : 2^j*8^B=2^i*32^A := by
      rw [show (32:ℕ)=2^5 by decide,show (8:ℕ)=2^3 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add,h1]
    have id3 : 3^b*9^B=3^a*27^A := by
      rw [show (27:ℕ)=3^3 by decide,show (9:ℕ)=3^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add,h2]
    have ht := Nat.mul_lt_mul_of_pos_right lo (by positivity : 0<8^B*9^B)
    have hj := congrArg (fun x => 8*3^a*9^B*x) id2
    have hb := congrArg (fun x => 9*2^i*8^B*x) id3
    linarith only [ht,hj,hb,Nat.mul_le_mul_left (3^a*2^i) hu]

def Split (s h r i : ℕ) : Prop :=
  ∃ x y, Inside s h x ∧ Inside s h y ∧ 20*x/s=r ∧ 20*y/s=r ∧
    shortcutOddCount i x < shortcutOddCount i y

theorem close {s h r x y : ℕ} (hx : Inside s h x)
    (he : 20*x/s=r) (hf : 20*y/s=r) (hs : 0<s) : 20*y ≤ 21*x := by
  have := (hx 0 (by omega)).1
  rw [iterate_zero_apply] at this
  have hi := (Nat.div_lt_iff_lt_mul hs).mp (show 20*y/s < r+1 by omega)
  have hj := (Nat.le_div_iff_mul_le hs).mp he.ge
  rw [add_mul,one_mul] at hi
  omega

theorem apart {s h r i j : ℕ} (hs : 0<s) (hh : 1001*h≤ s) (hi : i≤ h) (hj : j≤ h)
    (hij : i<j) (ha : Split s h r i) (hb : Split s h r j) : i+8≤ j := by
  obtain ⟨x,y,hx,hy,ex,ey,a⟩ := ha
  obtain ⟨z,w,hz,hw,ez,ew,b⟩ := hb
  exact spacing hij (compare hs hh hz hy (close hy ey ez hs) hj hi rfl a)
    (compare hs hh hx hw (close hw ew ex hs) hi hj rfl b)

end CollatzConjecture.SparseSplit
