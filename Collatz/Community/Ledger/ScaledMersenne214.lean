import Collatz.Community.Ledger.TriplingMersenneSupport

/-! Scaled Mersenne requests. Affine trace and exit computation adapted from
@kelvinleung, Principia n-42ab4a268e. The sparse predicate is the literal paper list. -/
namespace CollatzConjecture.ScaledMersenne214Affine

/-- Number of odd letters in the first `k` shortcut steps from `c`. -/
def oddc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, c => (if c % 2 = 1 then 1 else 0) + oddc k (shortcutStep c)

theorem step_even_add (c s : ℕ) (hc : c % 2 = 0) :
    shortcutStep (c + 2*s) = shortcutStep c + s := by
  unfold shortcutStep; split <;> split <;> first | omega | (simp_all [Nat.even_iff])

theorem step_odd_add (c s : ℕ) (hc : c % 2 = 1) :
    shortcutStep (c + 2*s) = shortcutStep c + 3*s := by
  unfold shortcutStep; split <;> split <;> first | omega | (simp_all [Nat.even_iff])

end CollatzConjecture.ScaledMersenne214Affine

namespace CollatzConjecture.ScaledMersenne214
open Function
open ScaledMersenne214Affine (oddc step_even_add step_odd_add)
set_option exponentiation.threshold 8192
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem affine_trace (k n t : ℕ) :
    shortcutStep^[k] (n+2^k*t) = shortcutStep^[k] n+3^(oddc k n)*t ∧
    oddc k (n+2^k*t)=oddc k n := by
  induction k generalizing n t with
  | zero => simp [oddc]
  | succ k ih =>
    have move : n+2^(k+1)*t=n+2*(2^k*t) := by rw [pow_succ]; ring
    have parity : (n+2^(k+1)*t)%2=n%2 := by rw [move]; omega
    rcases Nat.mod_two_eq_zero_or_one n with even | odd
    · have step : shortcutStep (n+2^(k+1)*t)=shortcutStep n+2^k*t := by
        rw [move,step_even_add _ _ even]
      obtain ⟨output,count⟩ := ih (shortcutStep n) t
      refine ⟨?_,?_⟩
      · rw [iterate_succ_apply,step,output,iterate_succ_apply]
        simp [oddc,even]
      · simp only [oddc,parity,step,count]
    · have step : shortcutStep (n+2^(k+1)*t)=shortcutStep n+2^k*(3*t) := by
        rw [move,step_odd_add _ _ odd]
        ring
      obtain ⟨output,count⟩ := ih (shortcutStep n) (3*t)
      refine ⟨?_,?_⟩
      · rw [iterate_succ_apply,step,output,iterate_succ_apply]
        simp only [oddc,odd,ite_true,pow_add,pow_one]; ring
      · simp only [oddc,parity,step,count]

private abbrev Chart := ℕ × ℕ
private def eval (f : Chart) (t : ℕ) : ℕ := f.1+f.2*t
private def upper (f : Chart) : Chart := (9*f.1-1,9*f.2)
private def jump (k : ℕ) (f : Chart) : Chart :=
  (shortcutStep^[k] f.1,3^(oddc k f.1)*(f.2/2^k))

private theorem jump_sound (k : ℕ) (f : Chart) (divisible : 2^k ∣ f.2) (t : ℕ) :
    shortcutStep^[k] (eval f t)=eval (jump k f) t := by
  have slope : 2^k*(f.2/2^k)=f.2 := Nat.mul_div_cancel' divisible
  have shape : eval f t=f.1+2^k*(f.2/2^k*t) := by
    unfold eval
    rw [←Nat.mul_assoc,slope]
  rw [shape,(affine_trace k f.1 _).1]
  unfold eval jump
  ring

private theorem upper_eval {f : Chart} (positive : 0<f.1) (t : ℕ) :
    eval (upper f) t=9*eval f t-1 := by
  rcases f with ⟨a,s⟩
  have h : 1≤9*a := by change 0<a at positive; omega
  change (9*a-1)+(9*s)*t=9*(a+s*t)-1
  rw [Nat.mul_add,Nat.add_comm (9*a),Nat.add_sub_assoc h,Nat.add_comm _ (9*a-1)]
  ring

private theorem tower_step (a : ℕ) (ha : 0<a) : shortcutStep (2*a-1)=3*a-1 := by
  have odd : ¬Even (2*a-1) := by rintro ⟨w,hw⟩; omega
  rw [shortcutStep,ite_eq_right odd]
  omega

theorem odd_tower (j a : ℕ) (ha : 0<a) : shortcutStep^[j] (2^j*a-1)=3^j*a-1 := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    have start : 2^(j+1)*a-1=2*(2^j*a)-1 := by
      have m : (2:ℕ)^(j+1)*a=2*(2^j*a) := by rw [pow_succ]; ring
      rw [m]
    rw [iterate_succ_apply,start,tower_step _ (by positivity)]
    have step : 3*(2^j*a)-1=2^j*(3*a)-1 := by
      have m : 3*(2^j*a)=2^j*(3*a) := by ring
      rw [m]
    rw [step,ih _ (by positivity)]
    rw [pow_succ]
    congr 1
    ring

private abbrev base : Chart := (87370,262144)
private abbrev lower : Chart := (8191,24576)
private abbrev higher : Chart := (7775,23328)

private theorem arms {J z a : ℕ} (ha : 0<a) (large : 13≤J)
    (aligned : 2^J*a=8192+24576*z) :
    shortcutStep^[J+5] (eval base z)=3^J*a-1 ∧
    shortcutStep^[J+5] (9*eval base z-1)=3^(J-3)*a-1 := by
  have left : jump 5 base=lower := by decide +kernel
  have right : jump 13 (upper base)=higher := by decide +kernel
  have lowerNow : eval lower z=2^J*a-1 := by rw [aligned]; unfold eval lower; omega
  have broken : 2^J*a=256*(2^(J-8)*a) := by
    conv_lhs => rw [show J=8+(J-8) by omega,pow_add]
    rw [Nat.mul_assoc]
    rfl
  have upperNow : eval higher z=2^(J-8) * (3^5*a) -1 := by
    have quotient : 2^(J-8)*a=32+96*z := by rw [aligned] at broken; omega
    rw [mul_left_comm,quotient]
    unfold eval higher
    norm_num
    omega
  constructor
  · rw [iterate_add_apply,jump_sound 5 base (by decide +kernel) z,left,lowerNow,odd_tower J a ha]
  · have c : J+5=(J-8)+13 := by omega
    rw [c,iterate_add_apply,←upper_eval (f:=base) (by decide +kernel) z,
      jump_sound 13 (upper base) (by decide +kernel) z,right,upperNow,
      odd_tower _ _ (by positivity),←mul_assoc,←pow_add,show (J-8)+5=J-3 by omega]

private abbrev tailX : Chart := (1+8*5631,8*32768)
private abbrev tailLeft : Chart := (27*tailX.1-1,27*tailX.2)
private abbrev tailRight : Chart := (tailX.1-1,tailX.2)

theorem example_tail_contact (z : ℕ) :
    shortcutStep^[18] (eval tailLeft z)=shortcutStep^[18] (eval tailRight z) := by
  rw [jump_sound 18 tailLeft (by decide +kernel) z,
      jump_sound 18 tailRight (by decide +kernel) z,
      show jump 18 tailLeft=jump 18 tailRight by decide +kernel]

open TriplingOneFamilySparseRequests TriplingMersenneArithmetic TriplingMersenneSupport

private theorem safe (n f x : ℕ) (h : ∀ i ≤ f, n ≤ shortcutStep^[i] x) :
    drops n f x = false := by
  have h0 : n ≤ x := h 0 (by omega)
  induction f generalizing x with
  | zero => simp [drops,Nat.not_lt.mpr h0]
  | succ f ih =>
    have tail : ∀ i ≤ f, n ≤ shortcutStep^[i] (shortcutStep x) :=
      fun i hi => h (i+1) (by omega)
    simp [drops,Nat.not_lt.mpr h0,ih _ tail (tail 0 (by omega))]

private theorem half (i x : ℕ) : x ≤ 2^i * shortcutStep^[i] x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    rw [iterate_succ_apply,pow_succ',mul_assoc]
    exact le_trans (show x ≤ 2 * shortcutStep x by
      unfold shortcutStep
      split
      · rename_i h; rw [Nat.even_iff] at h; omega
      · omega) (Nat.mul_le_mul_left 2 (ih _))

private theorem reserve (J : ℕ) : 2^(J+J/2) ≤ (3:ℕ)^J := by
  have aux : (2:ℕ)^(3*(J/2)) ≤ 3^(2*(J/2)) := by
    rw [pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  rcases Nat.mod_two_eq_zero_or_one J with h|h
  · convert aux using 2 <;> omega
  · calc
      _ = 2^(3*(J/2))*2 := by rw [←pow_succ]; congr 1; omega
      _ ≤ 3^(2*(J/2))*3 := Nat.mul_le_mul aux (by decide)
      _ = _ := by rw [←pow_succ]; congr 1; omega

theorem survival (J a : ℕ) (ha : 0<a) (lim : a ≤ 2^(J/2)) :
    Nat.size (2^J*a-1) ≤ J+J/2 ∧
    drops (2^J*a-1) (Nat.size (2^J*a-1)) (2^J*a-1) = false := by
  have size : Nat.size (2^J*a-1) ≤ J+J/2 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have := Nat.mul_le_mul_left (2^J) lim
    have hp : 0 < 2^J*a := by positivity
    omega
  refine ⟨size,safe _ _ _ ?_⟩
  intro i hi
  by_cases h : i ≤ J
  · have eq : 2^J*a = 2^i*(2^(J-i)*a) := by
      rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h]
    rw [eq,odd_tower _ _ (by positivity)]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)) _
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show J ≤ i by omega)
    rw [add_comm J k,iterate_add_apply,odd_tower J a ha]
    have p : 2^k * (2^J*a) ≤ 3^J*a := by
      rw [←mul_assoc,←pow_add]
      exact Nat.mul_le_mul_right a (le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (reserve J))
    have q := half k (3^J*a-1)
    have e : 2^k * (2^J*a-1) ≤ 3^J*a-1 := by
      rw [Nat.mul_sub,Nat.mul_one]
      have hp : 0 < (2:ℕ)^k := by positivity
      omega
    exact Nat.le_of_mul_le_mul_left (e.trans q) (by positivity)

def buyer (J a : ℕ) := (32*2^J*a-34)/3

theorem exists_scale (j : ℕ) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ 2^(exponent j/2) ∧ a%27=1 ∧
      (3^(exponent j-3)*a)%2^18=45049 := by
  let k := exponent j-3
  let b := 174763^k*45049
  let a := (262144 + 6815745*b)%7077888
  have ha : a%27=1 := by
    unfold a
    rw [Nat.mod_mod_of_dvd _ (by decide : 27 ∣ 7077888)]
    omega
  have hab : a ≡ b [MOD 262144] := by
    unfold Nat.ModEq a
    rw [Nat.mod_mod_of_dvd _ (by decide : 262144 ∣ 7077888)]
    rw [Nat.add_mod,Nat.mul_mod 6815745 b]
    norm_num
  have lim : 2^23 ≤ (2:ℕ)^(exponent j/2) :=
    Nat.pow_le_pow_right (by decide) (by unfold exponent; omega)
  have small : a < 7077888 := Nat.mod_lt _ (by decide)
  refine ⟨a,by omega,by omega,ha,?_⟩
  change 3^k*a ≡ 45049 [MOD 262144]
  refine (hab.mul_left (3^k)).trans ?_
  unfold b
  rw [←mul_assoc,←mul_pow]
  simpa using (((show 3*174763 ≡ 1 [MOD 262144] by decide).pow k).mul_right 45049)

theorem scaled (j a : ℕ) (ha : 1 ≤ a) (lim : a ≤ 2^(exponent j/2))
    (res : a%27=1) (exit : (3^(exponent j-3)*a)%2^18=45049) :
    S (buyer (exponent j) a) ∧
    shortcutStep^[exponent j+23] (buyer (exponent j) a) =
      shortcutStep^[exponent j+23] (9*buyer (exponent j) a-1) := by
  let J := exponent j
  have large : 13 ≤ J := by unfold J exponent; omega
  obtain ⟨t,_,ht⟩ := request_coordinates j
  have e : 2^J=12800+6912*t := by change 2^J-1=_ at ht; omega
  have ea : a=1+27*(a/27) := by omega
  have eq : 2^J*a=12800+6912*(t+50*(a/27)+27*t*(a/27)) := by
    rw [e]; conv_lhs => rw [ea]
    ring
  let u := (2^J*a-12800)/6912
  have hu : 2^J*a=12800+6912*u := by unfold u; omega
  have hb : buyer J a = 136522+73728*u := by unfold buyer; rw [mul_assoc]; omega
  constructor
  · change S (buyer J a)
    have hp : buyer J a = parent mersenneRay u := hb
    unfold S
    rw [hp]
    apply sparse_of_request (List.mem_of_getElem? request_at_one) (by decide)
    · change (136522+73728*u)%144=10
      omega
    · have hn : source mersenneRay u=2^J*a-1 := by change 12799+6912*u=_; omega
      rw [hn]
      exact (survival J a ha lim).2
  · have hd : 8192 ∣ 2^J*a := dvd_mul_of_dvd_left
      (show 2^13 ∣ (2:ℕ)^J from pow_dvd_pow 2 large) _
    obtain ⟨v,hv⟩ := hd
    let z := v/3
    have align : 2^J*a=8192+24576*z := by unfold z; omega
    have bz : buyer J a = eval base z := by
      change buyer J a = 87370 + 262144*z
      unfold buyer
      rw [mul_assoc,align]
      omega
    obtain ⟨lo,hi⟩ := arms ha large align
    change shortcutStep^[J+23] (buyer J a) = shortcutStep^[J+23] (9*buyer J a-1)
    rw [bz,show J+23=18+(J+5) by omega,iterate_add_apply,lo,iterate_add_apply,hi]
    let w := (3^(J-3)*a)/262144
    change (3^(J-3)*a)%262144=45049 at exit
    have top : 3^J*a=27*(3^(J-3)*a) := by
      conv_lhs => rw [show J=3+(J-3) by omega,pow_add,mul_assoc]
      rfl
    have x : 3^J*a-1=eval tailLeft w := by unfold eval tailLeft tailX w; norm_num; omega
    have y : 3^(J-3)*a-1=eval tailRight w := by unfold eval tailRight tailX w; norm_num; omega
    rw [x,y]
    exact example_tail_contact w

#print axioms survival
#print axioms exists_scale
#print axioms scaled
end CollatzConjecture.ScaledMersenne214
