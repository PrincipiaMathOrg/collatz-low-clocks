import Collatz.Community.Ledger.RayFortyReturns

/- Integer version of n-b62f2b54fd. Track x+1, for which the odd step
    is purely multiplicative. The counts in this file are shortcut clocks. -/
namespace CollatzConjecture.NegativeLag
open Function

set_option maxHeartbeats 9000000
set_option maxRecDepth 40000

def O (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => if Even (shortcutStep^[t] x) then O x t else O x t + 1

def U (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => if Even (shortcutStep^[t] x) then U x t + 2^t else 3 * U x t

def Offset (H : ℕ) : Prop := H=4 ∨ H=6 ∨ H=9


theorem expansion (x t : ℕ) :
    2^t*(shortcutStep^[t] x+1)=3^(O x t)*(x+1)+U x t := by
  induction t with
  | zero => simp [O,U]
  | succ t ih =>
    rw [iterate_succ_apply',O,U,pow_succ]
    by_cases ev : Even (shortcutStep^[t] x)
    · have step : 2*(shortcutStep (shortcutStep^[t] x)+1)
          = (shortcutStep^[t] x+1)+1 := by
        rw [shortcutStep,ite_eq_left ev]
        have := Nat.even_iff.mp ev
        omega
      rw [ite_eq_left ev,ite_eq_left ev,Nat.mul_assoc,step,Nat.mul_add,ih]
      ring
    · have step : 2*(shortcutStep (shortcutStep^[t] x)+1)
          = 3*(shortcutStep^[t] x+1) := by
        rw [shortcutStep,ite_eq_right ev]
        have ne : (shortcutStep^[t] x)%2≠0 := fun h => ev (Nat.even_iff.mpr h)
        omega
      rw [ite_eq_right ev,ite_eq_right ev,Nat.mul_assoc,step,Nat.mul_left_comm,ih,pow_succ]
      ring

theorem count_le (x t : ℕ) : O x t ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => rw [O]; split <;> omega

theorem small (x t : ℕ) : U x t < 3^(O x t)*2^(t-O x t) := by
  induction t with
  | zero => simp [O,U]
  | succ t ih =>
    have le := count_le x t
    rw [O,U]
    by_cases ev : Even (shortcutStep^[t] x)
    · rw [ite_eq_left ev,ite_eq_left ev,show t+1-O x t=(t-O x t)+1 by omega,pow_succ]
      have w : 2^t ≤ 3^(O x t)*2^(t-O x t) := by
        calc
          _ = 2^(O x t)*2^(t-O x t) := by rw [←pow_add,Nat.add_sub_of_le le]
          _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      rw [←Nat.mul_assoc]
      omega
    · rw [ite_eq_right ev,ite_eq_right ev,show t+1-(O x t+1)=t-O x t by omega,
        pow_succ',Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left ih (by decide)

/-- A zero at any prefix would take the signed cycle to −1. The
    stronger induction tracks every possible integer intercept. -/
theorem integer_offset {H : ℕ} (init : Offset H) (x t : ℕ) {z : ℕ}
    (eq : U x t + z*2^t = H*3^(O x t)) : Offset z := by
  induction t generalizing z with
  | zero =>
    have hz : z=H := by simpa [O,U] using eq
    exact hz.symm ▸ init
  | succ t ih =>
    rw [O,U,pow_succ] at eq
    by_cases ev : Even (shortcutStep^[t] x)
    · rw [ite_eq_left ev,ite_eq_left ev] at eq
      have prior := ih (z:=2*z+1) (by rw [←eq];ring)
      unfold Offset at prior ⊢
      omega
    · rw [ite_eq_right ev,ite_eq_right ev,pow_succ] at eq
      have div : 3∣z*2^(t+1) := by
        rw [pow_succ]
        exact ⟨H*3^(O x t)-U x t,by rw [←Nat.mul_assoc H] at eq; omega⟩
      have cop : Nat.Coprime 3 (2^(t+1)) := (by decide : Nat.Coprime 3 2).pow_right _
      obtain ⟨w,rfl⟩ := cop.dvd_of_dvd_mul_right div
      have prior := ih (z:=2*w) (by
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
        calc
          _ = 3*U x t+3*w*(2^t*2) := by ring
          _ = _ := eq.trans (by ring))
      unfold Offset at prior ⊢
      omega

theorem no_zero {H : ℕ} (init : Offset H) (x t : ℕ) : U x t ≠ H*3^(O x t) := by
  intro eq
  have off := integer_offset init x t (z:=0) (by simpa using eq)
  unfold Offset at off
  omega


/-- Integral substitute for comparing two logarithms. -/
theorem growth {b p K : ℕ} (h : 3^b < 3^p*2^(b+K)) :
    b+K < 3*(p+K) := by
  by_contra! bad
  obtain ⟨r,eq⟩ := Nat.exists_eq_add_of_le (show 3*p+2*K≤b by omega)
  apply not_lt_of_ge ?_ h
  calc
    _ = (3*2^3)^p*(2^3)^K*2^r := by
      rw [show b+K=3*p+3*K+r by omega,pow_add,pow_add,
        pow_mul,pow_mul,mul_pow]
      ring
    _ ≤ (3^3)^p*(3^2)^K*3^r :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _)
        (Nat.pow_le_pow_left (by decide) _)) (Nat.pow_le_pow_left (by decide) _)
    _ = 3^b := by rw [eq,pow_add,pow_add,pow_mul,pow_mul]

def gap (a b : ℕ) := (a-b)+(b-a)

theorem gap_pos {a b : ℕ} (ne : a≠b) : 0<gap a b := by unfold gap; omega

/-- The scaled distance from zero has a lower bound depending only on
    the remaining capacity for even steps. The reserve inequality at
    a prefix is necessary for the final high offset to become positive. -/
theorem prefix_bound {H : ℕ} (init : Offset H) (x t K : ℕ)
    (quota : t ≤ O x t + K)
    (reserve : H*3^(O x t)+2^t < U x t + 2^(O x t+K)) :
    ∃ p : ℕ, p+K ≤ 3^(t-O x t)*K ∧
      3^(O x t) ≤ 3^p*gap (U x t) (H*3^(O x t)) := by
  induction t with
  | zero =>
    refine ⟨0,by simp [O],?_⟩
    have q := gap_pos (no_zero init x 0)
    simpa only [O,pow_zero,one_mul] using (show 1≤gap (U x 0) (H*3^(O x 0)) from q)
  | succ t ih =>
    have atMost := count_le x t
    rw [O] at quota
    rw [O,U,pow_succ] at reserve
    rw [O,U]
    by_cases ev : Even (shortcutStep^[t] x)
    · rw [ite_eq_left ev] at quota
      rw [ite_eq_left ev,ite_eq_left ev] at reserve ⊢
      obtain ⟨p,len,amp⟩ := ih (by omega) (by omega)
      rw [show t+1-O x t=(t-O x t)+1 by omega,pow_succ',Nat.mul_assoc]
      by_cases past : H*3^(O x t) < U x t
      · refine ⟨p,by omega,amp.trans (Nat.mul_le_mul_left _ ?_)⟩
        unfold gap
        omega
      · have width : gap (U x t) (H*3^(O x t)) < 2^(O x t+K) := by unfold gap; omega
        have step := growth (amp.trans_lt
          (Nat.mul_lt_mul_of_pos_left width (by positivity : 0<(3:ℕ)^p)))
        refine ⟨O x t,by omega,Nat.le_mul_of_pos_right _ (gap_pos ?_)⟩
        have not0 := no_zero init x (t+1)
        rw [O,U,ite_eq_left ev,ite_eq_left ev] at not0
        exact not0
    · rw [ite_eq_right ev] at quota
      rw [ite_eq_right ev,ite_eq_right ev,pow_succ',←Nat.mul_assoc H,
        show O x t+1+K=O x t+K+1 by omega,pow_succ] at reserve
      rw [show H*3*3^(O x t)=3*(H*3^(O x t)) by ac_rfl] at reserve
      have cap := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
        (show t≤O x t+K by omega)
      obtain ⟨p,len,amp⟩ := ih (by omega) (by omega)
      rw [ite_eq_right ev,ite_eq_right ev,show t+1-(O x t+1)=t-O x t by omega,pow_succ']
      refine ⟨p,len,?_⟩
      rw [show H*(3*3^(O x t))=3*(H*3^(O x t)) by ac_rfl,
        show gap (3*U x t) (3*(H*3^(O x t)))=
          3*gap (U x t) (H*3^(O x t)) by unfold gap; omega,
        Nat.mul_left_comm (3^p : ℕ) 3]
      exact Nat.mul_le_mul_left _ amp

/- Arithmetic for the incoming prefix. In x+1 coordinates an odd step
multiplies by 3/2. The upper intercepts -10, -5, -7 are represented by
adding 10, 5, 7 to the corresponding nonnegative orbit values. -/
private theorem incomingOdd {x a b : ℕ} (eq : x+1+2*a=2*b) :
    shortcutStep x+1+3*a=3*b := by
  have odd : ¬Even x := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right odd]
  omega

private theorem incomingEven {x b : ℕ} (eq : x+10=2*b) :
    shortcutStep x+5=b := by
  have even : Even x := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_left even]
  omega

private theorem incomingLow (n : ℕ) {x v : ℕ} (eq : x+1=2^n*v) :
    shortcutStep^[n] x+1=3^n*v := by
  induction n generalizing x v with
  | zero => simpa only [iterate_zero_apply,pow_zero,one_mul] using eq
  | succ n ih =>
    rw [pow_succ' (2:ℕ) n,Nat.mul_assoc] at eq
    have step : shortcutStep x+1=2^n*(3*v) := by
      have h := incomingOdd (x:=x) (a:=0) (b:=2^n*v) (by omega)
      rw [show (2:ℕ)^n*(3*v)=3*(2^n*v) by ac_rfl]
      omega
    rw [iterate_succ_apply,ih step,pow_succ (3:ℕ) n,Nat.mul_assoc]

private theorem incomingHigh (n : ℕ) {x v : ℕ} (eq : x+10=2^n*v) :
    ∃ H : ℕ, Offset H ∧ shortcutStep^[n] x+1+H=3^(2*n/3)*v := by
  induction n using Nat.strong_induction_on generalizing x v with
  | ind n ih =>
    by_cases zero : n=0
    · subst n
      refine ⟨9,Or.inr (Or.inr rfl),?_⟩
      change x+10=1*v
      exact eq
    by_cases one : n=1
    · subst n
      refine ⟨4,Or.inl rfl,?_⟩
      change shortcutStep x+5=1*v
      rw [one_mul]
      exact incomingEven eq
    by_cases two : n=2
    · subst n
      refine ⟨6,Or.inr (Or.inl rfl),?_⟩
      change shortcutStep (shortcutStep x)+7=3*v
      have h : shortcutStep x+5=2*v := incomingEven (by change x+10=4*v at eq; omega)
      exact incomingOdd (x:=shortcutStep x) (a:=2) (b:=v) h
    obtain ⟨t,rfl⟩ : ∃ t : ℕ, n=t+3 := ⟨n-3,by omega⟩
    have eq8 : x+10=8*(2^t*v) := by
      rw [eq,pow_add (2:ℕ) t 3,show (2:ℕ)^3=8 by decide]
      ring
    have first : shortcutStep x+5=4*(2^t*v) := incomingEven (by omega)
    have second := incomingOdd (x:=shortcutStep x) (a:=2) (b:=2*(2^t*v)) (by omega)
    have third := incomingOdd (x:=shortcutStep (shortcutStep x)) (a:=3)
      (b:=3*(2^t*v)) (by omega)
    have step : shortcutStep^[3] x+10=2^t*(9*v) := by
      change shortcutStep (shortcutStep (shortcutStep x))+10=_
      change shortcutStep (shortcutStep (shortcutStep x))+10=3*(3*(2^t*v)) at third
      rw [third]
      ring
    obtain ⟨H,off,last⟩ := ih t (by omega) (x:=shortcutStep^[3] x) (v:=9*v) step
    refine ⟨H,off,?_⟩
    rw [iterate_add_apply,last,show 2*(t+3)/3=2*t/3+2 by omega,pow_add]
    ring

theorem incoming {d u L : ℕ} (h : d+1=2^L*u) (big : 7≤L) :
    ∃ H : ℕ, Offset H ∧ shortcutStep^[L] d+1=3^L*u ∧
      shortcutStep^[L] (9*d-1)+1+H=3^(2*L/3+2)*u := by
  have pos : 0<d := by
    have even : 2 ∣ d+1 := by
      rw [h]
      exact dvd_mul_of_dvd_left (by
        simpa only [pow_one] using Nat.pow_dvd_pow 2 (show 1≤L by omega)) u
    obtain ⟨z,hz⟩ := even
    omega
  have base : 9*d-1+10=2^L*(9*u) := by
    rw [show 9*d-1+10=9*(d+1) by omega,h]
    ac_rfl
  obtain ⟨H,off,high⟩ := incomingHigh L base
  refine ⟨H,off,incomingLow L h,?_⟩
  rw [high,pow_add]
  ring

#print axioms incoming


theorem align {x y V e r H : ℕ} (hx : x+1=3^e*V) (hy : y+1+H=V)
    (hH : Offset H) (hv : 3^(2*e+4) ≤ V) (hr : r ≤ 2*e)
    (meet : shortcutStep^[r] x=shortcutStep^[r] y) :
    O y r=e+O x r ∧ U y r=3^(O y r)*H+U x r := by
  have rem_lt (z : ℕ) : U z r < 3^r := by
    calc
      _ < 3^(O z r)*2^(r-O z r) := small z r
      _ ≤ 3^(O z r)*3^(r-O z r) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)
      _ = 3^r := by rw [← pow_add, Nat.add_sub_of_le (count_le z r)]
  have offset_le : 3^(O y r)*H ≤ 3^r*9 :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (count_le y r))
      (by unfold Offset at hH; omega)
  have room : 3^r*81 ≤ V := by
    calc
      _ = 3^(r+4) := (pow_add (3 : ℕ) r 4).symm
      _ ≤ 3^(2*e+4) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ V := hv
  have left_lt : 3^(O y r)*H + U x r < V := by
    have h := rem_lt x
    omega
  have right_lt : U y r < V := by
    have h := rem_lt y
    omega
  have eq : 3^(e+O x r)*V + (3^(O y r)*H + U x r) = 3^(O y r)*V + U y r := by
    calc
      _ = 3^(O x r)*(x+1) + U x r + 3^(O y r)*H := by rw [hx,pow_add]; ring
      _ = 3^(O y r)*(y+1) + U y r + 3^(O y r)*H := by
        rw [← expansion x r,meet,expansion y r]
      _ = _ := by rw [← hy]; ring
  have gap {i j : ℕ} (lt : i < j) : 3^i*V + V ≤ 3^j*V := by
    have le : 3^(i+1) ≤ 3^j := Nat.pow_le_pow_right (by decide) lt
    rw [pow_succ] at le
    have pos : 0 < (3 : ℕ)^i := by positivity
    have step : 3^i + 1 ≤ 3^j := by omega
    simpa only [Nat.add_mul,Nat.one_mul] using Nat.mul_le_mul_right V step
  have counts : O y r = e+O x r := by
    by_contra bad
    rcases lt_or_gt_of_ne bad with h | h
    · have bound := gap h
      omega
    · have bound := gap h
      omega
  refine ⟨counts,?_⟩
  rw [← counts] at eq
  exact (Nat.add_left_cancel eq).symm


theorem suffix {x y e H r : ℕ} (init : Offset H)
    (counts : O y r=e+O x r) (eq : U y r=3^(O y r)*H+U x r) :
    r < 3^(r-e+1)*(r-e) := by
  let k := r-O y r
  have bc := count_le y r
  have back : O y r+k=r := by dsimp only [k]; omega
  have ne := no_zero init y r
  rw [Nat.mul_comm (3^(O y r)) H] at eq
  have openGap : H*3^(O y r)+2^r < U y r + 2^(O y r+k) := by rw [back]; omega
  obtain ⟨p,len,amp⟩ := prefix_bound init y r k back.ge openGap
  have paid : gap (U y r) (H*3^(O y r))=U x r := by unfold gap; omega
  rw [paid] at amp
  have scale : 3^e < 3^p*2^(e+k) := by
    by_contra! bad
    apply not_lt_of_ge (Nat.mul_le_mul_right (3^(O x r)) bad)
    calc
      _ = 3^(O y r) := by rw [counts,pow_add]
      _ ≤ 3^p*U x r := amp
      _ < 3^p*(3^(O x r)*2^(r-O x r)) := Nat.mul_lt_mul_of_pos_left (small x r) (by positivity)
      _ = _ := by rw [show r-O x r=e+k by omega]; ac_rfl
  have jump := growth scale
  have lower : e+k < 3^(k+1)*k := by
    change p+k≤3^k*k at len
    rw [pow_succ',Nat.mul_assoc]
    omega
  have cmp : k≤r-e := by omega
  have factor : 3^(k+1)≤3^(r-e+1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have first := lower.trans_le (Nat.mul_le_mul_right k factor)
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le cmp
  have plus : v ≤ 3^(r-e+1)*v := Nat.le_mul_of_pos_left _ (by positivity)
  have sum : 3^(r-e+1)*(r-e) = 3^(r-e+1)*k+3^(r-e+1)*v := by
    rw [←Nat.mul_add,←hv]
  omega

/-- The two shortcut iterates cannot agree at any time up to L+e.
    A later equal-clock hit requires a further, unbounded delay. -/
theorem delay {d L t : ℕ} (phase : 2^L∣d+1) (big : 7≤L)
    (meet : shortcutStep^[t] d=shortcutStep^[t] (9*d-1)) :
    let e := L-(2*L/3+2)
    L+e<t ∧ t-L < 3^(t-L-e+1)*(t-L-e) := by
  obtain ⟨u,hu⟩ := phase
  obtain ⟨H,off,low,high⟩ := incoming hu big
  let e := L-(2*L/3+2)
  let V := 3^(2*L/3+2)*u
  have hu' : 0<u := by
    by_contra! bad
    rw [show u=0 by omega,Nat.mul_zero] at hu
    omega
  have hv : 3^(2*e+4) ≤ V := by
    have order : 2*e+4≤2*L/3+2 := by unfold e; omega
    exact (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) order).trans
      (Nat.le_mul_of_pos_right _ hu')
  have hx : shortcutStep^[L] d+1=3^e*V := by
    rw [low]
    unfold V
    rw [←Nat.mul_assoc,←pow_add,show e+(2*L/3+2)=L by unfold e; omega]
  let r := t-L
  have bound : r < 3^(r-e+1)*(r-e) := by
    by_cases short : r ≤ 2*e
    · have hit : shortcutStep^[r] (shortcutStep^[L] d)=
          shortcutStep^[r] (shortcutStep^[L] (9*d-1)) := by
        have eq : r+L=(r+L-t)+t := by unfold r; omega
        rw [←iterate_add_apply,←iterate_add_apply,eq,iterate_add_apply,iterate_add_apply,meet]
      obtain ⟨counts,same⟩ := align (V:=V) hx high off hv short hit
      exact suffix off counts same
    · have larger : 3 ≤ 3^(r-e+1) :=
        Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega : 1≤r-e+1)
      exact lt_of_lt_of_le (by omega : r<3*(r-e)) (Nat.mul_le_mul_right _ larger)
  have pos : e<r := by
    by_contra! bad
    rw [show r-e=0 by omega,Nat.mul_zero] at bound
    omega
  exact ⟨by change L+e<t; unfold r at pos; omega,bound⟩

#print axioms expansion
#print axioms integer_offset
#print axioms prefix_bound
#print axioms align
#print axioms suffix
#print axioms delay
end CollatzConjecture.NegativeLag
