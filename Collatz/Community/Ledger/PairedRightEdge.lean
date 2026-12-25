import Collatz.Community.Ledger.PairedRightTrit


/-! The first attainable off-diagonal odd contact at the signed seventeen cycle. -/
namespace CollatzConjecture.PairedRightTrit
namespace CutPrice

local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
set_option maxHeartbeats 3200000
set_option maxRecDepth 30000

/- The potential and its reverse induction are from PairedRightTrit. The public
   sharp_le there only covers k ≥ 11m. Expose the full potential inequality to
   handle arbitrary clocks without depending on private declarations. -/
private def neg (b : ℕ) := if b%2=0 then b/2 else (3*b-1)/2
private def gain (b : ℕ) := if b%2=0 then 1 else 2048
def ok (b : ℕ) : Prop := 17≤b ∧ b≠19 ∧ b≠22 ∧ b≠28
private instance : DecidablePred ok := fun b => by unfold ok; infer_instance

private theorem back {b : ℕ} (h : ok (neg b)) : ok b := by
  unfold ok neg at *
  split at h <;> omega

/-- Only 22 exceptional small integers vary from the seventh power. -/
def W (b : ℕ) : ℕ :=
  if 137≤b then b^7 else
  if b=17 then 450272136 else
  if b=20 then 1307544151 else
  if b=23 then 3602177082 else
  if b=25 then 7204354176 else
  if b=26 then 8042412110 else
  if b=31 then 28817416656 else
  if b=32 then 34499752618 else
  if b=34 then 57634833408 else
  if b=37 then 115269666816 else
  if b=40 then 167365651248 else
  if b=41 then 230539333632 else
  if b=43 then 275998020944 else
  if b=46 then 461078666496 else
  if b=49 then 681895087632 else
  if b=52 then 1029428750000 else
  if b=55 then 1844314669056 else
  if b=61 then 3688629338112 else
  if b=64 then 4415968335104 else
  if b=68 then 7377258676224 else
  if b=82 then 29509034704896 else
  if b=91 then 59018069409792 else
  if b=136 then 944289110556672 else
  b^7

private theorem small : ∀ b : Fin 137, b.val^7 ≤ W b.val ∧
    (ok (neg b.val) → gain b.val*W b.val ≤ 128*W (neg b.val)) := by
  decide +kernel

private theorem low (b : ℕ) : b^7 ≤ W b := by
  by_cases h : 137≤b
  · rw [W,ite_eq_left h]
  exact (small ⟨b,by omega⟩).1

private theorem step {b : ℕ} (h : ok (neg b)) :
    gain b*W b ≤ 128*W (neg b) := by
  by_cases p : 137≤b
  · apply le_trans _ (Nat.mul_le_mul_left 128 (low (neg b)))
    rw [W,ite_eq_left p]
    unfold neg gain
    split
    · rw [one_mul]
      conv => lhs; rw [show b=2*(b/2) by omega,mul_pow]
      omega
    have s : 55*b ≤ 37*((3*b-1)/2) := by omega
    have t := Nat.pow_le_pow_left s 7
    rw [mul_pow,mul_pow] at t
    omega
  exact (small ⟨b,by omega⟩).2 h

private theorem root : ok 17 ∧ W 17 ≤ 18^7 := by decide +kernel

theorem rev {k x d : ℕ} (h : T^[k] x+17=shortcutSlope k x*d) :
    ∃ b : ℕ, ok b ∧ x+b=2^k*d ∧ 2048^(shortcutOddCount k x)*W b ≤ 128^k*W 17 := by
  induction k generalizing x d with
  | zero =>
    rw [shortcutSlope,one_mul,Function.iterate_zero_apply] at h
    exact ⟨17,root.1,by simpa using h,by simp [shortcutOddCount]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply,shortcutSlope,Nat.mul_assoc,Nat.mul_left_comm] at h
    obtain ⟨b,o,z,y⟩ := ih h
    have r : ∃ v, x+v=2^(k+1)*d ∧ neg v=b ∧ gain v=2048^(if Even x then 0 else 1) := by
      rw [pow_succ',Nat.mul_assoc]
      rw [Nat.mul_left_comm,shortcutStep] at z
      split at z
      · rename_i e
        refine ⟨2*b,?_,?_,?_⟩
        · rw [one_mul] at z
          rw [Nat.even_iff] at e
          omega
        · unfold neg
          split <;> omega
        · rw [ite_eq_left e]
          unfold gain
          split <;> omega
      rename_i e
      rw [ite_eq_right e]
      rw [Nat.even_iff] at e
      refine ⟨(2*b+1)/3,by omega,?_,?_⟩
      · unfold neg
        split <;> omega
      · unfold gain
        split <;> omega
    obtain ⟨v,xv,ev,gv⟩ := r
    have f : ok (neg v) := ev.symm ▸ o
    refine ⟨v,back f,xv,?_⟩
    rw [shortcutOddCount,pow_add,←gv,Nat.mul_assoc,pow_succ' 128,Nat.mul_assoc 128]
    have u := step f
    rw [ev] at u
    apply (Nat.mul_le_mul_left _ u).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ y

private theorem rate_edge {t k n : ℕ} (p : 0 < t) (e : 7*n ≤ 7*k+11*t) :
    2187*2^n ≤ 2048*(2^k*3^t) := by
  by_cases h : t < 7
  · have aux (s : ℕ) (q : n ≤ k+s) (w : 2187*2^s ≤ 2048*3^t) :
        2187*2^n ≤ 2048*(2^k*3^t) := by
      have d := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) q
      rw [pow_add] at d
      apply (Nat.mul_le_mul_left 2187 d).trans
      calc
        _ = 2^k*(2187*2^s) := by ring
        _ ≤ 2^k*(2048*3^t) := Nat.mul_le_mul_left _ w
        _ = _ := by ring
    interval_cases t
    · exact aux 1 (by omega) (by decide)
    · exact aux 3 (by omega) (by decide)
    · exact aux 4 (by omega) (by decide)
    · exact aux 6 (by omega) (by decide)
    · exact aux 7 (by omega) (by decide)
    · exact aux 9 (by omega) (by decide)
  have d := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) e
  rw [mul_comm 7 n,pow_add,mul_comm 7 k,pow_mul,pow_mul,pow_mul] at d
  have p := Nat.pow_le_pow_left (by decide : 2048 ≤ (2187:ℕ)) (t-7)
  have l : 2187^7*2048^t ≤ 2048^7*(2187:ℕ)^t := by
    rw [show t=7+(t-7) by omega,pow_add 2048,pow_add 2187]
    calc
      _ = (2187^7*2048^7)*2048^(t-7) := by ring
      _ ≤ (2187^7*2048^7)*2187^(t-7) := Nat.mul_le_mul_left _ p
      _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
  rw [mul_pow,mul_pow,mul_pow (2^k) (3^t),← pow_mul 3,mul_comm t 7,pow_mul]
  apply (Nat.mul_le_mul_left _ d).trans
  change 2187^7*((2^k)^7*2048^t) ≤ 2048^7*((2^k)^7*2187^t)
  rw [Nat.mul_left_comm  _ ((2^k)^7),Nat.mul_left_comm (2048^7) ((2^k)^7)]
  exact Nat.mul_le_mul_left _ l

private theorem scale_edge {N b x : ℕ} (h : 128 ≤ N) (o : 20 ≤ b)
    (q : N*b ≤ 18*(x+b)) : 2187*N ≤ 2048*(x+17) := by
  have a := Nat.mul_le_mul_left (N-18) o
  rw [Nat.sub_mul,Nat.sub_mul] at a
  omega

/-- No restriction on the visitor clock. Only the odd count is bounded.
The sole cheaper exception is the original input itself. -/
theorem first_edge {m k x w : ℕ}
    (big : 128 ≤ 2^(11*m)*w) (odd : x%2=1)
    (meet : T^[k] x + 17 = 2187^m*w) (count : O k x ≤ 7*m) :
    x+17=2^(11*m)*w ∨ 2187*(2^(11*m)*w) ≤ 2048*(x+17) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le count
  have e : (2187:ℕ)^m = shortcutSlope k x * 3^t := by
    rw [shortcutSlope_eq_three_pow,← pow_add,← ht,show (2187:ℕ)=3^7 by decide,pow_mul]
  rw [e,mul_assoc] at meet
  obtain ⟨b,ob,f,g⟩ := rev meet
  rw [← mul_assoc] at f
  by_cases r : b=17
  · subst b
    have h := Nat.le_of_mul_le_mul_right g (lt_of_lt_of_le (by decide : 0 < (17:ℕ)^7) (low 17))
    rw [show (2048:ℕ)=2^11 by decide,show (128:ℕ)=2^7 by decide,←pow_mul,←pow_mul] at h
    have z := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp h
    rw [f]
    rcases Nat.eq_zero_or_pos t with a|a
    · subst t
      rw [pow_zero,mul_one]
      by_cases b : k=11*m
      · exact .inl (by rw [b])
      have l := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 11*m+1≤k by omega)
      rw [pow_succ] at l
      have := Nat.mul_le_mul_right w l
      rw [mul_right_comm] at this
      omega
    · right
      rw [←mul_assoc,←mul_assoc 2048]
      exact Nat.mul_le_mul_right w (rate_edge a (by omega))
  right
  have b20 : 20 ≤ b := by
    unfold ok at ob
    cases k with
    | zero => simp only [Function.iterate_zero_apply] at meet
              rw [shortcutSlope] at meet
              simp only [pow_zero,one_mul] at meet f
              omega
    | succ k => rw [pow_succ',mul_assoc,mul_assoc] at f; omega
  apply scale_edge big b20
  rw [f,mul_right_comm _ w b,←mul_assoc 18]
  have c : (2048:ℕ)^(7*m) = (2^(11*m))^7 := by
    rw [show (2048:ℕ)=2^11 by decide,← pow_mul,← pow_mul,show 11*(7*m)=11*m*7 by omega]
  apply Nat.mul_le_mul_right
  apply (Nat.pow_le_pow_iff_left (by decide : 7 ≠ 0)).mp
  rw [mul_pow,← c,ht,pow_add,mul_pow,mul_pow (2^k) (3^t)]
  calc
    _ = 2048^t * (2048^(O k x) * b^7) := by ring
    _ ≤ 2187^t * (128^k * 18^7) := Nat.mul_le_mul
       (Nat.pow_le_pow_left (by decide) _) ((Nat.mul_le_mul_left _ (low b)).trans
        (g.trans (Nat.mul_le_mul_left _ root.2)))
    _ = _ := by
      rw [show (2187:ℕ)=3^7 by decide,show (128:ℕ)=2^7 by decide,
        ←pow_mul,←pow_mul,mul_comm 7 t,mul_comm 7 k,pow_mul,pow_mul]
      ring

/-- A meeting anywhere on the primary laps extends to the complete endpoint
with the same excess in the number of odd steps. -/
theorem clock_edge {m j i x w : ℕ} (big : 128 ≤ 2^(11*m)*w) (odd : x%2=1)
    (limit : i ≤ 11*m) (meet : T^[j] x = T^[i] (2^(11*m)*w-17))
    (count : O j x ≤ O i (2^(11*m)*w-17)) :
    x+17=2^(11*m)*w ∨ 2187*(2^(11*m)*w) ≤ 2048*(x+17) := by
  have pow : 0 < w := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at big;omega)
  have l : 128 ≤ 2187^m*w := big.trans (Nat.mul_le_mul_right w (by
    rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) m))
  obtain ⟨s,eq⟩ := Nat.exists_eq_add_of_le limit
  apply first_edge (k:=j+s) big odd
  · rw [add_comm j s,Function.iterate_add_apply,meet,← Function.iterate_add_apply,
      add_comm s i,←eq,PairedSignedLift.laps m w pow]
    omega
  rw [shortcutOddCount_iterate_add,meet]
  have c := lap_count m w pow
  rw [eq,shortcutOddCount_iterate_add,←eq] at c
  omega

/-- At every right index prime to 3, the first row is the exact lowest
join within the odd-count budget. The visitor clock is unrestricted. -/
theorem earlier_join_excess {v r j i h w : ℕ}
    (p : 0 < v) (unit : ¬3 ∣ v) (e : 2^67*v=2^(11*h)*w) (bound : i ≤ 11*h)
    (meet : T^[j] (6*r+1) = T^[i] (2^67*v-17))
    (lo : r < 2^55*3^6*v-3) :
    O i (2^67*v-17) < O j (6*r+1) := by
  apply lt_of_not_ge
  intro count
  have big : 128 ≤ 2^(11*h)*w := by
    rw [←e]
    exact le_trans (by decide : 128 ≤ (2:ℕ)^67) (Nat.le_mul_of_pos_right _ p)
  rw [e] at count meet
  rcases clock_edge big (by omega) bound meet count with a|a
  · rw [←e] at a
    have d : 3 ∣ (2:ℕ)^67*v := ⟨2*r+6,by rw [←a];ring⟩
    exact unit ((Nat.prime_three.dvd_mul.mp d).resolve_left (by decide))
  · rw [←e] at a
    clear unit
    omega

/-- The boundary is attained for every v. -/
theorem at_edge {v : ℕ} (p : 0 < v) :
    T^[11] (2^67*v-17) = 6*(2^55*3^6*v-3)+1 := by
  rw [show 2^67*v=2^(11*1)*(2^56*v) by ring,
    PairedSignedLift.laps 1 (2^56*v) (by omega)]
  omega

/-- A pair of exact translates, even when no parity word is specified.
The excess e+1 requires e+2 trits in the primary translation. -/
theorem extra_trits {v r j i h w d b : ℕ}
    (p : 0 < v) (unit : ¬3 ∣ v) (e : 2^67*v=2^(11*h)*w) (bound : i ≤ 11*h)
    (meet : T^[j] (6*r+1) = T^[i] (2^67*v-17))
    (lo : r < 2^55*3^6*v-3)
    (again : T^[j] (6*(r+2^j*b)+1) = T^[i] (2^67*(v+2^i*d)-17)) :
    ∃ a, O j (6*r+1) = O i (2^67*v-17)+1+a ∧ 3^(a+2) ∣ d := by
  obtain ⟨a,u⟩ := Nat.exists_eq_add_of_le (earlier_join_excess p unit e bound meet lo)
  refine ⟨a,u,?_⟩
  rw [show 6*(r+2^j*b)+1=6*r+1+2^j*(6*b) by ring,
      show 2^67*(v+2^i*d)-17=2^67*v-17+2^i*(2^67*d) by
        rw [mul_add,mul_left_comm (2^67) (2^i)]
        omega,
      shortcutIterate_add_two_pow_mul,shortcutIterate_add_two_pow_mul,meet,u,
      Nat.succ_eq_add_one,add_assoc,pow_add] at again
  have z := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : (0:ℕ)<3))
    (by rw [←mul_assoc]; exact Nat.add_left_cancel again :
     3^(O i (2^67*v-17)) * (3^(1+a)*(6*b)) = 3^(O i (2^67*v-17)) * (2^67*d))
  have div : 3^(a+2) ∣ 2^67*d := by
    refine ⟨2*b,?_⟩
    rw [←z,pow_add,pow_add]
    ring
  exact (Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2))).dvd_of_dvd_mul_left div

#print axioms first_edge
#print axioms clock_edge
#print axioms earlier_join_excess
#print axioms at_edge
#print axioms extra_trits
end CutPrice
end CollatzConjecture.PairedRightTrit
