import Collatz.Community.Ledger.ThreeHeightSixGateCertificates
import Collatz.Ledger.OddMergerObstruction

/-!
# Exact terminal placement of the forward v2=9 receipt

If the last gate of a row-314 chain is the forward receipt on `4402+4608n` or
`9010+4608n` (clock `J ≤ 9`), its exit equals the upper endpoint of the source.
This file determines every source and clock for which that equality can hold.
It proves neither row-314 callback.
-/

namespace CollatzConjecture.Row314TerminalV2Nine
open Function ThreeHeightSixGateCertificates

/-- Constant of the upper endpoint of the receipt. -/
def exitConstant (c0 J : ℕ) : ℕ := shortcutStep^[J] (9*c0-1)

/-- One eighty-first of its slope. -/
def exitRate (J : ℕ) : ℕ := [512,768,384,576,288,432,216,108,162,81].getD J 0

private theorem seed_exit : ∀ J < 10, ∀ c0 ∈ [4402,9010],
    endpoint (upper ⟨c0,4608⟩) J = ⟨exitConstant c0 J,81*exitRate J⟩ := by
  decide +kernel

private theorem even_run (s x : ℕ) :
    shortcutStep^[s] (2^s*x)=x ∧ shortcutSlope s (2^s*x)=1 := by
  induction s with
  | zero => simp [shortcutSlope]
  | succ s ih =>
    have e : Even (2^(s+1)*x) := ⟨2^s*x,by ring⟩
    have step : shortcutStep (2^(s+1)*x)=2^s*x := by
      rw [shortcutStep,if_pos e,show 2^(s+1)*x=2*(2^s*x) by ring]
      omega
    refine ⟨by rw [iterate_succ_apply,step,ih.1],?_⟩
    rw [shortcutSlope,if_pos e,step,ih.2]

private theorem no_odd (s x : ℕ) (h : shortcutOddCount s x=0) :
    2^s*shortcutStep^[s] x=x := by
  induction s generalizing x with
  | zero => simp
  | succ s ih =>
    rw [shortcutOddCount] at h
    by_cases e : Even x
    · rw [if_pos e] at h
      have half : 2*shortcutStep x=x := by
        rw [shortcutStep,if_pos e]
        rw [Nat.even_iff] at e
        omega
      rw [iterate_succ_apply,show 2^(s+1)*shortcutStep^[s] (shortcutStep x)=
        2*(2^s*shortcutStep^[s] (shortcutStep x)) by ring,ih _ (by omega),half]
    · rw [if_neg e] at h
      omega

/-- The first `t ≤ 6` upper steps of a source in class `82 mod 576`. -/
private theorem upper_prefix (q t : ℕ) (h : t ≤ 6) :
    shortcutStep^[t] (737+5184*q)=
      shortcutStep^[t] 737+shortcutSlope t 737*(2^(6-t)*(81*q)) ∧
    shortcutSlope t (737+5184*q)=shortcutSlope t 737 := by
  have split : 737+5184*q=737+2^t*(2^(6-t)*(81*q)) := by
    rw [← Nat.mul_assoc,← pow_add,Nat.add_sub_of_le h]
    ring
  rw [split]
  exact ⟨shortcutIterate_add_pow _ _ _,shortcutSlope_add_pow _ _ _⟩

private theorem clock_mod (s X : ℕ) (r : ℕ)
    (table : ∀ u < 54, ∀ v < 81, 2^(81*u+v)*X%6561=935 → 81*u+v=r)
    (h : 2^s*X%6561=935) : s%4374=r := by
  have period : 2^s*X%6561=2^(s%4374)*X%6561 := by
    conv_lhs => rw [← Nat.mod_add_div s 4374,pow_add,pow_mul]
    have one : (2^4374)^(s/4374)%6561=1 := by
      rw [Nat.pow_mod,show 2^4374%6561=1 by decide +kernel,one_pow]
      norm_num
    rw [Nat.mul_right_comm,Nat.mul_mod,one,mul_one,Nat.mod_mod]
  rw [period] at h
  have lt : s%4374<4374 := Nat.mod_lt _ (by decide)
  have hd := Nat.div_add_mod (s%4374) 81
  have key := table (s%4374/81) (by omega) (s%4374%81) (Nat.mod_lt _ (by decide))
  rw [hd] at key
  exact key h

private theorem table8 : ∀ X ∈ [12536,25658], ∀ u < 54, ∀ v < 81,
    2^(81*u+v)*X%6561=935 → 81*u+v=696 := by decide +kernel
private theorem table9 : ∀ X ∈ [6268,12829], ∀ u < 54, ∀ v < 81,
    2^(81*u+v)*X%6561=935 → 81*u+v=697 := by decide +kernel

private theorem unit_power {b w r : ℕ} (h : b*3^w=r) (small : ¬3∣r) : w=0 := by
  by_contra bad
  exact small (h ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 bad) b)

/-- Necessary and sufficient conditions for the v2=9 receipt to be terminal. -/
theorem terminal_iff (f : Form) (t J c0 : ℕ) (hJ : J < 10) (seed : c0 ∈ [4402,9010])
    (row : f.constant%576=82) (flat : f.slope%576=0) (precise : 2^t∣f.slope) :
    endpoint (upper f) t=endpoint (upper ⟨c0,4608⟩) J ↔
      (J=8 ∨ J=9) ∧ t%4374=694+J ∧
      729*f.constant+62=2^t*exitConstant c0 J ∧ f.slope=9*2^(t+9-J) := by
  obtain ⟨c,S⟩ := f
  dsimp only at row flat precise
  obtain ⟨q,rfl⟩ : ∃ q,c=82+576*q := ⟨c/576,by omega⟩
  obtain ⟨b,rfl⟩ := precise
  have start : 9*(82+576*q)-1=737+5184*q := by omega
  have rate : 9*(2^t*b)/2^t=9*b := by
    rw [show 9*(2^t*b)=2^t*(9*b) by ring]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have nine : 9∣b := by
    have h : 9∣2^t*b := (by decide : 9∣576).trans (Nat.dvd_of_mod_eq_zero flat)
    exact (Nat.Coprime.pow_right t (by decide : Nat.Coprime 9 2)).dvd_of_dvd_mul_left h
  obtain ⟨a,rfl⟩ := nine
  rw [seed_exit J hJ c0 seed]
  unfold endpoint upper
  dsimp only
  rw [start,rate,Form.mk.injEq]
  by_cases ht : t<6
  · constructor
    · rintro ⟨con,slo⟩
      exfalso
      obtain ⟨p1,p2⟩ := upper_prefix q t (by omega)
      rw [p1] at con
      rw [p2] at slo
      simp only [List.mem_cons,List.not_mem_nil,or_false] at seed
      rcases seed with rfl|rfl <;> interval_cases t <;> interval_cases J <;>
        norm_num [exitConstant,exitRate,shortcutSlope,shortcutStep,Nat.even_iff] at con slo <;>
        omega
    · rintro ⟨side,clock,_⟩
      exfalso
      omega
  · obtain ⟨s,rfl⟩ : ∃ s,t=6+s := ⟨t-6,by omega⟩
    obtain ⟨p1,p2⟩ := upper_prefix q 6 le_rfl
    have six : shortcutStep^[6] (737+5184*q)=935+6561*q := by
      rw [p1,show shortcutStep^[6] 737=935 by decide,
        show shortcutSlope 6 737=81 by decide]
      ring
    have slope6 : shortcutSlope 6 (737+5184*q)=81 := by rw [p2]; decide
    rw [Nat.add_comm 6 s,iterate_add_apply,six,Nat.add_comm s 6,shortcutSlope_add,slope6,six]
    constructor
    · rintro ⟨con,slo⟩
      rw [shortcutSlope_eq_three_pow] at slo
      have budget : 81*(a*3^shortcutOddCount s (935+6561*q))=exitRate J := by
        have e : 81*(81*(a*3^shortcutOddCount s (935+6561*q)))=81*exitRate J := by
          rw [← slo]; ring
        omega
      have side : J=8 ∨ J=9 := by
        generalize a*3^shortcutOddCount s (935+6561*q)=P at budget
        interval_cases J <;> simp [exitRate] at budget ⊢ <;> omega
      have core : shortcutOddCount s (935+6561*q)=0 ∧ a=2^(9-J) := by
        rcases side with rfl|rfl
        · have two : a*3^shortcutOddCount s (935+6561*q)=2 := by
            change _=162 at budget; omega
          have z := unit_power two (by decide)
          rw [z] at two
          exact ⟨z,by simpa using two⟩
        · have two : a*3^shortcutOddCount s (935+6561*q)=1 := by
            change _=81 at budget; omega
          have z := unit_power two (by decide)
          rw [z] at two
          exact ⟨z,by simpa using two⟩
      have line := no_odd s _ core.1
      rw [con] at line
      refine ⟨side,?_,?_,?_⟩
      · have res : 2^s*exitConstant c0 J%6561=935 := by rw [line]; omega
        simp only [List.mem_cons,List.not_mem_nil,or_false] at seed
        rcases side with rfl|rfl
        · have hs : s%4374=696 := clock_mod s _ 696
            (table8 _ (by rcases seed with rfl|rfl <;> decide)) res
          omega
        · have hs : s%4374=697 := clock_mod s _ 697
            (table9 _ (by rcases seed with rfl|rfl <;> decide)) res
          omega
      · rw [pow_add,Nat.mul_assoc,line]
        norm_num
        ring
      · rw [core.2,show 6+s+9-J=6+s+(9-J) by omega,pow_add (2:ℕ) (6+s)]
        ring
    · rintro ⟨side,_,con,slo⟩
      have line : 935+6561*q=2^s*exitConstant c0 J := by
        rw [pow_add,Nat.mul_assoc] at con
        norm_num at con
        omega
      have ha : a=2^(9-J) := by
        rw [show 6+s+9-J=6+s+(9-J) by omega,pow_add (2:ℕ) (6+s)] at slo
        apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<9*2^(6+s))
        rw [← show 2^(6+s)*(9*a)=9*2^(6+s)*a by ring,slo]
        ring
      obtain ⟨e1,e2⟩ := even_run s (exitConstant c0 J)
      rw [line,e1,e2,ha]
      refine ⟨rfl,?_⟩
      rcases side with rfl|rfl <;> decide

private theorem cycle_run (i A r : ℕ) :
    shortcutStep^[2*i] (A*2^(2*i+r)+2)=A*3^i*2^r+2 ∧
      shortcutSlope (2*i) (A*2^(2*i+r)+2)=3^i := by
  induction i generalizing A with
  | zero => simp [shortcutSlope]
  | succ i ih =>
    have form : A*2^(2*(i+1)+r)+2=2*(2*(A*2^(2*i+r))+1) := by
      rw [show 2*(i+1)+r=2*i+r+2 by ring,pow_add]; ring
    have e1 : shortcutStep (A*2^(2*(i+1)+r)+2)=2*(A*2^(2*i+r))+1 := by
      rw [form,shortcutStep,if_pos (even_two_mul _)]; omega
    have odd : ¬Even (2*(A*2^(2*i+r))+1) := by rw [Nat.even_iff]; omega
    have e2 : shortcutStep (2*(A*2^(2*i+r))+1)=3*A*2^(2*i+r)+2 := by
      rw [shortcutStep,if_neg odd]
      rw [show 3*(2*(A*2^(2*i+r))+1)+1=2*(3*A*2^(2*i+r)+2) by ring]
      omega
    have ev : Even (A*2^(2*(i+1)+r)+2) := by rw [form]; exact even_two_mul _
    obtain ⟨h1,h2⟩ := ih (3*A)
    constructor
    · rw [show 2*(i+1)=2*i+1+1 by ring,iterate_succ_apply,iterate_succ_apply,
        show 2*i+1+1+r=2*(i+1)+r by ring,e1,e2,h1,pow_succ]
      ring
    · rw [show 2*(i+1)=2*i+1+1 by ring,shortcutSlope,shortcutSlope,
        show 2*i+1+1+r=2*(i+1)+r by ring,if_pos ev,e1,if_neg odd,e2,h2,pow_succ]
      ring

/-- At a terminal placement the lower arm of the source has odd count
`352+2187m` and ends at `3^(346+2187m)*X+2` (J=8) or `+1` (J=9). -/
theorem terminal_lower (c X m : ℕ) (d : ℕ) (hd : d<2)
    (h : 729*c+62=2^(702+d+4374*m)*X) :
    shortcutStep^[702+d+4374*m] c=3^(346+2187*m)*X+(2-d) ∧
      shortcutSlope (702+d+4374*m) c=3^(352+2187*m) := by
  set i := 344+2187*m with hi
  set Z := 2^(2*i+d)*X with hZ
  have clock : 702+d+4374*m=14+(2*i+d) := by omega
  have big : 729*c+62=16384*Z := by
    rw [h,clock,pow_add,Nat.mul_assoc]; norm_num [hZ]
  have rep : c=8338+2^14*(c/2^14) := by norm_num; omega
  have quot : Z=371+729*(c/2^14) := by norm_num at rep ⊢; omega
  have first : shortcutStep^[14] c=9*X*2^(2*i+d)+2 ∧ shortcutSlope 14 c=3^8 := by
    constructor
    · rw [rep,shortcutIterate_add_pow,show shortcutStep^[14] 8338=9*371+2 by decide +kernel,
        show shortcutSlope 14 8338=6561 by decide +kernel]
      rw [show 9*X*2^(2*i+d)=9*Z by rw [hZ]; ring,quot]
      ring
    · rw [rep,shortcutSlope_add_pow]; decide +kernel
  obtain ⟨r1,r2⟩ := cycle_run i (9*X) d
  have all := shortcutSlope_add (14+2*i) d c
  have two := shortcutSlope_add 14 (2*i) c
  have mid : shortcutStep^[14+2*i] c=9*X*3^i*2^d+2 := by
    rw [Nat.add_comm,iterate_add_apply,first.1,r1]
  rw [clock,show 14+(2*i+d)=14+2*i+d by ring]
  rw [all,two,first.1,first.2,r2,mid]
  rw [show 14+2*i+d=d+(14+2*i) by ring,iterate_add_apply,mid]
  have p1 : 3^(346+2187*m)=9*3^i := by rw [show 346+2187*m=2+i by omega,pow_add]; norm_num
  have p2 : 3^(352+2187*m)=3^8*3^i := by rw [show 352+2187*m=8+i by omega,pow_add]
  rw [p1,p2]
  interval_cases d
  · simp [shortcutSlope]; ring
  · have ev : Even (9*X*3^i*2^1+2) := ⟨9*X*3^i+1,by ring⟩
    constructor
    · rw [iterate_one,shortcutStep,if_pos ev,show 9*X*3^i*2^1+2=2*(9*X*3^i+1) by ring,
        Nat.mul_div_cancel_left _ (by decide)]
      ring
    · have ev2 : Even (9*X*3^i*2+2) := ⟨9*X*3^i+1,by ring⟩
      simp [shortcutSlope,ev2]

#print axioms terminal_iff
#print axioms terminal_lower
end CollatzConjecture.Row314TerminalV2Nine
