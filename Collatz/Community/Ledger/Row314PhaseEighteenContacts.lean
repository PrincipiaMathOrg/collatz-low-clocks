import Collatz.Community.Ledger.ThreeGradeLadder
import Mathlib.Tactic.IntervalCases

namespace CollatzConjecture.Row314PhaseEighteenContacts
open Function
open ThreeGradeLadder (oddc step_even_add step_odd_add)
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

private theorem lt_eval {c b : Chart} (a : c.1<b.1) (s : c.2≤b.2) (t : ℕ) :
    eval c t<eval b t := Nat.add_lt_add_of_lt_of_le a (Nat.mul_le_mul_right t s)

private abbrev r56Buyer : Chart := (29633437411166065002979827222081298,49902333528584478619319218382831616)
private abbrev r56Helper : Chart := (11627932306219510464821676178,19581290828384376075935809536)

theorem r56_contact (t : ℕ) :
    shortcutStep^[72] (eval r56Buyer t)=eval r56Helper t ∧
    shortcutStep^[84] (9*eval r56Buyer t-1)=shortcutStep^[12] (9*eval r56Helper t-1) ∧
    eval r56Helper t=5086988434+4831838208*(2406523522862856268+4052555153018976267*t) ∧
    eval r56Helper t<eval r56Buyer t := by
  have price := lt_eval (c:=r56Helper) (b:=r56Buyer) (by decide +kernel) (by decide +kernel) t
  have one : jump 72 r56Buyer=r56Helper := by decide +kernel
  have two : jump 84 (upper r56Buyer)=jump 12 (upper r56Helper) := by decide +kernel
  refine ⟨?_,?_,?_,price⟩
  · rw [jump_sound 72 r56Buyer (by decide +kernel) t,one]
  · rw [← upper_eval (f:=r56Buyer) (by decide +kernel) t,← upper_eval (f:=r56Helper) (by decide +kernel) t,
      jump_sound 84 (upper r56Buyer) (by decide +kernel) t, jump_sound 12 (upper r56Helper) (by decide +kernel) t,two]
  · unfold eval r56Helper; ring

private abbrev r486Buyer : Chart := (34544511256244258420325294042898,97465495173016559803357848403968)
private abbrev r486Helper : Chart := (40664999426056134425004178,114734125947564703569936384)

theorem r486_contact (t : ℕ) :
    shortcutStep^[72] (eval r486Buyer t)=eval r486Helper t ∧
    shortcutStep^[84] (9*eval r486Buyer t-1)=shortcutStep^[12] (9*eval r486Helper t-1) ∧
    eval r486Helper t=301156498+254803968*(159593273783146635+450283905890997363*t) ∧
    eval r486Helper t<eval r486Buyer t := by
  have price := lt_eval (c:=r486Helper) (b:=r486Buyer) (by decide +kernel) (by decide +kernel) t
  have one : jump 72 r486Buyer=r486Helper := by decide +kernel
  have two : jump 84 (upper r486Buyer)=jump 12 (upper r486Helper) := by decide +kernel
  refine ⟨?_,?_,?_,price⟩
  · rw [jump_sound 72 r486Buyer (by decide +kernel) t,one]
  · rw [← upper_eval (f:=r486Buyer) (by decide +kernel) t,← upper_eval (f:=r486Helper) (by decide +kernel) t,
      jump_sound 84 (upper r486Buyer) (by decide +kernel) t, jump_sound 12 (upper r486Helper) (by decide +kernel) t,two]
  · unfold eval r486Helper; ring

private abbrev l288Buyer : Chart := (1904875361387926490707620544103345938,3193749345829406631636429976501223424)
private abbrev l288Helper : Chart := (6727125612195181844544969377938,11278823517149400619739026292736)

theorem l288_contact (t : ℕ) :
    shortcutStep^[72] (9*eval l288Buyer t-1)=eval l288Helper t ∧
    shortcutStep^[95] (eval l288Buyer t)=shortcutStep^[23] (9*eval l288Helper t-1) ∧
    eval l288Helper t=357017716882+309237645312*(21753902586497721638+36472996377170786403*t) ∧
    eval l288Helper t<eval l288Buyer t := by
  have price := lt_eval (c:=l288Helper) (b:=l288Buyer) (by decide +kernel) (by decide +kernel) t
  have one : jump 72 (upper l288Buyer)=l288Helper := by decide +kernel
  have two : jump 95 l288Buyer=jump 23 (upper l288Helper) := by decide +kernel
  refine ⟨?_,?_,?_,price⟩
  · rw [← upper_eval (f:=l288Buyer) (by decide +kernel) t,jump_sound 72 (upper l288Buyer) (by decide +kernel) t,one]
  · rw [← upper_eval (f:=l288Helper) (by decide +kernel) t,
      jump_sound 95 l288Buyer (by decide +kernel) t, jump_sound 23 (upper l288Helper) (by decide +kernel) t,two]
  · unfold eval l288Helper; ring

private abbrev l222Buyer : Chart := (2867938366948414743051611219558690578,3193749345829406631636429976501223424)
private abbrev l222Helper : Chart := (30384636234318277004603880507538,33836470551448201859217078878208)

theorem l222_contact (t : ℕ) :
    shortcutStep^[72] (9*eval l222Buyer t-1)=eval l222Helper t ∧
    shortcutStep^[95] (eval l222Buyer t)=shortcutStep^[23] (9*eval l222Helper t-1) ∧
    eval l222Helper t=357017716882+309237645312*(98256589050347415563+109418989131512359209*t) ∧
    eval l222Helper t<eval l222Buyer t := by
  have price := lt_eval (c:=l222Helper) (b:=l222Buyer) (by decide +kernel) (by decide +kernel) t
  have one : jump 72 (upper l222Buyer)=l222Helper := by decide +kernel
  have two : jump 95 l222Buyer=jump 23 (upper l222Helper) := by decide +kernel
  refine ⟨?_,?_,?_,price⟩
  · rw [← upper_eval (f:=l222Buyer) (by decide +kernel) t,jump_sound 72 (upper l222Buyer) (by decide +kernel) t,one]
  · rw [← upper_eval (f:=l222Helper) (by decide +kernel) t,
      jump_sound 95 l222Buyer (by decide +kernel) t, jump_sound 23 (upper l222Helper) (by decide +kernel) t,two]
  · unfold eval l222Helper; ring


#print axioms r56_contact
#print axioms r486_contact
#print axioms l288_contact
#print axioms l222_contact
end CollatzConjecture.Row314PhaseEighteenContacts
