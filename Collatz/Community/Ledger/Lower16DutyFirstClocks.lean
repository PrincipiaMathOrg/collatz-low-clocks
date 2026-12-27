import Collatz.Community.Ledger.Lower16DutyCutoff
import Collatz.Community.Ledger.Lower16DutyIsolation
namespace CollatzConjecture.Lower16DutyFirstClocks
open Lower16DutyEndpoints (X b z)
open Lower16DutyContraction (x y)
open Lower16DutyCutoff (k)
open Lower16DutyIsolation (Status bl bu eval)
open Lower16SiblingPaths (B)
open NativeUpperPathAPI (Form upper value)
open OriginalEvenIntervalPrice (actualRate)
set_option exponentiation.threshold 12000
set_option maxRecDepth 50000
set_option maxHeartbeats 18000000
def last (n : ℕ):=10+288*((196609*n-11)/288)
def Fits (t n : ℕ):=actualRate*last n<b t
theorem room (n : ℕ) : n≤last n ∧ 196609*(n-1)≤last n ∧ (0<n → last n<196609*n) :=by unfold last;omega

private theorem shift {f : Form} {c m : ℕ} (st : Status f c m)
    (cy : ∀ n,shortcutStep^[2] (c+4*n)=c+3*n) (t j w : ℕ) (hit : X t=1+2^20*(4^j*w)) :
    eval f (z t) (40+2*j)=c+m*(3^j*w) :=by
  have init:=st t (4^j*w) hit
  change shortcutStep^[f.e+40] (value f (z t))=_ at init
  unfold eval
  rw [show f.e+(40+2*j)=2*j+(f.e+40) by omega,Function.iterate_add_apply,init,
    show m*(4^j*w)=4^j*(m*w) by ring,Lower16DutyContraction.period c cy]
  ring

theorem positions (t j w : ℕ) (hit : X t=1+2^20*(4^j*w)) :
    shortcutStep^[70+2*j] (b t)=x j w ∧ shortcutStep^[70+2*j] (9*b t-1)=y j w :=by
  have l:=shift bl Lower16DutyContraction.steps2 t j w hit
  have u:=shift bu Lower16DutyContraction.steps1 t j w hit
  change shortcutStep^[30+(40+2*j)] (value (upper B) (z t))=_ at u
  rw [NativeUpperPathAPI.upper_value (by decide : 0<B.a)] at u
  rw [show 70+2*j=30+(40+2*j) by omega]
  exact ⟨l,u⟩

private theorem unroll (n i : ℕ) : n≤2^i*(shortcutStep^[i] n) :=by
  induction i generalizing n with
  | zero => simp
  | succ j ih =>
    have step : n≤2*shortcutStep n :=by
      unfold shortcutStep
      split_ifs with q
      · obtain ⟨w,hw⟩:=q;omega
      · omega
    calc
      n ≤ 2*shortcutStep n :=step
      _ ≤ 2*(2^j*(shortcutStep^[j] (shortcutStep n))) :=Nat.mul_le_mul_left 2 (ih _)
      _ = _ :=by rw [Function.iterate_succ_apply,pow_succ];ring

theorem before70 (t n i : ℕ) (above : b t≤n) (early : i≤70) : ¬Fits t (shortcutStep^[i] n) :=by
  have mul : 2^i≤actualRate :=
    (Nat.pow_le_pow_right (by decide) early).trans (by decide +kernel : 2^70≤actualRate)
  exact Nat.not_lt_of_ge (above.trans ((unroll n i).trans (Nat.mul_le_mul mul (room _).1)))

private theorem phase {t w j : ℕ} (original : X t=1+2^20*(4^k*w)) (pos : 0<w) (early : j≤5114) :
    ∃ a,0<a ∧ X t=1+2^20*(4^j*(2*a)) :=by
  let e:=5114-j
  have eq : k=j+(e+1) :=by unfold k;dsimp [e];omega
  refine ⟨2*(4^e*w),by positivity,?_⟩
  rw [original,eq,pow_add,pow_succ]
  ring

private theorem odd_upper (j a : ℕ) : y j (2*a) ≤ shortcutStep (y j (2*a)) :=by
  have form : y j (2*a)=1+2*(3^14*(3^j*a)) :=by unfold y;ring
  rw [form];unfold shortcutStep
  rw [if_neg (by rintro ⟨z,h⟩;omega)];omega

theorem upper_first {t w : ℕ} (hit : X t=1+2^20*(4^k*w)) (pos : 0<w) :
    Fits t (shortcutStep^[10300] (9*b t-1)) ∧ ∀ i<10300,¬Fits t (shortcutStep^[i] (9*b t-1)) :=by
  constructor
  · have pt:=(positions t k w hit).2
    change shortcutStep^[10300] (9*b t-1)=_ at pt
    have positive : 0<y k w :=by unfold y;omega
    rw [pt];unfold Fits
    exact (Nat.mul_le_mul_left _ ((room _).2.2 positive).le).trans_lt
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_max_right (x k w) (y k w)))).trans_lt
        (Lower16DutyCutoff.exact_buy t w pos hit))
  intro i early
  by_cases small : i≤70
  · apply before70 t _ _ _ small
    have bp:=Lower16DutyEndpoints.large t;omega
  let j:=(i-70)/2
  have limit : j≤5114 :=by dsimp [j];omega
  obtain ⟨a,wp,form⟩:=phase hit pos limit
  have pt:=(positions t j (2*a) form).2
  have old:=Lower16DutyCutoff.exact_miss j t (2*a) limit (by omega) form
  have e : i=70+2*j ∨ i=1+(70+2*j) :=by dsimp [j];omega
  rcases e with ei|ei
  · rw [ei,pt];exact Nat.not_lt_of_ge (old.trans (Nat.mul_le_mul_left _ (room _).2.1))
  · rw [ei,Function.iterate_add_apply,pt]
    change ¬actualRate*last (shortcutStep (y j (2*a)))<b t
    have l:=odd_upper j a
    exact Nat.not_lt_of_ge (old.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 196609 (Nat.sub_le_sub_right l 1)).trans (room _).2.1)))
private theorem decline {A C j J : ℕ} (bound : A*4^J ≤ C*3^J) (le : j≤J) : A*4^j≤C*3^j :=by
  let e:=J-j
  have add : j+e=J :=by dsimp [e];omega
  apply Nat.le_of_mul_le_mul_right ?_ (by positivity : 0<3^e)
  calc
    _ ≤ (A*4^j)*4^e :=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = A*4^J :=by rw [←add,pow_add];ring
    _ ≤ C*3^J :=bound
    _ = _ :=by rw [←add,pow_add];ring

private theorem limit (t j a C : ℕ) (pos : 0<a) (hit : X t=1+2^20*(4^j*(2*a)))
    (slope : 1329*(1+2^21)*4^j≤actualRate*196609*C*3^j) :
    b t≤(actualRate*196609*C*3^j)*a :=by
  have positive : 0<4^j*a :=Nat.mul_pos (by positivity) pos
  calc
    b t ≤ 1329*X t :=(Lower16DutyCutoff.range t).2
    _ ≤ (1329*(1+2^21)*4^j)*a :=by
      rw [hit,show 2^20*(4^j*(2*a))=2^21*(4^j*a) by ring,
        show (1329*(1+2^21)*4^j)*a=1329*((1+2^21)*(4^j*a)) by ring]
      omega
    _ ≤ _ :=Nat.mul_le_mul_right _ slope

private theorem half (j a : ℕ) : shortcutStep (x j (2*a))=1+3^12*(3^j*a) :=by
  have form : x j (2*a)=2*(1+3^12*(3^j*a)) :=by unfold x;ring
  rw [form];unfold shortcutStep
  rw [if_pos (by exact ⟨1+3^12*(3^j*a),by ring⟩)]
  omega

private theorem lowEven : 1329*(1+2^21)*4^5105≤actualRate*196609*(2*3^12)*3^5105 :=by decide +kernel
private theorem lowOdd : 1329*(1+2^21)*4^5104≤actualRate*196609*3^12*3^5104 :=by decide +kernel
private theorem lowBuy : actualRate*196609*(3^12+1)*3^5105 < 1328*2^21*4^5105 :=by decide +kernel

theorem lower_first {t w : ℕ} (hit : X t=1+2^20*(4^k*w)) (pos : 0<w) :
    Fits t (shortcutStep^[10281] (b t)) ∧ ∀ i<10281,¬Fits t (shortcutStep^[i] (b t)) :=by
  constructor
  · obtain ⟨a,wp,form⟩:=phase (j:=5105) hit pos (by decide)
    have pp:=(positions t 5105 (2*a) form).1
    rw [show 10281=1+(70+2*5105) by decide,Function.iterate_add_apply,pp]
    change actualRate*last (shortcutStep (x 5105 (2*a)))<b t
    rw [half]
    have big : 1≤3^5105*a :=Nat.mul_pos (by positivity) wp
    calc
      _ ≤ actualRate*(196609*(1+3^12*(3^5105*a))) :=
        Nat.mul_le_mul_left _ ((room _).2.2 (by omega)).le
      _ ≤ actualRate*(196609*((3^12+1)*(3^5105*a))) :=by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul,Nat.one_mul]
        omega
      _ = (actualRate*196609*(3^12+1)*3^5105)*a :=by ring
      _ < (1328*2^21*4^5105)*a :=Nat.mul_lt_mul_of_pos_right lowBuy wp
      _ ≤ 1328*X t :=by rw [form];ring_nf;omega
      _ ≤ b t :=(Lower16DutyCutoff.range t).1
  intro i early
  by_cases first : i≤70
  · exact before70 t _ _ le_rfl first
  let j:=(i-70)/2
  have cut : j≤5105 :=by dsimp [j];omega
  obtain ⟨a,wp,form⟩:=phase hit pos (by omega : j≤5114)
  have pt:=(positions t j (2*a) form).1
  have e : i=70+2*j ∨ i=1+(70+2*j) :=by dsimp [j];omega
  rcases e with ei|ei
  · rw [ei,pt]
    apply Nat.not_lt_of_ge
    have small:=limit _ _ _ _ wp form (decline lowEven cut)
    calc
      b t ≤ _ :=small
      _ = actualRate*(196609*(2*(3^12*(3^j*a)))) :=by ring
      _ ≤ actualRate*(196609*(x j (2*a)-1)) :=by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        have form' : x j (2*a)=2+2*(3^12*(3^j*a)) :=by unfold x;ring
        rw [form'];omega
      _ ≤ _ :=Nat.mul_le_mul_left _ (room _).2.1
  · have small:=limit _ _ _ _ wp form (decline lowOdd (by omega : j≤5104))
    rw [ei,Function.iterate_add_apply,pt]
    change ¬actualRate*last (shortcutStep (x j (2*a)))<b t
    rw [half]
    apply Nat.not_lt_of_ge
    calc
      b t ≤ _ :=small
      _ = actualRate*(196609*((1+3^12*(3^j*a))-1)) :=by rw [Nat.add_sub_cancel_left];ring
      _ ≤ _ :=Nat.mul_le_mul_left _ (room _).2.1
#print axioms lower_first

#print axioms upper_first
end CollatzConjecture.Lower16DutyFirstClocks
