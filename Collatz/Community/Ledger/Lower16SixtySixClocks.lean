import Collatz.Community.Ledger.Lower16SixtySixPositions
namespace CollatzConjecture.Lower16SixtySixClocks
open Lower16DutyEndpoints (X b)
open Lower16SixtySixPositions (x y positions)
open OriginalEvenIntervalPrice (actualRate)
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 16000
set_option maxRecDepth 20000
def k : ℕ :=5096
def last (n : ℕ):=10+288*((196609*n-11)/288)
def Fits (t n : ℕ):=actualRate*last n<b t
theorem room (n : ℕ) : n≤last n ∧ 196609*(n-1)≤last n ∧ (0<n → last n<196609*n) :=by unfold last;omega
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

theorem before125 (t n i : ℕ) (above : b t≤n) (early : i≤125) : ¬Fits t (shortcutStep^[i] n) :=by
  have mul : 2^i≤actualRate :=
    (Nat.pow_le_pow_right (by decide) early).trans (by decide +kernel : 2^125≤actualRate)
  exact Nat.not_lt_of_ge (above.trans ((unroll n i).trans (Nat.mul_le_mul mul (room _).1)))

private theorem phase {t w j : ℕ} (original : X t=66+2^75*(4^k*w)) (pos : 0<w) (early : j≤5095) :
    ∃ a,0<a ∧ X t=66+2^75*(4^j*(2*a)) :=by
  let e:=5095-j
  have eq : k=j+(e+1) :=by unfold k;dsimp [e];omega
  refine ⟨2*(4^e*w),by positivity,?_⟩
  rw [original,eq,pow_add,pow_succ]
  ring

private theorem odd_upper (j a : ℕ) : y j (2*a) ≤ shortcutStep (y j (2*a)) :=by
  have form : y j (2*a)=1+2*(3^41*(3^j*a)) :=by unfold y;ring
  rw [form];unfold shortcutStep
  rw [if_neg (by rintro ⟨z,h⟩;omega)];omega

private theorem decline {A C j J : ℕ} (bound : A*4^J ≤ C*3^J) (le : j≤J) : A*4^j≤C*3^j :=by
  let e:=J-j
  have add : j+e=J :=by dsimp [e];omega
  apply Nat.le_of_mul_le_mul_right ?_ (by positivity : 0<3^e)
  calc
    _ ≤ (A*4^j)*4^e :=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
    _ = A*4^J :=by rw [←add,pow_add];ring
    _ ≤ C*3^J :=bound
    _ = _ :=by rw [←add,pow_add];ring

private theorem limit (t j a C : ℕ) (pos : 0<a) (hit : X t=66+2^75*(4^j*(2*a)))
    (slope : 1329*(66+2^76)*4^j≤actualRate*196609*C*3^j) :
    b t≤(actualRate*196609*C*3^j)*a :=by
  have positive : 0<4^j*a :=Nat.mul_pos (by positivity) pos
  calc
    b t ≤ 1329*X t :=(Lower16DutyCutoff.range t).2
    _ ≤ (1329*(66+2^76)*4^j)*a :=by
      rw [hit,show 2^75*(4^j*(2*a))=2^76*(4^j*a) by ring,
        show (1329*(66+2^76)*4^j)*a=1329*((66+2^76)*(4^j*a)) by ring]
      omega
    _ ≤ _ :=Nat.mul_le_mul_right _ slope

private theorem half (j a : ℕ) : shortcutStep (x j (2*a))=1+3^44*(3^j*a) :=by
  have form : x j (2*a)=2*(1+3^44*(3^j*a)) :=by unfold x;ring
  rw [form];unfold shortcutStep
  rw [if_pos (by exact ⟨1+3^44*(3^j*a),by ring⟩)]
  omega

private theorem lowEven : 1329*(66+2^76)*4^5095≤actualRate*196609*(2*3^44)*3^5095 :=by decide +kernel
private theorem lowOdd : 1329*(66+2^76)*4^5094≤actualRate*196609*3^44*3^5094 :=by decide +kernel
private theorem lowBuy : actualRate*196609*(3^44+1)*3^5095 < 1328*2^76*4^5095 :=by decide +kernel

theorem lower_first {t w : ℕ} (hit : X t=66+2^75*(4^k*w)) (pos : 0<w) :
    Fits t (shortcutStep^[10316] (b t)) ∧ ∀ i<10316,¬Fits t (shortcutStep^[i] (b t)) :=by
  constructor
  · obtain ⟨a,wp,form⟩:=phase (j:=5095) hit pos (by decide)
    have pp:=(positions t 5095 (2*a) form).1
    rw [show 10316=1+(125+2*5095) by decide,Function.iterate_add_apply,pp]
    change actualRate*last (shortcutStep (x 5095 (2*a)))<b t
    rw [half]
    have big : 1≤3^5095*a :=Nat.mul_pos (by positivity) wp
    calc
      _ ≤ actualRate*(196609*(1+3^44*(3^5095*a))) :=
        Nat.mul_le_mul_left _ ((room _).2.2 (by omega)).le
      _ ≤ actualRate*(196609*((3^44+1)*(3^5095*a))) :=by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        rw [Nat.add_mul,Nat.one_mul]
        omega
      _ = (actualRate*196609*(3^44+1)*3^5095)*a :=by ring
      _ < (1328*2^76*4^5095)*a :=Nat.mul_lt_mul_of_pos_right lowBuy wp
      _ ≤ 1328*X t :=by rw [form];ring_nf;omega
      _ ≤ b t :=(Lower16DutyCutoff.range t).1
  intro i early
  by_cases first : i≤125
  · exact before125 t _ _ le_rfl first
  let j:=(i-125)/2
  have cut : j≤5095 :=by dsimp [j];omega
  obtain ⟨a,wp,form⟩:=phase hit pos (by omega : j≤5095)
  have pt:=(positions t j (2*a) form).1
  have e : i=125+2*j ∨ i=1+(125+2*j) :=by dsimp [j];omega
  rcases e with ei|ei
  · rw [ei,pt]
    apply Nat.not_lt_of_ge
    have small:=limit _ _ _ _ wp form (decline lowEven cut)
    calc
      b t ≤ _ :=small
      _ = actualRate*(196609*(2*(3^44*(3^j*a)))) :=by ring
      _ ≤ actualRate*(196609*(x j (2*a)-1)) :=by
        apply Nat.mul_le_mul_left
        apply Nat.mul_le_mul_left
        have form' : x j (2*a)=2+2*(3^44*(3^j*a)) :=by unfold x;ring
        rw [form'];omega
      _ ≤ _ :=Nat.mul_le_mul_left _ (room _).2.1
  · have small:=limit _ _ _ _ wp form (decline lowOdd (by omega : j≤5094))
    rw [ei,Function.iterate_add_apply,pt]
    change ¬actualRate*last (shortcutStep (x j (2*a)))<b t
    rw [half]
    apply Nat.not_lt_of_ge
    calc
      b t ≤ _ :=small
      _ = actualRate*(196609*((1+3^44*(3^j*a))-1)) :=by rw [Nat.add_sub_cancel_left];ring
      _ ≤ _ :=Nat.mul_le_mul_left _ (room _).2.1
private theorem upEven : 1329*(66+2^76)*4^5085≤actualRate*196609*(2*3^41)*3^5085 :=by decide +kernel
private theorem upBuy : actualRate*196609*(2*3^41+1)*3^5086 < 1328*2^76*4^5086 :=by decide +kernel
theorem upper_first {t w : ℕ} (hit : X t=66+2^75*(4^k*w)) (pos : 0<w) :
    Fits t (shortcutStep^[10297] (9*b t-1)) ∧ ∀ i<10297,¬Fits t (shortcutStep^[i] (9*b t-1)) :=by
  constructor
  · obtain ⟨a,wp,form⟩:=phase (j:=5086) hit pos (by decide)
    have pt:=(positions t 5086 (2*a) form).2
    change shortcutStep^[10297] _=_ at pt
    rw [pt];unfold Fits
    have big : 1≤3^5086*a :=Nat.mul_pos (by positivity) wp
    have size : y 5086 (2*a)=1+(2*3^41)*(3^5086*a) :=by unfold y;ring
    calc
      _ ≤ actualRate*(196609*(1+(2*3^41)*(3^5086*a))) :=by
        rw [←size];apply Nat.mul_le_mul_left;exact ((room _).2.2 (by unfold y;omega)).le
      _ ≤ actualRate*(196609*((2*3^41+1)*(3^5086*a))) :=by
        apply Nat.mul_le_mul_left;apply Nat.mul_le_mul_left;rw [Nat.add_mul,Nat.one_mul];omega
      _ = (actualRate*196609*(2*3^41+1)*3^5086)*a :=by ring
      _ < (1328*2^76*4^5086)*a :=Nat.mul_lt_mul_of_pos_right upBuy wp
      _ ≤ 1328*X t :=by rw [form];ring_nf;omega
      _ ≤ b t :=(Lower16DutyCutoff.range t).1
  intro i early
  by_cases pre : i≤125
  · apply before125 t _ _ _ pre;have:=Lower16DutyEndpoints.large t;omega
  let j:=(i-125)/2
  have cut : j≤5085 :=by dsimp [j];omega
  obtain ⟨a,wp,form⟩:=phase hit pos (by omega : j≤5095)
  have pt:=(positions t j (2*a) form).2
  have lim:=limit _ _ _ _ wp form (decline upEven cut)
  have fail : b t≤actualRate*(196609*(y j (2*a)-1)) :=by
    rw [show y j (2*a)-1=(2*3^41)*(3^j*a) by unfold y;rw [Nat.add_sub_cancel_left];ring]
    exact lim.trans_eq (by ring)
  have e : i=125+2*j ∨ i=1+(125+2*j) :=by dsimp [j];omega
  rcases e with ei|ei
  · rw [ei,pt];exact Nat.not_lt_of_ge (fail.trans (Nat.mul_le_mul_left _ (room _).2.1))
  · rw [ei,Function.iterate_add_apply,pt]
    change ¬actualRate*last (shortcutStep (y j (2*a)))<b t
    have le:=Nat.sub_le_sub_right (odd_upper j a) 1
    exact Nat.not_lt_of_ge (fail.trans (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left 196609 le).trans (room _).2.1)))
#print axioms lower_first
#print axioms upper_first
end CollatzConjecture.Lower16SixtySixClocks
