import Collatz.Community.Ledger.OriginalTwoSpineDense
namespace CollatzConjecture.OriginalFourArm24
open OriginalDenseLadder (arm)
open OriginalSparseEvenCriterion (gate Keep clock)
open OriginalSparseEvenDonors (covered)
open ThreeHeightSixGateCertificates (Form value endpoint)
open private endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open OriginalEveryH1Clock (buyer)
open OriginalTwoSpineDense (oneIndex oneClock)
open Function
set_option maxRecDepth 25000
set_option maxHeartbeats 5000000
def t (z : ℕ):=1739973+6291456*z
def E (t : ℕ):=(2^(91+162*t)-2)/27
def V (t : ℕ):=3^(88+162*t)
def time (t : ℕ):=96+162*t
def state (v : ℕ):=138494+177147*(v/16777216)
private theorem modular (b e m a : ℕ) (ok : Nat.powMod b e m=a) : b^e%m=a :=
  (Nat.powMod_def b e m).symm.trans ok
private theorem periodic {b e step m a : ℕ} (starting : b^e%m=a) (loop : Nat.powMod b step m=1) (lim : a < m) :
    b^(e+step)%m=a :=by rw [pow_add,Nat.mul_mod,starting,modular _ _ _ _ loop,Nat.mul_one,Nat.mod_eq_of_lt lim]

private theorem initial3 : Nat.powMod 3 281875714 16777216=13116425 :=by decide +kernel
private theorem initial2 : Nat.powMod 2 281875717 729=677 :=by decide +kernel
private theorem initialV (t0 : ℕ) (h : Nat.powMod 3 (88+162*t0) 16777216=13116425) :
    V t0%16777216=13116425 :=modular 3 _ _ _ h
theorem phase (z : ℕ) : V (t z)%16777216=13116425 ∧ 2^(91+162*t z)%729=677 :=by
  induction z with
  | zero=>
    exact ⟨initialV (t 0) initial3,
      modular 2 (91+162*t 0) 729 677 initial2⟩
  | succ z ih=>
    have exp (n : ℕ) : n+162*t (z+1)=(n+162*t z)+1019215872 :=by unfold t;omega
    unfold V at *
    rw [exp 88,exp 91]
    exact ⟨periodic ih.1 (by decide +kernel) (by decide),periodic ih.2 (by decide +kernel) (by decide)⟩
private theorem clear {q : ℕ} (addr : q%27=25) : covered q=false :=by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨s,mem,test⟩:=List.any_eq_true.mp hit
  have e : q%s.buyer.slope=s.buyer.constant :=by simpa using test
  have crib : OriginalSparseEvenDonors.book.all (fun w=>decide (27∣w.buyer.slope ∧ w.buyer.constant%27≠25))=true :=by decide_cbv
  obtain ⟨dvd,no⟩:=of_decide_eq_true (List.all_eq_true.mp crib _ mem)
  apply no;rw [←e,Nat.mod_mod_of_dvd _ dvd,addr]
theorem coordinate (z : ℕ) : 2+27*E (t z)=2^(91+162*t z) ∧ E (t z)%27=25 :=by
  have eq:=Nat.mod_add_div (2^(91+162*t z)) 729
  rw [(phase z).2] at eq
  unfold E;omega

def form (i : ℕ) : Form:=⟨3^i*13116425-1,3^i*16777216⟩
theorem suffix {v i : ℕ} (phase : v%16777216=13116425) (choice : i=0 ∨ i=3 ∨ i=5 ∨ i=7) :
    shortcutStep^[24] (arm i v)=state v :=by
  let w:=v/16777216
  have sum:=Nat.mod_add_div v 16777216
  rw [phase] at sum
  have prec : 2^24∣(form i).slope :=dvd_mul_left _ _
  have eval:=endpoint_value (form i) 24 w prec
  have source : value (form i) w=arm i v :=by
    change 3^i*13116425-1+(3^i*16777216)*w=3^i*v-1
    change 13116425+16777216*w=v at sum
    rw [←sum,Nat.mul_add,←Nat.mul_assoc]
    have p : 0<3^i*13116425 :=Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
    omega
  have result : endpoint (form i) 24=⟨138494,177147⟩ :=by
    rcases choice with rfl|rfl|rfl|rfl <;> decide_cbv
  rw [source,result] at eval
  exact eval

theorem strict (z : ℕ) : let t0:=t z
    Keep (E t0) ∧ covered (E t0)=false ∧ OriginalFixedWalletCensus.Keep (oneIndex t0) ∧
    shortcutStep^[24+time t0] (gate (E t0))=state (V t0) ∧
    shortcutStep^[24+time t0] (9*gate (E t0)-1)=state (V t0) ∧
    shortcutStep^[24+oneClock t0] (value buyer (oneIndex t0))=state (V t0) ∧
    shortcutStep^[24+oneClock t0] (9*value buyer (oneIndex t0)-1)=state (V t0) :=by
  let t0:=t z
  obtain ⟨e,addr⟩:=coordinate z
  change 2+27*E t0=2^(91+162*t0) at e
  have er : 2+27*E t0=2^((83+162*t0)+8)*1 :=by rw [Nat.mul_one];convert e using 2 <;> omega
  have hr : 37+243*oneIndex t0=2^((90+162*t0)+6)*1 :=by rw [Nat.mul_one];convert (OriginalTwoSpineDense.shape t0).2.2 using 2 <;> omega
  obtain ⟨el,eu⟩:=OriginalWholeSpineExit.exits er
  obtain ⟨hl,hu⟩:=OriginalH1PostExit.exits hr
  rw [show 83+162*t0+5=88+162*t0 by omega,Nat.mul_one,show 83+162*t0+13=time t0 by unfold time;omega] at el eu
  rw [show 90+162*t0+3=5+(88+162*t0) by omega,pow_add,Nat.mul_one,
    show 90+162*t0+12=oneClock t0 by unfold OriginalTwoSpineDense.oneClock;omega] at hl hu
  have positive : 0<E t0 :=by change E t0%27=25 at addr;omega
  have highEnough:=OriginalSpineMaskStrict.overpriced positive e (j:=clock _) le_rfl
  have post {x d i : ℕ} (out : shortcutStep^[d] x=arm i (V t0)) (yes : i=0 ∨ i=3 ∨ i=5 ∨ i=7) :
      shortcutStep^[24+d] x=state (V t0) :=by rw [iterate_add_apply,out];exact suffix (phase z).1 yes
  have keep : Keep (E t0) :=Or.inl (by omega)
  refine ⟨keep,clear addr,(OriginalTwoSpineDense.kept t0).2.2,
    post (i:=3) el (by decide),post (i:=0) ?_ (by decide),post (i:=7) ?_ (by decide),post (i:=5) hu (by decide)⟩
  · simpa [OriginalWholeSpinePrice.gate,OriginalSparseEvenCriterion.gate,arm,V] using eu
  · simpa only [arm,V,←Nat.mul_assoc,show 9*3^5=(3:ℕ)^7 by decide] using hl
#print axioms phase
#print axioms suffix
#print axioms strict
end CollatzConjecture.OriginalFourArm24
