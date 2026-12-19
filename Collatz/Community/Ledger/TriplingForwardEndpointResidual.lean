import Collatz.Community.Ledger.OneFamilyReduction
import Collatz.Community.Ledger.TriplingResidualFirstPassage
import Collatz.Community.Ledger.TriplingFixedHeightSparse
import Collatz.Community.Ledger.TriplingLowerFirstReturnThreshold
import Collatz.Community.Ledger.TriplingJoint224225Sparse

/-! Independent Lean verification of the three conclusions of the original
two-arm residual (Principia n-4a0d260295, @edwinhou). The density proof
reuses the established finite parity-period estimates. The cofinal witness
is constructed independently as described in n-623a1fc064. -/
namespace CollatzConjecture.TriplingForwardEndpointResidual

open Function TriplingOneFamilySparseRequests
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open private solve_mul from Collatz.Community.Ledger.TriplingFixedHeightSparse
open private odd_then_reserve reserve_growth from Collatz.Community.Ledger.TriplingFixedHeightSparse
open private reverse_run_order from Collatz.Community.Ledger.TriplingLowerFirstReturnThreshold

def wordTest (x : ℕ) : Prop :=
  ∃ D ≤ (x+1).log2, 3^(2*D+35) ∣ 2^D*x+1

def forwardTest (B x : ℕ) : Prop :=
  ∃ i ≤ B.log2+1, 0 < shortcutStep^[i] x ∧ 196609 * shortcutStep^[i] x ≤ B

private theorem drops_of_iterate {n f x i : ℕ} (hi : i ≤ f)
    (pos : 0 < shortcutStep^[i] x) (lt : shortcutStep^[i] x < n) :
    drops n f x = true := by
  induction i generalizing f x with
  | zero =>
    have px : 0 < x := pos
    have lx : x < n := lt
    cases f <;> simp [drops,px,lx]
  | succ i ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [Function.iterate_succ_apply] at pos lt
      simp only [drops, Bool.or_eq_true]
      exact Or.inr (ih (by omega) pos lt)

private theorem q_bounds (q : ℕ) (hq : 8 ≤ q) :
    4*q+6 ≤ 3^(q-2) ∧ 3^(q-2)+2*q+11 < 3^(q-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hq
  have e (i : ℕ) : 3^(8+i-2) = 3^(6+i) := by congr 1; omega
  have e' (i : ℕ) : 3^(8+i-1) = 3^(7+i) := by congr 1; omega
  rw [e,e']
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 6+(j+1)=6+j+1 by omega,show 7+(j+1)=7+j+1 by omega,pow_succ,pow_succ]
    omega

private theorem inverse_exponent_growth (n : ℕ) : n+5<3^(2*n+34) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have step : 3^(2*(n+1)+34)=9*3^(2*n+34) := by
      rw [show 2*(n+1)+34=2*n+34+2 by omega,pow_add]
      ring
    rw [step]
    omega

private theorem noWord_of_congruence {q x : ℕ} (hq : 8 ≤ q)
    (hm : x ≡ 32 [MOD 3^q]) (size : (x+1).log2+5 < 3^(q-1)) :
    ¬wordTest x := by
  rintro ⟨D,hD,legal⟩
  let r := min q (2*D+35)
  have rp : 0<r := lt_min (by omega) (by omega)
  have hsmall := (Nat.pow_dvd_pow 3 (min_le_right q (2*D+35))).trans legal
  have modr := hm.of_dvd (Nat.pow_dvd_pow 3 (min_le_left q (2*D+35)))
  have carry := ((modr.mul_left (2^D)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hsmall)
  have div : 3^r ∣ 2^(D+5)+1 := by
    simpa only [pow_add,show (2:ℕ)^5=32 by decide] using Nat.modEq_zero_iff_dvd.mp carry
  have ord := (reverse_run_order rp div).2
  have least := Nat.le_of_dvd (show 0<D+5 by omega) ord
  by_cases he : q ≤ 2*D+35
  · have eq : r=q := min_eq_left he
    rw [eq] at least
    omega
  · have eq : r=2*D+35 := min_eq_right (by omega)
    rw [eq,show 2*D+35-1=2*D+34 by omega] at least
    exact (not_lt_of_ge least) (inverse_exponent_growth D)

private theorem construct (q : ℕ) (hq : 8 ≤ q) :
    ∃ k, q < k ∧ ¬forwardTest (10+144*k) (9*(10+144*k)-1) ∧
      ¬wordTest (6*(10+144*k)-1) := by
  let M := 3^(q-2)
  let p := 3^(q+2)
  obtain ⟨grow, address⟩ := q_bounds q hq
  have Mbound : 4*q+6 ≤ M := grow
  have pp : 0<p := by dsimp [p]; positivity
  obtain ⟨a,ma⟩ := solve_mul ((by decide : Nat.Coprime 2 3).pow (M+5) (q+2)) 301
  let w := a%p
  have wp : 0<w := by
    by_contra! h
    have hw : w=0 := by omega
    have hz : (2^(M+5)*w) ≡ 301 [MOD p] :=
      ((Nat.mod_modEq a p).mul_left (2^(M+5))).trans ma
    rw [hw,mul_zero] at hz
    have pbig : 301<p := (by decide : 301<3^6).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 6≤q+2))
    have impossible := Eq.symm (show 0%p=301%p from hz)
    rw [Nat.mod_eq_of_lt pbig,Nat.zero_mod] at impossible
    omega
  have wlt : w<p := Nat.mod_lt _ pp
  let t := 2^M*w
  have target : 32*t ≡ 301 [MOD p] := by
    have hz : (2^(M+5)*w) ≡ 301 [MOD p] :=
      ((Nat.mod_modEq a p).mul_left (2^(M+5))).trans ma
    simpa [t,pow_add,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc] using hz
  have tlo : 2^M ≤ t := Nat.le_mul_of_pos_right _ wp
  have t17 : t ≡ 17 [MOD 243] := by
    have h := target.of_dvd (show 243∣p from Nat.pow_dvd_pow 3 (by omega : 5≤q+2))
    have h' : 32*t ≡ 32*17 [MOD 243] := h.trans (by decide)
    exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 243 32 = 1) h'
  have large : 17+243*(q+1) ≤ t := by
    have h := (Nat.pow_le_pow_right (by decide : 0<2) Mbound).trans tlo
    have hq' : 17+243*(q+1) ≤ 2^(4*q+6) := by
      have diff : 4*(q-1)+10=4*q+6 := by omega
      have aux' (n : ℕ) : 17+243*(n+2) ≤ 2^(4*n+10) := by
        induction n with
        | zero => decide
        | succ n ih =>
          have step : 2^(4*(n+1)+10)=16*2^(4*n+10) := by
            rw [show 4*(n+1)+10=(4*n+10)+4 by omega,pow_add]
            ring
          rw [step]
          omega
      simpa only [diff,show q-1+2=q+1 by omega] using aux' (q-1)
    exact hq'.trans h
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' (show 17≤t by omega)).mp t17.symm
  have tform : t=17+243*k := by omega
  let B := 10+144*k
  let U := 6*B-1
  have bform : 27*B+2=16*t := by dsimp [B]; omega
  have uform : 9*U+13=32*t := by dsimp [B,U]; omega
  have Bpos : 0<B := by dsimp [B]; omega
  have Bt : B<t := by omega
  have wt : w<2^(2*q+4) := wlt.trans_le (by
    dsimp [p]
    rw [show 2*q+4=2*(q+2) by omega,pow_mul]
    exact Nat.pow_le_pow_left (by decide) _)
  have tcap : t<2^(M+2*q+4) := by
    dsimp only [t]
    rw [show M+2*q+4=M+(2*q+4) by omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_left wt (by positivity)
  have log_lt {x e : ℕ} (pos : 0<x) (hx : x<2^e) : x.log2<e := by
    by_contra! h
    exact (not_le_of_gt hx) ((Nat.pow_le_pow_right (by decide) h).trans
      ((Nat.log2_eq_iff (by omega : x≠0)).mp (rfl : x.log2=x.log2)).1)
  have cB : B.log2+1≤M+2*q+4 := by have := log_lt Bpos (Bt.trans tcap); omega
  have cu : (U+1).log2+5<3^(q-1) := by
    have um : U+1<4*t := by omega
    have cap : U+1<2^(M+2*q+6) := by
      have h := Nat.mul_lt_mul_of_pos_left tcap (by decide : 0<4)
      have exp : 4*2^(M+2*q+4)=2^(M+2*q+6) := by
        have he : M+2*q+6=2+(M+2*q+4) := by omega
        calc
          _ = 2^2*2^(M+2*q+4) := rfl
          _ = _ := (pow_add 2 2 (M+2*q+4)).symm.trans (congrArg (2^·) he.symm)
      exact um.trans (exp ▸ h)
    have hlog := log_lt (by omega) cap
    exact lt_of_le_of_lt (by omega : (U+1).log2+5≤M+2*q+11) address
  have congrU : U ≡ 32 [MOD 3^q] := by
    have h : 9*U+13 ≡ 9*32+13 [MOD 9*3^q] := by
      rw [uform,show 9*32+13=301 by decide,show 9*3^q=p by
        dsimp [p];rw [pow_add];ring]
      exact target
    have diff : 9*U ≡ 9*32 [MOD 9*3^q] :=
      Nat.ModEq.add_right_cancel' 13 h
    change (9*U)%(9*3^q)=(9*32)%(9*3^q) at diff
    rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at diff
    show U%3^q=32%3^q
    omega
  have nof : ¬forwardTest B (9*B-1) := by
    let f := 2*q+2
    have enough : 2^(f+1) * 2^M ≤ 3^M := by
      rw [←pow_add,Nat.add_comm]
      apply reserve_growth
      dsimp [f]
      omega
    have reserve : 2^f*B ≤ 3^(M+2)*w-1 := by
      have h := Nat.mul_le_mul_right w enough
      have left : 2^(f+1)*2^M*w=2*(2^f*t) := by
        rw [pow_succ]; dsimp [t]; ring
      rw [left] at h
      have y : 2^f*B≤2^f*t := Nat.mul_le_mul_left _ Bt.le
      have pbt : 0<2^f*t := by positivity
      have more := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<3) (show M≤M+2 by omega))
      omega
    have xy : 2^(M+2)*w=4*t := by dsimp [t]; rw [pow_add]; ring
    have e₁ : shortcutStep (9*B-1) = 134+1944*k := by
      have r : 9*B-1=89+1296*k := by dsimp [B]; omega
      rw [r,shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    have e₂ : shortcutStep (134+1944*k)=2^(M+2)*w-1 := by
      rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega),xy]
      omega
    have base := odd_then_reserve B (M+2) f w wp (by rw [xy]; omega) reserve
    have clear : drops B ((f+(M+2))+2) (9*B-1) = false := by
      simp only [drops,e₁,e₂,
        show ¬9*B-1<B by omega,show ¬134+1944*k<B by dsimp [B]; omega,
        and_false,decide_false,Bool.false_or]
      exact base
    rintro ⟨i,hi,pos,cost⟩
    have yes := drops_of_iterate (show i≤f+(M+2)+2 by dsimp [f];omega)
      pos (show shortcutStep^[i] (9*B-1)<B by omega)
    rw [clear] at yes
    contradiction
  exact ⟨k,by omega,nof,noWord_of_congruence hq congrU cu⟩

private theorem cofinal_exact (N : ℕ) :
    ∃ k>N, let B := 10+144*k
      ¬ ((forwardTest B B ∨ wordTest B) ∧
         (forwardTest B (9*B-1) ∨ wordTest (6*B-1))) := by
  obtain ⟨k,large,nof,noword⟩ := construct (max N 8) (le_max_right ..)
  exact ⟨k,lt_of_le_of_lt (le_max_left ..) large,fun h => h.2.elim nof noword⟩

open Function

private theorem odd_tower (h q : ℕ) (hq : 0<q) :
    shortcutStep^[h] (2^h*q-1)=3^h*q-1 := by
  induction h generalizing q with
  | zero => simp
  | succ h ih =>
    have step : shortcutStep (2^(h+1)*q-1)=2^h*(3*q)-1 := by
      have eq : 2^(h+1)*q=2*(2^h*q) := by rw [pow_succ]; ring
      have p : 0<2^h*q := by positivity
      rw [eq,shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
      have eq' : 2^h*(3*q)=3*(2^h*q) := by ring
      rw [eq']
      omega
    rw [Function.iterate_succ_apply,step,ih _ (by omega),pow_succ,Nat.mul_assoc]

private theorem even_tower (d u : ℕ) : shortcutStep^[d] (2^d*u)=u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    have eq : 2^(d+1)*u=2*(2^d*u) := by rw [pow_succ]; ring
    rw [eq,shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
    simpa using ih

private theorem price_factor (d : ℕ) : 7*196609*2^d*2^(2*d+35)<3^(2*d+35) := by
  induction d with
  | zero => decide
  | succ d ih =>
    have lhs : 7*196609*2^(d+1)*2^(2*(d+1)+35) =
        8*(7*196609*2^d*2^(2*d+35)) := by
      rw [show 2*(d+1)+35=(2*d+35)+2 by omega,pow_succ (2:ℕ) d,pow_add 2]
      ring
    have rhs : 3^(2*(d+1)+35)=9*3^(2*d+35) := by
      rw [show 2*(d+1)+35=(2*d+35)+2 by omega,pow_add]
      ring
    rw [lhs,rhs]
    have h := Nat.mul_lt_mul_of_pos_left ih (by decide : 0<8)
    omega

private theorem reaches_arm {B x : ℕ} (limit : x+1≤6*B) (yes : wordTest x) :
    ∃ y i, 0<y ∧ 196609*y≤B ∧ shortcutStep^[i] y=x := by
  obtain ⟨d,_,q,hq⟩ := yes
  let h := 2*d+35
  have eq : 2^d*x+1=3^h*q := hq
  have qp : 0<q := by
    by_contra! nq
    rw [show q=0 by omega,mul_zero] at eq
    omega
  let y := 2^h*q-1
  have hp : 2^1 ≤ 2^h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by dsimp [h]; omega : 1 ≤ h)
  norm_num at hp
  have yp : 0<y := by
    dsimp [y]
    exact Nat.sub_pos_of_lt (by have := Nat.le_mul_of_pos_right (2^h) qp; omega)
  have cap : 7*196609*2^d*2^h<3^h := price_factor d
  have cap' := Nat.mul_lt_mul_of_pos_right cap qp
  have ten : 2^d*x+1≤2^d*(6*B) := calc
    _ ≤ 2^d*x+2^d := Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity : 0 < (2:ℕ)^d)) _
    _ = 2^d*(x+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ limit
  have cancel : 2^d*(7*196609*(2^h*q)) < 2^d*(6*B) := by
    have e : 2^d*(7*196609*(2^h*q))=(7*196609*2^d*2^h)*q := by ring
    rw [e]
    apply cap'.trans_le
    rw [←eq]
    exact ten
  have strict := Nat.lt_of_mul_lt_mul_left cancel
  refine ⟨y,d+h,yp,?_,?_⟩
  · have ly := Nat.mul_le_mul_left 196609 (Nat.sub_le (2^h*q) 1)
    omega
  · rw [Function.iterate_add_apply,show y=2^h*q-1 by rfl,odd_tower h q qp,←eq]
    simpa using even_tower d x

theorem lowerWord_sound (k : ℕ) (ok : wordTest (10+144*k)) :
    ∃ y i, 0<y ∧ 196609*y≤10+144*k ∧ shortcutStep^[i] y=10+144*k :=
  reaches_arm (by omega) ok

theorem upperWord_sound (k : ℕ) (ok : wordTest (6*(10+144*k)-1)) :
    ∃ y i, 0<y ∧ 196609*y≤10+144*k ∧ shortcutStep^[i] y=9*(10+144*k)-1 := by
  obtain ⟨y,i,pos,price,eq⟩ := reaches_arm (B := 10+144*k) (by omega) ok
  refine ⟨y,i+1,pos,price,?_⟩
  rw [Function.iterate_succ_apply',eq,shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

open Function TriplingDensity
open TriplingIntervalParityDensity TriplingAffineStrongDensity


def timedBad (C : ℕ) : Set ℕ :=
  {x | ∀ i, 2^(i+4) ≤ x → x ≤ C * shortcutStep^[i] x}

theorem timedBad_zeroDensity (C : ℕ) : ZeroDensity (timedBad C) := by
  apply zeroDensity_of_periodic_covers
  intro d
  have pos : (0:ℚ)<(2*d+1:ℕ) := by positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show (0:ℚ)<1/(2*d+1:ℕ) by positivity) (by norm_num : (243/256:ℚ)<1)
  let j := k+5*C
  have frac : ((bad j).card:ℚ)/2^(5*j)<1/(2*d+1:ℕ) :=
    (fraction_bound j).trans_lt ((pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤243/256)
      (by norm_num) (by dsimp [j];omega : k≤ j)).trans_lt hk)
  have bound := (div_lt_div_iff₀ (by positivity) pos).mp frac
  let m := 2^(5*j)
  refine ⟨m,max ((C+1)*m*m*m) (2^(5*j+4)),bad j,by dsimp [m];positivity,?_,?_⟩
  · dsimp [m]
    exact_mod_cast (show (2*d+1:ℕ)*((bad j).card:ℚ)≤(2:ℚ)^(5*j) by
      push_cast at bound ⊢; linarith only [bound])
  · intro n large none
    by_contra hn
    exact (not_lt_of_ge (none (5*j) ((le_max_right ..).trans large)))
      (strongDescent C (by dsimp [j];omega : 5*C≤ j) hn ((le_max_left ..).trans large))

private theorem iter_pos (i x : ℕ) (hx : 0<x) : 0<shortcutStep^[i] x := by
  induction i generalizing x with
  | zero => exact hx
  | succ i ih =>
      rw [Function.iterate_succ_apply]
      apply ih
      unfold shortcutStep
      split
      · rename_i h
        have := Nat.even_iff.mp h
        omega
      · omega

private theorem forward_of_not_timedBad {B x : ℕ} (hB : 0<B) (hx : 0<x)
    (bound : x≤9*B) (ok : x∉timedBad (9*196609)) : forwardTest B x := by
  have hm : ¬ ∀ i, 2^(i+4)≤x → x≤(9*196609)*shortcutStep^[i] x := ok
  push Not at hm
  obtain ⟨i,pow,cost⟩ := hm
  rw [pow_add] at pow
  norm_num at pow
  have small : 2^i≤B := by omega
  have clock : i≤B.log2 := by
    by_contra! h
    have big := Nat.pow_le_pow_right (by decide : 0<2) (show B.log2 + 1 ≤ i by omega)
    have cap := (Nat.log2_eq_iff (by omega : B≠0)).mp (rfl : B.log2=B.log2)
    omega
  exact ⟨i,by omega,iter_pos i x hx,by omega⟩

theorem residual_zeroDensity (wordTest : ℕ → Prop) :
    ZeroDensity {k | let B := 10+144*k
      ¬ ((forwardTest B B ∨ wordTest B) ∧ (forwardTest B (9*B-1) ∨ wordTest (6*B-1)))} := by
  let E := timedBad (9*196609)
  have z : ZeroDensity E := timedBad_zeroDensity _
  apply ((z.affine 10 144 0 1 (by decide)).union
    (z.affine 89 1296 0 1 (by decide))).subset
  intro k hk
  by_contra h
  have lo : 10+144*k ∉ E := by
    intro hmem
    exact h (Or.inl ⟨k,hmem,by simp⟩)
  have hi : 9*(10+144*k)-1 ∉ E := by
    intro hmem
    have eq : 9*(10+144*k)-1=89+1296*k := by omega
    exact h (Or.inr ⟨k,eq ▸ hmem,by simp⟩)
  exact hk ⟨Or.inl (forward_of_not_timedBad (by omega) (by omega) (by omega) lo),
    Or.inl (forward_of_not_timedBad (by omega) (by omega) (by omega) hi)⟩

theorem fraction_tendsto_zero {E : Set ℕ} (h : ZeroDensity E) :
    Filter.Tendsto (fun n : ℕ => (countBelow E n : ℝ) / n) Filter.atTop (nhds 0) := by
  apply Metric.tendsto_nhds.2
  intro ε εpos
  obtain ⟨d,hd⟩ := exists_nat_gt (1/ε)
  have dp : (0:ℝ)<d := (by positivity : (0:ℝ)<1/ε).trans hd
  obtain ⟨N,hn⟩ := h d
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n nlarge
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hc : (d:ℝ)*(countBelow E n:ℝ)≤n := by exact_mod_cast hn n (by omega)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ np).2
  have e : 1<(d:ℝ)*ε := by
    exact (div_lt_iff₀ εpos).mp hd
  by_contra! notlt
  have mul := mul_le_mul_of_nonneg_left notlt dp.le
  nlinarith only [mul,hc,mul_lt_mul_of_pos_right e np]

open Function
open TriplingResidualFirstPassage


private def goodWith (wordTest : ℕ → Prop) (k : ℕ) : Prop :=
  let B := 10+144*k
  (forwardTest B B ∨ wordTest B) ∧ (forwardTest B (9*B-1) ∨ wordTest (6*B-1))

private theorem collatz_iff_two_arm_residual_of_word_sound
    (wordTest : ℕ → Prop)
    (lo : ∀ k, let B := 10+144*k; wordTest B →
      ∃ y i, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[i] y = B)
    (hi : ∀ k, let B := 10+144*k; wordTest (6*B-1) →
      ∃ y i, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[i] y = 9*B-1) :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ k, ¬ goodWith wordTest k →
        (ReachesOne (10+144*k) ↔ ReachesOne (9*(10+144*k)-1)) := by
  constructor
  · intro all k _
    exact ⟨fun _ => all _ (by omega), fun _ => all _ (by omega)⟩
  · intro residual
    apply OneFamilyReduction.collatz_iff_profile214.mpr
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases goodHere : goodWith wordTest k
      · let B := 10+144*k
        have paid (y : ℕ) (pos : 0<y) (cost : 196609*y ≤ B) :
            ReachesOne y ↔ ReachesOne 1 :=
          OneFamilyReduction.invariant_below_of_profile214 invariant y
            (fun j lt => ih j (by dsimp only [B] at cost; omega))
            y pos le_rfl
        have forward {x : ℕ} (h : forwardTest B x) : ReachesOne x ↔ ReachesOne 1 := by
          obtain ⟨i,_,pos,cost⟩ := h
          exact (label invariant i x).trans (paid _ pos cost)
        have backward {x : ℕ} (h : ∃ y i, 0 < y ∧ 196609*y ≤ B ∧ shortcutStep^[i] y = x) :
            ReachesOne x ↔ ReachesOne 1 := by
          obtain ⟨y,i,pos,cost,eq⟩ := h
          have lab := label invariant i y
          rw [eq] at lab
          exact lab.symm.trans (paid _ pos cost)
        obtain ⟨low,high⟩ := goodHere
        have a := low.elim forward (fun h => backward (lo k h))
        have b := high.elim forward (fun h => backward (hi k h))
        exact a.trans b.symm
      · exact residual k goodHere

def good (k : ℕ) : Prop := goodWith wordTest k

theorem collatz_iff_two_arm_residual :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ k, ¬ good k →
        (ReachesOne (10+144*k) ↔ ReachesOne (9*(10+144*k)-1)) :=
  collatz_iff_two_arm_residual_of_word_sound wordTest lowerWord_sound upperWord_sound

theorem residual_fraction_tendsto_zero :
    Filter.Tendsto (fun n : ℕ =>
      (TriplingDensity.countBelow {k | ¬ good k} n : ℝ) / n) Filter.atTop (nhds 0) :=
  fraction_tendsto_zero (residual_zeroDensity wordTest)

theorem unresolved_cofinal (N : ℕ) : ∃ k>N, ¬ good k :=
  cofinal_exact N

#print axioms collatz_iff_two_arm_residual
#print axioms residual_fraction_tendsto_zero
#print axioms unresolved_cofinal
end CollatzConjecture.TriplingForwardEndpointResidual
