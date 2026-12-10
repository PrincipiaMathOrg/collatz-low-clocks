import Collatz.Community.Ledger.TriplingMersenneSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Archimedean.Basic

namespace CollatzConjecture.TriplingFixedHeightCRT

private theorem solve_mul {e n : ℕ} (co : e.Coprime n) (b : ℕ) :
    ∃ x : ℕ, e*x ≡ b [MOD n] := by
  let y := Nat.chineseRemainder co 0 b
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp y.prop.1
  exact ⟨x,hx ▸ y.prop.2⟩

/-- Bounded simultaneous lifts on the fixed-height source ray.  The representative
lies in the second copy of the CRT modulus so it can exceed any required 2^D. -/
theorem fixed_height_crt (L R a D m : ℕ) (hDm : D ≤ m) :
    ∃ w q : ℕ, 0<w ∧ w%2=1 ∧ 3^(L+2)*w+1=2^(m+1)*q ∧
      2^L*w ≡ 17+243*a [MOD 3^(R+5)] ∧ 2^D≤w ∧ w≤2^(m+2)*3^(R+5) := by
  let A : ℕ := 2^(m+1)
  let B : ℕ := 3^(R+5)
  have pA : 0 < A := by dsimp [A]; positivity
  have pB : 0 < B := by dsimp [B]; positivity
  have co23 : Nat.Coprime 2 3 := by decide
  have co : A.Coprime B := co23.pow _ _
  obtain ⟨x,hx⟩ := solve_mul (co23.symm.pow (L+2) (m+1)) (A-1)
  obtain ⟨y,hy⟩ := solve_mul (co23.pow L (R+5)) (17+243*a)
  let z := Nat.chineseRemainder co x y
  let w := A*B+(z:ℕ)
  have wzA : w ≡ (z:ℕ) [MOD A] := Nat.ModEq.modulus_mul_add
  have wzB : w ≡ (z:ℕ) [MOD B] := by
    dsimp only [w]; rw [mul_comm A B]; exact Nat.ModEq.modulus_mul_add
  have eqA : 3^(L+2)*w+1 ≡ 0 [MOD A] := by
    have t : 3^(L+2)*w ≡ A-1 [MOD A] :=
      ((wzA.trans z.prop.1).mul_left _).trans hx
    have h1 : A-1+1=A := by omega
    exact ((t.add_right 1).trans (by rw [h1]; exact (dvd_refl A).modEq_zero_nat))
  obtain ⟨q,hq⟩ := Nat.modEq_zero_iff_dvd.mp eqA
  have eqB : 2^L*w ≡ 17+243*a [MOD B] := ((wzB.trans z.prop.2).mul_left _).trans hy
  have mod2 : (3^(L+2)*w+1)%2=0 := by
    exact (Nat.dvd_iff_mod_eq_zero.mp ((show 2∣A by
      dsimp [A]; rw [pow_succ]; exact dvd_mul_left 2 _).trans
      (Nat.modEq_zero_iff_dvd.mp eqA)))
  have hodd : 3^(L+2) ≡ 1 [MOD 2] := by
    simpa using ((show (3:ℕ) ≡ 1 [MOD 2] by decide).pow (L+2))
  have odd : w%2=1 := by
    have hw : (w+1)%2=0 := by
      have h := (hodd.mul_right w).add_right 1
      simp only [one_mul] at h
      exact (show (w+1)%2=(3^(L+2)*w+1)%2 from h.symm).trans mod2
    omega
  have hd : 2^D ≤ A := Nat.pow_le_pow_right (by decide) (by omega)
  have lo : A ≤ A*B := Nat.le_mul_of_pos_right _ pB
  have zlt : (z:ℕ)<A*B := Nat.chineseRemainder_lt_mul co x y (by omega) (by omega)
  have cap : 2^(m+2)*3^(R+5)=A*B+A*B := by dsimp [A,B]; rw [pow_succ (2:ℕ) (m+1)]; ring
  exact ⟨w,q,by dsimp [w]; omega,odd,hq,eqB,by dsimp [w]; omega,by rw [cap]; dsimp [w]; omega⟩

end CollatzConjecture.TriplingFixedHeightCRT

namespace CollatzConjecture.TriplingFixedHeightSparse

open TriplingAffineRoute TriplingOneFamilySparseRequests

/-- Starting at 2^f times the threshold pays for any subsequent f parities. -/
private theorem halves_reserve (n f x : ℕ) (h : 2^f*n ≤ x) : drops n f x = false := by
  induction f generalizing x with
  | zero => simp only [pow_zero,one_mul] at h; simp only [drops,Nat.not_lt.mpr h,and_false,decide_false]
  | succ f ih =>
    have h₁ : n ≤ 2^f*n := Nat.le_mul_of_pos_left n (by positivity)
    have e : 2^(f+1)*n = 2*(2^f*n) := by rw [pow_succ]; ring
    rw [e] at h
    have h₂ : n ≤ x := by omega
    have h₃ : 2^f*n ≤ shortcutStep x := by unfold shortcutStep; split <;> omega
    simp only [drops,Nat.not_lt.mpr h₂,and_false,decide_false,Bool.false_or]
    exact ih _ h₃

/-- The source survives h initial odd steps and then f arbitrary steps whenever its
terminal reserve suffices even for f consecutive halvings. -/
private theorem odd_then_reserve (n h f d : ℕ) (hd : 0<d) (start : n≤2^h*d-1)
    (reserve : 2^f*n ≤ 3^h*d-1) : drops n (f+h) (2^h*d-1) = false := by
  induction h generalizing d with
  | zero =>
    simp only [pow_zero,one_mul] at reserve
    simpa only [Nat.add_zero,pow_zero,one_mul] using halves_reserve n f (d-1) reserve
  | succ h ih =>
    have hx : 0 < 2^h*d := Nat.mul_pos (by positivity) hd
    have e₁ : 2^(h+1)*d = 2*(2^h*d) := by rw [pow_succ]; ring
    have e₂ : 2^h*(3*d) = 3*(2^h*d) := by ring
    have step : shortcutStep (2^(h+1)*d-1) = 2^h*(3*d)-1 := by
      rw [e₁,e₂]
      unfold shortcutStep
      rw [ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    have start' : n ≤ 2^h*(3*d)-1 := by rw [e₁] at start; rw [e₂]; omega
    have res' : 2^f*n ≤ 3^h*(3*d)-1 := by simpa only [pow_succ,Nat.mul_assoc] using reserve
    simp only [Nat.add_succ,drops,Nat.not_lt.mpr start,and_false,decide_false,Bool.false_or,step]
    exact ih _ (by omega) start' res'

/-- A forced odd run carries a full remaining test to its exact terminal state. -/
private theorem through_odd (n h d f : ℕ) (hd : 0<d) (hs : n≤2^h*d-1) :
    drops n (f+h) (2^h*d-1) = drops n f (3^h*d-1) := by
  induction h generalizing d with
  | zero => simp
  | succ h ih =>
    have e₁ : 2^(h+1)*d=2*(2^h*d) := by rw [pow_succ]; ring
    have e₂ : 2^h*(3*d)=3*(2^h*d) := by ring
    have hx : 0<2^h*d := by positivity
    have he : shortcutStep (2^(h+1)*d-1)=2^h*(3*d)-1 := by
      rw [e₁,e₂,shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
      omega
    have ps : n≤2^h*(3*d)-1 := by rw [e₁] at hs; rw [e₂]; omega
    simp only [Nat.add_succ,drops,Nat.not_lt.mpr hs,and_false,decide_false,Bool.false_or,he]
    rw [show 3^(h+1)*d=3^h*(3*d) by rw [pow_succ]; ring]
    exact ih (3*d) (by omega) ps

private theorem through_head (u f : ℕ) :
    drops (615+576*u) (f+4) (615+576*u) = drops (615+576*u) f (1039+972*u) := by
  have e₁ : shortcutStep (615+576*u)=923+864*u := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
  have e₂ : shortcutStep (923+864*u)=1385+1296*u := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
  have e₃ : shortcutStep (1385+1296*u)=2078+1944*u := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]; omega
  have e₄ : shortcutStep (2078+1944*u)=1039+972*u := by
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]; omega
  simp only [drops,e₁,e₂,e₃,e₄,show ¬(615+576*u<615+576*u) by omega,
    show ¬(923+864*u<615+576*u) by omega,show ¬(1385+1296*u<615+576*u) by omega,
    show ¬(2078+1944*u<615+576*u) by omega,and_false,decide_false,Bool.false_or]

private theorem reserve_growth (f m : ℕ) (hle : 2*f ≤ m) : 2^(m+f) ≤ 3^m := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hle
  calc
    2^(2*f+j+f)=8^f*2^j := by rw [show 2*f+j+f=3*f+j by omega,pow_add,pow_mul]; norm_num
    _ ≤ 9^f*3^j := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
    _ = 3^(2*f+j) := by rw [pow_add,pow_mul]; norm_num

private theorem first_growth (L : ℕ) : 2*2^(L+2)+1≤3^(L+2) := by
  induction L with
  | zero => decide
  | succ L ih =>
    rw [show L+1+2=L+2+1 by omega, pow_succ (2:ℕ) (L+2), pow_succ (3:ℕ) (L+2)]
    omega

/-- The exact inclusive survivor criterion after two forced odd blocks with the single
intervening halving at the fixed-height centre. -/
theorem sparse_two_blocks (u L w m q f : ℕ) (hw : 0<w)
    (ltau : 260+243*u=2^L*w) (checkpoint : 3^(L+2)*w+1=2^(m+1)*q)
    (hsize : (615+576*u).size ≤ f+m+1+(L+2)+4) (htail : 2*f ≤ m) :
    TriplingMersenneSupport.S (154+144*u) := by
  let n := 615+576*u
  let N := L+2
  have shape : 1039+972*u=2^N*w-1 := by
    dsimp [N]; rw [show L+2=2+L by omega,pow_add]; norm_num
    have e : (4*2^L)*w=4*(2^L*w) := by ring
    omega
  have low : n<2^N*w := by dsimp only [n]; omega
  have hN : 2*2^N+1≤3^N := first_growth L
  have hNw := Nat.mul_le_mul_right w hN
  have dbl : 2^(m+1)*q=2*(2^m*q) := by rw [pow_succ]; ring
  have enough : n≤2^m*q-1 := by
    dsimp only [N] at low hNw ⊢
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at hNw
    omega
  have hq : 0<q := by by_contra! hz; simp [show q=0 by omega] at checkpoint
  have nxt : shortcutStep (3^N*w-1)=2^m*q-1 := by
    change 3^N*w+1=2^(m+1)*q at checkpoint
    rw [dbl] at checkpoint
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have budget : 2^f*n≤3^m*q-1 := by
    have h1 : n+1≤2^m*q := by omega
    have h2 := Nat.mul_le_mul_left (2^f) h1
    have h3 := Nat.mul_le_mul_right q (reserve_growth f m htail)
    rw [show m+f=f+m by omega,pow_add,Nat.mul_assoc] at h3
    rw [Nat.mul_add,Nat.mul_one] at h2
    have : 0<2^f := by positivity
    omega
  have endok := odd_then_reserve n m f q hq enough budget
  have atmid : drops n (f+m+1) (3^N*w-1)=false := by
    have hh : n≤3^N*w-1 := by
      change 3^N*w+1=2^(m+1)*q at checkpoint
      rw [dbl] at checkpoint
      omega
    simp only [drops,Nat.not_lt.mpr hh,and_false,decide_false,Bool.false_or,nxt,endok]
  have total : drops n (f+m+1+N+4) n=false := by
    rw [through_head,shape,through_odd n N w (f+m+1) hw (by omega)]
    exact atmid
  have exactTest : drops n n.size n=false := by
    cases test : drops n n.size n with
    | false => rfl
    | true =>
      have bounds : n.size≤f+m+1+N+4 := hsize
      have contrad := drops_mono n _ _ n bounds test
      rw [total] at contrad
      contradiction
  let head : RequestRay := ⟨615,576,154,144⟩
  have reg : TriplingMersenneSupport.paperRequests[0]?=some head := rfl
  change sparse Nat.size TriplingMersenneSupport.paperRequests (parent head u)=true
  apply sparse_of_request (List.mem_of_getElem? reg) (by decide)
  · change (154+144*u)%144=10; omega
  · exact exactTest

/-- Every admissible ternary cylinder contains arbitrarily large true sparse parents
at each exact dyadic height.  With t=17+243k the mixed dyadic centre is expressed
by 2^H dividing 3^(L+2)t+2^L; the ternary coordinate is on the physical index k. -/
theorem fixed_height_mixed_cofinal (L H R a D : ℕ) :
    ∃ k : ℕ, D≤k ∧ k ≡ a [MOD 3^R] ∧
      2^L ∣ (17+243*k) ∧ ¬2^(L+1) ∣ (17+243*k) ∧
      2^H ∣ 3^(L+2)*(17+243*k)+2^L ∧
      TriplingMersenneSupport.S (10+144*k) ∧
      rank Nat.size TriplingMersenneSupport.paperRequests 196609 (10+144*k)=10+144*k := by
  let f := 2*(R+5)
  let b := a+D+10
  let m := 2*f+H+b
  have bm : b ≤ m := by dsimp only [m]; omega
  obtain ⟨w,q,hw,odd,checkpoint,tres,wlo,wtop⟩ :=
    TriplingFixedHeightCRT.fixed_height_crt L R a b m bm
  have htpos : w≤2^L*w := Nat.le_mul_of_pos_left w (by positivity)
  have large : 17+243*a+243*D+243 ≤ 2^L*w := by
    have bpow : 2^b=2^(a+D)*1024 := by dsimp only [b]; rw [pow_add]; norm_num
    have big : a+D<2^(a+D) := Nat.lt_two_pow_self
    omega
  have ha : 17+243*a≤2^L*w := by omega
  obtain ⟨z,hz⟩ := (Nat.modEq_iff_dvd' ha).mp tres.symm
  let k := a+3^R*z
  have t : 17+243*k=2^L*w := by
    have base : 3^(R+5)*z=243*(3^R*z) := by rw [pow_add]; ring
    dsimp only [k]; omega
  have klo : D≤k := by omega
  have pk : 0<k := by omega
  have tern : k ≡ a [MOD 3^R] := by
    dsimp only [k]
    rw [Nat.add_comm]; exact Nat.ModEq.modulus_mul_add
  have dy : 2^L ∣ 17+243*k := by rw [t]; exact dvd_mul_right _ _
  have exact_height : ¬ 2^(L+1) ∣ 17+243*k := by
    rw [t,pow_succ,Nat.mul_dvd_mul_iff_left (by positivity : 0<(2:ℕ)^L)]
    omega
  have bin : 2^H ∣ 3^(L+2)*(17+243*k)+2^L := by
    rw [t,show 3^(L+2)*(2^L*w)+2^L=2^L*(3^(L+2)*w+1) by ring,checkpoint]
    have hm : H ≤ m+1 := by dsimp only [m]; omega
    exact (Nat.pow_dvd_pow 2 hm).trans ((dvd_mul_right (2^(m+1)) q).trans (dvd_mul_left _ _))
  have hs : 260+243*(k-1)=2^L*w := by omega
  have hp : 154+144*(k-1)=10+144*k := by omega
  have two : 3^(R+5)≤2^f := by
    dsimp only [f]; rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have wcap : w≤2^(m+2+f) := by
    rw [pow_add]; exact wtop.trans (Nat.mul_le_mul_left _ two)
  have hsize : (615+576*(k-1)).size≤f+m+1+(L+2)+4 := by
    apply Nat.size_le.mpr
    calc
      615+576*(k-1) < 4*(2^L*w) := by omega
      _ ≤ 4*(2^L*2^(m+2+f)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ wcap)
      _ = 2^(2+L+(m+2+f)) := by rw [pow_add (2:ℕ) (2+L) (m+2+f),pow_add (2:ℕ) 2 L]; ring
      _ ≤ 2^(f+m+1+(L+2)+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have mem := sparse_two_blocks (k-1) L w m q f hw hs checkpoint hsize
    (by dsimp only [m]; omega)
  rw [hp] at mem
  exact ⟨k,klo,tern,dy,exact_height,bin,mem,rank_at_sparse mem⟩

end CollatzConjecture.TriplingFixedHeightSparse

#print axioms CollatzConjecture.TriplingFixedHeightSparse.fixed_height_mixed_cofinal
