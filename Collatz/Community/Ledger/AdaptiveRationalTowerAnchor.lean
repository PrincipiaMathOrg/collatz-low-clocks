import Collatz.Ledger.TriplingRationalFiveCycle
import Collatz.Ledger.OddMergerObstruction
import Collatz.Community.Ledger.RationalCycleTowerPair
import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Community.Ledger.PhysicalBinaryRank
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovering a shared rational anchor from the two actual prefix traces

For prescribed endpoints of the two signed prefixes, the rational
displacement is determined by either ordinary output and its odd count.
The proportionality condition on the two displacements is an exact
integer criterion. There is no search over rational denominators.
-/
namespace CollatzConjecture.AdaptiveRationalTowerAnchor

open Function

/-- An integral two-trace representation of the dyadic displacement.
The two cofactors are computed by exact division at the stated precision. -/
def TraceMatch (x y d e L l r : ℕ) : Prop :=
  ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
    shortcutStep^[d] x = l+2^(L-d)*m ∧
    shortcutStep^[e] y = r+2^(L-e)*n ∧
    3^(shortcutOddCount d x)*n = 3^(shortcutOddCount e y)*(3*m)

/-- A shared positive displacement represented with one odd denominator. -/
def SignedPair (x y d e L l r : ℕ) : Prop :=
  ∃ M a : ℕ, (M:ℤ)%2=1 ∧ 0 < a ∧
    (shortcutRationalNumeratorStep (M:ℤ))^[d] ((M:ℤ)*(x:ℤ)-2^L*(a:ℤ))=(M:ℤ)*(l:ℤ) ∧
    (shortcutRationalNumeratorStep (M:ℤ))^[e] ((M:ℤ)*(y:ℤ)-2^L*(3*(a:ℤ)))=(M:ℤ)*(r:ℤ)

private theorem oddCount_mul {M : ℤ} (odd : M%2=1) (k x : ℕ) :
    shortcutRationalOddCount M k (M*(x:ℤ))=shortcutOddCount k x := by
  induction k generalizing x with
  | zero => simp [shortcutRationalOddCount,shortcutOddCount]
  | succ k ih =>
    have step : shortcutRationalNumeratorStep M (M*(x:ℤ))=M*(shortcutStep x:ℤ) := by
      change (shortcutRationalNumeratorStep M)^[1] (M*(x:ℤ))=M*(shortcutStep^[1] x:ℤ)
      rw [shortcutRationalNumeratorIterate_mul_nat odd]
    have parity : (M*(x:ℤ))%2=(x:ℤ)%2 := by
      rw [Int.mul_emod,odd,one_mul,Int.emod_emod]
    rw [shortcutRationalOddCount,shortcutOddCount,step,ih,parity]
    by_cases he : Even x
    · have h : (x:ℤ)%2=0 := by exact_mod_cast Nat.even_iff.mp he
      simp [h,he]
    · have hx : x%2≠0 := fun h => he (Nat.even_iff.mpr h)
      have h : (x:ℤ)%2≠0 := by exact_mod_cast hx
      simp [h,he,Nat.add_comm]

private theorem shift_at {M z : ℤ} {x d L : ℕ} (odd : M%2=1) (le : d≤L) :
    (shortcutRationalNumeratorStep M)^[d] (M*(x:ℤ)-2^L*z) =
      M*(shortcutStep^[d] x:ℤ)-2^(L-d)*(3^(shortcutOddCount d x)*z) := by
  have stride : (2:ℤ)^L=2^d*2^(L-d) := by
    rw [←pow_add,Nat.add_sub_of_le le]
  rw [show M*(x:ℤ)-2^L*z=M*(x:ℤ)+2^d*(-(2^(L-d)*z)) by rw [stride]; ring,
    shortcutRationalNumeratorIterate_add_pow,
    shortcutRationalNumeratorIterate_mul_nat odd,oddCount_mul odd]
  ring

private theorem anchor_iff {M a x d L l : ℕ} (odd : (M:ℤ)%2=1) (le : d≤L) :
    (shortcutRationalNumeratorStep (M:ℤ))^[d] ((M:ℤ)*(x:ℤ)-2^L*(a:ℤ))=(M:ℤ)*(l:ℤ) ↔
      M*shortcutStep^[d] x=M*l+2^(L-d)*(3^(shortcutOddCount d x)*a) := by
  rw [shift_at odd le,sub_eq_iff_eq_add]
  exact_mod_cast Iff.rfl

private theorem extract_trace {M a x d L l : ℕ}
    (odd : (M:ℤ)%2=1) (ap : 0 < a)
    (landing : M*shortcutStep^[d] x=M*l+2^(L-d)*(3^(shortcutOddCount d x)*a)) :
    ∃ m, 0 < m ∧ shortcutStep^[d] x=l+2^(L-d)*m ∧ M*m=3^(shortcutOddCount d x)*a := by
  have mp : 0 < M := by omega
  let u := shortcutStep^[d] x
  let s := (2:ℕ)^(L-d)
  let q := (3:ℕ)^(shortcutOddCount d x)*a
  have sp : 0 < s := by dsimp only [s];positivity
  have qp : 0 < q := by dsimp only [q];positivity
  change M*u=M*l+s*q at landing
  have le : l≤u := Nat.le_of_mul_le_mul_left (by omega : M*l≤M*u) mp
  have eq : M*(u-l)=s*q := by rw [Nat.mul_sub_left_distrib];omega
  have oddN : M%2=1 := by exact_mod_cast odd
  have cop : (2:ℕ).Coprime M := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr oddN)
  have sdvd : s ∣ u-l := (cop.pow_left _).dvd_mul_left.mp ⟨q,eq⟩
  obtain ⟨m,hm⟩ := sdvd
  have hmu : u=l+s*m := by omega
  have prod : M*m=q := by
    apply Nat.eq_of_mul_eq_mul_left sp
    rw [show s*(M*m)=M*(s*m) by ring,←hm,eq]
  exact ⟨m,by by_contra! bad; simp [Nat.eq_zero_of_le_zero bad] at prod; omega,hmu,prod⟩

/-- The shared rational anchor exists exactly when the two actual prefix
traces have matching affine displacements. The construction takes the
denominator to be the left prefix's power of three. -/
theorem signedPair_iff_traceMatch {x y d e L l r : ℕ} (hd : d≤L) (he : e≤L) :
    SignedPair x y d e L l r ↔ TraceMatch x y d e L l r := by
  constructor
  · rintro ⟨M,a,odd,ap,lo,hi⟩
    have hip :
        (shortcutRationalNumeratorStep (M:ℤ))^[e] ((M:ℤ)*(y:ℤ)-2^L*((3*a:ℕ):ℤ))=(M:ℤ)*(r:ℤ) := by
      push_cast
      exact hi
    obtain ⟨m,mp,lval,ml⟩ := extract_trace odd ap ((anchor_iff odd hd).mp lo)
    obtain ⟨n,np,rval,mr⟩ := extract_trace odd (by omega : 0 < 3*a) ((anchor_iff odd he).mp hip)
    refine ⟨m,n,mp,np,lval,rval,Nat.eq_of_mul_eq_mul_left (by omega : 0 < M) ?_⟩
    calc
      M*(3^(shortcutOddCount d x)*n) = 3^(shortcutOddCount d x)*(M*n) := by ring
      _ = 3^(shortcutOddCount d x)*(3^(shortcutOddCount e y)*(3*a)) := by rw [mr]
      _ = 3^(shortcutOddCount e y)*(3*(3^(shortcutOddCount d x)*a)) := by ring
      _ = M*(3^(shortcutOddCount e y)*(3*m)) := by rw [←ml];ring
  · rintro ⟨m,n,mp,_,lo,hi,balance⟩
    let M := 3^(shortcutOddCount d x)
    have odd : (M:ℤ)%2=1 := by
      have h : Odd M := Odd.pow (by decide : Odd (3:ℕ))
      exact_mod_cast Nat.odd_iff.mp h
    have lpay : M*shortcutStep^[d] x=M*l+2^(L-d)*(3^(shortcutOddCount d x)*m) := by
      rw [lo]
      dsimp only [M]
      ring
    have rpay : M*shortcutStep^[e] y=M*r+2^(L-e)*(3^(shortcutOddCount e y)*(3*m)) := by
      rw [hi,mul_add,show M*(2^(L-e)*n)=2^(L-e)*(M*n) by ring]
      rw [show M*n=3^(shortcutOddCount e y)*(3*m) from balance]
    have landR := (anchor_iff odd he).mpr rpay
    push_cast at landR
    exact ⟨M,m,odd,mp,(anchor_iff odd hd).mpr lpay,landR⟩

private theorem intercept_bounds (d x : ℕ) :
    3^(shortcutOddCount d x)*x≤2^d*shortcutStep^[d] x ∧
      2^d*shortcutStep^[d] x≤3^(shortcutOddCount d x)*x+3^d := by
  have lo := shortcutSlope_mul_le_shortcutIterate d x
  have hi := (shortcutIterate_add_one_bounds d x).2
  rw [shortcutSlope_eq_three_pow] at lo hi
  exact ⟨lo,(Nat.mul_le_mul_left _ (Nat.le_add_right ..)).trans hi⟩

/-- Two deep enough dyadic landings on the whole adjacent-tower line
force an exact common rational center. The bounds are controlled by the
actual prefix clocks and odd counts, independently of the input size. -/
theorem traceMatch_of_precision {x d e L l r m n : ℕ} (hd : d≤L) (he : e≤L)
    (pl : l≤2) (pr : r≤2) (mp : 0 < m) (np : 0 < n)
    (lo : shortcutStep^[d] x=l+2^(L-d)*m)
    (hi : shortcutStep^[e] (3*x+2)=r+2^(L-e)*n)
    (precision : let P := 3^(shortcutOddCount d x); let Q := 3^(shortcutOddCount e (3*x+2))
      3*Q*3^d+2*P*2^e < 2^L ∧ 2*P*Q+P*3^e+6*Q*2^d < 2^L) :
    TraceMatch x (3*x+2) d e L l r := by
  let P := 3^(shortcutOddCount d x)
  let Q := 3^(shortcutOddCount e (3*x+2))
  let S := 2^L
  let base := 3*P*Q*x
  have h1 : 2^d*2^(L-d)=S := by dsimp only [S];rw [←pow_add,Nat.add_sub_of_le hd]
  have h2 : 2^e*2^(L-e)=S := by dsimp only [S];rw [←pow_add,Nat.add_sub_of_le he]
  have hl : 2^d*shortcutStep^[d] x=2^d*l+S*m := by rw [lo,mul_add,←mul_assoc,h1]
  have hr : 2^e*shortcutStep^[e] (3*x+2)=2^e*r+S*n := by rw [hi,mul_add,←mul_assoc,h2]
  obtain ⟨l0,l1⟩ := intercept_bounds d x
  obtain ⟨r0,r1⟩ := intercept_bounds e (3*x+2)
  change P*x≤2^d*shortcutStep^[d] x at l0
  change 2^d*shortcutStep^[d] x≤P*x+3^d at l1
  change Q*(3*x+2)≤2^e*shortcutStep^[e] (3*x+2) at r0
  change 2^e*shortcutStep^[e] (3*x+2)≤Q*(3*x+2)+3^e at r1
  rw [hl] at l0 l1
  rw [hr] at r0 r1
  have scaleL : 3*Q*(2^d*l+S*m)=S*(3*Q*m)+3*Q*2^d*l := by ring
  have scaleR : P*(2^e*r+S*n)=S*(P*n)+P*2^e*r := by ring
  have left0 := Nat.mul_le_mul_left (3*Q) l0
  have left1 := Nat.mul_le_mul_left (3*Q) l1
  have right0 := Nat.mul_le_mul_left P r0
  have right1 := Nat.mul_le_mul_left P r1
  rw [scaleL,show 3*Q*(P*x)=base by dsimp only [base];ring] at left0
  rw [scaleL,show 3*Q*(P*x+3^d)=base+3*Q*3^d by dsimp only [base];ring] at left1
  rw [scaleR,show P*(Q*(3*x+2))=base+2*P*Q by dsimp only [base];ring] at right0
  rw [scaleR,show P*(Q*(3*x+2)+3^e)=base+2*P*Q+P*3^e by dsimp only [base];ring] at right1
  have lb : 3*Q*2^d*l≤6*Q*2^d := (Nat.mul_le_mul_left _ pl).trans_eq (by ring)
  have rb : P*2^e*r≤2*P*2^e := (Nat.mul_le_mul_left _ pr).trans_eq (by ring)
  have b₀ : S*(3*Q*m)≤S*(P*n)+3*Q*3^d+2*P*2^e := by omega
  have b₁ : S*(P*n)≤S*(3*Q*m)+2*P*Q+P*3^e+6*Q*2^d := by omega
  change 3*Q*3^d+2*P*2^e < S ∧ 2*P*Q+P*3^e+6*Q*2^d < S at precision
  have center : P*n=3*Q*m := by
    apply le_antisymm
    · by_contra! h
      have sep := Nat.mul_le_mul_left S (show 3*Q*m+1≤P*n by omega)
      rw [mul_add,mul_one] at sep
      omega
    · by_contra! h
      have sep := Nat.mul_le_mul_left S (show P*n+1≤3*Q*m by omega)
      rw [mul_add,mul_one] at sep
      omega
  exact ⟨m,n,mp,np,lo,hi,center.trans (by ring)⟩

/-- The ordinary prefix traces determine the candidate phases and
displacements by quotient and remainder. This test constructs the
signed anchor without guessing denominator, numerator, or phase. -/
theorem signedPair_of_remainders {x d e L : ℕ} (hd : d≤L) (he : e≤L)
    (precision : let P := 3^(shortcutOddCount d x); let Q := 3^(shortcutOddCount e (3*x+2))
      3*Q*3^d+2*P*2^e < 2^L ∧ 2*P*Q+P*3^e+6*Q*2^d < 2^L) :
    let u := shortcutStep^[d] x
    let v := shortcutStep^[e] (3*x+2)
    let A := 2^(L-d)
    let C := 2^(L-e)
    u%A≤2 → v%C≤2 → A≤u → C≤v →
      SignedPair x (3*x+2) d e L (u%A) (v%C) := by
  intro u v A C pl pr ul vr
  apply (signedPair_iff_traceMatch hd he).mpr
  exact traceMatch_of_precision hd he pl pr
    (Nat.div_pos ul (by dsimp [A];positivity))
    (Nat.div_pos vr (by dsimp [C];positivity))
    (Nat.mod_add_div u A).symm (Nat.mod_add_div v C).symm precision

private theorem lap_power (h : ℕ) : (2:ℕ)^(2*h)=4^h := by
  rw [pow_mul]
  rfl

private theorem endpoint {u v h m : ℕ} (phase : v≤2) (eq : u=v+4^h*m) :
    shortcutStep^[2*h] u = v+3^(RationalCycleTowerPair.lapOdds v h)*((u-v)/4^h) := by
  have hu : (1:ℤ)*(u:ℤ)=(v:ℤ)+2^(0+2*h)*(m:ℤ) := by
    rw [Nat.zero_add,one_mul]
    have form : u=v+2^(2*h)*m := by rwa [lap_power]
    exact_mod_cast form
  have land : (shortcutRationalNumeratorStep 1)^[0] (v:ℤ)=(1:ℤ)*(v:ℤ) := by simp
  have replay := RationalCycleTowerPair.iterate_at (M:=1) (d:=0) (D:=0)
    (by decide) le_rfl phase hu land
  simp [shortcutRationalOddCount] at replay
  rw [eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by positivity)]
  simpa only [←eq] using replay

private theorem label_iterate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (k n : ℕ) : P n ↔ P (shortcutStep^[k] n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)

/-- At the literal original sparse rank, pay two independently detected
cycle continuations. Ordinary quotients of the two prefix outputs give
their exact endpoint prices. -/
theorem paid_of_cycle_traces {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w B d e l r hL hR : ℕ}
    (live : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (pl : l≤2) (pr : r≤2)
    (left : ∃ m, 0 < m ∧ shortcutStep^[d] (3^(s+2)*w-1)=l+4^hL*m)
    (right : ∃ n, 0 < n ∧ shortcutStep^[e] (3^(s+3)*w-1)=r+4^hR*n)
    (leftFee : 196609*(l+3^(RationalCycleTowerPair.lapOdds l hL)*
      ((shortcutStep^[d] (3^(s+2)*w-1)-l)/4^hL))≤B)
    (rightFee : 196609*(r+3^(RationalCycleTowerPair.lapOdds r hR)*
      ((shortcutStep^[e] (3^(s+3)*w-1)-r)/4^hR))≤B) :
    PhysicalBinaryRank.Tower P s w := by
  obtain ⟨m,mp,lo⟩ := left
  obtain ⟨n,np,hi⟩ := right
  have el := endpoint pl lo
  have er := endpoint pr hi
  have dp (v h m u : ℕ) (mp : 0 < m) (eq : u=v+4^h*m) :
      0 < v+3^(RationalCycleTowerPair.lapOdds v h)*((u-v)/4^h) := by
    rw [eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by positivity)]
    positivity
  have ll := OneFamilyStepBridge.labels_of_sparse_below inv live below (dp l hL m _ mp lo) leftFee
  have rr := OneFamilyStepBridge.labels_of_sparse_below inv live below (dp r hR n _ np hi) rightFee
  unfold PhysicalBinaryRank.Tower
  have lx := label_iterate inv (2*hL+d) (3^(s+2)*w-1)
  have rx := label_iterate inv (2*hR+e) (3^(s+3)*w-1)
  rw [iterate_add_apply,el] at lx
  rw [iterate_add_apply,er] at rx
  exact (lx.trans ll).trans (rx.trans rr).symm

/-- Apply the original-price test to matched traces, retaining the
freedom to choose a different cycle depth on each arm. -/
theorem paid_of_traceMatch {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {s w B d e L l r hL hR : ℕ}
    (live : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (pl : l≤2) (pr : r≤2) (dl : d+2*hL≤L) (dr : e+2*hR≤L)
    (matched : TraceMatch (3^(s+2)*w-1) (3^(s+3)*w-1) d e L l r)
    (leftFee : 196609*(l+3^(RationalCycleTowerPair.lapOdds l hL)*
      ((shortcutStep^[d] (3^(s+2)*w-1)-l)/4^hL))≤B)
    (rightFee : 196609*(r+3^(RationalCycleTowerPair.lapOdds r hR)*
      ((shortcutStep^[e] (3^(s+3)*w-1)-r)/4^hR))≤B) :
    PhysicalBinaryRank.Tower P s w := by
  obtain ⟨m,n,mp,np,lo,hi,_⟩ := matched
  have shape {k h : ℕ} (le : 2*h≤k) : (2:ℕ)^k=4^h*2^(k-2*h) := by
    rw [←lap_power,←pow_add,show 2*h+(k-2*h)=k by omega]
  refine paid_of_cycle_traces inv live below pl pr ?_ ?_ leftFee rightFee
  · exact ⟨2^(L-d-2*hL)*m,by positivity,by rw [lo,shape (by omega : 2*hL≤L-d),mul_assoc]⟩
  · exact ⟨2^(L-e-2*hR)*n,by positivity,by rw [hi,shape (by omega : 2*hR≤L-e),mul_assoc]⟩

#print axioms signedPair_iff_traceMatch
#print axioms traceMatch_of_precision
#print axioms signedPair_of_remainders
#print axioms paid_of_cycle_traces
#print axioms paid_of_traceMatch

end CollatzConjecture.AdaptiveRationalTowerAnchor
