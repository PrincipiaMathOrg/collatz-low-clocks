import Collatz.Ledger.HLRestartPrice
import Mathlib.Topology.Order.IntermediateValue

/-!
# Three inverse branches at negative spectral parameters

The real-root part of n-c656b40724 (the fourth spacing language from
n-b8c0eebf03). At every suffix, simultaneously for odd s and r ≥ 2s,
a selected escaping itinerary cannot have pulses at distances s or r
with AAA, BBB, AABA and ABAA forbidden. AA and BB may both recur.

Pulse compression follows HLScopeBands. The signed polynomial is from
HLScopeRenewal. The density argument and the priority at the end use
HLScopeAdaptive. The identical selection proof lives in a nested
namespace here because importing HLScopeAdaptive brings a second
SignedPower into the combined Community ledger. In the main ledger
Selection can be replaced by HLScopeAdaptive verbatim.
-/
namespace CollatzConjecture.PulseThree

/-!
# Window counts from three and four pulse spacings

At each pulse the next three spacings contain one or two long spacings.
In the former case the first four contain exactly two long spacings.
For a window beginning between pulses the previous pulse supplies
the lower bound and the following pulse supplies the upper bound.
No bound on the ratio of the two spacings is required.
-/

open HLScopeFilter (date)
open HLTwoDistances (Code)

variable {e P : ℕ → ℕ} {s r : ℕ}

private theorem inside (c : Code e P s r) {n : ℕ}
    (h : date e (P n)=P n+n) (i : ℕ) (a : P n < i) (b : i ≤ P (n+1)) :
    date e i = i+(n+1) := by
  induction i,a using Nat.le_induction with
  | base => rw [date,c.two,h]; omega
  | succ i a ih =>
    rw [date,c.one n i a b,ih (by omega)]
    omega

private theorem at_two (c : Code e P s r) (n : ℕ) : date e (P n) = P n+n := by
  induction n with
  | zero => rw [c.zero,date,zero_add]
  | succ n ih => exact inside c ih _ (c.inc (Nat.lt_succ_self n)) le_rfl

/-- The two symbolic alternatives share a pair of one-sided bounds. -/
theorem bound (c : Code e P s r)
    (rule : ∀ n, P (n+3)=P n+(2*r+s) ∨
      (P (n+3)=P n+(2*s+r) ∧ P (n+4)=P n+(2*s+2*r))) (n : ℕ) :
    P (n+3) ≤ P n+(2*r+s) ∧ P n+(2*r+2*s) ≤ P (n+4) := by
  have lt := c.lt
  have next := c.step (n+3)
  rw [show n+3+1=n+4 by omega] at next
  rcases rule n with a|⟨a,b⟩ <;> omega

private theorem bracket (c : Code e P s r)
    (rule : ∀ n, P (n+3)=P n+(2*r+s) ∨
      (P (n+3)=P n+(2*s+r) ∧ P (n+4)=P n+(2*s+2*r))) (i : ℕ) :
    ∃ n, date e i = i+n ∧ P (n+2) < i+(2*r+s) ∧ i+(2*r+2*s) ≤ P (n+4) := by
  obtain ⟨n,p,q⟩ := c.cover i
  obtain ⟨lo,hi⟩ := bound c rule n
  rcases p.eq_or_lt with a|a
  · subst i
    exact ⟨n,at_two c n,(c.inc (show n+2 < n+3 by omega)).trans_le lo,hi⟩
  have next := (bound c rule (n+1)).2
  refine ⟨n+1, inside c (at_two c n) i a q.le, ?_, ?_⟩
  · rw [show n+1+2=n+3 by omega]
    omega
  · omega

/-- The two endpoints have either three or four pulses before them in
the window. The earlier endpoint cannot have more than the later one. -/
theorem windows (c : Code e P s r)
    (rule : ∀ n, P (n+3)=P n+(2*r+s) ∨
      (P (n+3)=P n+(2*s+r) ∧ P (n+4)=P n+(2*s+2*r))) (i : ℕ) :
    date e i+(2*r+s)+3 ≤ date e (i+(2*r+s)) ∧
    date e (i+(2*r+2*s)) ≤ date e i+(2*r+2*s)+4 ∧
    (date e (i+(2*r+s)) = date e i+(2*r+s)+3 ∨
     date e (i+(2*r+2*s)) = date e i+(2*r+2*s)+4) := by
  obtain ⟨n,t,p,q⟩ := bracket c rule i
  have score (j : ℕ) (a : i+(2*r+s) ≤ j) (b : j ≤ i+(2*r+2*s)) :
      date e j = j+(n+3) ∨ date e j = j+(n+4) := by
    rcases le_or_gt j (P (n+3)) with h|h
    · exact Or.inl (inside c (at_two c (n+2)) j (p.trans_le a) h)
    · exact Or.inr (inside c (at_two c (n+3)) j h (b.trans q))
  have left := score (i+(2*r+s)) le_rfl (by omega)
  have right := score (i+(2*r+2*s)) (by omega) le_rfl
  rcases le_or_gt (i+(2*r+s)) (P (n+3)) with h|h
  · have v : date e (i+(2*r+s)) = i+(2*r+s)+(n+3) :=
      inside c (at_two c (n+2)) _ p h
    omega
  · have v : date e (i+(2*r+2*s)) = i+(2*r+2*s)+(n+4) :=
      inside c (at_two c (n+3)) _ (by omega) q
    omega

/-- At a pulse, at least one of the two endpoints is itself a pulse. -/
theorem strict (c : Code e P s r)
    (rule : ∀ n, P (n+3)=P n+(2*r+s) ∨
      (P (n+3)=P n+(2*s+r) ∧ P (n+4)=P n+(2*s+2*r))) (i : ℕ) :
    e i < e (i+(2*r+s)) + e (i+(2*r+2*s)) := by
  have left := c.binary (i+(2*r+s))
  have right := c.binary (i+(2*r+2*s))
  obtain ⟨n,p,q⟩ := c.cover i
  rcases p.eq_or_lt with a|a
  · have pulse := c.two n
    rw [a] at pulse
    rcases rule n with h|⟨_,h⟩
    · have dest := c.two (n+3)
      rw [h,a] at dest
      omega
    · have dest := c.two (n+4)
      rw [h,a,show 2*s+2*r = 2*r+2*s by omega] at dest
      omega
  · have u := c.one n i a q
    omega

/-- The same estimates at the widths U and U+s used for renewal. -/
theorem renewal (c : Code e P s r)
    (rule : ∀ n, P (n+3)=P n+(2*r+s) ∨
      (P (n+3)=P n+(2*s+r) ∧ P (n+4)=P n+(2*s+2*r))) (i : ℕ) :
    date e i+(2*r+s)+3 ≤ date e (i+(2*r+s)) ∧
    date e (i+(2*r+s+s)) ≤ date e i+(2*r+s+s)+4 ∧
    (date e (i+(2*r+s)) = date e i+(2*r+s)+3 ∨
     date e (i+(2*r+s+s)) = date e i+(2*r+s+s)+4) ∧
    e i < e (i+(2*r+s)) + e (i+(2*r+s+s)) := by
  rw [show 2*r+s+s = 2*r+2*s by omega]
  obtain ⟨lo,hi,w⟩ := windows c rule i
  exact ⟨lo,hi,w,strict c rule i⟩

#print axioms windows
#print axioms strict
#print axioms renewal

end CollatzConjecture.PulseThree

namespace CollatzConjecture.PulseThree

variable {K : Type*} [Field K]

def A (p x : K) := 1+x/p
def B (q x : K) := 1+x/q
def F (p q : K) := A p ∘ B q
def G (p q : K) := A p ∘ B q ∘ B q
def H (p q : K) := A p ∘ A p ∘ B q ∘ B q

def X (b : K) := b^2/(1-b)
def Y (b : K) := (b^2+(b^2-1)^2+(b^2-1)*b)/(1-b^2)
def C (b x : K) := X b+(Y b-X b)*x

/-- The numerator of the fixed-point difference. -/
theorem center_difference {b : K} (bp : b≠1) (bm : b≠ -1) :
    (Y b-X b)*(1-b^2)=b^4-2*b^2-b+1 := by
  have sb : b^2 ≠ 1 := sq_ne_one_iff.mpr ⟨bp,bm⟩
  unfold X Y
  field_simp [sub_ne_zero.mpr bp.symm,sub_ne_zero.mpr sb.symm]
  ring

theorem centers_ne {b : K} (bp : b≠1) (bm : b≠ -1) (nz : b^4-2*b^2-b+1≠0) :
    X b≠Y b := by
  intro h
  apply nz
  rw [←center_difference bp bm,h,sub_self,zero_mul]

/-- The two separation criteria coincide under the pulse parameter equations. -/
theorem polynomial_zero_iff {p q b : K} (hp : p≠0) (hq : q≠0)
    (product : b*p*q=1) (unit : 1+1/p=b^2) : b^4-2*b^2-b+1=0 ↔ p=q := by
  have alpha : p⁻¹=b^2-1 := by rw [←unit]; simp
  have beta : q⁻¹=b*p := by simpa using ((eq_div_iff hq).mpr product).symm
  constructor
  · intro zero
    have eq : (b^2-1)^2=b := by linear_combination zero
    apply inv_injective
    calc
      p⁻¹ = p⁻¹*(p⁻¹*p) := by rw [inv_mul_cancel₀ hp,mul_one]
      _ = (p⁻¹)^2*p := by ring
      _ = q⁻¹ := by rw [alpha,eq,beta]
  · rintro rfl
    have eq : (b^2-1)^2=b := by
      calc
        _ = p⁻¹*p⁻¹ := by rw [←alpha,pow_two]
        _ = (b*p)*p⁻¹ := congrArg (· * p⁻¹) beta
        _ = b := by rw [mul_assoc,mul_inv_cancel₀ hp,mul_one]
    linear_combination eq

/-- Conjugacy of all three pulse words by the line through the two fixed points. -/
theorem conjugacies {p q b : K} (hq : q≠0) (product : b*p*q=1)
    (unit : 1+1/p=b^2) (bp : b≠1) (bm : b≠ -1) (x : K) :
    F p q (C b x)=C b (b*x) ∧
    G p q (C b x)=C b (b/(1-b)-b^2/(1-b^2)*x) ∧
    H p q (C b x)=C b (1-b^2+b^2*x) := by
  have sb : b^2 ≠ 1 := sq_ne_one_iff.mpr ⟨bp,bm⟩
  have alpha : p⁻¹=b^2-1 := by rw [←unit]; simp
  have beta : q⁻¹=b/(b^2-1) := by
    rw [←alpha,div_inv_eq_mul]
    simpa using ((eq_div_iff hq).mpr product).symm
  have left (z : K) : A p z=1+z*(b^2-1) := by simp only [A,div_eq_mul_inv,alpha]
  have right (z : K) : B q z=1+z*(b/(b^2-1)) := by rw [B,div_eq_mul_inv,beta]
  simp only [F,G,H,Function.comp_apply,left,right,C,X,Y]
  constructor
  · field_simp [sub_ne_zero.mpr bp.symm,sub_ne_zero.mpr sb.symm,sub_ne_zero.mpr sb]
    ring
  constructor
  · field_simp [sub_ne_zero.mpr bp.symm,sub_ne_zero.mpr sb.symm,sub_ne_zero.mpr sb]
    ring
  · field_simp [sub_ne_zero.mpr bp.symm,sub_ne_zero.mpr sb.symm,sub_ne_zero.mpr sb]
    ring

theorem normalize {p q b : K} (hq : q≠0) (product : b*p*q=1) (unit : 1+1/p=b^2)
    (bp : b≠1) (bm : b≠ -1) (nz : b^4-2*b^2-b+1≠0) :
    X b≠Y b ∧ ∀ x, F p q (C b x)=C b (b*x) ∧
      G p q (C b x)=C b (b/(1-b)-b^2/(1-b^2)*x) ∧
      H p q (C b x)=C b (1-b^2+b^2*x) :=
  ⟨centers_ne bp bm nz,conjugacies hq product unit bp bm⟩

theorem normalize_of_ne {p q b : K} (hp : p≠0) (hq : q≠0) (product : b*p*q=1)
    (unit : 1+1/p=b^2) (bp : b≠1) (bm : b≠ -1) (hne : p≠q) :
    X b≠Y b ∧ ∀ x, F p q (C b x)=C b (b*x) ∧
      G p q (C b x)=C b (b/(1-b)-b^2/(1-b^2)*x) ∧
      H p q (C b x)=C b (1-b^2+b^2*x) :=
  normalize hq product unit bp bm (fun hz => hne ((polynomial_zero_iff hp hq product unit).mp hz))

#print axioms normalize
#print axioms normalize_of_ne
end CollatzConjecture.PulseThree

namespace CollatzConjecture.PulseThree

private theorem positive_root {s r : ℕ} (ps : 0<s) (sep : 2*s≤r) :
    ∃ t : ℝ, 1<t ∧ (t^s-2)*(t^r)^2*t^s=16 := by
  let f (t : ℝ) := (t^s-2)*(t^r)^2*t^s
  have cont : ContinuousOn f (Set.Icc 1 4) := by unfold f; fun_prop
  have lo : f 1 ≤ 16 := by simp [f]; norm_num
  have four (n : ℕ) (hn : 0<n) : (4:ℝ) ≤ 4^n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (by omega : 1 ≤ n)
  have hi : 16 ≤ f 4 := by
    have sx := four s ps
    have rx := four r (by omega)
    have h1 : 2*4^2 ≤ ((4:ℝ)^s-2)*(4^r)^2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) rx _) (by norm_num) (by linarith)
    have h2 := mul_le_mul h1 sx (by norm_num) (by positivity)
    unfold f
    linarith only [h2]
  obtain ⟨t,ht,root⟩ := intermediate_value_Icc (by norm_num : (1:ℝ)≤4) cont
    (show (16:ℝ)∈Set.Icc (f 1) (f 4) from ⟨lo,hi⟩)
  refine ⟨t,lt_of_le_of_ne ht.1 ?_,root⟩
  rintro rfl
  norm_num [f] at root

/-- On the positive auxiliary root, the product t^(r+s) is at least 10.
Below that threshold the root equation forces t^s above 9/4, whereas
r≥2s would put its cube below 10. -/
private theorem product_lower {s r : ℕ} (sep : 2*s≤r) {t : ℝ} (one : 1<t)
    (root : (t^s-2)*(t^r)^2*t^s=16) : 10≤t^r*t^s := by
  let x := t^s
  let y := t^r
  have pos : 0<t := by linarith
  have xp : 0<x := pow_pos pos _
  have yp : 0<y := pow_pos pos _
  have eq : (x-2)*y^2*x=16 := root
  have top : 2<x := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg y)) xp.le
    linarith only [this,eq]
  have yy : x^2 ≤ y := by
    change (t^s)^2 ≤ t^r
    rw [←pow_mul,Nat.mul_comm s 2]
    exact pow_le_pow_right₀ one.le sep
  change 10≤y*x
  by_contra! small
  by_cases hi : 9/4 ≤ x
  · have cube : (9/4:ℝ)^3≤x^3 := pow_le_pow_left₀ (by norm_num) hi _
    have := mul_le_mul_of_nonneg_right yy xp.le
    nlinarith only [cube,this,small]
  · have sq : (y*x)^2≤10^2 := pow_le_pow_left₀ (mul_pos yp xp).le small.le _
    have up : (x-2)*(y*x)^2 ≤ (1/4:ℝ)*10^2 :=
      mul_le_mul (by linarith) sq (sq_nonneg _) (by norm_num)
    have gross : (x-2)*(y*x)^2 = 16*x := by linear_combination x*eq
    linarith only [gross,up,top]

/-- An odd short spacing admits a negative real renewal root whose inverse
coefficient has magnitude at most 2/5. -/
theorem real_root {s r : ℕ} (odd : Odd s) (ps : 0<s) (sep : 2*s≤r) :
    ∃ z b : ℝ, z < -1 ∧ b ≠ 0 ∧ |b| ≤ 2/5 ∧
      b*(z^s/2)*(z^r/2)=1 ∧ 1+1/(z^s/2)=b^2 ∧ z^(2*r+2*s)+2*z^(2*r+s)=16 := by
  obtain ⟨t,one,root⟩ := positive_root ps sep
  have pos : 0<t := by linarith
  have bound := product_lower sep one root
  let b := 4/((-t)^s*(-t)^r)
  have neg : -t ≠ 0 := neg_ne_zero.mpr pos.ne'
  have ds : (-t)^s≠0 := pow_ne_zero _ neg
  have dr : (-t)^r≠0 := pow_ne_zero _ neg
  have vb : b ≠ 0 := div_ne_zero (by norm_num) (mul_ne_zero ds dr)
  have ab : |b|=4/(t^r*t^s) := by
    unfold b
    rw [abs_div,abs_mul,abs_pow,abs_pow,abs_neg,abs_of_pos pos,mul_comm (t^s)]
    norm_num
  have sq : b^2=(4/(t^r*t^s))^2 := by rw [←sq_abs b,ab]
  have xy : 0<t^r*t^s := by positivity
  refine ⟨-t,b,by linarith,vb,?_,?_,?_,?_⟩
  · rw [ab]
    apply (div_le_iff₀ xy).mpr
    linarith only [bound]
  · unfold b
    field_simp [ds,dr]
    norm_num
  · rw [odd.neg_pow,sq]
    field_simp [pos.ne']
    linear_combination root
  · have evenpow (n : ℕ) : (-t)^(2*n)=(t^n)^2 := by
      rw [pow_mul,neg_sq,←pow_mul,Nat.mul_comm 2 n,pow_mul]
    rw [pow_add,pow_add,evenpow,evenpow,odd.neg_pow]
    linear_combination root

#print axioms real_root
end CollatzConjecture.PulseThree

namespace CollatzConjecture.PulseThree
noncomputable section

def tokenMap (b : ℝ) (i : ℕ) (x : ℝ) :=
  if i=0 then b*x else if i=1 then b/(1-b)-b^2/(1-b^2)*x else 1-b^2+b^2*x

variable {b : ℝ} {V : ℕ → ℝ} {w : ℕ → ℕ}

private theorem coefficients (bd : |b| ≤ 2/5) :
    b^2 ≤ 4/25 ∧ 0 < 1-b^2 ∧ |b/(1-b)| ≤ 2/3 ∧
    0 ≤ b^2/(1-b^2) ∧ b^2/(1-b^2) ≤ 4/21 := by
  have h := (abs_le.mp bd).2
  have sq : b^2 ≤ 4/25 := by
    have a := pow_le_pow_left₀ (abs_nonneg b) bd 2
    rw [sq_abs] at a
    linarith only [a]
  have hd : 0 < 1-b^2 := by linarith
  refine ⟨sq,hd,?_,div_nonneg (sq_nonneg _) hd.le,?_⟩
  · rw [abs_div,abs_of_pos (show 0 < 1-b by linarith), div_le_iff₀ (by linarith)]
    linarith
  · rw [div_le_iff₀ hd]
    linarith

private theorem range_abs (bd : |b| ≤ 2/5) (fin : (Set.range V).Finite)
    (step : ∀ i, V i = tokenMap b (w i) (V (i+1))) (i : ℕ) : |V i| ≤ 1 := by
  obtain ⟨_,⟨n,rfl⟩,maximal⟩ := Set.exists_max_image _ (fun x : ℝ => |x|) fin
    (show (Set.range V).Nonempty from ⟨V 0,0,rfl⟩)
  apply (show |V i| ≤ |V n| from maximal _ ⟨i,rfl⟩).trans
  have next : |V (n+1)| ≤ |V n| := maximal _ ⟨n+1,rfl⟩
  obtain ⟨_,den,shift,nonneg,small⟩ := coefficients bd
  have eq := congrArg abs (step n)
  unfold tokenMap at eq
  split at eq
  · rw [abs_mul] at eq
    have h := mul_le_mul bd next (abs_nonneg _) (by norm_num)
    linarith only [eq,h]
  split at eq
  · have t := eq.trans_le (abs_sub _ _)
    rw [abs_mul,abs_of_nonneg nonneg] at t
    have h := mul_le_mul small next (abs_nonneg _) (by norm_num)
    linarith only [t,h,shift]
  have t := eq.trans_le (abs_add_le _ _)
  rw [abs_of_pos den,abs_mul,abs_of_nonneg (sq_nonneg b)] at t
  apply le_of_mul_le_mul_left _ den
  linarith only [t,mul_le_mul_of_nonneg_left next (sq_nonneg b)]

private theorem middle_formula (bd : |b| ≤ 2/5) (x : ℝ) :
    b/(1-b)-b^2/(1-b^2)*x = (b+b^2*(1-x))/(1-b^2) := by
  have h := (abs_le.mp bd).2
  have hn : 0 < 1-b := by linarith
  have hd := (coefficients bd).2.1
  field_simp
  ring

private theorem middle_lower (bd : |b| ≤ 2/5) {x : ℝ} (hx : x ≤ 1) :
    b/(1-b^2) ≤ b/(1-b)-b^2/(1-b^2)*x := by
  rw [middle_formula bd]
  exact div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx)))
    (coefficients bd).2.1.le

/-- A single interval works for either sign. -/
private theorem range_lower (bd : |b| ≤ 2/5) {x : ℝ} (hx : |x| ≤ 1) (a : ℕ) :
    -(12/25:ℝ) ≤ tokenMap b a x := by
  obtain ⟨sq,den,_,_,_⟩ := coefficients bd
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  unfold tokenMap
  split
  · have h : |b*x| ≤ (2:ℝ)/5 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans bd
    linarith only [(abs_le.mp h).1]
  split
  · apply le_trans _ (middle_lower bd hi)
    rw [le_div_iff₀ den]
    linarith only [sq,(abs_le.mp bd).1]
  linarith only [sq, mul_le_mul_of_nonneg_left lo (sq_nonneg b)]

private theorem last_iff (bd : |b| ≤ 2/5) {x : ℝ} (hx : |x| ≤ 1)
    (lo : -(12/25:ℝ) ≤ x) {a : ℕ} (ha : a ≤ 2) :
    19/25 < tokenMap b a x ↔ a = 2 := by
  obtain ⟨sq,_,shift,nonneg,small⟩ := coefficients bd
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl|rfl|rfl
  · have h : |b*x| ≤ (2:ℝ)/5 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans bd
    simp only [tokenMap,ite_true]
    exact iff_of_false (by linarith only [(abs_le.mp h).2]) (by decide)
  · have h : -(12/25:ℝ)*(4/21) ≤ b^2/(1-b^2)*x := by
      linarith only [mul_le_mul_of_nonneg_left lo nonneg,small]
    change 19/25 < b/(1-b)-b^2/(1-b^2)*x ↔ (1:ℕ) = 2
    exact iff_of_false (by linarith only [h,(abs_le.mp shift).2]) (by decide)
  · change 19/25 < 1-b^2+b^2*x ↔ (2:ℕ) = 2
    exact iff_of_true (by linarith only [sq,mul_le_mul_of_nonneg_left lo (sq_nonneg b)]) rfl

private theorem neg_middle (neg : b < 0) (bd : |b| ≤ 2/5)
    {x : ℝ} (lo : -(12/25:ℝ) ≤ x) :
    b/(1-b)-b^2/(1-b^2)*x < b*(2/5) := by
  have den := (coefficients bd).2.1
  rw [middle_formula bd,div_lt_iff₀ den]
  have h : b^2 ≤ -(2/5)*b := by
    linarith only [mul_le_mul_of_nonpos_right (abs_le.mp bd).1 neg.le]
  have j := mul_neg_of_neg_of_pos neg (sq_pos_of_ne_zero neg.ne)
  linarith only [mul_le_mul_of_nonneg_left lo (sq_nonneg b), h, j, neg]

private theorem first_ne_second (nz : b ≠ 0) (bd : |b| ≤ 2/5)
    (ha : ∀ k, |V k| ≤ 1) (hl : ∀ k, -(12/25:ℝ) ≤ V k)
    (digit : ∀ k, w k ≤ 2) (fh : ∀ k, w k=0 → w (k+1)≠2)
    (step : ∀ k, V k = tokenMap b (w k) (V (k+1)))
    {i j : ℕ} (hi : w i = 0) (hj : w j = 1) : V i ≠ V j := by
  have ei : V i = b * V (i+1) := by rw [step i,hi]; rfl
  have ej : V j = b/(1-b)-b^2/(1-b^2)*V (j+1) := by rw [step j,hj]; rfl
  rcases lt_or_gt_of_ne nz with neg|pos
  · have next : V (i+1) ≤ 2/5 := by
      have h := digit (i+1)
      have ne := fh i hi
      rcases (show w (i+1)=0 ∨ w (i+1)=1 by omega) with h0|h1
      · rw [step (i+1),h0]
        change b*V (i+1+1) ≤ 2/5
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (ha _)).trans bd
      rw [step (i+1),h1]
      exact (neg_middle neg bd (hl _)).le.trans (by linarith)
    exact ne_of_gt (by
      rw [ei,ej]
      exact (neg_middle neg bd (hl _)).trans_le (mul_le_mul_of_nonpos_left next neg.le))
  have small : b < b/(1-b^2) := by
    rw [lt_div_iff₀ (coefficients bd).2.1]
    linarith only [mul_pos pos (sq_pos_of_ne_zero nz)]
  rw [ei,ej]
  exact ne_of_lt ((mul_le_of_le_one_right pos.le (abs_le.mp (ha _)).2).trans_lt
    (small.trans_le (middle_lower bd (abs_le.mp (ha _)).2)))

theorem token_unique {b : ℝ} (nz : b≠0) (bd : |b|≤2/5) {V : ℕ → ℝ} {w : ℕ → ℕ}
    (fin : (Set.range V).Finite) (digit : ∀ i, w i ≤ 2)
    (fh : ∀ i, w i=0 → w (i+1)≠2)
    (step : ∀ i, V i = tokenMap b (w i) (V (i+1))) {i j : ℕ} (eq : V i=V j) :
    w i=w j ∧ V (i+1)=V (j+1) := by
  have ha := range_abs bd fin step
  have hl (n : ℕ) : -(12/25:ℝ) ≤ V n := by
    rw [step n]
    exact range_lower bd (ha _) _
  have test (n : ℕ) : 19/25 < V n ↔ w n = 2 := by
    rw [step n]
    exact last_iff bd (ha _) (hl _) (digit n)
  have same : w i = 2 ↔ w j = 2 := by rw [← test,← test,eq]
  have ne : ∀ {i j : ℕ}, w i=0 → w j=1 → V i ≠ V j := first_ne_second nz bd ha hl digit fh step
  have code : w i = w j := by
    have di := digit i
    have dj := digit j
    by_contra bad
    rcases (show (w i = 0 ∧ w j = 1) ∨ (w j = 0 ∧ w i = 1) by omega) with a|a
    · exact ne a.1 a.2 eq
    · exact ne a.1 a.2 eq.symm
  refine ⟨code,?_⟩
  rw [step i,step j,code] at eq
  unfold tokenMap at eq
  split at eq
  · exact mul_left_cancel₀ nz eq
  split at eq
  · apply mul_left_cancel₀ (div_ne_zero (pow_ne_zero 2 nz) (coefficients bd).2.1.ne')
    linarith only [eq]
  exact mul_left_cancel₀ (pow_ne_zero 2 nz) (add_left_cancel eq)

#print axioms token_unique

end
end CollatzConjecture.PulseThree

namespace CollatzConjecture.PulseThree
open HLTwoDistances (Code)
variable {e P : ℕ → ℕ} {s r : ℕ}

/-- Under Code this forbids AAA, BBB, AABA and ABAA.
A spacing of length s is A and one of length r is B. -/
def Rule (P : ℕ → ℕ) (s r : ℕ) : Prop :=
  ∀ n, P (n+3)=P n+(2*r+s) ∨
    (P (n+3)=P n+(2*s+r) ∧ P (n+4)=P n+(2*s+2*r))

def Short (P : ℕ → ℕ) (s n : ℕ) := P (n+1)=P n+s

def label (P : ℕ → ℕ) (s n : ℕ) :=
  if P (n+2)=P (n+1)+s then 2 else if P (n+3)=P (n+2)+s then 0 else 1

def Frame (P : ℕ → ℕ) (s r n k : ℕ) : Prop :=
  Short P s n ∧ (
    (k=0 ∧ P (n+2)=P (n+1)+r) ∨
    (k=1 ∧ P (n+2)=P (n+1)+r ∧ P (n+3)=P (n+2)+r) ∨
    (k=2 ∧ P (n+2)=P (n+1)+s ∧ P (n+3)=P (n+2)+r ∧ P (n+4)=P (n+3)+r))

theorem frame (c : Code e P s r) (h : Rule P s r) {n} (a : Short P s n) :
    let k := label P s n
    Frame P s r n k ∧ Short P s (n+(k+2)) ∧ (k=0 → label P s (n+(k+2))≠2) := by
  have u := h n
  have w := h (n+1)
  have y := h (n+2)
  have ls := c.lt
  have a1 := c.step (n+1)
  have a2 := c.step (n+2)
  have a3 := c.step (n+3)
  have a4 := c.step (n+4)
  unfold Short at a
  simp only [Nat.add_assoc,Nat.reduceAdd] at w y a1 a2 a3 a4
  dsimp only
  unfold label
  by_cases sa : P (n+2)=P (n+1)+s
  · rw [ite_eq_left sa]
    have b3 : P (n+3)=P (n+2)+r := by clear w y a3 a4; omega
    have b4 : P (n+4)=P (n+3)+r := by clear w y a4; omega
    have a5 : P (n+5)=P (n+4)+s := by clear w u a1 a2 a3; omega
    exact ⟨⟨a,.inr (.inr ⟨rfl,sa,b3,b4⟩)⟩,a5,by omega⟩
  rw [ite_eq_right sa]
  have b2 := a1.resolve_left sa
  by_cases sb : P (n+3)=P (n+2)+s
  · rw [ite_eq_left sb]
    refine ⟨⟨a,.inl ⟨rfl,b2⟩⟩,sb,?_⟩
    have b4 : P (n+4)≠P (n+3)+s := by clear w y a4; omega
    intro _
    rw [ite_eq_right b4]
    split <;> omega
  rw [ite_eq_right sb]
  have b3 := a2.resolve_left sb
  have a4' : P (n+4)=P (n+3)+s := by clear u y a1 a2 a4; omega
  exact ⟨⟨a,.inr (.inl ⟨rfl,b2,b3⟩)⟩,a4',by omega⟩

def boundary (P : ℕ → ℕ) (s m : ℕ) : ℕ → ℕ
  | 0 => m
  | i+1 => boundary P s m i+(label P s (boundary P s m i)+2)

structure Parsed (P : ℕ → ℕ) (s r : ℕ) (I w : ℕ → ℕ) : Prop where
  link : ∀ i, I (i+1)=I i+(w i+2)
  frm : ∀ i, Frame P s r (I i) (w i)
  fh : ∀ i, w i=0 → w (i+1)≠2

theorem parse (c : Code e P s r) (h : Rule P s r) :
    ∃ I w, Parsed P s r I w := by
  have : ∃ n, Short P s n := by
    have u := h 0
    have := c.lt
    have x := c.step 0
    have y := c.step 1
    have z := c.step 2
    by_cases j : Short P s 0
    · exact ⟨0,j⟩
    by_cases k : Short P s 1
    · exact ⟨1,k⟩
    refine ⟨2,?_⟩
    unfold Short at j k ⊢
    simp only [Nat.reduceAdd] at j k x y z u ⊢
    omega
  obtain ⟨m,a⟩ := this
  let I := boundary P s m
  have ok (i : ℕ) : Short P s (I i) := by
    induction i with
    | zero => exact a
    | succ i ih => exact (frame c h ih).2.1
  exact ⟨I,fun i => label P s (I i),fun _ => rfl,
    fun i => (frame c h (ok i)).1,fun i => (frame c h (ok i)).2.2⟩

variable {I w : ℕ → ℕ}

theorem Parsed.inc (c : Parsed P s r I w) : StrictMono I := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [c.link]
  omega

theorem Parsed.digit (c : Parsed P s r I w) (i : ℕ) : w i ≤ 2 := by
  rcases (c.frm i).2 with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩ <;> omega

theorem Parsed.affine {K : Type*} [Field K] {V : ℕ → K} {p q : K}
    (c : Parsed P s r I w)
    (a : ∀ i, P (i+1)=P i+s → V i=A p (V (i+1)))
    (b : ∀ i, P (i+1)=P i+r → V i=B q (V (i+1))) (i : ℕ) :
    V (I i) = (if w i=0 then F p q else if w i=1 then G p q else H p q) (V (I (i+1))) := by
  obtain ⟨h,z⟩ := c.frm i
  rw [c.link,a _ h]
  rcases z with ⟨k,u⟩|⟨k,u,v⟩|⟨k,u,v,t⟩
  · rw [k,b (I i+1) u]; rfl
  · rw [k,b (I i+1) u,b (I i+2) v]; rfl
  · rw [k,a (I i+1) u,b (I i+2) v,b (I i+3) t]; rfl

#print axioms parse
#print axioms Parsed.affine
end CollatzConjecture.PulseThree


namespace CollatzConjecture.PulseThree

/-- Equal block labels specify equal physical offsets at every pulse in the block. -/
private theorem frame_offsets {P : ℕ → ℕ} {s r a b k : ℕ}
    (left : Frame P s r a k) (right : Frame P s r b k)
    (d : ℕ) (inside : d≤k+2) : P (a+d)+P b=P (b+d)+P a := by
  obtain ⟨a0,fa⟩ := left
  obtain ⟨b0,fb⟩ := right
  unfold Short at a0 b0
  rcases fa with ⟨rfl,ha⟩|⟨rfl,ha,ha'⟩|⟨rfl,ha,ha',ha''⟩ <;>
    rcases fb with ⟨hb,_⟩|⟨hb,_,_⟩|⟨hb,_,_,_⟩ <;> try omega
  all_goals interval_cases d
  all_goals try simp only [Nat.add_zero]
  all_goals omega

private theorem same_pulses {P I w : ℕ → ℕ} {s r : ℕ} (p : Parsed P s r I w)
    (d : ℕ) : ∀ i j, (∀ n, w (i+n)=w (j+n)) →
      P (I i+d)+P (I j)=P (I j+d)+P (I i) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j eq
    have w0 : w i=w j := by simpa using eq 0
    have left := p.frm i
    have right : Frame P s r (I j) (w i) := w0 ▸ p.frm j
    by_cases inside : d≤w i+2
    · exact frame_offsets left right d inside
    have later (n : ℕ) : w (i+1+n)=w (j+1+n) := by
      simpa only [Nat.add_assoc] using eq (1+n)
    have tail := ih (d-(w i+2)) (by omega) (i+1) (j+1) later
    have stop := frame_offsets left right (w i+2) le_rfl
    have li := p.link i
    have lj := p.link j
    rw [←w0] at lj
    rw [←li,←lj] at stop
    rw [show I (i+1)+(d-(w i+2))=I i+d by omega,
      show I (j+1)+(d-(w i+2))=I j+d by omega] at tail
    omega

/-- A repeated infinite block tail repeats the gap at every physical offset. -/
theorem Parsed.repeat_gap {e P I w : ℕ → ℕ} {s r i j : ℕ} (p : Parsed P s r I w)
    (c : HLTwoDistances.Code e P s r) (eq : ∀ n, w (i+n)=w (j+n)) (n : ℕ) :
    e (P (I i)+n)=e (P (I j)+n) := by
  obtain ⟨k,lo,hi⟩ := c.cover (P (I i)+n)
  have ge : I i ≤ k := by
    by_contra! z
    have := c.inc.monotone (show k+1 ≤ I i by omega)
    omega
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ge
  have first := same_pulses p m i j eq
  have next := same_pulses p (m+1) i j eq
  rw [← Nat.add_assoc (I i) m 1,← Nat.add_assoc (I j) m 1] at next
  by_cases pulse : P (I i)+n=P (I i+m)
  · rw [pulse,show P (I j)+n=P (I j+m) by omega,c.two,c.two]
  rw [c.one (I i+m) (P (I i)+n) (by omega) hi,c.one (I j+m) (P (I j)+n) (by omega) (by omega)]

#print axioms Parsed.repeat_gap
end CollatzConjecture.PulseThree

namespace CollatzConjecture.PulseThree
open HLTwoDistances (Code)
variable {e P I w : ℕ → ℕ} {s r : ℕ}

/- The pulse compression in HLScopeBands works at negative real roots as well. -/
private theorem between {z : ℝ} {Z : ℕ → ℝ}
    (v : ∀ i, e i = 1 → Z (i+1)-1=z*(Z i-1)) {i j : ℕ} (le : i ≤ j)
    (ones : ∀ k, i ≤ k → k < j → e k = 1) :
    Z j-1=z^(j-i)*(Z i-1) := by
  induction j,le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    rw [v j (ones j le (by omega)),ih (fun k h g => ones k h (by omega)),
      show j+1-i=j-i+1 by omega,pow_succ',mul_assoc]

theorem compress_negative (c : Code e P s r) {z : ℝ} (a : z < -1)
    (l : ∃ U : ℕ → ℝ, (Set.range U).Finite ∧ ∀ i, 2*z*U i = 2*z+2^(e i)*U (i+1)) :
    ∃ V : ℕ → ℝ, (Set.range V).Finite ∧
      ∀ n g, P (n+1)=P n+g → V (n+1)=(z^g/2)*(V n-1) := by
  obtain ⟨U,fin,step⟩ := l
  have p : z ≠ 0 := by linarith
  let Z (i : ℕ) := 2*(1-1/z)*U i-1
  have one (i : ℕ) (h : e i=1) : Z (i+1)-1=z*(Z i-1) := by
    have t := step i
    rw [h,pow_one] at t
    unfold Z
    field_simp
    linear_combination (1-z)*t
  have two (n : ℕ) : 2*Z (P n+1)=z*(Z (P n)-1) := by
    have t := step (P n)
    rw [c.two] at t
    unfold Z
    field_simp
    linear_combination (1-z)*t
  refine ⟨fun n => Z (P n+1),?_,fun n g h => ?_⟩
  · apply (fin.image (fun t => 2*(1-1/z)*t-1)).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨_,⟨P n+1,rfl⟩,rfl⟩
  have b : P n+1 ≤ P (n+1) := c.inc (Nat.lt_succ_self n)
  have t := between one b (fun k h g => c.one n k h g)
  have q := two (n+1)
  rw [t,← mul_assoc,← pow_succ',show P (n+1)-(P n+1)+1=g by omega] at q
  linarith

theorem cycle_of_finite {b : ℝ} (nz : b≠0) (bd : |b|≤2/5)
    {V : ℕ → ℝ} (d : Parsed P s r I w) (fin : (Set.range V).Finite)
    (step : ∀ i, V i = tokenMap b (w i) (V (i+1))) :
    ∃ i j : ℕ, i≠j ∧ ∀ k, w (i+k)=w (j+k) := by
  have := fin.to_subtype
  obtain ⟨i,j,ne,h⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨V k,k,rfl⟩ : Set.range V))
  have unique := @token_unique b nz bd V w fin d.digit d.fh step
  have eq (n : ℕ) : V (i+n) = V (j+n) := by
    induction n with
    | zero => exact congrArg Subtype.val h
    | succ n ih => exact (unique ih).2
  exact ⟨i,j,ne,fun k => (unique (eq k)).1⟩

theorem parsed_cycle {z b : ℝ} (a : z < -1) (nz : b ≠ 0) (bd : |b|≤2/5)
    (product : b*(z^s/2)*(z^r/2)=1) (unit : 1+1/(z^s/2)=b^2)
    (c : Code e P s r) (d : Parsed P s r I w)
    (l : ∃ U : ℕ → ℝ, (Set.range U).Finite ∧ ∀ i, 2*z*U i = 2*z+2^(e i)*U (i+1)) :
    ∃ i j : ℕ, i≠j ∧ ∀ k, w (i+k)=w (j+k) := by
  obtain ⟨V,fin,step⟩ := compress_negative c a l
  have zn : z ≠ 0 := by linarith
  have h (i g : ℕ) (u : P (i+1)=P i+g) : V i = 1+V (i+1)/(z^g/2) := by
    rw [step i g u]
    field_simp
    ring
  have m := d.affine (V:=V) (p:=z^s/2) (q:=z^r/2)
    (fun i => h i s) (fun i => h i r)
  have p : z^s/2 ≠ 0 := by exact div_ne_zero (pow_ne_zero _ zn) (by norm_num)
  have q : z^r/2 ≠ 0 := by exact div_ne_zero (pow_ne_zero _ zn) (by norm_num)
  have diff : z^s/2 ≠ z^r/2 := by
    intro eq
    have t := pow_lt_pow_right₀ (show 1 < |z| by rw [abs_of_neg (by linarith : z<0)]; linarith) c.lt
    rw [← abs_pow,← abs_pow,show z^s=z^r by linarith] at t
    exact (lt_irrefl _ t)
  obtain ⟨bp,bm⟩ := abs_le.mp bd
  obtain ⟨ne,id⟩ := normalize_of_ne p q product unit (by linarith) (by linarith) diff
  let W (i : ℕ) := (V (I i)-X b)/(Y b-X b)
  have den : Y b-X b ≠ 0 := sub_ne_zero.mpr ne.symm
  have v (i : ℕ) : V (I i) = C b (W i) := by
    unfold C W
    field_simp
    ring
  apply cycle_of_finite nz bd (V:=W) d
  · apply (fin.image (fun x => (x-X b)/(Y b-X b))).subset
    rintro _ ⟨i,rfl⟩
    exact ⟨_,⟨I i,rfl⟩,rfl⟩
  intro i
  have u := m i
  rw [v,v] at u
  have j : Function.Injective (C b) := fun _ _ t =>
    mul_left_cancel₀ den (add_left_cancel t)
  apply j
  unfold tokenMap
  split_ifs at u ⊢
  · exact u.trans (id _).1
  · exact u.trans (id _).2.1
  · exact u.trans (id _).2.2

#print axioms parsed_cycle
end CollatzConjecture.PulseThree

namespace CollatzConjecture.PulseThree
open HLTwoDistances (Code)
open HLScopeFilter (date)
variable {e P : ℕ → ℕ} {s r : ℕ}

def Signal (s r : ℕ) (z : ℝ) : Prop :=
  z < -1 ∧ z^(2*r+2*s)+2*z^(2*r+s)=16 ∧
  ∃ b : ℝ, b ≠ 0 ∧ |b| ≤ 2/5 ∧ b*(z^s/2)*(z^r/2)=1 ∧ 1+1/(z^s/2)=b^2

theorem exists_signal (odd : Odd s) (ps : 0<s) (sep : 2*s≤r) :
    ∃ z, Signal s r z := by
  obtain ⟨z,b,neg,nz,bd,m,u,v⟩ := real_root odd ps sep
  exact ⟨z,neg,v,b,nz,bd,m,u⟩

/-- A finite real solution at the negative spectral parameter forces
two identical gap tails, starting at distinct pulse positions. -/
theorem repeat_of_signal {z : ℝ} (t : Signal s r z)
    (c : Code e P s r) (rule : Rule P s r)
    (l : ∃ U : ℕ → ℝ, (Set.range U).Finite ∧ ∀ i, 2*z*U i=2*z+2^(e i)*U (i+1)) :
    ∃ a b : ℕ, a ≠ b ∧ ∀ n, e (a+n)=e (b+n) := by
  obtain ⟨a,_,_,nz,bd,m,u⟩ := t
  obtain ⟨I,w,d⟩ := parse c rule
  obtain ⟨i,j,ne,h⟩ := parsed_cycle a nz bd m u c d l
  exact ⟨_,_,fun he => ne (d.inc.injective (c.inc.injective he)),d.repeat_gap c h⟩

/-- A clock with these windows has a lower density at some radius. -/
theorem has_density (c : Code e P s r) (rule : Rule P s r) (inc : Monotone (date e)) :
    ∃ C, ∀ n, ((2*r+s)+1)*n ≤ (2*r+s)*date e n+C := by
  let U := 2*r+s
  have pu : 0<U := by unfold U; have := c.pos; omega
  have grow (k : ℕ) : (U+1)*k ≤ date e (U*k) := by
    induction k with
    | zero => simp
    | succ k h =>
      rw [Nat.mul_succ,Nat.mul_succ]
      have lo : date e (U*k)+U+3 ≤ date e (U*k+U) := (renewal c rule _).1
      omega
  refine ⟨(U+1)*U,fun n => ?_⟩
  have h := Nat.mod_lt n pu
  have t := Nat.mod_add_div n U
  have v := (grow (n/U)).trans (inc (Nat.mul_div_le n U))
  calc
    (U+1)*n ≤ (U+1)*(U*(n/U)+U) := Nat.mul_le_mul_left _ (by omega)
    _ = U*((U+1)*(n/U)) + (U+1)*U := by ring
    _ ≤ U*date e n + (U+1)*U := Nat.add_le_add_right (Nat.mul_le_mul_left U v) _

theorem radius_bound (c : Code e P s r) (rule : Rule P s r) (k : ℕ)
    (dens : ∃ C, ∀ n, (k+1)*n ≤ k*date e n+C) : 2*r+2*s ≤ 4*k := by
  let V := 2*r+2*s
  have cap (i : ℕ) : date e (V*i) ≤ (V+4)*i := by
    induction i with
    | zero => simp [date]
    | succ i h =>
      rw [Nat.mul_succ,Nat.mul_succ]
      have hi : date e (V*i+V) ≤ date e (V*i)+V+4 := (windows c rule _).2.1
      omega
  obtain ⟨C,h⟩ := dens
  have a := h (V*(C+1))
  have b := Nat.mul_le_mul_left k (cap (C+1))
  change V ≤ 4*k
  by_contra! bad
  have v := Nat.mul_le_mul_right (C+1) (show 4*k+1 ≤ V from bad)
  nlinarith only [a,b,v]

private theorem grow_pow {n m d : ℕ} (lo : m ≤ n) (base : 2^(m+d)<3^m) :
    2^(n+d) < 3^n := by
  induction n,lo using Nat.le_induction with
  | base => exact base
  | succ n _ ih => rw [show n+1+d=n+d+1 by omega,pow_succ,pow_succ]; omega

theorem positive (ps : 0<s) (sep : 2*s≤r) :
    2^(2*r+s+s+3+1)<3^(2*r+s+s)+2^(s+1)*3^(2*r+s) := by
  let U := 2*r+s
  have a := grow_pow (n:=U) (m:=5) (d:=2) (by unfold U; omega) (by decide)
  have b := grow_pow (n:=U+s) (m:=6) (d:=3) (by unfold U; omega) (by decide)
  have v := Nat.mul_lt_mul_of_pos_left a (by positivity : 0 < 2^(s+1))
  rw [← pow_add,show s+1+(U+2)=U+s+3 by omega] at v
  change 2^(U+s+3+1)<3^(U+s)+2^(s+1)*3^U
  rw [pow_succ]
  omega

#print axioms repeat_of_signal
#print axioms has_density
#print axioms radius_bound
#print axioms positive
end CollatzConjecture.PulseThree

namespace CollatzConjecture.PulseThree
open HLScopeFilter
open HLTwoDistances (Code)

variable {e P : ℕ → ℕ} {s r U H D : ℕ}

/- Use the HLScopeRenewal polynomial with counts 3 and 4.
The spectral parameter for decoding here is negative. -/
def plus (U H : ℕ) : Terms := [(U+H,1),(U,2^(H+1))]
def minus (U H : ℕ) : Terms := [(0,2^(U+H+3+1))]
def out (e : ℕ → ℕ) (U H i : ℕ) :=
  date e (i+(U+H))+date e (i+U)-(date e i+U+3)

structure Ready (e : ℕ → ℕ) (U H : ℕ) : Prop where
  windows : ∀ i, date e (i+U)=date e i+U+3 ∨ date e (i+(U+H))=date e i+(U+H)+4
  strict : ∀ i, e i < e (i+U)+e (i+(U+H))
  sign : leading (minus U H) < leading (plus U H)

theorem ready (c : Code e P s r) (rule : Rule P s r) (sep : 2*s≤r) :
    Ready e (2*r+s) s := by
  refine ⟨fun i => (renewal c rule i).2.2.1,fun i => (renewal c rule i).2.2.2,?_⟩
  simp only [plus,minus,leading,pow_zero,one_mul,mul_one,add_zero]
  exact positive c.pos sep

theorem Ready.mono (c : Ready e U H) : StrictMono (out e U H) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have := c.strict i
  have := c.windows i
  unfold out
  rw [show i+1+(U+H)=i+(U+H)+1 by omega,show i+1+U=i+U+1 by omega,date,date,date]
  omega

theorem Ready.powers (c : Ready e U H) (i : ℕ) :
    dot (plus U H) (power e) i = dot (minus U H) (power e) i + 1*2^(out e U H i) := by
  simp only [plus,minus,power,dot,one_mul,add_zero]
  rw [← pow_add,← pow_add]
  unfold out
  rcases c.windows i with h|h
  · rw [show date e (i+(U+H))+date e (i+U)-(date e i+U+3)=date e (i+(U+H)) by omega,
      show H+1+date e (i+U)=U+H+3+1+date e i by omega,add_comm]
  rw [show date e (i+(U+H))+date e (i+U)-(date e i+U+3)=H+1+date e (i+U) by omega,
    show date e (i+(U+H))=U+H+3+1+date e i by omega]

theorem eval_eq {z : ℝ} (t : Signal s r z) :
    HLScopeField.eval (2*z) (plus (2*r+s) s)=HLScopeField.eval (2*z) (minus (2*r+s) s) := by
  have a : z^(2*r+s+s)+2*z^(2*r+s)=16 := by
    rw [show 2*r+s+s=2*r+2*s by omega]
    exact t.2.1
  simp only [plus,minus,HLScopeField.eval,pow_zero,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
    one_mul,mul_one,add_zero,mul_pow]
  rw [pow_succ (2:ℝ) s,pow_succ (2:ℝ) (2*r+s+s+3),
      pow_add (2:ℝ) (2*r+s+s) 3,pow_add (2:ℝ) (2*r+s) s]
  linear_combination (2:ℝ)^(2*r+s)*2^s*a

#print axioms Ready.mono
#print axioms Ready.powers
#print axioms eval_eq
end CollatzConjecture.PulseThree


namespace CollatzConjecture.PulseThree.Selection

open HLScopeFilter HLScopeLagScore HLScopeRange HLPriority HLRestartPrice

variable {x y e f g : Seq} {p q : Terms} {d D : ℕ} {w : Seq}
variable {L : List Test} {F : ℕ → List Test}

def Drift (e f : Seq) : Prop :=
  ∃ B, ∀ i, date e i ≤ date f i+B ∧ date f i ≤ date e i+B

def Density (e : Seq) (k : ℕ) : Prop :=
  ∃ C, ∀ n, (k+1)*n ≤ k*date e n+C

open Classical in
noncomputable def index (P : ℕ → Prop) : ℕ :=
  if h : ∃ k, P k then Nat.find h else 0

noncomputable def radius (e : Seq) := index (Density e)

theorem density_radius {k : ℕ} (b : Density e k) : Density e (radius e) := by
  classical
  have t : ∃ k, Density e k := ⟨k,b⟩
  unfold radius index
  rw [dite_eq_left t]
  exact Nat.find_spec t

theorem Drift.symm (h : Drift e f) : Drift f e := by
  obtain ⟨B,b⟩ := h
  exact ⟨B,fun i => (b i).symm⟩

theorem Drift.density (h : Drift e f) (k : ℕ) (a : Density e k) : Density f k := by
  obtain ⟨B,b⟩ := h
  obtain ⟨C,c⟩ := a
  refine ⟨k*B+C,fun n => (c n).trans ?_⟩
  rw [← Nat.add_assoc,← Nat.mul_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left k (b n).1) C

theorem Drift.same (h : Drift e f) : radius e = radius f :=
  congrArg index (funext (fun k => propext ⟨h.density k,h.symm.density k⟩))

private theorem shift_date (e : Seq) (i j : ℕ) :
    date e (i+j) = date e i + date (fun n => e (i+n)) j := by
  induction j with
  | zero => simp [date]
  | succ j ih => rw [← Nat.add_assoc,date,ih,date,Nat.add_assoc]

theorem shift_back {i : ℕ} (h : Bounded (fun n => e (i+n))) : Bounded e := by
  obtain ⟨B,b⟩ := h
  have g : (Set.range (fun j : Fin i => e j.val)).Finite := Set.finite_range _
  obtain ⟨C,c⟩ := g.bddAbove
  refine ⟨max B C,fun n => ?_⟩
  rcases lt_or_ge n i with t|t
  · exact (c (show e n ∈ Set.range (fun j : Fin i => e j.val) from ⟨⟨n,t⟩,rfl⟩)).trans
      (le_max_right _ _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  exact (b k).trans (le_max_left _ _)

theorem drift_shift (b : Bounded e) (i : ℕ) : Drift e (fun n => e (i+n)) := by
  obtain ⟨B,h⟩ := b
  have a (n k : ℕ) : date e n ≤ date e (n+k) ∧ date e (n+k) ≤ date e n+B*k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc n k 1,date,Nat.mul_succ]
      have := h (n+k)
      omega
  refine ⟨date e i+B*i,fun n => ?_⟩
  have q := a n i
  rw [Nat.add_comm n i,shift_date] at q
  omega

theorem bounded_cons (b : Bounded e) (j : ℕ) : Bounded (cons j e) := by
  obtain ⟨B,h⟩ := b
  refine ⟨max j B,?_⟩
  rintro (_|n)
  · exact le_max_left _ _
  exact (h n).trans (le_max_right _ _)

theorem radius_cons (b : Bounded e) (j : ℕ) : radius (cons j e) = radius e := by
  have h : (fun n => cons j e (1+n)) = e := by
    funext n
    rw [Nat.add_comm]
    rfl
  exact (drift_shift (bounded_cons b j) 1).same.trans (congrArg radius h)

private theorem den_compare (s : Schedule x e p q d D w)
    {i j : ℕ} (h : den e p q i ≤ den e p q j) :
    w i + date e j ≤ w j + date e i := by
  have hd : 0 < D := by
    have a := s.oddD
    by_contra! bad
    rw [show D=0 by omega] at a
    exact (by decide : ¬Nat.Coprime 0 2) a
  have hd' : 0 < (D:ℝ) := by exact_mod_cast hd
  have a : (D:ℝ)*2^(w i+date e j) ≤ (D:ℝ)*2^(w j+date e i) := by
    rw [pow_add,pow_add,← mul_assoc,← mul_assoc,← den_eq s,← den_eq s]
    have b := mul_le_mul_of_nonneg_left h
      (show 0 ≤ (2:ℝ)^date e i*2^date e j by positivity)
    linarith only [b]
  exact (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp (le_of_mul_le_mul_left a hd')

theorem drift_signed (s : Schedule x e p q d D w) (b : Bounded e) :
    Drift e (fun n => w (n+1)-w n) := by
  let f := den e p q
  have f0 : (Set.range f).Nonempty := ⟨f 0,0,rfl⟩
  obtain ⟨_,⟨i,rfl⟩,m⟩ := Set.exists_min_image _ id (finite_den b p q) f0
  obtain ⟨_,⟨j,rfl⟩,M⟩ := Set.exists_max_image _ id (finite_den b p q) f0
  have eq (n : ℕ) : w n = date (fun k => w (k+1)-w k) n + w 0 := by
    induction n with
    | zero => simp [date]
    | succ n ih =>
      rw [date]
      have v : w n < w (n+1) := s.inc (Nat.lt_succ_self n)
      omega
  refine ⟨date e i + w j + w 0,fun n => ?_⟩
  have a := den_compare s (i:=i) (j:=n) (m _ ⟨n,rfl⟩)
  have t := den_compare s (i:=n) (j:=j) (M _ ⟨n,rfl⟩)
  have := eq n
  omega

def Full (L : List Test) (F : ℕ → List Test) (e : Seq) : Prop :=
  Bounded e ∧ ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) →
    Bounded f → radius f=radius e → keep (tests L) e f →
    keep (F (radius e)) e f → keep (F (radius e)) f e

theorem Full.transfer (h : Full L F e) (b : Bounded f) (q : radius f=radius e)
    (u : keep (tests L) e f) (v : keep (F (radius e)) e f) : Full L F f := by
  refine ⟨b,?_⟩
  intro y g a r bg j w t
  rw [q] at t ⊢
  exact (h.2 a r bg (j.trans q) (u.trans w) (v.trans t)).trans v

noncomputable def adaptive (L : List Test) (F : ℕ → List Test) : Test where
  holds := Full L F
  tail := by
    intro e h i
    obtain ⟨B,b⟩ := h.1
    exact h.transfer ⟨B,fun n => b (i+n)⟩ (drift_shift h.1 i).same.symm
      (keep_tail _ e i) (keep_tail _ e i)
  signed := by
    intro x e p q d D w s h
    exact h.transfer (output_bounded s h.1) (drift_signed s h.1).same.symm
      (keep_signed _ s) (keep_signed _ s)

theorem adaptive_stable (st : Stable L) (su : ∀ k, Stable (F k)) :
    Stable (adaptive L F :: L) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl|m
  · intro e h j
    change Full L F e at h
    exact h.transfer (bounded_cons h.1 j) (radius_cons h.1 j)
      (fun _ m b => stable_tests st _ m b j) (fun _ m b => su _ _ m b j)
  exact st _ m

private theorem maximize (K : List Test) {A : Seq → Prop} (h : Available A) :
    ∃ x e, Marks x e ∧ HasUnboundedOrbit (x 0) ∧ A e ∧
      ∀ {y f}, Marks y f → HasUnboundedOrbit (y 0) → A f → keep K e f → keep K f e := by
  induction K generalizing A with
  | nil =>
    obtain ⟨x,e,hx,u,a⟩ := h
    exact ⟨x,e,hx,u,a,fun _ _ _ _ _ m => by simp at m⟩
  | cons t K ih =>
    let B (g : Seq) := A g ∧ (Available (fun f => A f ∧ t.holds f) → t.holds g)
    have ha : Available B := by
      by_cases r : Available (fun f => A f ∧ t.holds f)
      · obtain ⟨x,e,hx,u,a,b⟩ := r
        exact ⟨x,e,hx,u,a,fun _ => b⟩
      obtain ⟨x,e,hx,u,a⟩ := h
      exact ⟨x,e,hx,u,a,fun v => (r v).elim⟩
    obtain ⟨x,e,hx,u,⟨a,b⟩,k⟩ := ih ha
    refine ⟨x,e,hx,u,a,?_⟩
    intro y f hy uy ay r z hz q
    rcases List.mem_cons.mp hz with rfl|g
    · exact b ⟨y,f,hy,uy,ay,q⟩
    exact k hy uy ⟨ay,fun v => r t List.mem_cons_self (b v)⟩
      (fun w m => r w (List.mem_cons_of_mem _ m)) z g q

theorem force (h : Compared (adaptive L F :: L) x e) (b : Bounded e) : Full L F e := by
  let A (f : Seq) := Bounded f ∧ radius f=radius e ∧ keep (tests L) e f
  have z : Available A := ⟨x,e,h.marks,h.escapes,b,rfl,fun _ _ => id⟩
  obtain ⟨y,f,hy,u,⟨bf,q,k⟩,maxi⟩ := maximize (F (radius e)) z
  have a : Full L F f := by
    refine ⟨bf,?_⟩
    intro w g hw v bg r w0 t
    rw [q] at t ⊢
    exact maxi hw v ⟨bg,r.trans q,k.trans w0⟩ t
  have p : keep (tests (adaptive L F :: L)) e f := by
    intro t ht l
    rcases (show t=adaptive L F ∨ t ∈ tests L by
        simpa [tests,or_left_comm,or_assoc,or_comm] using ht) with rfl|m
    · exact a
    exact k t m l
  exact (h.compare hy u p).1 (adaptive L F) (by simp [tests]) a

theorem suffix (h : Compared (adaptive L F :: L) x e) (i : ℕ)
    (s : Schedule (fun n => x (i+n)) (fun n => e (i+n)) p q d D w)
    (b : Bounded (fun n => e (i+n))) :
    keep (F (radius (fun n => e (i+n)))) (fun n => w (n+1)-w n) (fun n => e (i+n)) := by
  have a := (force h (shift_back b)).transfer b
    (drift_shift (shift_back b) i).same.symm (keep_tail _ e i) (keep_tail _ e i)
  have u := HLScopeCommon.unb_shift h.marks h.escapes i
  have g := s.admissible (HLScopeCommon.pos_shift h.marks i) u
  exact a.2 g.output (g.unbounded u) (output_bounded s b) (drift_signed s b).same.symm
    (keep_signed _ s) (keep_signed _ s)

theorem root {K : Type} [Field K] [CharZero K] {R : K}
    (h : Compared (adaptive L F :: L) x e) (i : ℕ)
    (s : Schedule (fun n => x (i+n)) (fun n => e (i+n)) p q d D w)
    (b : Bounded (fun n => e (i+n)))
    (m : fieldTest R ∈ F (radius (fun n => e (i+n))))
    (z : HLScopeField.eval R p=HLScopeField.eval R q) :
    HLScopeField.Light R (fun n => e (i+n)) :=
  suffix h i s b _ m (HLScopeField.entry s b z)

#print axioms adaptive_stable
#print axioms force
#print axioms suffix
#print axioms root
#print axioms density_radius
#print axioms drift_shift
#print axioms drift_signed

end CollatzConjecture.PulseThree.Selection

namespace CollatzConjecture.PulseThree

open HLScopeFilter HLScopeLagScore HLPriority HLRestartPrice HLTwoDistances
open PulseThree.Selection (adaptive radius density_radius)
variable {e x P : Seq} {s r U H : ℕ}

theorem Ready.schedule (m : Ready e U H) (hx : Marks x e) :
    Schedule x e (plus U H) (minus U H) (U+H) 1 (out e U H) := by
  refine ⟨hx,?_,?_,m.sign,by decide,m.mono,m.powers,?_⟩
  · simp [Fits,plus]
  · simp [Fits,minus]
  · simp [Nat.ModEq,Nat.mod_one]

def signalTest (s r : ℕ) : Test where
  holds := fun e => ∃ z, Signal s r z ∧ HLScopeRange.Light (2*z) e
  tail := by
    rintro e ⟨z,t,l⟩ i
    exact ⟨z,t,(spectral (2*z)).tail l i⟩
  signed := by
    rintro x e p q d D w a ⟨z,t,l⟩
    exact ⟨z,t,HLScopeRange.transfer a l⟩

def signals (k : ℕ) : List Test :=
  (List.range (4*k+1)).flatMap fun i =>
    (List.range (4*k+1)).map fun j => signalTest i j

theorem signals_stable (k : ℕ) : Stable (signals k) := by
  intro t h
  obtain ⟨s,_,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  rintro e ⟨z,t,l⟩ j
  exact ⟨z,t,spectral_prefix (show 2*z≠0 by linarith [t.1]) l j⟩

noncomputable def suite (L : List Test) := adaptive L signals :: L

theorem stable {L : List Test} (st : Stable L) : Stable (suite L) :=
  Selection.adaptive_stable st signals_stable

/-- Every length and all suffixes at one choice of escaping witness. -/
theorem no_tail {L : List Test} (h : Compared (suite L) x e)
    (i : ℕ) (c : Code (fun n => e (i+n)) P s r) (rule : Rule P s r)
    (odd : Odd s) (sep : 2*s≤r) : False := by
  let f := fun n => e (i+n)
  have hx := HLScopeCommon.shift h.marks i
  have hu := HLScopeCommon.unb_shift h.marks h.escapes i
  have bound := radius_bound c rule (radius f)
    (density_radius (k:=2*r+s) (has_density c rule hx.inc.monotone))
  have mem : signalTest s r ∈ signals (radius f) :=
    List.mem_flatMap.mpr ⟨s,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨r,List.mem_range.mpr (by omega),rfl⟩⟩
  have a := (ready c rule sep).schedule hx
  obtain ⟨z,t⟩ := exists_signal odd c.pos sep
  have gain := HLScopeField.entry a c.bounded (eval_eq t)
  have lit : ∃ y, Signal s r y ∧ HLScopeRange.Light (2*y) f :=
    Selection.suffix (L:=L) (F:=signals) h i a c.bounded _ mem ⟨z,t,gain⟩
  obtain ⟨y,q,l⟩ := lit
  obtain ⟨j,k,ne,w⟩ := repeat_of_signal q c rule l.2
  exact ne (HLScopeLift.distinct hx hu w)

structure Remaining (L : List Test) (x e : Seq) : Prop where
  prior : First (suite L) x e
  clear : ∀ (i : ℕ) (P : Seq) (s r : ℕ), Code (fun n => e (i+n)) P s r →
    Rule P s r → Odd s → 2*s≤r → False

theorem reduce (L : List Test) {m : ℕ} (hp : 0 < m) (hu : HasUnboundedOrbit m) :
    ∃ x e, Remaining L x e := by
  obtain ⟨x,e,h⟩ := choose_first (suite L) hp hu
  exact ⟨x,e,h,fun i _ _ _ c => no_tail h.compared i c⟩

theorem noDivergentOrbit_iff (L : List Test) :
    NoDivergentOrbit ↔ ¬ ∃ x e, Remaining L x e := by
  constructor
  · rintro h ⟨x,e,f⟩
    exact ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp f.prior.escapes)
      (h (x 0) (HLScopeCommon.pos_shift f.prior.marks 0))
  intro h n hp
  by_contra bad
  exact h (reduce L hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms Ready.schedule
#print axioms stable
#print axioms no_tail
#print axioms reduce
#print axioms noDivergentOrbit_iff
end CollatzConjecture.PulseThree
