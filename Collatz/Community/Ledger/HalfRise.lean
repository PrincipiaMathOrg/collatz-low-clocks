import Collatz.Community.Ledger.RatioReset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic

/-!
# Bounded actual gaps from one half-integral opening

See n-a6b36922c1, result 2. Work in the true odd phases of HLPhaseBudget.Row.
The bound on all finite costs is the bound on their supremum. The function q
in the internal argument equals twice the comparison. We bound heights by
convexity of the accumulated clocks on a fixed period. Only the negative
trajectories admitted on a long flat interval need to repeat.

The final statement common_gaps permits a nonunit opening and arbitrary
initial height. It bounds the actual odd exponents on every ray in the
component after a common hit. Existence of such an opening is an assumption.
-/

namespace CollatzConjecture.HalfRise
open Function

/-- Dyadic exponent in the odd map of the negative half-line. -/
def g (r : ℕ) : ℕ := (3*r-1).factorization 2

/-- Absolute value of the next negative odd iterate. -/
def T (r : ℕ) : ℕ := (3*r-1)/2^g r

def clock (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => clock r j + g (T^[j] r)

theorem minus {r : ℕ} (o : r%2=1) :
    1 ≤ g r ∧ (T r)%2=1 ∧ 2^g r * T r + 1 = 3*r := by
  have nz : 3*r-1 ≠ 0 := by omega
  have ho : ¬ 2 ∣ T r := Nat.not_dvd_ordCompl Nat.prime_two nz
  have eq : 2^g r*T r = 3*r-1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  rw [Nat.dvd_iff_mod_eq_zero] at ho
  refine ⟨?_,by omega,by omega⟩
  by_contra! small
  rw [show g r=0 by omega,pow_zero,one_mul] at eq
  omega

private theorem valuation_lt_absurd {i j x y z : ℕ} (o : x%2=1) (lt : i < j)
    (h : 2^(i+1) ∣ z) (eq : 2^i*x+2^j*y=z) : False := by
  have dz : 2^(i+1) ∣ 2^i*x+2^j*y := eq.symm ▸ h
  have dy : 2^(i+1) ∣ 2^j*y := dvd_mul_of_dvd_left (pow_dvd_pow 2 lt) _
  have dx : 2^(i+1) ∣ 2^i*x := (Nat.dvd_add_iff_left dy).mpr dz
  obtain ⟨t,ht⟩ := dx
  rw [pow_succ,mul_assoc] at ht
  have := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) ht
  omega

theorem reflect {x y e r H : ℕ} (rel : 2^e*y=3*x+1) (yo : y%2=1)
    (ro : r%2=1) (split : x+r=H) (dvd : 2^(g r+1) ∣ H) :
    e=g r ∧ 2^e*(y + T r)=3*H := by
  have hr := minus ro
  have eq : 2^e*y+2^g r*T r=3*H := by omega
  have p : 2^(g r+1) ∣ 3*H := dvd_mul_of_dvd_right dvd _
  have same : e=g r := by
    rcases lt_trichotomy e (g r) with lt|he|gt
    · exact (valuation_lt_absurd yo lt ((pow_dvd_pow 2 (Nat.succ_le_succ lt.le)).trans p) eq).elim
    · exact he
    exact (valuation_lt_absurd hr.2.1 gt p ((add_comm _ _).trans eq)).elim
  exact ⟨same,by rw [← same] at eq; rw [mul_add]; exact eq⟩

theorem minus_odd {r : ℕ} (ro : r%2=1) (n : ℕ) : (T^[n] r)%2=1 := by
  induction n with
  | zero => exact ro
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (minus ih).2.1

theorem track_minus (z e : ℕ → ℕ) (a r n : ℕ)
    (step : ∀ i, 2^(e i)*z (i+1)=3*z i+1)
    (odd : ∀ i, z i%2=1) (ro : r%2=1)
    (dvd : 2^(clock r n+1) ∣ z a + r) :
    (∀ j, j < n → e (a+j)=g (T^[j] r)) ∧
    2^(clock r n)*(z (a+n) + T^[n] r)=3^n*(z a+r) := by
  induction n with
  | zero => simp [clock]
  | succ n ih =>
    have sm : clock r n+1 ≤ clock r (n+1)+1 := by rw [clock]; omega
    obtain ⟨prev,eq⟩ := ih ((pow_dvd_pow 2 sm).trans dvd)
    have p : 2^(g (T^[n] r)+1) ∣ z (a+n)+T^[n] r := by
      have t := dvd_mul_of_dvd_right dvd (3^n)
      rw [← eq,clock,add_assoc,pow_add] at t
      exact Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos _) t
    obtain ⟨he,hs⟩ := reflect (step (a+n)) (odd _) (minus_odd ro n) rfl p
    constructor
    · intro j hj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
      · exact he
      exact prev _ lt
    rw [clock,pow_add,mul_assoc,← he,iterate_succ_apply',← Nat.add_assoc,hs,pow_succ',
        mul_assoc 3,← eq,mul_left_comm]


end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise

/-- Along each residue class of the period, an interior strict rise
propagates to the right margin. The left margin costs at most three
units per site. -/
theorem convex_cap (h : ℕ → ℕ) (p a b m R : ℕ) (pp : 0 < p)
    (inc : ∀ i, h (i+1) ≤ h i + 3) (left : h a ≤ R)
    (right : ∀ i, a ≤ i → i ≤ b → b ≤ i + (m + 2*p) → h i ≤ R)
    (conv : ∀ i, a+m ≤ i → i+2*p+m ≤ b → 2*h (i+p) ≤ h i + h (i+2*p)) :
    ∀ i, a ≤ i → i ≤ b → h i ≤ R + 3*(m+p) := by
  have grow (j : ℕ) (aj : a ≤ j) : h j ≤ R + 3*(j-a) := by
    induction j, aj using Nat.le_induction with
    | base => simpa using left
    | succ j aj ih => have := inc j; omega
  intro i ai ib
  by_contra hi
  have bad : ∃ j, a ≤ j ∧ j ≤ b ∧ R + 3*(m+p) < h j := ⟨i,ai,ib,by omega⟩
  have climb (t : ℕ) :
      ∃ j, t ≤ j ∧ a+m+p < j ∧ j ≤ b ∧ h (j-p) < h j ∧ R + 3*(m+p) < h j := by
    induction t with
    | zero =>
      let j := Nat.find bad
      obtain ⟨aj,jb,large⟩ : a ≤ j ∧ j ≤ b ∧ R + 3*(m+p) < h j := Nat.find_spec bad
      have low : a+m+p < j := by have := grow j aj; omega
      refine ⟨j,Nat.zero_le _,low,jb,?_,large⟩
      have earlier := Nat.find_min bad (show j-p < Nat.find bad from
        (show j-p < j by omega))
      by_contra weak
      exact earlier ⟨by omega,by omega,by omega⟩
    | succ t ih =>
      obtain ⟨j,tj,low,jb,rise,large⟩ := ih
      have room : j + (m + 2*p) < b := by
        by_contra slow
        have := right j (by omega) jb (by omega)
        omega
      have v := conv (j-p) (by omega) (by omega)
      rw [show j-p+p=j by omega,show j-p+2*p=j+p by omega] at v
      exact ⟨j+p,by omega,by omega,by omega,by rw [Nat.add_sub_cancel]; omega,by omega⟩
  obtain ⟨j,bj,_,jb,_⟩ := climb (b+1)
  omega

/-- Bounds on every high excursion, together with arbitrarily late
returns below the threshold, give a pointwise bound everywhere. -/
theorem islands (h : ℕ → ℕ) (H R : ℕ) (down : ∀ a, ∃ b, a ≤ b ∧ h b < H)
    (cap : ∀ a b, a < b → (a = 0 ∨ h a ≤ H+3) →
      (∀ i, a ≤ i → i < b → H ≤ h i) → h b < H → ∀ i, a ≤ i → i < b → h i ≤ R)
    (inc : ∀ i, h (i+1) ≤ h i+3) : ∀ i, h i ≤ H+R := by
  have start (i : ℕ) (high : H ≤ h i) :
      ∃ a, a ≤ i ∧ (a = 0 ∨ h a ≤ H+3) ∧ ∀ j, a ≤ j → j ≤ i → H ≤ h j := by
    induction i with
    | zero => exact ⟨0,le_rfl,Or.inl rfl,fun j _ hj => by rw [show j=0 by omega]; exact high⟩
    | succ i ih =>
      by_cases past : H ≤ h i
      · obtain ⟨a,ai,beg,rest⟩ := ih past
        refine ⟨a,by omega,beg,fun j aj ji => ?_⟩
        by_cases e : j=i+1
        · rw [e]; exact high
        exact rest j aj (by omega)
      have rise := inc i
      exact ⟨i+1,le_rfl,Or.inr (by omega),fun j lo up => by rw [le_antisymm up lo]; exact high⟩
  intro i
  by_cases hi : H ≤ h i
  · obtain ⟨a,ai,beg,rest⟩ := start i hi
    let b := Nat.find (down i)
    obtain ⟨ib,low⟩ : i ≤ b ∧ h b < H := Nat.find_spec (down i)
    have strict : i < b := by
      by_cases eq : i=b
      · rw [← eq] at low; omega
      omega
    have segment (j : ℕ) (aj : a ≤ j) (jb : j < b) : H ≤ h j := by
      rcases le_total j i with le|le
      · exact rest j aj le
      exact le_of_not_gt (fun lo => Nat.find_min (down i) jb ⟨le,lo⟩)
    have := cap a b (by omega) beg segment low i ai strict
    omega
  omega

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise

/-- When the sign vanishes, powers of two propagate backwards and powers of
three forwards. The integer q may represent twice a half-integral center. -/
theorem center_dvd (q d : ℕ → ℕ) (a b : ℕ) (lo : ∀ i, 1 ≤ d i)
    (flat : ∀ i, a ≤ i → i < b → 2^d i*q (i+1) = 3*q i)
    (i : ℕ) (ai : a ≤ i) (ib : i ≤ b) :
    2^(b-i)*3^(i-a) ∣ q i := by
  have cp : Nat.Coprime 2 3 := by decide
  apply ((cp.pow_left (b-i)).pow_right (i-a)).mul_dvd_of_dvd_of_dvd
  · induction ib using Nat.decreasingInduction with
    | self => simp
    | of_succ j jb ih =>
      apply (cp.pow_left _).dvd_of_dvd_mul_left
      rw [← flat j ai jb, show b-j=1+(b-(j+1)) by omega, pow_add]
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (lo j)) (ih (by omega))
  · induction i,ai using Nat.le_induction with
    | base => simp
    | succ j aj ih =>
      apply ((cp.symm.pow_left _).pow_right (d j)).dvd_of_dvd_mul_left
      rw [flat j aj ib, show j+1-a=(j-a)+1 by omega, pow_succ']
      exact Nat.mul_dvd_mul (dvd_refl _) (ih (by omega))

/-- A positive center cannot have zero sign forever, since q a is finite. -/
theorem center_ends (q d : ℕ → ℕ) (pos : ∀ i, 0 < q i) (lo : ∀ i, 1 ≤ d i)
    (a : ℕ) : ∃ i, a ≤ i ∧ 2^d i*q (i+1) ≠ 3*q i := by
  by_contra h
  have flat (i : ℕ) (ai : a ≤ i) (_ : i < a+q a) : 2^d i*q (i+1)=3*q i :=
    by_contra fun e => h ⟨i,ai,e⟩
  have dvd := center_dvd q d a (a+q a) lo flat a le_rfl (by omega)
  simp only [Nat.add_sub_cancel_left,Nat.sub_self,pow_zero,Nat.mul_one] at dvd
  exact Nat.lt_two_pow_self.not_ge (Nat.le_of_dvd (pos a) dvd)

/-- Removing the common odd residue from a scaled center yields a positive
odd 3-unit, while preserving the requested divisibility of its translate. -/
private theorem center_offset (D M r k : ℕ) (kp : 0 < k) (size : r < 2^M)
    (ru : r%3 ≠ 0) (ro : r%2=1) :
    ∃ t, t%2=1 ∧ t%3 ≠ 0 ∧ t+r = 2^(D+1)*(2^M*3*k) := by
  have big : 2^M ≤ 2^M*(2^D*k) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) kp)
  have eq : 2^(D+1)*(2^M*3*k) = 6*(2^M*(2^D*k)) := by
    rw [pow_succ]
    ring
  rw [eq]
  exact ⟨6*(2^M*(2^D*k))-r,by omega,by omega,by omega⟩

/-- The two shifts by opposite multiples of the period give admissible unit
starts without any sign hypothesis on the candidate heights. -/
theorem split_center (q D P L M r : ℕ) (pos : 0 < q) (size : r < 2^M)
    (dvd : 2^(D+L+M+1)*3^(P+1) ∣ q) (ru : r%3 ≠ 0) (ro : r%2=1) :
    ∃ x y, x%2=1 ∧ x%3 ≠ 0 ∧ y%2=1 ∧ y%3 ≠ 0 ∧
      3^P*(x+r)=2^L*q ∧ 2^L*(y+r)=3^P*q ∧
      2^(D+1) ∣ (x+r) ∧ 2^(D+1) ∣ (y+r) := by
  obtain ⟨s,rfl⟩ := dvd
  have sp : 0 < s := by
    by_contra! e
    have : s=0 := by omega
    simp [this] at pos
  obtain ⟨x,xo,xu,ex⟩ := center_offset D M r (2^(L+L)*s)
    (Nat.mul_pos (Nat.two_pow_pos _) sp) size ru ro
  obtain ⟨y,yo,yu,ey⟩ := center_offset D M r (3^(P+P)*s)
    (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 3)) sp) size ru ro
  refine ⟨x,y,xo,xu,yo,yu,?_,?_,⟨_,ex⟩,⟨_,ey⟩⟩
  · rw [ex]
    simp only [pow_add]
    ring
  · rw [ey]
    simp only [pow_add]
    ring

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise

/-- A sufficiently long interval of high visitor heights starts with small normalized defect. -/
theorem small_defect (F D : ℕ → ℝ) (d h : ℕ → ℕ) (B : ℝ) (bc : 1 ≤ B)
    (flo : ∀ i, 1 ≤ F i) (fhi : ∀ i, F i ≤ B)
    (fr : ∀ i, 3*F i=1+2^d i*F (i+1))
    (dhi : ∀ i, D i ≤ F i)
    (dr : ∀ i, 3*D i=(1:ℝ)/2^h i+2^d i*D (i+1)) :
    ∃ H t : ℕ, 2 ≤ H ∧ 1 ≤ t ∧ ∀ i,
      (∀ j, i ≤ j → j < i+t → H ≤ h j) → D i < 1/6 := by
  have bp : 0 < B := by linarith
  let s : ℝ := 1/(12*B)
  let delta : ℝ := s/(3*B)
  have sp : 0 < s := by dsimp [s]; positivity
  have dp : 0 < delta := by dsimp [delta]; positivity
  have initial : (2*s)*B = 1/6 := by dsimp [s]; field_simp; norm_num
  have fee : delta*(3*B)=s := div_mul_cancel₀ _ (by positivity)
  obtain ⟨H, hH⟩ := exists_nat_gt (12*B)
  obtain ⟨t, ht⟩ := exists_nat_gt (1/delta)
  have duration : 1 < (t:ℝ)*delta := (div_lt_iff₀ dp).mp ht
  refine ⟨H+2, t+1, by omega, by omega, ?_⟩
  intro i high
  by_contra! start
  have slope (k : ℕ) (hk : k ≤ t+1) :
      (2*s+(k:ℝ)*delta)*F (i+k) ≤ D (i+k) := by
    induction k with
    | zero =>
      simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.add_zero] using
        (mul_le_mul_of_nonneg_left (fhi i) (by positivity : 0 ≤ 2*s)).trans (initial.le.trans start)
    | succ k ih =>
      let j := i+k
      let r := 2*s+(k:ℝ)*delta
      have prev : r*F j ≤ D j := ih (by omega)
      have hj : H ≤ h j := by
        have highj := high (i+k) (by omega) (by omega)
        dsimp [j]; omega
      have small : 1/(2:ℝ)^h j ≤ s := by
        apply one_div_le_one_div_of_le (by positivity : 0 < 12*B)
        have size : (H:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast (Nat.lt_two_pow_self (n := H)).le
        exact (hH.le.trans size).trans (pow_le_pow_right₀ (by norm_num) hj)
      have cost : (2:ℝ)^d j * F (j+1) ≤ 3*B := by linarith only [fr j, fhi j]
      have room := (mul_le_mul_of_nonneg_left cost dp.le).trans fee.le
      have base : 2*s ≤ r := le_add_of_nonneg_right (by positivity)
      have scaledF := congrArg (fun z : ℝ => r*z) (fr j)
      have next : (2:ℝ)^d j * ((r+delta)*F (j+1)) ≤ 2^d j*D (j+1) := by
        linarith only [dr j, scaledF, prev, small, room, base]
      have advance := le_of_mul_le_mul_left next (by positivity : 0 < (2:ℝ)^d j)
      simpa only [r, j, Nat.cast_succ, add_mul, one_mul, ← add_assoc] using advance
  have finish := slope t (by omega)
  have highcost : 1 < 2*s+(t:ℝ)*delta := by linarith only [duration, sp]
  have contradiction := mul_lt_mul_of_pos_right highcost (by linarith only [flo (i+t)] : 0 < F (i+t))
  linarith only [contradiction, finish, dhi (i+t)]


end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise

/-- On a zero-charge transition the normalized carry loses at most a
factor two, and above twice the phase cost it grows by a uniform factor. -/
theorem ratio_steps {f f' n n' c : ℝ} {e d h h' : ℕ}
    (lo : 1 ≤ f) (lo' : 1 ≤ f') (nc : 1 ≤ n) (cp : 0 < c)
    (fc : 6*c*f ≤ 1) (fr : 3*f = 1 + 2^d*f') (nr : 2^e*n'+1 = 3*n)
    (hr : e+h' = h+d) :
    n/(2^h*f) ≤ 2*(n'/(2^h'*f')) ∧
      (2*f ≤ n → (1+c)*(n/(2^h*f)) ≤ n'/(2^h'*f')) := by
  have fp : 0 < f := lt_of_lt_of_le zero_lt_one lo
  have fp' : 0 < f' := lt_of_lt_of_le zero_lt_one lo'
  have np : 0 < n := lt_of_lt_of_le zero_lt_one nc
  have he : (2:ℝ)^e * n' = 3*n-1 := by linarith only [nr]
  have hd : (2:ℝ)^d * f' = 3*f-1 := by linarith only [fr]
  have q : n'/(2^h'*f') = (3*n-1)/(2^h*(3*f-1)) := by
    rw [← he, ← hd, ← mul_assoc ((2:ℝ)^h), ← pow_add, ← hr, pow_add, mul_assoc]
    exact (mul_div_mul_left _ _ (by positivity : (2:ℝ)^e ≠ 0)).symm
  have bot : 0 < (2:ℝ)^h*(3*f-1) := by rw [← hd]; positivity
  have top : 0 < (2:ℝ)^h*f := by positivity
  rw [q]
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ top bot, mul_left_comm n,
      mul_left_comm (2*(3*n-1))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right nc fp.le, np, fp]
  · intro hn
    rw [← mul_div_assoc, div_le_div_iff₀ top bot, mul_left_comm ((1+c)*n),
      mul_left_comm (3*n-1)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_right fc np.le, mul_pos cp np, hn]

/-- The same small constant controls the opening and the growth condition. -/
theorem ratio_start (B : ℝ) (bc : 1 ≤ B) (H : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ f n : ℝ, ∀ h : ℕ,
      1 ≤ f → f ≤ B → 1 ≤ n → h ≤ H → 6*c*f ≤ 1 ∧ c ≤ n/(2^h*f) := by
  let M := (2:ℝ)^H*B
  have bp : 0 < B := lt_of_lt_of_le zero_lt_one bc
  have bm : B ≤ M := le_mul_of_one_le_left bp.le (one_le_pow₀ (by norm_num))
  have om := bc.trans bm
  have mp : 0 < M := lt_of_lt_of_le zero_lt_one om
  let c := 1/(6*M)
  have cp : 0 < c := by unfold c; positivity
  have ce : c*(6*M) = 1 := div_mul_cancel₀ _ (by positivity)
  have cu : c ≤ 1 := by
    calc
      c ≤ c*(6*M) := le_mul_of_one_le_right cp.le (by linarith only [om])
      _ = 1 := ce
  refine ⟨c, cp, cu, ?_⟩
  intro f n h hf hB hn hH
  have fp : 0 < f := lt_of_lt_of_le zero_lt_one hf
  have prod : (2:ℝ)^h*f ≤ M :=
    mul_le_mul (pow_le_pow_right₀ (by norm_num) hH) hB fp.le (by positivity)
  constructor
  · linarith only [ce, mul_le_mul_of_nonneg_left (hB.trans bm) cp.le]
  · apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^h*f)).mpr
    have hh : (2:ℝ)^h*f ≤ 6*M := by linarith only [prod, mp]
    exact (mul_le_mul_of_nonneg_left hh cp.le).trans (ce.le.trans hn)

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function

private theorem above (f : ℕ → ℕ) (inj : Injective f) (A : ℕ) :
    ∃ n, ∀ i ≥ n, A ≤ f i := by
  induction A with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ A ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases hit : ∃ j, f j = A
    · obtain ⟨j,hj⟩ := hit
      refine ⟨max n (j+1),fun i hi => ?_⟩
      have ne : f i ≠ A := fun e => (show i ≠ j by omega) (inj (e.trans hj.symm))
      have := hn i (by omega)
      omega
    refine ⟨n,fun i hi => ?_⟩
    have ne : f i ≠ A := fun e => hit ⟨i,e⟩
    have := hn i hi
    omega

private def Capped (T : ℕ → ℕ) (A : ℕ) (c : ℝ) (r M P : ℕ) : Prop :=
  ∀ (G : ℕ → ℝ), c ≤ G 0 → (∀ i, i ≤ M → G i ≤ 1) →
    (∀ i, i < M → G i ≤ 2*G (i+1)) →
    (∀ i, i < M → A ≤ T^[i] r → (1+c)*G i ≤ G (i+1)) →
    ∀ j, M ≤ j → T^[j+P] r = T^[j] r

private theorem capped_point (T : ℕ → ℕ) (A : ℕ) (c : ℝ) (hc : c ∈ Set.Ioc 0 1) (r : ℕ) :
    ∃ M P, 0 < P ∧ Capped T A c r M P := by
  have cp := hc.1
  by_cases hit : ∃ i j : ℕ, i < j ∧ T^[i] r = T^[j] r
  · obtain ⟨i,j,h,e⟩ := hit
    refine ⟨i,j-i,by omega,?_⟩
    intro G _ _ _ _ k hk
    rw [show k+(j-i)=(k-i)+j by omega,iterate_add_apply,←e,←iterate_add_apply,
      Nat.sub_add_cancel hk]
  have inj : Injective (fun i => T^[i] r) := by
    intro i j eq
    rcases lt_trichotomy i j with l|e|l
    · exact (hit ⟨i,j,l,eq⟩).elim
    · exact e
    exact (hit ⟨j,i,l,eq.symm⟩).elim
  obtain ⟨n,late⟩ := above _ inj A
  let a := c / 2^n
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨k,big⟩ := pow_unbounded_of_one_lt (1/a) (show (1:ℝ) < 1+c by linarith)
  refine ⟨n+k,1,by omega,?_⟩
  intro G start cap slow fast _ _
  have pre (j : ℕ) (hj : j ≤ n) : c ≤ 2^j * G j := by
    induction j with
    | zero => simpa using start
    | succ j ih =>
      rw [pow_succ,mul_assoc]
      exact (ih (by omega)).trans
        (mul_le_mul_of_nonneg_left (slow j (by omega)) (by positivity))
  have lo : a ≤ G n := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr
    rw [mul_comm]
    exact pre n le_rfl
  have post (j : ℕ) (hj : j ≤ k) : (1+c)^j * a ≤ G (n+j) := by
    induction j with
    | zero => simpa using lo
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity)).trans
        (fast (n+j) (by omega) (late _ (by omega)))
  exact ((div_lt_iff₀ ap).mp big).not_ge
    ((post k le_rfl).trans (cap _ le_rfl)) |>.elim

private theorem amplify {T : ℕ → ℕ} {A r M P L : ℕ} {c : ℝ}
    (p : Capped T A c r M P) (le : M ≤ L) (k : ℕ) :
    Capped T A c r L (P*k) := by
  intro G start cap slow fast j hj
  have step := p G start (fun i hi => cap i (hi.trans le))
    (fun i hi => slow i (hi.trans_le le)) (fun i hi => fast i (hi.trans_le le))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,step _ (by omega),ih]

/-- For all starts in a fixed finite range, the growth test forces
a common eventual period after a uniform number of steps. -/
theorem repeat_cap (T : ℕ → ℕ) (A : ℕ) (c : ℝ) (cp : 0 < c) (cl : c ≤ 1) :
    ∃ M P : ℕ, 0 < P ∧ ∀ (r : ℕ), r ≤ A → ∀ (G : ℕ → ℝ), c ≤ G 0 →
    (∀ i, i ≤ M → G i ≤ 1) → (∀ i, i < M → G i ≤ 2*G (i+1)) →
    (∀ i, i < M → A ≤ T^[i] r → (1+c)*G i ≤ G (i+1)) →
    ∀ j, M ≤ j → T^[j+P] r = T^[j] r := by
  suffices all : ∀ b : ℕ, ∃ M P, 0 < P ∧ ∀ r ≤ b, Capped T A c r M P from all A
  intro b
  induction b with
  | zero =>
    obtain ⟨m,p,hp,u⟩ := capped_point T A c ⟨cp,cl⟩ 0
    exact ⟨m,p,hp,fun r hr => by rw [show r=0 by omega]; exact u⟩
  | succ b ih =>
    obtain ⟨m,p,hp,u⟩ := ih
    obtain ⟨n,q,hq,v⟩ := capped_point T A c ⟨cp,cl⟩ (b+1)
    refine ⟨max m n,p*q,Nat.mul_pos hp hq,fun r hr => ?_⟩
    by_cases old : r ≤ b
    · exact amplify (u _ old) (le_max_left _ _) q
    rw [show r=b+1 by omega,Nat.mul_comm]
    exact amplify v (le_max_right _ _) p

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function TieCost
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

structure World (P : ℕ → ℕ → Prop) (S E d : ℕ → ℕ) (K U F : ℕ → ℝ) (B : ℝ) : Prop
    extends Track P S E d K U where
  prev : ∀ {i x}, x%2=1 → P (i+1) (S x) → P i x
  stepOdd : ∀ {x}, x%2=1 → (S x)%2=1
  trueStep : ∀ {x}, x%2=1 → 2^E x * S x = 3*x+1
  flo : ∀ i, 1 ≤ F i
  fhi : ∀ i, F i ≤ B
  fr : ∀ i, 3*F i=1+2^d i*F (i+1)

def span (d : ℕ → ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => span d i j + d (i+j)

structure Path (P : ℕ → ℕ → Prop) (S E d : ℕ → ℕ) (K U : ℕ → ℝ)
    (i : ℕ) (z h : ℕ → ℕ) : Prop where
  visit : ∀ j, Visit P K U (i+j) (z j) (h j)
  move : ∀ j, z (j+1) = S (z j)
  eqn : ∀ j, E (z j) + h (j+1) = h j + d (i+j)

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function TieCost
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

theorem World.path (w : World P S E d K U F B) {i x l : ℕ} (v : Visit P K U i x l) :
    ∃ h : ℕ → ℕ, h 0=l ∧ Path P S E d K U i (fun j => S^[j] x) h := by
  let z (j : ℕ) := S^[j] x
  let h : ℕ → ℕ := Nat.rec l (fun j t => t+d (i+j)-E (z j))
  have hp (j : ℕ) : Visit P K U (i+j) (z j) (h j) := by
    induction j with
    | zero => exact v
    | succ j ih =>
      have he := w.count ih
      have eq : h (j+1) = h j+d (i+j)-E (z j) := rfl
      have hz : z (j+1) = S (z j) := iterate_succ_apply' S j x
      rw [hz, ← Nat.add_assoc]
      exact w.toTrack.move ih (by omega)
  refine ⟨h,rfl,hp,fun j => iterate_succ_apply' S j x,?_⟩
  intro j
  exact Nat.add_sub_of_le (w.count (hp j))

theorem World.price (w : World P S E d K U F B) {i x l : ℕ} (v : Visit P K U i x l) :
    1 < K x-(x:ℝ) ∧ U i-(x:ℝ)/2^l ≤ F i := by
  obtain ⟨low,t⟩ := RatioReset.defects w.toTrack
    (fun i => lt_of_lt_of_le zero_lt_one (w.flo i)) w.fr v.1
  have a : U i ≤ K x := by
    rw [v.2];exact le_mul_of_one_le_left (w.pos i).le (one_le_pow₀ (by norm_num))
  have z := t a
  rw [v.2] at z
  have ui := w.pos i
  refine ⟨low,?_⟩
  field_simp at z ⊢
  linarith

structure Compare (q d : ℕ → ℕ) (U : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < q i
  le : ∀ i, (q i : ℝ) ≤ 2 * U i
  step : ∀ i, 3*q i ≤ 2^d i*q (i+1)

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

/-- One common entry bound, threshold and period for all admissible
negative tracks starting at height at most H. -/
structure Regime (F : ℕ → ℝ) (d : ℕ → ℕ) (H A M p : ℕ) : Prop where
  pp : 0 < p
  rep : ∀ (i r : ℕ) (h : ℕ → ℕ), r%2=1 → h 0 ≤ H →
    (∀ j, j ≤ M → ((T^[j] r : ℕ) : ℝ) ≤ 2^h j * F (i+j)) →
    (∀ j, j < M → g (T^[j] r) + h (j+1) = h j + d (i+j)) →
    r ≤ A ∧ ∀ j, M ≤ j → T^[j+p] r = T^[j] r

theorem World.uniform (w : World P S E d K U F B) (H : ℕ) :
    ∃ A M p : ℕ, Regime F d H A M p := by
  have bc := (w.flo 0).trans (w.fhi 0)
  have bp : 0 < B := zero_lt_one.trans_le bc
  obtain ⟨A,large⟩ := exists_nat_gt (B * (2^H+2))
  obtain ⟨c,cp,cl,start⟩ := ratio_start B bc H
  obtain ⟨M,p,pp,rep⟩ := repeat_cap T A c cp cl
  refine ⟨A,M,p,pp,?_⟩
  intro i r h ro h0 cap clock
  have small : r ≤ A := by
    have b : (r:ℝ) ≤ 2^h 0 * F i := cap 0 (Nat.zero_le _)
    have u : (2:ℝ)^h 0 * F i ≤ 2^H*B :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) h0) (w.fhi i)
        (zero_le_one.trans (w.flo i)) (by positivity)
    have lim : (r:ℝ) ≤ A := by linarith only [b,u,large,bp]
    exact_mod_cast lim
  let G (j : ℕ) := (T^[j] r : ℝ)/(2^h j * F (i+j))
  have nz (j : ℕ) : (1:ℝ) ≤ T^[j] r := by
    have o := minus_odd ro j
    exact_mod_cast (show 1 ≤ T^[j] r by omega)
  have gain (j : ℕ) (hj : j < M) :
      G j ≤ 2*G (j+1) ∧ (A ≤ T^[j] r → (1+c)*G j ≤ G (j+1)) := by
    have fc := (start _ 1 0 (w.flo (i+j)) (w.fhi _) le_rfl (Nat.zero_le _)).1
    have nr : (2:ℝ)^g (T^[j] r) * (T^[j+1] r:ℝ) + 1 = 3*(T^[j] r:ℝ) := by
      rw [iterate_succ_apply']
      exact_mod_cast (minus (minus_odd ro j)).2.2
    have z := ratio_steps (w.flo (i+j)) (w.flo _) (nz j) cp fc (w.fr (i+j)) nr (clock j hj)
    refine ⟨z.1,fun big => z.2 ?_⟩
    have ge : (A:ℝ) ≤ T^[j] r := by exact_mod_cast big
    have non : 0 ≤ B*2^H := by positivity
    linarith only [ge,large,w.fhi (i+j),non]
  refine ⟨small,rep r small G ?_ ?_ (fun j hj => (gain j hj).1)
    (fun j hj => (gain j hj).2)⟩
  · exact (start _ _ _ (w.flo i) (w.fhi i) (nz 0) h0).2
  intro j hj
  have fp : 0 < F (i+j) := zero_lt_one.trans_le (w.flo _)
  exact (div_le_one (by positivity : (0:ℝ) < 2^h j * F (i+j))).mpr (cap j hj)

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function TieCost
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

/-- An even next center forces the entire next gap to agree with that of the
negative odd trajectory. Here A is twice the next center. -/
private theorem shadow_step {x y r A e : ℕ} (ro : r%2=1) (yo : y%2=1)
    (val : 2^e*y=3*x+1) (eq : 2^e*A=3*(2*(x+r))) (ev : 4 ∣ A) :
    e=g r ∧ 2*(y+T r)=A := by
  have center : 2^(e+1) ∣ 3*(x+r) := by
    obtain ⟨t,rfl⟩ := ev
    refine ⟨t,?_⟩
    rw [pow_succ,mul_assoc]
    rw [show 2^e*(4*t)=2*(2^e*(2*t)) by ring] at eq
    omega
  have ge : g r ≤ e := by
    by_contra! lt
    have sub : 2^(e+1) ∣ 2^e*y+2^g r*T r := by
      rw [show 2^e*y+2^g r*T r=3*(x+r) by have := (minus ro).2.2; omega]
      exact center
    have p : 2^(e+1) ∣ 2^g r*T r := dvd_mul_of_dvd_left (pow_dvd_pow 2 lt) _
    have h := (Nat.dvd_add_iff_left p).mpr sub
    rw [pow_succ] at h
    have d := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos e) h
    omega
  have dvd : 2^(g r+1) ∣ x+r :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
      ((pow_dvd_pow 2 (Nat.succ_le_succ ge)).trans center)
  obtain ⟨matchG,next⟩ := reflect val yo ro rfl dvd
  refine ⟨matchG,Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e) ?_⟩
  rw [eq,mul_left_comm _ 2,next]
  ring

theorem World.shadow (w : World P S E d K U F B) {q : ℕ → ℕ} (c : Compare q d U)
    (i x r l n : ℕ) {h : ℕ → ℕ} (v : Path P S E d K U i (fun j => S^[j] x) h)
    (h0 : h 0=l) (ro : r%2=1) (split : 2*(x+r)=2^l*q i)
    (flat : ∀ j, j < n → 2^d (i+j)*q (i+j+1)=3*q (i+j))
    (even : ∀ j, j ≤ n → 4 ∣ 2^h j*q (i+j)) :
    (∀ j, j ≤ n → 2*(S^[j] x + T^[j] r)=2^h j*q (i+j) ∧
      ((T^[j] r : ℕ):ℝ) ≤ (2:ℝ)^h j*F (i+j)) ∧
    (∀ j, j < n → E (S^[j] x) = g (T^[j] r)) := by
  have push (j : ℕ) (hj : j < n) (a : 2*(S^[j] x + T^[j] r)=2^h j*q (i+j)) :
      E (S^[j] x) = g (T^[j] r) ∧
      2*(S^[j+1] x + T^[j+1] r)=2^h (j+1)*q (i+(j+1)) := by
    rw [iterate_succ_apply',iterate_succ_apply']
    have vo := w.odd (v.visit j).1
    refine shadow_step (minus_odd ro j) (w.stepOdd vo) (w.trueStep vo) ?_ (even _ hj)
    have he : E (S^[j] x)+h (j+1)=h j+d (i+j) := v.eqn j
    rw [← mul_assoc,← pow_add,he,pow_add,← Nat.add_assoc i,mul_assoc,flat j hj,a]
    ring
  have all (j : ℕ) (hj : j ≤ n) : 2*(S^[j] x + T^[j] r)=2^h j*q (i+j) := by
    induction j with
    | zero => rw [h0];exact split
    | succ j ih => exact (push j hj (ih (Nat.le_of_succ_le hj))).2
  refine ⟨fun j hj => ⟨all j hj,?_⟩,fun j hj => (push j hj (all j hj.le)).1⟩
  have ident : (2:ℝ)*((S^[j] x:ℕ)+(T^[j] r:ℕ))=(2:ℝ)^h j*q (i+j) := by
    exact_mod_cast all j hj
  have high := mul_le_mul_of_nonneg_left (c.le (i+j))
    (show (0:ℝ) ≤ 2^h j by positivity)
  have low : U (i+j)-((S^[j] x:ℕ):ℝ)/2^h j ≤ F (i+j) := (w.price (v.visit j)).2
  field_simp at low
  linarith only [low,ident,high]

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function

variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

private theorem shift_frame (w : World P S E d K U F B) {x r n : ℕ}
    (xo : x%2=1) (ro : r%2=1) (dvd : 2^(clock r n+1) ∣ x+r) :
    (∀ j, j < n → E (S^[j] x)=g (T^[j] r)) ∧
    2^(clock r n)*(S^[n] x+T^[n] r)=3^n*(x+r) := by
  have odd (j : ℕ) : (S^[j] x)%2=1 := by
    induction j with
    | zero => exact xo
    | succ j ih => rw [iterate_succ_apply']; exact w.stepOdd ih
  have step (j : ℕ) : 2^E (S^[j] x) * S^[j+1] x=3*S^[j] x+1 := by
    rw [iterate_succ_apply']
    exact w.trueStep (odd j)
  simpa only [Nat.zero_add, iterate_zero_apply] using track_minus (fun j => S^[j] x)
    (fun j => E (S^[j] x)) 0 r n step odd ro dvd

private theorem shift_member (w : World P S E d K U F B) {i x : ℕ}
    (xo : x%2=1) (n : ℕ) :
    P i x ↔ P (i+n) (S^[n] x) := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, show i+(n+1)=i+1+n by omega, ← ih (w.stepOdd xo)]
    exact ⟨fun p => (w.next p).1, w.prev xo⟩

private theorem shift_spend (w : World P S E d K U F B) {n r i x : ℕ}
    (px : P i x) (matchE : ∀ j, j < n → E (S^[j] x)=g (T^[j] r)) :
    (2:ℝ)^clock r n * K (S^[n] x)=3^n * K x := by
  induction n with
  | zero => simp [clock]
  | succ n ih =>
    have seen := (shift_member w (i:=i) (w.odd px) n).mp px
    rw [clock,pow_add,← matchE n (by omega),iterate_succ_apply',mul_assoc,w.jump seen,
      mul_left_comm _ 3,ih (fun j hj => matchE j (by omega)),pow_succ',mul_assoc]

private theorem shift_rate (w : World P S E d K U F B) (i p : ℕ) :
    (2:ℝ)^span d i p * U (i+p)=3^p*U i := by
  induction p with
  | zero => simp [span]
  | succ p ih =>
    rw [span,pow_add,← Nat.add_assoc,mul_assoc,w.rate,mul_left_comm _ 3,ih,pow_succ',mul_assoc]

/-- Translating by one negative period identifies the actual endpoints.
Reversibility on odd starts then transports phase membership. -/
private theorem shift_match (w : World P S E d K U F B) {p M x y r L : ℕ}
    (xo : x%2=1) (yo : y%2=1) (ro : r%2=1)
    (period : T^[M+p] r = T^[M] r) (rise : clock r (M+p) = clock r M + L)
    (dx : 2^(clock r (M+p)+1) ∣ x+r) (dy : 2^(clock r M+1) ∣ y+r)
    (link : 3^p*(x+r) = 2^L*(y+r)) (i : ℕ) :
    (P i x ↔ P (i+p) y) ∧ (P i x → (3:ℝ)^p*K x = 2^L*K y) := by
  obtain ⟨xe,xs⟩ := shift_frame w xo ro dx
  obtain ⟨ye,ys⟩ := shift_frame w yo ro dy
  have meet : S^[M+p] x = S^[M] y := by
    rw [rise,period,pow_add,pow_add,mul_assoc (2^clock r M),mul_assoc (3^M),link,
      mul_left_comm (3^M),← ys,mul_left_comm (2^L)] at xs
    have h := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) xs
    have hh := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) h
    exact Nat.add_right_cancel hh
  have phase : P i x ↔ P (i+p) y := by
    rw [shift_member w xo (M+p),shift_member w yo M,meet,show i+(M+p)=i+p+M by omega]
  refine ⟨phase,fun px => ?_⟩
  have ax := shift_spend w px xe
  have ay := shift_spend w (phase.mp px) ye
  apply mul_left_cancel₀ (show (3:ℝ)^M ≠ 0 by positivity)
  calc
    _ = 3^(M+p)*K x := by rw [pow_add,mul_assoc]
    _ = 2^clock r (M+p)*K (S^[M+p] x) := ax.symm
    _ = 2^L*(2^clock r M*K (S^[M] y)) := by rw [meet,rise,pow_add]; ring
    _ = 3^M*(2^L*K y) := by rw [ay]; ring

/-- In the middle of a flat interval, the minimizing unit admits both
shifts by the same negative period. Minimality puts that period's
elapsed clock between the two consecutive phase-clock totals. -/
theorem World.shift (w : World P S E d K U F B) (i p M x r q L : ℕ)
    (px : P (i+p) x) (unit : x%3 ≠ 0) (price : K x = U (i+p))
    (eq : x+r=q) (ro : r%2=1) (ru : r%3 ≠ 0)
    (period : T^[M+p] r = T^[M] r) (rise : clock r (M+p) = clock r M + L)
    (dvd : 2^(2*clock r (M+p)+r+2)*3^(p+1) ∣ q) :
    span d i p ≤ span d (i+p) p := by
  have dvd' : 2^(clock r (M+p)+L+(r+1)+1)*3^(p+1) ∣ q :=
    (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) (dvd_refl _)).trans dvd
  have size : r < 2^(r+1) :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨a,b,ao,au,bo,bu,la,lb,da,db⟩ :=
    split_center q (clock r (M+p)) p L (r+1) r (by omega) size dvd' ru ro
  have dx : 2^(clock r (M+p)+1) ∣ x+r := by
    rw [eq]
    exact (Nat.pow_dvd_pow 2 (by omega)).trans
      (dvd_of_mul_right_dvd dvd)
  have small : 2^(clock r M+1) ∣ 2^(clock r (M+p)+1) :=
    Nat.pow_dvd_pow 2 (by omega)
  rw [← eq] at la lb
  obtain ⟨pha,ka⟩ := shift_match w ao (w.odd px) ro period rise da (small.trans dx) la i
  obtain ⟨phb,kb⟩ := shift_match w (w.odd px) bo ro period rise dx (small.trans db)
    lb.symm (i+p)
  have pa := pha.mpr px
  have pb := phb.mp px
  have positive : 0 < K x := (w.pos _).trans_le (w.least px unit)
  rw [price] at positive
  have le : span d i p ≤ L := by
    have h : (2:ℝ)^span d i p * U (i+p) ≤ 2^L * U (i+p) := calc
      _ = 3^p * U i := shift_rate w i p
      _ ≤ 3^p * K a := mul_le_mul_of_nonneg_left (w.least pa au) (by positivity)
      _ = 2^L * K x := ka pa
      _ = _ := by rw [price]
    exact (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
      (le_of_mul_le_mul_right h positive)
  have ge : L ≤ span d (i+p) p := by
    have h : (2:ℝ)^L * U (i+p+p) ≤ 2^span d (i+p) p * U (i+p+p) := calc
      _ ≤ 2^L * K b := mul_le_mul_of_nonneg_left (w.least pb bu) (by positivity)
      _ = 3^p * K x := (kb px).symm
      _ = 3^p * U (i+p) := by rw [price]
      _ = _ := (shift_rate w (i+p) p).symm
    exact (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
      (le_of_mul_le_mul_right h (w.pos _))
  exact le.trans ge


end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function TieCost
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

private theorem inner_margin (A M p : ℕ) :
    ∃ m : ℕ, M+2 ≤ m ∧ ∀ r, r ≤ A → 2*clock r (M+p)+r+3 ≤ m := by
  induction A with
  | zero =>
    refine ⟨M+2 + (2*clock 0 (M+p)+3),by omega,?_⟩
    intro r hr
    rw [show r=0 by omega]
    omega
  | succ A ih =>
    obtain ⟨m,hm,all⟩ := ih
    refine ⟨max m (2*clock (A+1) (M+p)+(A+1)+3),hm.trans (le_max_left _ _),?_⟩
    intro r hr
    rcases Nat.eq_or_lt_of_le hr with rfl|lt
    · exact le_max_right _ _
    exact (all r (by omega)).trans (le_max_left _ _)

/-- A flat interval with centers near the unit minima has increasing
period sums away from a fixed margin at both ends. -/
theorem World.inner (w : World P S E d K U F B) {q : ℕ → ℕ} (c : Compare q d U)
    {H A M p : ℕ} (reg : Regime F d H A M p) :
    ∃ m : ℕ, ∀ a b,
      (∀ i, a ≤ i → i < b → 2^d i*q (i+1)=3*q i) →
      (∀ i, a ≤ i → i < b → 2*U i < (q i : ℝ)+1) →
      ∀ i, a+m ≤ i → i+2*p+m ≤ b → span d i p ≤ span d (i+p) p := by
  obtain ⟨m,mm,bound⟩ := inner_margin A M p
  refine ⟨m,?_⟩
  intro a b flat close i ai ib
  have room (j : ℕ) (hj : j ≤ M) : 4 ∣ q (i+p+j) := by
    have dv := center_dvd q d a b w.lo flat (i+p+j) (by omega) (by omega)
    exact (show 2^2 ∣ 2^(b-(i+p+j)) from Nat.pow_dvd_pow 2 (by omega)).trans
      (dvd_of_mul_right_dvd dv)
  have dv := center_dvd q d a b w.lo flat (i+p) (by omega) (by omega)
  have three : 3 ∣ q (i+p) :=
    (show 3^1 ∣ 3^(i+p-a) from Nat.pow_dvd_pow 3 (by omega)).trans
      (dvd_of_mul_left_dvd dv)
  have four : 4 ∣ q (i+p) := room 0 (Nat.zero_le _)
  obtain ⟨x,px,kx,unit⟩ := w.base (i+p)
  have v : Visit P K U (i+p) x 0 := ⟨px,by simpa using kx⟩
  have cheap := (w.price v).1
  have lt : 2*x < q (i+p) := by
    have low : (2:ℝ)*x < q (i+p) := by
      linarith only [cheap,kx,close (i+p) (by omega) (by omega)]
    exact_mod_cast low
  let r := q (i+p)/2 - x
  have xo := w.odd px
  have ro : r%2=1 := by unfold r; omega
  have ru : r%3 ≠ 0 := by unfold r; omega
  have eq : x+r=q (i+p)/2 := by unfold r; omega
  have dbl : 2*(x+r)=q (i+p) := by omega
  obtain ⟨h,h0,path⟩ := w.path v
  obtain ⟨shadow,matchE⟩ := w.shadow c (i+p) x r 0 M path h0 ro (by simpa using dbl)
    (fun j hj => flat _ (by omega) (by omega))
    (fun j hj => dvd_mul_of_dvd_right (room j hj) _)
  obtain ⟨ra,period⟩ := reg.rep (i+p) r h ro (by omega)
    (fun j hj => (shadow j hj).2)
    (fun j hj => by rw [← matchE j hj]; exact path.eqn j)
  have clk : clock r M ≤ clock r (M+p) := by
    have mono : Monotone (clock r) := by
      apply monotone_nat_of_le_succ
      intro j
      rw [clock]
      omega
    exact mono (by omega)
  obtain ⟨L,rise⟩ := Nat.exists_eq_add_of_le clk
  apply w.shift i p M x r (q (i+p)/2) L px unit kx eq ro ru (period M le_rfl) rise
  have needed : 2^(2*clock r (M+p)+r+2+1)*3^(p+1) ∣ q (i+p) :=
    (Nat.mul_dvd_mul (Nat.pow_dvd_pow 2 (by have := bound r ra; omega))
      (Nat.pow_dvd_pow 3 (by omega))).trans dv
  rw [pow_succ' 2, mul_assoc, ← dbl] at needed
  rw [← eq]
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) needed

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function

variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

theorem clock_eq {e : ℕ → ℕ} (a m r : ℕ)
    (he : ∀ j, j < m → e (a+j) = g (T^[j] r)) : span e a m = clock r m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [span, clock, ih (fun j hj => he j (by omega)), he m (by omega)]

/-- The difference of elapsed clocks equals the net change in height. -/
theorem World.step_clock (w : World P S E d K U F B) {z h : ℕ → ℕ}
    (v : Path P S E d K U 0 z h) (a m : ℕ) :
    h (a+m) + span (fun i => E (z i)) a m = h a + span d a m := by
  have _ := w.lo a
  induction m with
  | zero => rfl
  | succ m ih =>
    have step := v.eqn (a+m)
    rw [Nat.zero_add] at step
    rw [span, span, ← Nat.add_assoc a m 1]
    omega

/-- A large excess at the left endpoint forces agreement with the
negative odd trajectory for the entire interval, limiting the height loss. -/
theorem World.end_cap (w : World P S E d K U F B) {z h : ℕ → ℕ}
    (v : Path P S E d K U 0 z h) (b t H r q : ℕ) (ro : r%2=1)
    (split : 2*(z b + r) = 2^h b*q) (low : h (b+t) < H) :
    h b ≤ H + clock r t + 1 := by
  by_contra! ht
  have dv : 2^(clock r t+1) ∣ z b + r := by
    apply Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 by decide)
    rw [split, ← pow_succ']
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  have step (i : ℕ) : 2^E (z i) * z (i+1) = 3*z i+1 := by
    rw [v.move]
    exact w.val (v.visit i).1
  have odd (i : ℕ) : z i%2=1 := w.odd (v.visit i).1
  have agree := (track_minus z (fun i => E (z i)) b r t step odd ro dv).1
  have cost := w.step_clock v b t
  rw [clock_eq b t r agree] at cost
  omega

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function TieCost
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

private theorem local_max (f : ℕ → ℕ) (n : ℕ) : ∃ L : ℕ, ∀ i, i ≤ n → f i ≤ L := by
  induction n with
  | zero => exact ⟨f 0, fun i hi => by rw [show i=0 by omega]⟩
  | succ n ih =>
    obtain ⟨L,u⟩ := ih
    refine ⟨max L (f (n+1)), fun i hi => ?_⟩
    by_cases h : i ≤ n
    · exact (u i h).trans (le_max_left _ _)
    rw [show i=n+1 by omega]
    exact le_max_right _ _

private theorem orbit_max (A M p : ℕ) (hp : 0 < p) :
    ∃ R : ℕ, ∀ r, r ≤ A → (∀ j, M ≤ j → T^[j+p] r = T^[j] r) →
      ∀ j, T^[j] r ≤ R := by
  have ind (r : ℕ) : ∃ R : ℕ, ∀ j, j ≤ M+p → T^[j] r ≤ R :=
    local_max (fun j => T^[j] r) _
  choose f hf using ind
  obtain ⟨R,u⟩ := local_max f A
  refine ⟨R, fun r hr per j => ?_⟩
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases small : j ≤ M+p
    · exact (hf r j small).trans (u r hr)
    have pe := per (j-p) (by omega)
    rw [Nat.sub_add_cancel (by omega : p ≤ j)] at pe
    rw [pe]
    exact ih _ (by omega)

private theorem span_equal (e : ℕ → ℕ) (i p : ℕ)
    (same : ∀ l, i ≤ l → l < i+p → e l=e (l+p)) : span e i p = span e (i+p) p := by
  suffices ∀ n, n ≤ p → span e i n = span e (i+p) n from this p le_rfl
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [span,span,ih (by omega),same (i+n) (by omega) (by omega),
      show i+n+p=i+p+n by omega]

theorem World.high (w : World P S E d K U F B) {q z h : ℕ → ℕ}
    (c : Compare q d U) (v : Path P S E d K U 0 z h)
    (adm : ∀ j, 2*z j < 2^h j*q j) {L A M p : ℕ} (reg : Regime F d L A M p) :
    ∃ R : ℕ, ∀ a b, a+M ≤ b → h a ≤ L →
    (∀ j, a ≤ j → j ≤ b → 2 ≤ h j) → (∀ j, a ≤ j → j < b → 2^d j*q (j+1)=3*q j) →
    (∀ i, a ≤ i → i ≤ b → ∃ r, r ≤ R ∧ r%2=1 ∧ 2*(z i+r)=2^h i*q i) ∧
    (∀ i, a+M ≤ i → i+2*p ≤ b → span d i p ≤ span d (i+p) p →
      2*h (i+p) ≤ h i + h (i+2*p)) := by
  obtain ⟨R,bd⟩ := orbit_max A M p reg.pp
  refine ⟨R, fun a b len small high flat => ?_⟩
  have even (j : ℕ) (hj : j ≤ b-a) : 4 ∣ 2^h (a+j)*q (a+j) :=
    dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (high _ (by omega) (by omega))) _
  obtain ⟨r,ro,op⟩ : ∃ r, r%2=1 ∧ 2*(z a+r)=2^h a*q a := by
    obtain ⟨k,dv⟩ := even 0 (Nat.zero_le _)
    simp only [Nat.add_zero] at dv
    have o := w.odd (v.visit a).1
    have less := adm a
    rw [dv] at less ⊢
    exact ⟨2*k-z a,by omega,by omega⟩
  have zh (j : ℕ) : S^[j] (z a) = z (a+j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterate_succ_apply',ih,←Nat.add_assoc, v.move]
  have ray : Path P S E d K U a (fun j => S^[j] (z a)) (fun j => h (a+j)) := by
    refine ⟨fun j => ?_,fun j => iterate_succ_apply' _ _ _,fun j => ?_⟩
    · simpa only [zh,Nat.zero_add] using (v.visit (a+j))
    · simpa only [zh,Nat.zero_add,Nat.add_assoc] using (v.eqn (a+j))
  obtain ⟨rep,ex⟩ := w.shadow c a (z a) r (h a) (b-a) ray rfl ro op
    (fun j hj => flat (a+j) (by omega) (by omega)) even
  obtain ⟨ra,per⟩ := reg.rep a r (fun j => h (a+j)) ro small
    (fun j hj => (rep j (by omega)).2) (fun j hj => by
      rw [←ex j (by omega)]; exact ray.eqn j)
  constructor
  · intro i ai ib
    have he := (rep (i-a) (by omega)).1
    rw [zh,Nat.add_sub_of_le ai] at he
    exact ⟨_,bd _ ra per _,minus_odd ro _,he⟩
  intro i ai ib monot
  have same : span (fun j => E (z j)) i p = span (fun j => E (z j)) (i+p) p := by
    apply span_equal
    intro l il li
    have x := ex (l-a) (by omega)
    have y := ex (l-a+p) (by omega)
    rw [zh,Nat.add_sub_of_le (by omega : a ≤ l)] at x
    rw [zh,←Nat.add_assoc,Nat.add_sub_of_le (by omega : a ≤ l),per _ (by omega)] at y
    exact x.trans y.symm
  have left := w.step_clock v i p
  have right := w.step_clock v (i+p) p
  rw [show i+p+p=i+2*p by omega] at right
  omega
end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open TieCost
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

theorem World.force (w : World P S E d K U F B) {q z h : ℕ → ℕ}
    (c : Compare q d U) (v : Path P S E d K U 0 z h) (start : 2*z 0 < 2^h 0*q 0) :
    (∀ i, 2*z i < 2^h i*q i) ∧ ∃ H t : ℕ, 2 ≤ H ∧ 1 ≤ t ∧
      (∀ a, ∃ b, a ≤ b ∧ h b < H) ∧ ∀ i,
      (∀ j, i ≤ j → j < i+t → H ≤ h j) →
      2^d i*q (i+1)=3*q i ∧ 2*U i < (q i : ℝ)+1 := by
  have visit (i : ℕ) : Visit P K U i (z i) (h i) := by simpa using v.visit i
  have value (i : ℕ) : 2^E (z i)*z (i+1)=3*z i+1 := by
    rw [v.move]; exact w.val (visit i).1
  have powers (i : ℕ) : (2:ℕ)^h i*2^d i = 2^E (z i)*2^h (i+1) := by
    rw [← pow_add, ← pow_add]; exact congrArg (fun n : ℕ => 2^n) (by simpa using (v.eqn i).symm)
  have positive (i : ℕ) : 2*z i < 2^h i*q i := by
    induction i with
    | zero => exact start
    | succ i ih =>
      apply Nat.lt_of_mul_lt_mul_left (a := 2^E (z i))
      calc
        2^E (z i)*(2*z (i+1)) = 2*(2^E (z i)*z (i+1)) := by ring
        _ < 3*(2^h i*q i) := by rw [value]; omega
        _ = 2^h i*(3*q i) := by ring
        _ ≤ 2^h i*(2^d i*q (i+1)) := Nat.mul_le_mul_left _ (c.step i)
        _ = 2^E (z i)*(2^h (i+1)*q (i+1)) := by rw [← Nat.mul_assoc,powers,Nat.mul_assoc]
  let D (i : ℕ) := U i-(z i:ℝ)/2^h i
  have dr (i : ℕ) : 3*D i=(1:ℝ)/2^h i+2^d i*D (i+1) := by
    have p : (2:ℝ)^h i*2^d i=2^E (z i)*2^h (i+1) := by exact_mod_cast powers i
    have a : (2:ℝ)^E (z i)*(z (i+1):ℝ)=3*(z i:ℝ)+1 := by exact_mod_cast value i
    have rate : (2:ℝ)^d i/2^h (i+1) = 2^E (z i)/2^h i := by
      apply (div_eq_div_iff (by positivity) (by positivity)).2
      simpa only [mul_comm] using p
    have actual : (2:ℝ)^d i*((z (i+1):ℝ)/2^h (i+1)) = (3*z i+1:ℝ)/2^h i := by
      calc
        _ = ((2:ℝ)^d i/2^h (i+1))*(z (i+1):ℝ) := by ring
        _ = (2^E (z i)*(z (i+1):ℝ))/2^h i := by rw [rate]; ring
        _ = _ := by rw [a]
    dsimp [D]
    simp only [div_eq_mul_inv] at actual ⊢
    linarith only [w.rate i, actual]
  obtain ⟨H,t,hH,ht,small⟩ := small_defect F D d h B ((w.flo 0).trans (w.fhi 0))
    w.flo w.fhi w.fr (fun i => (w.price (visit i)).2) dr
  have forceAt (i : ℕ) (high : ∀ j, i ≤ j → j < i+t → H ≤ h j) :
      2^d i*q (i+1)=3*q i ∧ 2*U i < (q i : ℝ)+1 := by
    have upper : U i-(z i:ℝ)/2^h i < 1/6 := small i high
    have p : 2*(z i:ℝ) < 2^h i*(q i:ℝ) := by exact_mod_cast positive i
    have qr : 2*((z i:ℝ)/2^h i) < q i := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      simpa only [mul_comm] using p
    have near : 6*U i < 3*(q i:ℝ)+1 := by linarith only [upper,qr]
    refine ⟨?_, by linarith only [near]⟩
    by_contra no
    have step := c.step i
    have more : 3*(q i:ℝ)+1 ≤ 2^d i*(q (i+1):ℝ) := by
      exact_mod_cast (show 3*q i+1 ≤ 2^d i*q (i+1) by omega)
    have upperNext := mul_le_mul_of_nonneg_left (c.le (i+1)) (by positivity : 0 ≤ (2:ℝ)^d i)
    linarith only [more, upperNext, w.rate i, near]
  refine ⟨positive,H,t,hH,ht,?_,forceAt⟩
  intro a
  by_contra! forever
  obtain ⟨i, ai, diff⟩ := center_ends q d c.pos w.lo a
  exact diff (forceAt i fun j hj _ => forever j (ai.trans hj)).1

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function TieCost
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

private theorem grow_three (h : ℕ → ℕ) (inc : ∀ i, h (i+1) ≤ h i+3)
    {i j : ℕ} (ij : i ≤ j) : h j ≤ h i + 3*(j-i) := by
  induction j,ij using Nat.le_induction with
  | base => omega
  | succ k l ih => have := inc k; omega

private theorem box (R n : ℕ) : ∃ C : ℕ, ∀ r, r ≤ R → ∀ j, j ≤ n → clock r j ≤ C := by
  induction R with
  | zero =>
    refine ⟨clock 0 n,fun r hr j hj => ?_⟩
    rw [show r=0 by omega]
    induction n, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ k l ih => rw [clock]; omega
  | succ R ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨max C (clock (R+1) n),fun r hr j hj => ?_⟩
    by_cases h : r ≤ R
    · exact (hC r h j hj).trans (le_max_left _ _)
    rw [show r=R+1 by omega]
    apply le_trans _ (le_max_right _ _)
    clear hC
    induction n, hj using Nat.le_induction with
    | base => exact le_rfl
    | succ k l ih => rw [clock]; omega

/-- One opening suffices. The terminal margin uses the actual exponents
even after the signs cease to vanish. -/
theorem World.height_bound (w : World P S E d K U F B) {q z h : ℕ → ℕ}
    (c : Compare q d U) (v : Path P S E d K U 0 z h)
    (start : 2*z 0 < 2^h 0*q 0) : ∃ N : ℕ, ∀ i, h i ≤ N := by
  obtain ⟨adm,H,t,hH,ht,down,force⟩ := w.force c v start
  let L := H + 3 + h 0
  obtain ⟨A,M,p,reg⟩ := w.uniform L
  obtain ⟨m,inner⟩ := w.inner c reg
  obtain ⟨R,high⟩ := w.high c v adm reg
  let u := m+M
  obtain ⟨C,capped⟩ := box R (t+(u+2*p))
  let Y := L+C+1
  let N := Y+3*(u+p)+3*t
  have inc (i : ℕ) : h (i+1) ≤ h i+3 := by
    have he := v.eqn i
    have hi := w.hi (0+i)
    omega
  refine ⟨H+N,islands h H N down ?_ inc⟩
  intro a e ae first large low i ai ie
  have ha : h a ≤ L := by rcases first with rfl|f <;> unfold L <;> omega
  by_cases short : e ≤ a+M+t
  · have := grow_three h inc ai
    unfold N Y u
    omega
  let b := e-t
  have be : b+t=e := by unfold b;omega
  have flat (j : ℕ) (aj : a ≤ j) (jb : j < b) :
      2^d j*q (j+1)=3*q j ∧ 2*U j < (q j:ℝ)+1 :=
    force j (fun k jk ks => large k (by omega) (by omega))
  have eq := fun j aj jb => (flat j aj jb).1
  have mono := inner a b eq (fun j aj jb => (flat j aj jb).2)
  obtain ⟨neg,conv⟩ := high a b (by omega) ha
    (fun j aj jb => hH.trans (large _ aj (by omega))) eq
  have right (j : ℕ) (aj : a ≤ j) (jb : j ≤ b) (close : b ≤ j+(u+2*p)) : h j ≤ Y := by
    obtain ⟨r,small,ro,split⟩ := neg j aj jb
    have zlow : h (j+(e-j)) < H := by rwa [Nat.add_sub_of_le (by omega : j ≤ e)]
    have s := w.end_cap v j (e-j) H r _ ro split zlow
    have := capped r small (e-j) (by omega)
    unfold Y L
    omega
  have part := convex_cap h p a b u Y reg.pp inc (by unfold Y;omega) right
    (fun j aj jb => conv j (by unfold u at aj;omega) (by omega)
      (mono j (by unfold u at aj;omega) (by unfold u at jb;omega)))
  by_cases ib : i ≤ b
  · have := part i ai ib;unfold N;omega
  have := part b (by omega) le_rfl
  have gr := grow_three h inc (show b ≤ i by omega)
  unfold N
  omega

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise
open Function TieCost
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ} {B : ℝ}

theorem cost_limit (a : Track P S E d K U) (cost : ℕ → ℕ → ℝ)
    (step : ∀ i k, 3*cost i (k+1) = 1+2^d i*cost (i+1) k)
    (zero : ∀ i, cost i 0 = 0) (small : ∀ i k, cost i k ≤ B) :
    ∃ F : ℕ → ℝ, (∀ i, 1 ≤ F i) ∧ (∀ i, F i ≤ B) ∧
      ∀ i, 3*F i=1+2^d i*F (i+1) := by
  let G := fun i => sSup (Set.range (cost i))
  have upper (i : ℕ) : BddAbove (Set.range (cost i)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨k,rfl⟩
    exact small i k
  have bd (i k : ℕ) : cost i k ≤ G i := le_csSup (upper i) (Set.mem_range_self k)
  have gp (i : ℕ) : 0 < G i := by
    have h := step i 0
    rw [zero,mul_zero] at h
    linarith [bd i (0+1)]
  have gr (i : ℕ) : 3*G i = 1+2^d i*G (i+1) := by
    have h : 0 < (2:ℝ)^d i := by positivity
    apply le_antisymm
    · suffices g : G i ≤ (1+2^d i*G (i+1))/3 by linarith
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨k,rfl⟩
      cases k with
      | zero => rw [zero]; have := gp (i+1); positivity
      | succ k => linarith only [step i k,mul_le_mul_of_nonneg_left (bd (i+1) k) h.le]
    · suffices g : G (i+1) ≤ (3*G i-1)/2^d i by
        have e := (le_div_iff₀ h).mp g
        linarith
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨k,rfl⟩
      apply (le_div_iff₀ h).mpr
      linarith only [step i k,bd i (k+1)]
  refine ⟨G,fun i => ((a.budget gp gr).floor i).le,?_,gr⟩
  intro i
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  exact small i k

end CollatzConjecture.HalfRise

namespace CollatzConjecture.HalfRise

open Function Erdos1135.Tao HLPhaseBudget
variable {a i z h : ℕ} {b : ℤ} {n d : Seq} {B : ℝ}

private theorem phase_add (a x : ℕ) (p : ℤ) (o : Odd x) (v : ShortcutOddOffset a x p)
    (k : ℕ) : Odd (syracuse^[k] x) ∧ ShortcutOddOffset a (syracuse^[k] x) (p+k) := by
  induction k with
  | zero => simpa using And.intro o v
  | succ k ih =>
    have ne := (shortcutOddOffset_iff_of_iterate (syracuseExponent (syracuse^[k] x))).2 ih.2
    obtain ⟨u,t⟩ := shortcut_syracuse_return ih.1
    rw [u,t,Nat.cast_one] at ne
    rw [iterate_succ_apply',Nat.cast_succ,←add_assoc]
    exact ⟨syracuse_odd _,ne⟩

private theorem world_row (r : Row a b n d) (i : ℕ)
    (small : ∀ j, i ≤ j → ∀ k, cost n j k ≤ B) :
    ∃ F, World (fun j => TieCost.present a b (i+j)) syracuse syracuseExponent
      (fun j => d (i+j)) K (fun j => K (n (i+j))) F B := by
  have tr := TieCost.track r i
  obtain ⟨F,lo,hi,rate⟩ := cost_limit tr (fun j => cost n (i+j))
    (fun j => r.cost_step (i+j)) (fun j => by simp [cost])
    (fun j => small _ (by omega))
  refine ⟨F,tr,?_,fun {_} _ => Nat.odd_iff.mp (syracuse_odd _),
    fun {_} _ => two_pow_syracuseExponent_mul_syracuse _,lo,hi,rate⟩
  intro j x hx after
  have o : Odd x := Nat.odd_iff.mpr hx
  refine ⟨o,?_⟩
  apply (shortcutOddOffset_iff_of_iterate (syracuseExponent x)).mp
  obtain ⟨u,t⟩ := shortcut_syracuse_return o
  rw [u,t,Nat.cast_one]
  simpa only [Nat.cast_succ, Nat.cast_add, add_assoc, Nat.add_succ] using after.2

/-- On any tail of bounded phase costs, a half-integral comparison admitting
one visitor forces uniformly bounded gaps on that visitor and hence on
the common tail of every phase in this component. -/
theorem common_gaps (r : Row a b n d)
    (small : ∀ j, i ≤ j → ∀ k, cost n j k ≤ B)
    (Q : ℕ → ℝ)
    (half : ∀ j, i ≤ j → ∃ t : ℤ, 2*Q j=t)
    (below : ∀ j, i ≤ j → Q j ≤ K (n j))
    (growth : ∀ j, i ≤ j → 3*Q j ≤ 2^d j*Q (j+1))
    (o : Odd z) (phase : ShortcutOddOffset a z (b+i))
    (price : K z = 2^h*K (n i)) (admitZ : (z:ℝ) < 2^h*Q i) :
    ∃ N : ℕ, (∀ k : ℕ, syracuseExponent (syracuse^[k] z) ≤ N) ∧
      ∀ (p : ℤ) (y : ℕ), Odd y → ShortcutOddOffset a y p →
        ∃ J : ℕ, ∀ k : ℕ, J ≤ k → syracuseExponent (syracuse^[k] y) ≤ N := by
  obtain ⟨F,w⟩ := world_row r i small
  have pos (j : ℕ) : 0 < Q (i+j) := by
    induction j with
    | zero =>
      exact pos_of_mul_pos_right (lt_of_le_of_lt (Nat.cast_nonneg z) admitZ) (by positivity)
    | succ j ih =>
      rw [←Nat.add_assoc]
      exact pos_of_mul_pos_right
        ((mul_pos (by norm_num) ih).trans_le (growth (i+j) (by omega))) (by positivity)
  have ints (j : ℕ) : ∃ t : ℕ, (t:ℝ)=2*Q (i+j) := by
    obtain ⟨v,hv⟩ := half (i+j) (by omega)
    have he : 0 < v := by exact_mod_cast (show (0:ℝ) < v by rw [←hv];exact mul_pos (by norm_num) (pos j))
    refine ⟨v.toNat,?_⟩
    rw [hv]; exact_mod_cast Int.toNat_of_nonneg he.le
  choose q hq using ints
  have c : Compare q (fun j => d (i+j)) (fun j => K (n (i+j))) := by
    constructor
    · intro j
      exact_mod_cast (show (0:ℝ) < q j by rw [hq]; exact mul_pos (by norm_num) (pos j))
    · intro j
      rw [hq]; exact mul_le_mul_of_nonneg_left (below _ (by omega)) (by norm_num)
    intro j
    have qj := hq (j+1)
    rw [←Nat.add_assoc] at qj
    have t : 3*(q j:ℝ) ≤ 2^d (i+j)*(q (j+1):ℝ) := by
      rw [hq,qj];linarith only [growth (i+j) (by omega)]
    exact_mod_cast t
  obtain ⟨s,h0,v⟩ := w.path (i:=0) (l:=h) (x:=z) ⟨⟨o,phase⟩,price⟩
  have opening : 2*z < 2^s 0*q 0 := by
    rw [h0]
    exact_mod_cast (show 2*(z:ℝ) < 2^h*(q 0:ℝ) by rw [hq,Nat.add_zero];linarith)
  obtain ⟨N,bd⟩ := w.height_bound c v opening
  have bound (k : ℕ) : syracuseExponent (syracuse^[k] z) ≤ N+3 :=
    (w.count (v.visit k)).trans (Nat.add_le_add (bd k) (w.hi _))
  refine ⟨N+3,bound,?_⟩
  intro p y yo yp
  let l := (p-(b+i)).toNat
  let m := ((b+i)-p).toNat
  obtain ⟨zo,zp⟩ := phase_add a z _ o phase l
  obtain ⟨y1,y2⟩ := phase_add a y _ yo yp m
  rw [show p+(m:ℤ)=b+i+l by unfold l m;omega] at y2
  obtain ⟨k,hk⟩ := exists_syracuse_common_hit_of_same_oddOffset y1 zo y2 zp
  refine ⟨k+m,fun j hj => ?_⟩
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm (k+m), iterate_add_apply,iterate_add_apply,hk]
  simpa only [iterate_add_apply] using bound (u+(k+l))

#print axioms common_gaps
end CollatzConjecture.HalfRise
