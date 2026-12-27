import Collatz.Ledger.HLRestartTies
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Logic.Function.Iterate

/-!
# A local cost obstruction at every equal-price pair
See n-15df370cee. The upper bound is advanced from a single offset.
Two tied odd visitors would regenerate a tie after the digits 2,1
while decreasing the available cost by at least 10/27. The argument
includes visitors divisible by three and uses no spacing hypothesis.
-/

namespace CollatzConjecture.TieCost

/-- A records odd visitors, including nonunits, at the given dyadic height. -/
structure Budget (A : ℕ → ℕ → ℕ → Prop) (S E d : ℕ → ℕ) (U F : ℕ → ℝ) : Prop where
  fp : ∀ i, 0 < F i
  rate : ∀ i, 3*F i=1+2^d i*F (i+1)
  lo : ∀ i, 1 ≤ d i
  hi : ∀ i, d i ≤ 3
  base : ∀ i, ∃ z, A i z 0 ∧ z%3 ≠ 0
  odd : ∀ {i x h}, A i x h → x%2=1
  nextOdd : ∀ {i x h}, A i x h → S x%2=1
  count : ∀ {i x h}, A i x h → 1 ≤ E x ∧ E x ≤ h+d i
  cap : ∀ {i x}, A i x 0 → E x ≤ 2
  val : ∀ {i x h}, A i x h → 2^E x * S x = 3*x+1
  move : ∀ {i x h k}, A i x h → E x+k=h+d i → A (i+1) (S x) k
  zero : ∀ {i x}, A i x 0 → 1 < U i - (x:ℝ) ∧ U i - (x:ℝ) ≤ F i
  one : ∀ {i x}, A i x 1 → 1 < 2*U i - (x:ℝ) ∧
    2*U i - (x:ℝ) ≤ 2*F i-1/3 ∧ (E x=1 → 2*U i - (x:ℝ) ≤ 2*F i-5/9)

variable {A : ℕ → ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {U F : ℕ → ℝ}

def Tie (A : ℕ → ℕ → ℕ → Prop) (i : ℕ) := ∃ x y, A i x 0 ∧ A i y 0 ∧ x ≠ y

theorem Budget.floor (B : Budget A S E d U F) (i : ℕ) : 1 < F i := by
  obtain ⟨x,h,_⟩ := B.base i
  exact lt_of_lt_of_le (B.zero h).1 (B.zero h).2

end CollatzConjecture.TieCost

namespace CollatzConjecture.TieCost

variable {A : ℕ → ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {U F : ℕ → ℝ}

/-- If the gap-two successor has height one, the next minimum would have
to be a multiple of three. -/
private theorem Budget.open_pair (B : Budget A S E d U F) {i x y : ℕ}
    (hx : A i x 0) (hy : A i y 0) (ex : E x = 2) (ey : E y = 1)
    (pair : x+2=y ∨ y+2=x) (small : F i ≤ 109/27) :
    d i = 2 ∧ ∃ y z, A (i+1) y 0 ∧ A (i+1) z 1 ∧ (z+3=2*y ∨ z=2*y+3) := by
  have vx := B.val hx
  have vy := B.val hy
  rw [ex] at vx
  rw [ey] at vy
  have two : d i = 2 := by
    have lower := B.count hx
    have upper := B.hi i
    by_contra ne
    have three : d i = 3 := by omega
    have rate := B.rate i
    rw [three] at rate
    have cap : F (i+1) ≤ 25/18 := by linarith only [small,rate]
    obtain ⟨w,hw,unit⟩ := B.base (i+1)
    have next : A (i+1) (S x) 1 := B.move hx (by omega)
    obtain ⟨zl,zu⟩ := B.zero hw
    obtain ⟨ol,ou,_⟩ := B.one next
    have low : 2*w < S x+1 := by
      exact_mod_cast (show 2*(w:ℝ) < (S x:ℝ)+1 by linarith only [cap,zl,ou])
    have high : S x < 2*w+2 := by
      exact_mod_cast (show (S x:ℝ) < 2*(w:ℝ)+2 by linarith only [cap,zu,ol])
    have odd := B.odd next
    have eq : S x = 2*w+1 := by omega
    rw [eq] at vx
    omega
  exact ⟨two,S x,S y,B.move hx (by omega),B.move hy (by omega),by omega⟩

/-- A low-cost tie has consecutive odd representatives, with exponents
one and two. Their successors differ after scaling by exactly three. -/
theorem Budget.opening (B : Budget A S E d U F) {i : ℕ} (t : Tie A i)
    (small : F i ≤ 109/27) :
    d i = 2 ∧ ∃ y z, A (i+1) y 0 ∧ A (i+1) z 1 ∧ (z+3=2*y ∨ z=2*y+3) := by
  obtain ⟨x,y,hx,hy,ne⟩ := t
  obtain ⟨xl,xu⟩ := B.zero hx
  obtain ⟨yl,yu⟩ := B.zero hy
  have xy : x < y+4 := by
    exact_mod_cast (show (x:ℝ) < (y:ℝ)+4 by linarith only [small,xl,yu])
  have yx : y < x+4 := by
    exact_mod_cast (show (y:ℝ) < (x:ℝ)+4 by linarith only [small,yl,xu])
  have ox := B.odd hx
  have oy := B.odd hy
  have pair : x+2=y ∨ y+2=x := by omega
  have ex := B.cap hx
  have ey := B.cap hy
  have px := (B.count hx).1
  have py := (B.count hy).1
  have vx := B.val hx
  have vy := B.val hy
  have sx := B.nextOdd hx
  have sy := B.nextOdd hy
  rcases (show E x=1 ∨ E x=2 by omega) with a|a <;>
    rcases (show E y=1 ∨ E y=2 by omega) with b|b
  · rw [a] at vx
    rw [b] at vy
    omega
  · exact B.open_pair hy hx b a pair.symm small
  · exact B.open_pair hx hy a b pair small
  · rw [a] at vx
    rw [b] at vy
    omega

#print axioms Budget.opening

end CollatzConjecture.TieCost

namespace CollatzConjecture.TieCost

variable {A : ℕ → ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {U F : ℕ → ℝ}

theorem Budget.follow (B : Budget A S E d U F) {i y z : ℕ}
    (hy : A i y 0) (hz : A i z 1) (pair : z+3=2*y ∨ z=2*y+3)
    (small : F i ≤ 25/9) : d i=1 ∧ Tie A (i+1) := by
  have rate := B.rate i
  have floor := B.floor (i+1)
  have lim : d i≤2 := by
    have hi := B.hi i
    by_contra! no
    rw [show d i=3 by omega] at rate
    norm_num at rate
    linarith
  have yodd := B.odd hy
  have oddY := B.nextOdd hy
  have oddZ := B.nextOdd hz
  have yval := B.val hy
  have zval := B.val hz
  have yc := B.count hy
  have zc := B.count hz
  have yp : E y=1 ∨ E y=2 := by omega
  have zp : E z=1 ∨ E z=2 ∨ E z=3 := by omega
  rcases pair with neg|pos
  · have e1 : E z=1 := by
      rcases zp with h|h|h <;> rw [h] at zval <;> norm_num at zval <;> omega
    have low := (B.zero hy).1
    have up := (B.one hz).2.2 e1
    have shift : (z:ℝ)+3=2*y := by exact_mod_cast neg
    exfalso
    linarith only [low,up,shift,small]
  · have phases : E y=1 ∧ E z=2 ∧ S z=S y+2 := by
      rcases yp with a|a <;> rcases zp with b|b|b <;>
        rw [a] at yval <;> rw [b] at zval <;>
        norm_num at yval zval <;> omega
    obtain ⟨ey,ez,gap⟩ := phases
    rw [ey] at yval
    norm_num at yval
    have unit : d i=1 := by
      by_contra! no
      have di : d i=2 := by have := B.lo i; omega
      rw [di] at rate
      norm_num at rate
      have next : F (i+1)≤11/6 := by linarith only [rate,small]
      have Y := B.move (k:=1) hy (by omega)
      have Z := B.move (k:=1) hz (by omega)
      have lowZ := (B.one Z).1
      have upY := (B.one Y).2.1
      obtain ⟨w,hw,trit⟩ := B.base (i+1)
      obtain ⟨lowW,upW⟩ := B.zero hw
      have shift : (S z:ℝ)=(S y:ℝ)+2 := by exact_mod_cast gap
      have lower : 2*w<S y+2 := by
        exact_mod_cast (show 2*(w:ℝ)<(S y:ℝ)+2 by linarith only [lowW,upY,next])
      have upper : S y<2*w+1 := by
        exact_mod_cast (show (S y:ℝ)<2*(w:ℝ)+1 by linarith only [upW,lowZ,next,shift])
      omega
    refine ⟨unit,S y,S z,B.move hy (by omega),B.move hz (by omega),by omega⟩

#print axioms Budget.follow
end CollatzConjecture.TieCost
namespace CollatzConjecture.TieCost
open Function

/-- An odd component with the phases indexed from an arbitrary opening. -/
structure Track (P : ℕ → ℕ → Prop) (S E d : ℕ → ℕ) (K U : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < U i
  rate : ∀ i, 2^d i * U (i+1)=3*U i
  lo : ∀ i, 1 ≤ d i
  hi : ∀ i, d i ≤ 3
  base : ∀ i, ∃ z, P i z ∧ K z = U i ∧ z%3 ≠ 0
  odd : ∀ {i x}, P i x → x%2=1
  next : ∀ {i x}, P i x → P (i+1) (S x) ∧ S x%3 ≠ 0
  least : ∀ {i x}, P i x → x%3 ≠ 0 → U i ≤ K x
  trit : ∀ {i x}, P (i+1) x → x%3 ≠ 0 → K x = U (i+1) → d i=3 → x%9=7
  gap : ∀ {i x}, P i x → 1 ≤ E x
  val : ∀ {i x}, P i x → 2^E x * S x = 3*x+1
  jump : ∀ {i x}, P i x → 2^E x * K (S x) = 3*K x
  major : ∀ {i x}, P i x → (x:ℝ) ≤ K x
  limit : ∀ {i x}, P i x → ∀ ε : ℝ, 0 < ε → ∀ b : ℕ, ∃ j ≥ b,
    K (S^[j] x) - ((S^[j] x : ℕ) : ℝ) < ε*K (S^[j] x)

def Visit (P : ℕ → ℕ → Prop) (K U : ℕ → ℝ) (i x h : ℕ) : Prop :=
  P i x ∧ K x = 2^h * U i

variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U : ℕ → ℝ} {i x h : ℕ}
theorem Track.pay (r : Track P S E d K U) (p : Visit P K U i x h) :
    2^E x * K (S x) = 2^(h+d i)*U (i+1) := by
  rw [r.jump p.1,p.2,pow_add,mul_assoc,r.rate]
  ring

theorem Track.count (r : Track P S E d K U) (p : Visit P K U i x h) : E x ≤ h+d i := by
  obtain ⟨y,w⟩ := r.next p.1
  have q := mul_le_mul_of_nonneg_left (r.least y w) (show (0:ℝ)≤2^E x by positivity)
  rw [r.pay p] at q
  exact (pow_le_pow_iff_right₀ (show (1:ℝ)<2 by norm_num)).mp
    (le_of_mul_le_mul_right q (r.pos _))

theorem Track.move (r : Track P S E d K U) {k : ℕ} (p : Visit P K U i x h)
    (eq : E x+k=h+d i) : Visit P K U (i+1) (S x) k := by
  refine ⟨(r.next p.1).1,?_⟩
  apply mul_left_cancel₀ (show (2:ℝ)^E x ≠ 0 by positivity)
  rw [r.pay p,← mul_assoc,← pow_add,eq]

theorem Track.cap (r : Track P S E d K U) (p : Visit P K U i x 0) : E x≤2 := by
  by_contra! fail
  have := r.hi i
  have := r.count p
  have eq := r.move (k:=0) p (by omega)
  have t := r.trit eq.1 (r.next p.1).2 (by simpa using eq.2) (by omega)
  have v := r.val p.1
  rw [show E x = 3 by omega] at v
  norm_num at v
  omega

/-- Spend a bound on finite costs at the opening. -/
theorem potential (d : ℕ → ℕ) (cost : ℕ → ℕ → ℝ)
    (step : ∀ i k, 3*cost i (k+1) = 1+2^d i * cost (i+1) k)
    (zero : ∀ i, cost i 0 = 0)
    (small : ∀ k, cost 0 k ≤ 109/27) :
    ∃ F : ℕ → ℝ, F 0 = 109/27 ∧ (∀ i, 0 < F i) ∧
      ∀ i, 3*F i=1+2^d i*F (i+1) := by
  let F : ℕ → ℝ := Nat.rec (109/27) (fun i u => (3*u-1)/2^d i)
  have eq (i : ℕ) : 3*F i=1+2^d i*F (i+1) := by
    change 3*F i=1+2^d i*((3*F i-1)/2^d i)
    field_simp
    ring
  have bd (i k : ℕ) : cost i k ≤ F i := by
    induction i generalizing k with
    | zero => exact small k
    | succ i ih =>
      apply le_of_mul_le_mul_left _ (show (0:ℝ)<2^d i by positivity)
      linarith only [step i k,eq i,ih (k+1)]
  refine ⟨F,rfl,?_,eq⟩
  intro i
  have v := step i 0
  rw [zero,mul_zero] at v
  linarith only [v,bd i 1]

end CollatzConjecture.TieCost


namespace CollatzConjecture.TieCost

/-- A ray may open at a nonunit. Successor scores are bounded below by
the corresponding minimum unit scores. -/
structure Ray (U : ℕ → ℝ) (d : ℕ → ℕ) where
  z : ℕ → ℕ
  e : ℕ → ℕ
  K : ℕ → ℝ
  pos : ∀ i, 0 < K i
  epos : ∀ i, 1 ≤ e i
  value : ∀ i, 2^e i*z (i+1) = 3*z i + 1
  rate : ∀ i, 2^e i*K (i+1) = 3*K i
  major : ∀ i, (z i : ℝ) ≤ K i
  low : ∀ i, 0 < i → U i ≤ K i
  limit : ∀ ε : ℝ, 0 < ε → ∀ b : ℕ, ∃ i ≥ b, K i - (z i : ℝ) < ε*K i

variable {d : ℕ → ℕ} {U : ℕ → ℝ}

/-- No positive orbit can have only single halvings forever. -/
private theorem no_single_tail (o : Ray U d) (h : ∀ i, o.e i = 1) : False := by
  have hd (n i : ℕ) : 2^n ∣ o.z i + 1 := by
    induction n generalizing i with
    | zero => simp
    | succ n ih =>
      have hz := o.value i
      rw [h i, pow_one] at hz
      apply ((show Nat.Coprime 2 3 by decide).pow_left _).dvd_of_dvd_mul_left
      rw [show 3*(o.z i + 1) = 2*(o.z (i+1) + 1) by omega, pow_succ']
      exact mul_dvd_mul_left _ (ih (i+1))
  exact (Nat.not_le_of_gt Nat.lt_two_pow_self)
    (Nat.le_of_dvd (Nat.succ_pos _) (hd (o.z 0+1) 0))

private theorem strict_lower (o : Ray U d) {D : ℕ → ℝ} (nn : ∀ i, 0 ≤ D i)
    (eq : ∀ i, 3*D i = 1 + 2^o.e i * D (i+1)) : 1 < D 0 := by
  have le (i : ℕ) : 2 * D (i+1) ≤ 3 * D i - 1 := by
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (o.epos i)
    rw [pow_one] at hp
    linarith only [eq i, mul_le_mul_of_nonneg_right hp (nn (i+1))]
  have lower (k : ℕ) : 1 ≤ D k := by
    by_contra! h
    have grow (i : ℕ) : (1 + (i:ℝ)/2) * (1-D k) ≤ 1-D (k+i) := by
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Nat.cast_succ, ← Nat.add_assoc]
        linarith only [ih, le (k+i), mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (sub_nonneg.mpr h.le)]
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / (1 - D k))
    have hl := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
    linarith only [hl, grow n, nn (k+n), h]
  by_contra! hh
  have upper (i : ℕ) : D i ≤ 1 := by
    induction i with
    | zero => exact hh
    | succ i ih => linarith only [le i, ih]
  apply no_single_tail o
  intro i
  by_contra he
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2 ≤ o.e i by have := o.epos i; omega)
  have hn := mul_le_mul_of_nonneg_right hp (nn (i+1))
  linarith only [upper i, eq i, lower (i+1), hn]


/-- Subtracting the initial contribution shifts the normalized remainder. -/
private theorem shift {a b s t q : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hr : q*t = 3*s) (ha : 3*a = 1 + q*b) : (a - 1/3)/s = b/t := by
  apply (div_eq_div_iff hs.ne' ht.ne').mpr
  linarith only [congrArg (fun x => x*b) hr, congrArg (fun x => x*t) ha]

/-- Comparing the ray to the minimum-score sequence with one or two
initial terms retained exactly. -/
theorem Ray.bounds (r : Ray U d) (pos : ∀ i, 0 < U i) (lo : ∀ i, 1 ≤ d i)
    (rate : ∀ i, 2^d i*U (i+1) = 3*U i) (F : ℕ → ℝ) (fpos : ∀ i, 0 < F i)
    (fr : ∀ i, 3*F i=1+2^d i*F (i+1)) :
    1 < r.K 0 - (r.z 0 : ℝ) ∧
    (r.K 0 - (r.z 0 : ℝ)-1/3)*U 0 ≤ r.K 0*(F 0-1/3) ∧
    (r.e 0=1 → (r.K 0 - (r.z 0 : ℝ)-5/9)*U 0 ≤ r.K 0*(F 0-5/9)) := by
  let D (i : ℕ) := r.K i - (r.z i : ℝ)
  have recD (i : ℕ) : 3*D i = 1 + 2^r.e i * D (i+1) := by
    have hv : (2:ℝ)^r.e i * r.z (i+1) = 3*(r.z i : ℝ) + 1 := by
      exact_mod_cast r.value i
    unfold D
    linarith only [hv, r.rate i]
  have sd (i : ℕ) := shift (r.pos i) (r.pos (i+1)) (r.rate i) (recD i)
  have sf (i : ℕ) := shift (pos i) (pos (i+1)) (rate i) (fr i)
  -- The excess cannot decrease at any positive index. A positive excess
  -- would contradict the arbitrarily small normalized defect in the tail.
  have bound (j : ℕ) (hj : 0 < j) : D j / r.K j ≤ F j / U j := by
    by_contra! ht
    let ε := D j / r.K j - F j / U j
    have he : 0 < ε := sub_pos.mpr ht
    have grow (i : ℕ) (hi : j ≤ i) : ε ≤ D i / r.K i - F i / U i := by
      induction i, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        rw [← sd, ← sf, sub_div (D i), sub_div (F i)]
        have hh := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/3)
          (pos i) (r.low i (hj.trans_le hi))
        linarith only [ih, hh]
    obtain ⟨i, hi, hs⟩ := r.limit ε he j
    have hh : D i / r.K i < ε := (div_lt_iff₀ (r.pos i)).mpr hs
    linarith only [hh, grow i hi, div_pos (fpos i) (pos i)]
  refine ⟨strict_lower r (fun i => sub_nonneg.mpr (r.major i)) recD, ?_, ?_⟩
  · rw [mul_comm (r.K 0), ← div_le_div_iff₀ (r.pos 0) (pos 0)]
    change (D 0 - 1/3) / r.K 0 ≤ _
    rw [sd, sf]
    exact bound 1 (by decide)
  · intro he
    have hK := r.rate 0
    rw [he, pow_one] at hK
    have hU : 2*U 1 ≤ 3*U 0 := by
      have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (lo 0)
      rw [pow_one] at hp
      exact (mul_le_mul_of_nonneg_right hp (pos 1).le).trans_eq (rate 0)
    rw [mul_comm (r.K 0), ← div_le_div_iff₀ (r.pos 0) (pos 0)]
    change (D 0 - 5/9) / r.K 0 ≤ _
    calc
      _ = (D 1 - 1/3) / r.K 1 := by
        apply (div_eq_div_iff (r.pos 0).ne' (r.pos 1).ne').mpr
        have hh := (div_eq_div_iff (r.pos 0).ne' (r.pos 1).ne').mp (sd 0)
        linarith only [hK, hh]
      _ ≤ (F 1 - 1/3) / U 1 := by
        rw [sd, sf]
        exact bound 2 (by decide)
      _ ≤ _ := by
        apply (div_le_div_iff₀ (pos 1) (pos 0)).mpr
        have hh := (div_eq_div_iff (pos 0).ne' (pos 1).ne').mp (sf 0)
        linarith only [hU, hh]

end CollatzConjecture.TieCost

namespace CollatzConjecture.TieCost
open Function
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U F : ℕ → ℝ}

theorem Track.budget (r : Track P S E d K U) (fp : ∀ i, 0 < F i)
    (fr : ∀ i, 3*F i=1+2^d i*F (i+1)) : Budget (Visit P K U) S E d U F := by
  have estimate {i x : ℕ} (p : P i x) :
      1 < K x-(x:ℝ) ∧
      (K x-(x:ℝ)-1/3)*U i ≤ K x*(F i-1/3) ∧
      (E x=1 → (K x-(x:ℝ)-5/9)*U i ≤ K x*(F i-5/9)) := by
    let z (j : ℕ) := S^[j] x
    have mem (j : ℕ) : P (i+j) (z j) := by
      induction j with
      | zero => exact p
      | succ j ih =>
        simpa only [z,iterate_succ_apply',Nat.add_succ] using (r.next ih).1
    let a : Ray (fun j => U (i+j)) (fun j => d (i+j)) :=
      { z := z
        e := fun j => E (z j)
        K := fun j => K (z j)
        pos := fun j => by
          have o := r.odd (mem j)
          have l : 0 < z j := by omega
          exact lt_of_lt_of_le (by exact_mod_cast l) (r.major (mem j))
        epos := fun j => r.gap (mem j)
        value := fun j => by simpa only [z,iterate_succ_apply'] using r.val (mem j)
        rate := fun j => by simpa only [z,iterate_succ_apply'] using r.jump (mem j)
        major := fun j => r.major (mem j)
        low := fun j hj => by
          apply r.least (mem j)
          obtain _|j := j
          · omega
          simpa only [z,iterate_succ_apply'] using (r.next (mem j)).2
        limit := r.limit p }
    exact a.bounds (fun j => r.pos _) (fun j => r.lo _) (fun j => r.rate _)
      (fun j => F (i+j)) (fun j => fp _) (fun j => fr _)
  refine ⟨fp,fr,r.lo,r.hi,?_,fun p => r.odd p.1,fun p => r.odd (r.next p.1).1,
    fun p => ⟨r.gap p.1,r.count p⟩,r.cap,fun p => r.val p.1,r.move,?_,?_⟩
  · intro i
    obtain ⟨x,p,h,u⟩ := r.base i
    exact ⟨x,⟨p,by simpa using h⟩,u⟩
  · intro i x p
    have h := estimate p.1
    rw [p.2,pow_zero,one_mul] at h
    refine ⟨h.1,le_of_mul_le_mul_right ?_ (r.pos i)⟩
    linarith only [h.2.1]
  · intro i x p
    have h := estimate p.1
    rw [p.2,pow_one] at h
    refine ⟨h.1,le_of_mul_le_mul_right ?_ (r.pos i),?_⟩
    · linarith only [h.2.1]
    intro e
    apply le_of_mul_le_mul_right _ (r.pos i)
    linarith only [h.2.2 e]

/-- An exact tie would propagate every two phases while the available
cost strictly decreases. Nine repetitions are impossible. -/
theorem Budget.no_tie {A : ℕ → ℕ → ℕ → Prop} (b : Budget A S E d U F)
    (h : F 0 ≤ 109/27) (t : Tie A 0) : False := by
  have rep (j : ℕ) : ∃ i, Tie A i ∧ 27*F i + 10*(j:ℝ) ≤ 109 := by
    induction j with
    | zero => exact ⟨0,t,by push_cast; linarith⟩
    | succ j ih =>
      obtain ⟨i,ti,bd⟩ := ih
      have small : F i ≤ 109/27 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
      obtain ⟨two,y,z,hy,hz,pair⟩ := b.opening ti small
      have a := b.rate i
      rw [two] at a
      obtain ⟨one,nt⟩ := b.follow hy hz pair (by linarith)
      have g := b.rate (i+1)
      rw [one] at g
      refine ⟨i+1+1,nt,?_⟩
      push_cast
      linarith
  obtain ⟨i,_,bd⟩ := rep 9
  norm_num at bd
  linarith [b.floor i]

theorem Track.spike (r : Track P S E d K U) (cost : ℕ → ℕ → ℝ)
    (step : ∀ i k, 3*cost i (k+1) = 1+2^d i * cost (i+1) k)
    (zero : ∀ i, cost i 0 = 0) (t : Tie (Visit P K U) 0) :
    ∃ k, 109/27 < cost 0 k := by
  by_contra! small
  obtain ⟨F,h,fp,fr⟩ := potential d cost step zero small
  exact (r.budget fp fr).no_tie h.le t

#print axioms Track.spike
end CollatzConjecture.TieCost

namespace CollatzConjecture.TieCost
open Function Erdos1135.Tao HLPhaseBudget

/-- The relative score defect gets arbitrarily small along the odd returns. -/
private theorem late_visit {v : ℕ} (odd : Odd v) (hu : HasUnboundedOrbit v)
    (ε : ℝ) (he : 0 < ε) (b : ℕ) :
    ∃ j ≥ b, K (syracuse^[j] v) - ((syracuse^[j] v : ℕ) : ℝ) <
      ε*K (syracuse^[j] v) := by
  have price : 0 < K v := lt_of_lt_of_le
    (by exact_mod_cast odd.pos) (shortcutLimitScore_ge_start odd.pos hu)
  have hit : ∃ t, (1-ε)*K v < shortcutEndpointScore t v := by
    by_contra! h
    have hb : K v ≤ (1-ε)*K v := by
      unfold K shortcutLimitScore
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨t,rfl⟩
      exact h t
    nlinarith only [hb,mul_pos he price]
  obtain ⟨t,ht⟩ := hit
  have time (j : ℕ) : Odd (syracuse^[j] v) ∧
      ∃ r ≥ j, shortcutStep^[r] v = syracuse^[j] v := by
    induction j with
    | zero => exact ⟨odd,0,le_rfl,rfl⟩
    | succ j ih =>
      obtain ⟨o,r,le,h⟩ := ih
      have p := syracuseExponent_pos_of_odd o
      rw [iterate_succ_apply']
      refine ⟨syracuse_odd _,syracuseExponent (syracuse^[j] v)+r,by omega,?_⟩
      rw [iterate_add_apply,h,(shortcut_syracuse_return o).1]
  obtain ⟨_,r,le,h⟩ := time (b+t)
  refine ⟨b+t,by omega,?_⟩
  have g : (1-ε)*shortcutLimitScore v < shortcutEndpointScore r v := ht.trans_le (shortcutEndpointScore_mono v (show t ≤ r by omega))
  let q := (2:ℝ)^r/3^shortcutOddCount r v
  have eq : shortcutEndpointScore r v = q * (shortcutStep^[r] v : ℝ) := by
    unfold shortcutEndpointScore q
    ring
  rw [eq,shortcutLimitScore_iterate odd.pos hu r] at g
  rw [← h]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ q by unfold q; positivity)
  change (1-ε)*(q*K (shortcutStep^[r] v)) <
    q * (shortcutStep^[r] v : ℝ) at g
  linarith only [g]

variable {a : ℕ} {b : ℤ} {n d : ℕ → ℕ}

def present (a : ℕ) (b : ℤ) (i x : ℕ) : Prop :=
  Odd x ∧ ShortcutOddOffset a x (b+i)

theorem track (r : Row a b n d) (t : ℕ) :
    Track (fun i => present a b (t+i)) syracuse syracuseExponent (fun i => d (t+i))
      K (fun i => K (n (t+i))) := by
  refine ⟨fun i => (r.point _).score r.escape,?_,fun i => r.pos _,fun i => r.three _,
    ?_,fun p => Nat.odd_iff.mp p.1,?_,?_,?_,fun p => syracuseExponent_pos_of_odd p.1,
    fun {i x} _ => two_pow_syracuseExponent_mul_syracuse x,?_,
    fun p => shortcutLimitScore_ge_start p.1.pos (p.2.hasUnboundedOrbit r.escape),
    fun p => late_visit p.1 (p.2.hasUnboundedOrbit r.escape)⟩
  · intro i
    change 2^d (t+i)*K (n (t+i+1)) = 3*K (n (t+i))
    rw [r.step]
    field_simp
  · intro i
    have v := r.point (t+i)
    exact ⟨n (t+i),⟨v.odd,v.phase⟩,rfl,fun h => v.unit (Nat.dvd_of_mod_eq_zero h)⟩
  · intro i x p
    have v := (shortcutOddOffset_iff_of_iterate (syracuseExponent x)).2 p.2
    obtain ⟨hit,count⟩ := shortcut_syracuse_return p.1
    rw [hit,count,Nat.cast_one] at v
    refine ⟨⟨syracuse_odd _,?_⟩,fun h => syracuse_phase_unit _ (Nat.dvd_of_mod_eq_zero h)⟩
    simpa only [Nat.add_succ,Nat.cast_succ,add_assoc] using v
  · intro i x p u
    exact r.least _ _ ⟨p.1,fun h => u (Nat.mod_eq_zero_of_dvd h),p.2⟩
  · intro i x p u eq h
    have v : At a b n (t+i+1) x 0 := ⟨⟨p.1,
      fun w => u (Nat.mod_eq_zero_of_dvd w),p.2⟩,by rw [pow_zero, one_mul]; exact eq⟩
    exact (v.cap r).2 h
  · intro i x p
    have eq : K (syracuse x) = 3/(2:ℝ)^syracuseExponent x*K x :=
      shortcutLimitScore_syracuse_eq p.1 (p.2.hasUnboundedOrbit r.escape)
    rw [eq]
    field_simp

/-- Two distinct odd points at the unit minimum price force a large
finite reciprocal sum at the very same offset. Neither must be a unit. -/
theorem spike {i x y : ℕ} (r : Row a b n d)
    (hx : Odd x) (px : ShortcutOddOffset a x (b+i)) (kx : K x = K (n i))
    (hy : Odd y) (py : ShortcutOddOffset a y (b+i)) (ky : K y = K (n i))
    (ne : x ≠ y) : ∃ k, 109/27 < cost n i k := by
  exact (track r i).spike (fun j => cost n (i+j)) (fun j => r.cost_step _)
    (fun j => by simp [cost])
    ⟨x,y,⟨⟨hx,px⟩,by simpa using kx⟩,⟨⟨hy,py⟩,by simpa using ky⟩,ne⟩

theorem tied_cost {i : ℕ} (r : Row a b n d) (h : HLRestartTies.Tied a b n i) :
    ∃ k, 109/27 < cost n i k := by
  obtain ⟨x,o,v,u⟩ := h
  have p := r.point i
  exact spike r o v.1 v.2 p.odd p.phase rfl (fun e => u (congrArg (·%3) e))

theorem cofinal (r : Row a 0 n d) (o : Odd a) (u : ¬ 3 ∣ a)
    (big : ∀ m, ∃ j, m ≤ j ∧ 4 < syracuseExponent (syracuse^[j] a))
    (t : ℕ) : ∃ i ≥ t, HLRestartTies.Tied a 0 n i ∧ ∃ k, 109/27 < cost n i k := by
  obtain ⟨i,le,h⟩ := HLRestartTies.often r o u big t
  exact ⟨i,le,h,tied_cost r h⟩

#print axioms spike
#print axioms tied_cost
#print axioms cofinal
end CollatzConjecture.TieCost
