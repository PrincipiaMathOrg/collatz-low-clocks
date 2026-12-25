import Collatz.Community.Ledger.TieCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Price ties force a large cost by every meeting date

Finite refinement of TieCost.spike, n-5db86a55b3. The sum includes
the meeting term. The two weighted trajectories have the same final
price. Telescoping compares their finite costs and the shared terminal
weight gives a reverse geometric bound. At separation two we peel
21 versus 12 by strong induction on the common date.
-/

namespace CollatzConjecture.MergeBudget

/-- Unnormalized weights for an actual odd trajectory. -/
structure Arm where
  x : ℕ → ℕ
  e : ℕ → ℕ
  p : ℕ → ℝ
  odd : ∀ i, x i % 2=1
  pos : ∀ i, 0 < p i
  lo : ∀ i, 1 ≤ e i
  val : ∀ i, 2^e i*x (i+1) = 3*x i + 1
  rate : ∀ i, 3*p (i+1) = 2^e i*p i

/-- Includes the term at the final date. -/
noncomputable def bill (p : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => p i / 3
  | n+1 => p i / 3 + bill p (i+1) n

structure Pair (a b : Arm) (c : ℕ → ℝ) (i n : ℕ) : Prop where
  start : a.p i = b.p i
  meet : a.x (i+n) = b.x (i+n)
  stop : a.p (i+n) = b.p (i+n)
  left : ∀ j, a.p j ≤ c j
  right : ∀ j, b.p j ≤ c j
  quarter : ∀ j, a.x j%3=2 → 3 ≤ a.e j → 4*a.p j ≤ c j

theorem bill_le {p q : ℕ → ℝ} (h : ∀ j, p j ≤ q j) (i n : ℕ) :
    bill p i n ≤ bill q i n := by
  induction n generalizing i with
  | zero => rw [bill,bill]; linarith [h i]
  | succ n ih => rw [bill,bill]; linarith [h i, ih (i+1)]

end CollatzConjecture.MergeBudget

namespace CollatzConjecture.MergeBudget

/-- Every odd gap gives a multiplier of at least two thirds. -/
theorem Arm.last_lower (a : Arm) (i n : ℕ) :
    a.p i * (2/3:ℝ)^n ≤ a.p (i+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (a.lo (i+n))
    rw [pow_one] at hp
    rw [pow_succ, ← Nat.add_assoc]
    linarith only [ih, a.rate (i+n), mul_le_mul_of_nonneg_right hp (a.pos (i+n)).le]

theorem bill_append (p : ℕ → ℝ) (i n : ℕ) :
    bill p i (n+1) = bill p i n + p (i+(n+1))/3 := by
  induction n generalizing i with
  | zero => simp [bill]
  | succ n ih =>
    rw [bill, ih, show i+1+(n+1) = i+(n+1+1) by omega]
    conv_rhs => rw [bill]
    rw [← add_assoc]

/-- Keep the terminal weight exact and apply the geometric bound before it. -/
theorem Arm.lower (a : Arm) (i n : ℕ) :
    a.p i * (1-(2/3:ℝ)^n) + a.p (i+n)/3 ≤ bill a.p i n := by
  induction n with
  | zero => simp [bill]
  | succ n ih =>
    rw [bill_append, pow_succ]
    linarith only [ih, a.last_lower i n]

theorem Arm.geo (a : Arm) (i n : ℕ) :
    a.p i * (1-(2/3:ℝ)^(n+1)) ≤ bill a.p i n := by
  rw [pow_succ]
  linarith only [a.lower i n, a.last_lower i n]

/-- The final weight bounds all earlier weights by a reverse comparison. -/
theorem Arm.upper (a : Arm) (i n : ℕ) {L : ℝ}
    (h : a.p (i+n) ≤ L*(2/3:ℝ)^n) :
    bill a.p i n ≤ L*(1-(2/3:ℝ)^(n+1)) := by
  induction n generalizing i L with
  | zero =>
    simp only [Nat.add_zero, pow_zero, mul_one] at h
    rw [bill, pow_one]
    linarith only [h]
  | succ n ih =>
    have hi := le_of_mul_le_mul_right ((a.last_lower i (n+1)).trans h)
      (show (0:ℝ) < (2/3:ℝ)^(n+1) by positivity)
    have hn : a.p (i+1+n) ≤ L*(2/3:ℝ)*(2/3:ℝ)^n := by
      rw [show i+1+n = i+(n+1) by omega, mul_assoc, ← pow_succ']
      exact h
    rw [bill, pow_succ _ (n+1)]
    linarith only [hi, ih (i+1) hn]

/-- A fourfold terminal gain more than pays for the missing infinite tail. -/
theorem Arm.extra (a : Arm) (i n : ℕ)
    (h : 4*a.p i*(2/3:ℝ)^n ≤ a.p (i+n)) : a.p i < bill a.p i n := by
  have hp : 0 < a.p i * (2/3:ℝ)^n := mul_pos (a.pos i) (by positivity)
  linarith only [hp, h, a.lower i n]

end CollatzConjecture.MergeBudget

namespace CollatzConjecture.MergeBudget

variable {a b : Arm} {c : ℕ → ℝ} {i n : ℕ}

/-- The charge on each departure is the increment in the weighted value.
The final charge remains after telescoping. -/
private theorem telescope (a : Arm) (i n : ℕ) :
    bill a.p i n + a.p i*(a.x i:ℝ) =
      a.p (i+n)*(a.x (i+n):ℝ) + a.p (i+n)/3 := by
  induction n generalizing i with
  | zero => rw [bill,Nat.add_zero,add_comm]
  | succ n ih =>
    have val : (2:ℝ)^a.e i * a.x (i+1) = 3*(a.x i:ℝ)+1 := by exact_mod_cast a.val i
    have step : 3*(a.p (i+1)*(a.x (i+1):ℝ)) = a.p i*(3*(a.x i:ℝ)+1) := by
      rw [← mul_assoc,a.rate i,← val]
      ring
    rw [bill,show i+(n+1)=i+1+n by omega,← ih (i+1)]
    linarith only [step]

theorem Pair.balance (s : Pair a b c i n) :
    bill a.p i n + a.p i*(a.x i:ℝ) = bill b.p i n + a.p i*(b.x i:ℝ) := by
  rw [telescope a,s.start,telescope b,s.stop,s.meet]

theorem Pair.gap (s : Pair a b c i n) (xy : a.x i+2 = b.x i) :
    bill a.p i n = bill b.p i n + 2*a.p i := by
  have eq := s.balance
  rw [← xy] at eq
  push_cast at eq
  linarith only [eq]

private theorem no_eighteen {u v : ℕ} (hv : 1 ≤ v)
    (eq : (2:ℕ)^u = 2^v+18) : False := by
  have hu : 2 ≤ u := by
    by_contra h
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show u ≤ 1 by omega)
    exact (by norm_num : (2:ℕ)^1 < 18).not_ge ((Nat.le_add_left 18 (2^v)).trans (eq ▸ le))
  have dv : 4 ∣ (2:ℕ)^u := pow_dvd_pow 2 hu
  have one : v=1 := by
    by_contra h
    have d : 4 ∣ (2:ℕ)^v := pow_dvd_pow 2 (show 2 ≤ v by omega)
    omega
  rw [one] at eq
  by_cases h : u ≤ 4
  · have le := Nat.pow_le_pow_right (by decide : 0<2) h
    omega
  have ge := Nat.pow_le_pow_right (by decide : 0<2) (show 5 ≤ u by omega)
  omega

/-- At two departures the difference of the two first powers of two
would have to be eighteen. -/
theorem Pair.length (s : Pair a b c i n) (xy : a.x i+2 = b.x i) : 3 ≤ n := by
  by_contra h
  have stop := s.stop
  have start := s.start
  have gap := s.gap xy
  have pos := a.pos i
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
  · have meet := s.meet
    rw [Nat.add_zero] at meet
    omega
  · simp only [bill] at gap
    linarith only [gap,start,stop,pos]
  · simp only [bill] at gap
    change a.p (i+1+1) = b.p (i+1+1) at stop
    have br := b.rate i
    rw [← start] at br
    have eq : (2:ℝ)^a.e i = 2^b.e i+18 := by
      apply mul_right_cancel₀ pos.ne'
      linarith only [gap,stop,start,br,a.rate i]
    exact no_eighteen (u:=a.e i) (b.lo i) (by exact_mod_cast eq)


end CollatzConjecture.MergeBudget

namespace CollatzConjecture.MergeBudget
variable {a b : Arm} {c : ℕ → ℝ} {i n : ℕ}

private theorem plus_dvd {k e u : ℕ} (le : k≤e) : 2^k ∣ 2^e*u :=
  dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 le) _

private theorem plus_gaps {A B u v : ℕ} (ha : 2≤A) (hb : 1≤B)
    (ou : u%2=1) (ov : v%2=1) (rel : 2^B*v=2*(2^A*u)+8) :
    (A=2 ∧ 4≤B) ∨ (3≤A ∧ B=3) := by
  by_cases sa : A=2
  · left
    rw [sa] at rel
    refine ⟨sa,?_⟩
    by_contra! small
    rcases (show B=1 ∨ B=2 ∨ B=3 by omega) with h|h|h <;> rw [h] at rel <;> norm_num at rel <;> omega
  · right
    have le : 3≤A := by omega
    obtain ⟨q,hq⟩ := plus_dvd (u:=u) le
    change 2^A*u=8*q at hq
    rw [hq] at rel
    refine ⟨le,?_⟩
    by_cases big : 4≤B
    · obtain ⟨t,ht⟩ := plus_dvd (u:=v) big
      change 2^B*v=16*t at ht
      omega
    · rcases (show B=1 ∨ B=2 ∨ B=3 by omega) with h|h|h <;> rw [h] at rel <;> norm_num at rel <;> omega

/-- Until an extra halving occurs on the first arm, the doubled odd
relation persists on the second arm. -/
private theorem plus_persist (a b : Arm) (i n : ℕ) (rel : b.x i=2*a.x i+1) :
    2*a.p i*(2/3:ℝ)^n ≤ a.p (i+n) ∨ b.x (i+n)=2*a.x (i+n)+1 := by
  induction n generalizing i with
  | zero => right; simpa using rel
  | succ n ih =>
    have aa := a.val i
    have bb := b.val i
    have rate := a.rate i
    rw [rel] at bb
    by_cases unit : a.e i=1
    · rw [unit] at aa rate
      have other : b.e i=1 := by
        have lo := b.lo i
        by_contra! ne
        obtain ⟨t,ht⟩ := plus_dvd (u:=b.x (i+1)) (by omega : 2≤b.e i)
        change 2^(b.e i)*b.x (i+1)=4*t at ht
        omega
      rw [other] at bb
      have next : b.x (i+1)=2*a.x (i+1)+1 := by omega
      rw [show i+(n+1)=i+1+n by omega]
      rcases ih (i+1) next with gain|stay
      · left
        rw [pow_succ]
        have h := congrArg (fun x : ℝ => x*(2/3)^n) rate
        linarith only [h,gain]
      · exact Or.inr stay
    · left
      have ee : 2≤a.e i := by have := a.lo i; omega
      have more := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) ee
      have weight := mul_le_mul_of_nonneg_right more (a.pos i).le
      have l : 2*a.p i*(2/3:ℝ)≤a.p (i+1) := by linarith only [rate,weight]
      rw [pow_succ,show i+(n+1)=i+1+n by omega]
      have h := mul_le_mul_of_nonneg_right l (by positivity : (0:ℝ)≤(2/3)^n)
      linarith only [h,a.last_lower (i+1) n]

theorem Pair.plus_price (s : Pair a b c i (n+2)) (xy : a.x i+2=b.x i)
    (a1 : a.e i=2) (b1 : b.e i=1) (a2 : 2 ≤ a.e (i+1)) :
    7/3 * a.p i < bill b.p i (n+2) := by
  have ax := a.val i
  have bx := b.val i
  rw [a1] at ax
  rw [b1] at bx
  have step := a.val (i+1)
  have step' := b.val (i+1)
  have rel : 2^(b.e (i+1))*b.x (i+2)=2*(2^(a.e (i+1))*a.x (i+2))+8 := by
    change 2^(a.e (i+1))*a.x (i+2)=3*a.x (i+1)+1 at step
    change 2^(b.e (i+1))*b.x (i+2)=3*b.x (i+1)+1 at step'
    omega
  have ra := a.rate i
  have rb := b.rate i
  have rb' := b.rate (i+1)
  have ra' := a.rate (i+1)
  rw [a1] at ra
  rw [b1,←s.start] at rb
  rw [bill,bill]
  rcases plus_gaps a2 (b.lo _) (a.odd _) (b.odd _) rel with ⟨_,big⟩|⟨ge,eb⟩
  · have len := s.length xy
    have pow := pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤2/3) (by norm_num : (2/3:ℝ)≤1)
      (by omega : 2≤n+1)
    have max := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) big) (b.pos (i+1)).le
    have bound : (5/9:ℝ) ≤ 1-(2/3:ℝ)^(n+1) := by linarith only [pow]
    have lo := mul_le_mul_of_nonneg_left bound (b.pos (i+2)).le
    linarith only [rb,rb',s.start,b.geo (i+2) n,lo,max,a.pos i]
  · rw [eb] at rb' rel
    have same : a.p (i+2+n)=b.p (i+2+n) := by
      simpa only [show i+(n+2)=i+2+n by omega] using s.stop
    have factor : 4*b.p (i+2)*(2/3:ℝ)^n ≤ b.p (i+2+n) := by
      rw [←same]
      by_cases eq : a.e (i+1)=3
      · rw [eq] at rel ra'
        have paired : b.x (i+2)=2*a.x (i+2)+1 := by norm_num at rel; omega
        have final := s.meet
        rw [show i+(n+2)=i+2+n by omega] at final
        have gain := (plus_persist a b (i+2) n paired).resolve_right (by omega)
        have scale : 4*b.p (i+2)=2*a.p (i+2) := by linarith only [ra,rb,ra',rb']
        rwa [scale]
      · have big : 4≤a.e (i+1) := by omega
        have mult := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) big) (a.pos (i+1)).le
        have scale : 4*b.p (i+2)≤a.p (i+2) := by linarith only [ra,rb,ra',rb',mult]
        exact (mul_le_mul_of_nonneg_right scale (by positivity)).trans (a.last_lower _ _)
    linarith only [b.extra (i+2) n factor,rb,rb',s.start]

end CollatzConjecture.MergeBudget

namespace CollatzConjecture.MergeBudget

variable {a b : Arm} {c : ℕ → ℝ} {i n : ℕ}

private theorem minus_second (a b : Arm) (i : ℕ) (xy : a.x i+2=b.x i)
    (a1 : a.e i=1) (b1 : b.e i=2) : a.e (i+1) = 1 := by
  have ax := a.val i
  have bx := b.val i
  rw [a1] at ax
  rw [b1] at bx
  have au := a.val (i+1)
  have odd := b.odd (i+1)
  have lo := a.lo (i+1)
  by_contra fail
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ a.e (i+1))
  rw [ht,pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_assoc] at au
  omega

theorem Pair.minus_price (s : Pair a b c i (n+2)) (xy : a.x i+2=b.x i)
    (a1 : a.e i=1) (b1 : b.e i=2) :
    109/27 * a.p i < bill c i (n+2) := by
  have ra := a.rate i
  have rb := b.rate i
  have sa := a.rate (i+1)
  have sb := b.rate (i+1)
  rw [a1] at ra
  rw [b1,←s.start] at rb
  rw [minus_second a b i xy a1 b1] at sa
  have gap := s.gap xy
  have price : 5/3*a.p i < bill b.p i (n+2) := by
    by_contra! small
    have low := b.lower (i+1) (n+1)
    have same := s.stop
    rw [show i+(n+2)=i+2+n by omega] at same
    rw [show i+1+(n+1)=i+2+n by omega,pow_succ] at low
    have mul := congrArg (fun x : ℝ => x*(2/3)^n) rb
    rw [bill] at small
    have high : a.p (i+2+n) ≤ (8/3*a.p i)*(2/3:ℝ)^n := by
      linarith only [s.start,same,small,low,mul,rb]
    have up := a.upper (i+2) n high
    rw [pow_succ] at up
    rw [bill,bill,bill] at gap
    have pos := mul_pos (b.pos (i+2+n)) (by norm_num : (0:ℝ)<1/3)
    have t := mul_pos (a.pos i) (by positivity : (0:ℝ)<(2/3)^n)
    linarith only [s.start,gap,up,low,mul,rb,ra,pos,t,a.pos i]
  have len := s.length xy
  obtain _|n := n
  · omega
  have rate := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (b.lo (i+1))) (b.pos (i+1)).le
  have large : 11/3*a.p i < bill a.p i (n+1+2) := by linarith only [price,gap]
  rw [bill,bill,bill] at large ⊢
  linarith only [large,ra,rb,sa,sb,rate,s.left i,s.right (i+1),
    s.right (i+2),bill_le s.left (i+3) n]

end CollatzConjecture.MergeBudget

namespace CollatzConjecture.MergeBudget

variable {a b : Arm} {c : ℕ → ℝ} {i n : ℕ}

/-- A large first gap on the larger arm is enough by itself, once its
three following charges are included. -/
theorem Pair.big_price (s : Pair a b c i n) (xy : a.x i+2=b.x i) (h : 3≤b.e i) :
    109/27 * a.p i < bill c i n := by
  have hn := s.length xy
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n≠0 by omega)
  have first := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (b.pos i).le
  have ratio : (2/3:ℝ)^(m+1) ≤ (2/3:ℝ)^3 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have tail := mul_le_mul_of_nonneg_left ratio (b.pos (i+1)).le
  have gap := s.gap xy
  change bill a.p i (m+1) = (b.p i/3 + bill b.p (i+1) m) + 2*a.p i at gap
  apply lt_of_lt_of_le _ (bill_le s.left i (m+1))
  linarith only [s.start, b.pos i, b.rate i, first, tail, b.geo (i+1) m, gap]

/-- The finite charge on the larger arm already exceeds its initial price.
Otherwise the common terminal weight would force too small a charge on
the smaller arm to pay their exact difference. -/
theorem Pair.right_gt (s : Pair a b c i n) (xy : a.x i+2=b.x i) :
    a.p i < bill b.p i n := by
  by_contra! low
  have last : a.p (i+n) ≤ 3*a.p i*(2/3:ℝ)^n := by
    rw [s.stop]
    have lower := b.lower i n
    rw [← s.start] at lower
    linarith only [low,lower]
  have upper := a.upper i n last
  have lower := b.geo i n
  rw [← s.start] at lower
  have positive : 0 < a.p i*(2/3:ℝ)^(n+1) := mul_pos (a.pos i) (by positivity)
  linarith only [s.gap xy,positive,lower,upper]


end CollatzConjecture.MergeBudget

namespace CollatzConjecture.MergeBudget

variable {a b : Arm} {c : ℕ → ℝ} {i n : ℕ}

private theorem low_bits (a : Arm) (i : ℕ) :
    (a.e i = 1 ∧ a.x i % 4 = 3) ∨ (2 ≤ a.e i ∧ a.x i % 4 = 1) := by
  have hv := a.val i
  by_cases h : a.e i = 1
  · rw [h, pow_one] at hv
    have := a.odd (i+1)
    omega
  · have he : 2 ≤ a.e i := by have := a.lo i; omega
    have hd : 4 ∣ 2^a.e i * a.x (i+1) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 he) _
    omega

theorem Pair.alternate (s : Pair a b c i n) (xy : a.x i+2=b.x i) :
    (a.e i=1 ∧ 2≤b.e i) ∨ (2≤a.e i ∧ b.e i=1) := by
  have _ := s.start
  have ha := low_bits a i
  have hb := low_bits b i
  omega

/-- A pair with leading gaps 21 and 12 returns to distance two with
matching weights, and the lower value is now 2 modulo 3. -/
theorem Pair.shift (s : Pair a b c i (n+2)) (xy : a.x i+2=b.x i)
    (ha : a.e i=2) (hb : b.e i=1) (ha' : a.e (i+1)=1) :
    Pair a b c (i+2) n ∧ a.x (i+2)+2=b.x (i+2) ∧ a.x (i+2)%3=2 ∧
      9*a.p (i+2)=8*a.p i := by
  have va := a.val i
  have vb := b.val i
  have va' := a.val (i+1)
  have vb' := b.val (i+1)
  rw [ha] at va
  rw [hb] at vb
  rw [ha'] at va'
  rw [show i+1+1 = i+2 by rfl] at va' vb'
  have eq : 2^b.e (i+1) * b.x (i+2) = 4 * (a.x (i+2)+2) := by omega
  have hb' : b.e (i+1) = 2 := by
    by_cases ht : b.e (i+1) = 1
    · rw [ht] at eq
      have := b.odd (i+2)
      omega
    by_contra h
    have hg : 3 ≤ b.e (i+1) := by have := b.lo (i+1); omega
    have hd : 8 ∣ 2^b.e (i+1) * b.x (i+2) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 hg) _
    have := a.odd (i+2)
    omega
  rw [hb'] at eq
  have pa := a.rate i
  have pb := b.rate i
  have pa' := a.rate (i+1)
  have pb' := b.rate (i+1)
  rw [ha] at pa
  rw [hb, ← s.start] at pb
  rw [ha'] at pa'
  rw [hb'] at pb'
  have ix : i+2+n = i+(n+2) := by omega
  refine ⟨⟨?_, by rw [ix]; exact s.meet, by rw [ix]; exact s.stop,
    s.left, s.right, s.quarter⟩, by omega, by omega, ?_⟩
  · linarith only [pa, pb, pa', pb']
  · linarith only [pa, pa']

private theorem bill_pos (a : Arm) (i n : ℕ) : 0 < bill a.p i n := by
  induction n generalizing i with
  | zero => rw [bill]; exact div_pos (a.pos i) (by norm_num)
  | succ n ih => rw [bill]; exact add_pos (div_pos (a.pos i) (by norm_num)) (ih _)

theorem Pair.far (s : Pair a b c i n) (xy : a.x i+4≤b.x i) :
    109/27 * a.p i < bill c i n := by
  have hxy : (a.x i : ℝ)+4 ≤ b.x i := by exact_mod_cast xy
  have hh : b.p i / 3 ≤ bill b.p i n := by
    cases n with
    | zero => rw [bill]
    | succ n => rw [bill]; exact le_add_of_nonneg_right (bill_pos b _ _).le
  have hw := mul_le_mul_of_nonneg_left hxy (a.pos i).le
  linarith only [s.start, s.balance, hh, hw, a.pos i, bill_le s.left i n]

end CollatzConjecture.MergeBudget

namespace CollatzConjecture.MergeBudget

variable {a b : Arm} {c : ℕ → ℝ} {i n : ℕ}

theorem Pair.bound (s : Pair a b c i n) (xy : a.x i+2=b.x i)
    (cap : a.e i ≤2 ∨ a.x i%3=2) :
    4*a.p i < bill c i n ∧ (a.e i ≤ 2 → 109/27 * a.p i < bill c i n) := by
  induction n using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    have len := s.length xy
    obtain _|_|n := n
    · omega
    · omega
    by_cases large : 3 ≤ a.e i
    · have quad := s.quarter _ (cap.resolve_left (by omega)) large
      refine ⟨?_,by omega⟩
      have p : 3*a.p i < bill a.p i (n+2) := by
        linarith only [s.right_gt xy,s.gap xy]
      rw [bill] at p ⊢
      linarith only [p,quad,bill_le s.left (i+1) (n+1)]
    suffices top : 109/27 * a.p i < bill c i (n+2) from
      ⟨by linarith only [top,a.pos i], fun _ => top⟩
    rcases s.alternate xy with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · by_cases big : 3 ≤ b.e i
      · exact s.big_price xy big
      exact s.minus_price xy ha (by omega)
    have two : a.e i=2 := by omega
    by_cases he : 2 ≤ a.e (i+1)
    · linarith only [s.plus_price xy two hb he,s.gap xy,bill_le s.left i (n+2),a.pos i]
    have one : a.e (i+1)=1 := by have := a.lo (i+1); omega
    obtain ⟨step,eq,unit,scale⟩ := s.shift xy two hb one
    have low := (ih n (by omega) step eq (Or.inr unit)).1
    have ra := a.rate i
    rw [two] at ra
    rw [bill,bill]
    linarith only [low,scale,ra,s.left i,s.left (i+1),a.pos i]

theorem Pair.spike (s : Pair a b c i n) (xy : a.x i < b.x i)
    (cap : a.e i ≤2) : 109/27 * a.p i < bill c i n := by
  by_cases far : a.x i+4 ≤ b.x i
  · exact s.far far
  have eq : a.x i+2=b.x i := by
    have := a.odd i
    have := b.odd i
    omega
  exact (s.bound eq (Or.inl cap)).2 cap

end CollatzConjecture.MergeBudget

namespace CollatzConjecture.MergeBudget
open TieCost Function
variable {P : ℕ → ℕ → Prop} {S E d : ℕ → ℕ} {K U : ℕ → ℝ} {x y m : ℕ}

private theorem onward (r : Track P S E d K U) (p : P 0 x) (j : ℕ) : P j (S^[j] x) := by
  induction j with
  | zero => exact p
  | succ j ih => rw [iterate_succ_apply']; exact (r.next ih).1

private theorem paid (r : Track P S E d K U) (p : P 0 x) (kx : K x=U 0) (j : ℕ) :
    U j ≤ K (S^[j] x) := by
  cases j with
  | zero => exact kx.ge
  | succ j =>
    rw [iterate_succ_apply']
    obtain ⟨v,t⟩ := r.next (onward r p j)
    exact r.least v t

noncomputable def actual (r : Track P S E d K U) (p : P 0 x) (kx : K x=U 0) : Arm where
  x j := S^[j] x
  e j := E (S^[j] x)
  p j := U 0/K (S^[j] x)
  odd j := r.odd (onward r p j)
  pos j := div_pos (r.pos 0) ((r.pos j).trans_le (paid r p kx j))
  lo j := r.gap (onward r p j)
  val j := by rw [iterate_succ_apply']; exact r.val (onward r p j)
  rate j := by
    rw [iterate_succ_apply']
    have h : 0 < K (S^[j] x) := (r.pos j).trans_le (paid r p kx j)
    have k : 0 < K (S (S^[j] x)) := by
      obtain ⟨v,t⟩ := r.next (onward r p j)
      exact (r.pos (j+1)).trans_le (r.least v t)
    have e := r.jump (onward r p j)
    field_simp
    linarith only [e,congrArg (fun z : ℝ => z*U 0) e]

private theorem equal_bill (U : ℕ → ℝ) (m : ℕ) :
    bill (fun j => U 0/U j) 0 m = U 0 * ∑ j ∈ Finset.range (m+1), 1/(3*U j) := by
  induction m with
  | zero => simp [bill]; ring
  | succ m ih =>
    rw [bill_append,ih,Finset.sum_range_succ _ (m+1),Nat.zero_add]
    ring

theorem ordered (r : Track P S E d K U)
    (quad : ∀ j z, P j z → z%3=2 → 3 ≤ E z → 4*U j ≤ K z)
    (px : P 0 x) (kx : K x=U 0) (py : P 0 y) (ky : K y=U 0)
    (lt : x < y) (meet : S^[m] x=S^[m] y) :
    109/27 < U 0 * ∑ j ∈ Finset.range (m+1), 1/(3*U j) := by
  let a := actual r px kx
  let b := actual r py ky
  have u := r.pos 0
  have first : a.p 0=1 := by change U 0/K x=1; rw [kx,div_self u.ne']
  have init : b.p 0=1 := by change U 0/K y=1; rw [ky,div_self u.ne']
  have pair : Pair a b (fun j => U 0/U j) 0 m := by
    refine ⟨first.trans init.symm,by rw [Nat.zero_add]; exact meet,?_,?_,?_,?_⟩
    · rw [Nat.zero_add]
      change U 0/K (S^[m] x)=U 0/K (S^[m] y)
      rw [meet]
    · intro j
      exact div_le_div_of_nonneg_left u.le (r.pos j) (paid r px kx j)
    · intro j
      exact div_le_div_of_nonneg_left u.le (r.pos j) (paid r py ky j)
    · intro j z e
      have h := quad j _ (onward r px j) z e
      have v := r.pos j
      have w := (r.pos j).trans_le (paid r px kx j)
      change 4*(U 0/K (S^[j] x)) ≤ U 0/U j
      field_simp
      linarith only [h,mul_le_mul_of_nonneg_left h u.le]
  have cap : a.e 0 ≤ 2 := r.cap (x:=x) (i:=0) ⟨px,by simpa using kx⟩
  have k := pair.spike lt cap
  rwa [first,mul_one,equal_bill] at k

theorem both (r : Track P S E d K U)
    (quad : ∀ j z, P j z → z%3=2 → 3 ≤ E z → 4*U j ≤ K z)
    (px : P 0 x) (kx : K x=U 0) (py : P 0 y) (ky : K y=U 0)
    (ne : x ≠ y) (meet : S^[m] x=S^[m] y) :
    109/27 < U 0 * ∑ j ∈ Finset.range (m+1), 1/(3*U j) := by
  rcases ne.lt_or_gt with h|h
  · exact ordered r quad px kx py ky h meet
  · exact ordered r quad py ky px kx h meet.symm

end CollatzConjecture.MergeBudget

namespace CollatzConjecture.MergeBudget
open Function Erdos1135.Tao HLPhaseBudget

variable {a i x y m : ℕ} {b : ℤ} {n d : Seq}

private theorem quarter_score (r : Row a b n d) (p : TieCost.present a b i x)
    (t : x%3=2) (l : 3 ≤ syracuseExponent x) : 4*K (n i) ≤ K x := by
  have dv : 8 ∣ 3*x+1 := by
    rw [← two_pow_syracuseExponent_mul_syracuse x]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 l) _
  obtain ⟨y,o,h⟩ : ∃ y, Odd y ∧ x=4*y+1 :=
    ⟨(x-1)/4,by rw [Nat.odd_iff]; omega,by omega⟩
  have v : Visit a (b+i) y (K x/4) := by
    apply (Visit.quad r.escape o).mp
    rw [show (4:ℝ)*(K x/4)=K x by ring, ← h]
    exact ⟨p.2,rfl⟩
  have least := r.least i y ⟨o,by omega,v.1⟩
  rw [v.2] at least
  linarith only [least]

theorem by_meeting (r : Row a b n d)
    (hx : Odd x) (px : ShortcutOddOffset a x (b+i)) (kx : K x = K (n i))
    (hy : Odd y) (py : ShortcutOddOffset a y (b+i)) (ky : K y = K (n i))
    (ne : x ≠ y) (meet : syracuse^[m] x=syracuse^[m] y) :
    109/27 < cost n i (m+1) := by
  have h := both (TieCost.track r i) (fun _ _ v u e => quarter_score r v u e)
    (x:=x) (y:=y) ⟨hx,px⟩ kx ⟨hy,py⟩ ky ne meet
  exact h

/-- The same mixed-trit witness gives a common odd date and an
effective cost horizon for every such date. -/
theorem cofinal (r : Row a 0 n d) (o : Odd a) (u : ¬ 3 ∣ a)
    (big : ∀ m, ∃ j, m ≤ j ∧ 4 < syracuseExponent (syracuse^[j] a))
    (t : ℕ) : ∃ i ≥ t, ∃ x, Odd x ∧ Visit a (0+↑i) x (K (n i)) ∧ x%3 ≠ n i%3 ∧
      (∃ m : ℕ, syracuse^[m] x=syracuse^[m] (n i)) ∧
      ∀ m : ℕ, syracuse^[m] x=syracuse^[m] (n i) → 109/27 < cost n i (m+1) := by
  obtain ⟨j,hj,x,ox,v,q⟩ := HLRestartTies.often r o u big t
  have p := r.point j
  refine ⟨j,hj,x,ox,v,q,exists_syracuse_common_hit_of_same_oddOffset ox p.odd v.1 p.phase,?_⟩
  intro m h
  exact by_meeting r ox v.1 v.2 p.odd p.phase rfl (fun e => q (congrArg (·%3) e)) h

#print axioms by_meeting
#print axioms cofinal
end CollatzConjecture.MergeBudget
