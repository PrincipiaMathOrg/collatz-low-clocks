import Mathlib

/-! Exact ternary precision on the physical exponential family from
Principia notes n-4df482a809 and n-1f100be869. -/
namespace CollatzConjecture.TriplingExponentialPrecision

def L (t : ℕ) : ℕ := 37+162*t

def B (t : ℕ) : ℕ := (2^(L t)-2)/27

def Z (t : ℕ) : ℕ := 32*B t-6

theorem parent_eq (t : ℕ) : 27*B t+2 = 2^(L t) := by
  have h : 2^(L t) ≡ 2 [MOD 27] := by
    rw [L, pow_add, pow_mul]
    simpa only [one_pow, Nat.mul_one] using
      (show 2^37 ≡ 2 [MOD 27] by decide).mul ((show 2^162 ≡ 1 [MOD 27] by decide).pow t)
  change 2^(L t)%27 = 2 at h
  have eqn := Nat.mod_add_div (2^(L t)) 27
  unfold B
  omega

theorem parent_pos (t : ℕ) : 0 < B t := by
  have e := parent_eq t
  have h : (2:ℕ)^37 ≤ 2^(L t) := Nat.pow_le_pow_right (by decide) (by unfold L; omega)
  norm_num at h
  omega

theorem physical_eq (t : ℕ) : 27*Z t+226 = 2^(42+162*t) := by
  have e := parent_eq t
  have p := parent_pos t
  rw [show 42+162*t = L t+5 by unfold L; omega, pow_add]
  unfold Z
  omega

private theorem one_modEq_pow (s d : ℕ) :
    1 ≡ (2^162)^d [MOD 3^(s+5)] ↔ 3^s ∣ d := by
  have val : emultiplicity 3 ((2^162)^d-1 : ℕ) = (5 : ℕ∞) + emultiplicity 3 d := by
    have e : emultiplicity 3 (2^162-1 : ℕ) = 5 :=
      emultiplicity_eq_of_dvd_of_not_dvd (k:=5) (by decide) (by decide)
    rw [← e]
    simpa only [one_pow] using Nat.emultiplicity_pow_sub_pow Nat.prime_three
      (by decide : Odd 3) (x:=2^162) (y:=1) (by decide) (by decide) d
  rw [Nat.modEq_iff_dvd' (show 1 ≤ (2^162)^d by exact Nat.one_le_iff_ne_zero.mpr (by positivity)),
    pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity, val]
  rw [Nat.cast_add, add_comm (s : ℕ∞)]
  exact ENat.add_le_add_iff_left (by decide)

private theorem powers_ordered (s t d : ℕ) :
    2^(42+162*t) ≡ 2^(42+162*(t+d)) [MOD 3^(s+5)] ↔ t ≡ t+d [MOD 3^s] := by
  have cop : Nat.Coprime (3^(s+5)) (2^(42+162*t)) :=
    ((show Nat.Coprime 3 2 by decide).pow_left (s+5)).pow_right (42+162*t)
  rw [show 42+162*(t+d) = (42+162*t)+162*d by omega,
    pow_add 2 (42+162*t) (162*d), pow_mul 2 162 d,
    Nat.modEq_iff_dvd' (show t ≤ t+d by omega), Nat.add_sub_cancel_left]
  constructor
  · intro h
    apply (one_modEq_pow s d).mp
    apply Nat.ModEq.cancel_left_of_coprime cop
    simpa only [Nat.mul_one] using h
  · intro h
    simpa only [Nat.mul_one] using ((one_modEq_pow s d).mpr h).mul_left (2^(42+162*t))

private theorem powers (s t u : ℕ) :
    2^(42+162*t) ≡ 2^(42+162*u) [MOD 3^(s+5)] ↔ t ≡ u [MOD 3^s] := by
  rcases le_total t u with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact powers_ordered s t d
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨fun h => ((powers_ordered s u d).mp h.symm).symm,
      fun h => ((powers_ordered s u d).mpr h.symm).symm⟩

/-- Differences in the physical index gain exactly two ternary digits. -/
theorem precision (s t u : ℕ) :
    Z t ≡ Z u [MOD 3^(s+2)] ↔ t ≡ u [MOD 3^s] := by
  rw [← powers s t u, ← physical_eq t, ← physical_eq u]
  have modEqn : 3^(s+5) = 27*3^(s+2) := by
    rw [show s+5 = 3+(s+2) by omega, pow_add]
    rfl
  rw [modEqn]
  exact ⟨fun h => (h.mul_left' 27).add_right 226,
    fun h => Nat.ModEq.mul_left_cancel' (by decide) (Nat.ModEq.add_right_cancel' 226 h)⟩

theorem Z_mod_nine (t : ℕ) : Z t % 9 = 8 := by
  have h := (precision 0 t 0).mpr (Nat.modEq_one (a:=t) (b:=0))
  exact h.trans (show Z 0 ≡ 8 [MOD 9] by decide)

/-- Each residue congruent to 8 modulo 9 has exactly one index in a full period. -/
theorem full_image (s r : ℕ) (hr : r%9 = 8) :
    ∃! j : Fin (3^s), Z j ≡ r [MOD 3^(s+2)] := by
  let M := 3^(s+2)
  have hM : M = 3^s*9 := by dsimp [M]; rw [pow_add]; rfl
  have pos : 0<M := by dsimp [M]; positivity
  have dvdM : 9 ∣ M := ⟨3^s, by rw [hM, mul_comm]⟩
  have divlt (w : ℕ) : w%M/9 < 3^s := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<9)).mpr
    exact (Nat.mod_lt w pos).trans_eq hM
  let f : Fin (3^s) → Fin (3^s) := fun j => ⟨Z j % M / 9, divlt _⟩
  have fininj (i j : Fin (3^s)) (h : Z i ≡ Z j [MOD M]) : i = j := by
    have eqn := (precision s i j).mp h
    apply Fin.ext
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using eqn
  have injective : Function.Injective f := by
    intro i j eqn
    have h : Z i % M / 9 = Z j % M / 9 := congrArg Fin.val eqn
    have hi := (Nat.mod_mod_of_dvd (Z i) dvdM).trans (Z_mod_nine i)
    have hj := (Nat.mod_mod_of_dvd (Z j) dvdM).trans (Z_mod_nine j)
    apply fininj i j
    change Z i % M = Z j % M
    omega
  obtain ⟨j, eqn⟩ := Finite.surjective_of_injective injective ⟨r % M / 9, divlt _⟩
  have h : Z j % M / 9 = r % M / 9 := congrArg Fin.val eqn
  have hj := (Nat.mod_mod_of_dvd (Z j) dvdM).trans (Z_mod_nine j)
  have hr' := (Nat.mod_mod_of_dvd r dvdM).trans hr
  have hit : Z j ≡ r [MOD M] := by change Z j % M = r % M; omega
  exact ⟨j, hit, fun j' h' => fininj j' j (h'.trans hit.symm)⟩

#print axioms full_image
#print axioms parent_eq
#print axioms physical_eq
#print axioms precision
#print axioms Z_mod_nine
end CollatzConjecture.TriplingExponentialPrecision

/-! Bounded doubling to an odd-inverse receiver in each finite ternary
column, as proposed by @JulianJuan in n-1f100be869. -/
namespace CollatzConjecture.TriplingTernaryFundingChoice

/-- The period at one ternary precision changes the next digit by a unit. -/
private theorem period_lift (n : ℕ) :
    ∃ w : ℕ, 4^(3^n) = 1+3^(n+1)*(1+3*w) := by
  induction n with
  | zero => exact ⟨0,by decide⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    let u := 1+3*w
    refine ⟨w+3^n*u^2+(3^n)^2*u^3,?_⟩
    rw [pow_succ 3 n, pow_mul, hw]
    dsimp [u]
    simp only [pow_succ]
    ring

/-- With one ternary digit of freedom, one of 1, f, f² finishes the lift. -/
private theorem choose_digit {A x y f w : ℕ} (ha : 3∣A)
    (old : x+1=A*y) (hf : f=1+A*(1+3*w)) :
    ∃ k : ℕ, k<3 ∧ 3*A ∣ f^k*x+1 := by
  let u := 1+3*w
  have hx : x%3=2 := by
    have hd : 3∣x+1 := old ▸ ha.trans (dvd_mul_right _ _)
    omega
  have hu : u%3=1 := by dsimp [u]; omega
  have ux : (u*x)%3=2 := by rw [Nat.mul_mod,hu,hx]
  have zero : (A*u^2*x)%3=0 :=
    Nat.mod_eq_zero_of_dvd (((ha.trans (dvd_mul_right _ _))).trans (dvd_mul_right _ _))
  have finish (k q : ℕ) (hq : f^k*x+1=A*q) (hd : 3∣q) : 3*A ∣ f^k*x+1 := by
    obtain ⟨c,ec⟩ := hd
    exact ⟨c,by rw [hq,ec]; ring⟩
  rcases (show y%3=0 ∨ y%3=1 ∨ y%3=2 by omega) with h|h|h
  · refine ⟨0,by decide,finish 0 y (by simpa using old) (Nat.dvd_of_mod_eq_zero h)⟩
  · refine ⟨1,by decide,finish 1 (y+u*x) ?_ ?_⟩
    · rw [pow_one,hf]
      dsimp [u]
      linear_combination old
    · apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,h,ux]
  · refine ⟨2,by decide,finish 2 (y+(u*x+u*x)+A*u^2*x) ?_ ?_⟩
    · rw [hf]
      dsimp [u]
      linear_combination old
    · apply Nat.dvd_of_mod_eq_zero
      have twice : (u*x+u*x)%3=1 := by rw [Nat.add_mod,ux]
      have total : (y+(u*x+u*x))%3=0 := by rw [Nat.add_mod,h,twice]
      rw [Nat.add_mod,total,zero]

private theorem bounded_lift (n Z : ℕ) (unit : ¬3∣Z) :
    ∃ a : ℕ, a<2*3^n ∧ 3^(n+1)∣2^a*Z+1 := by
  induction n with
  | zero =>
    have nz : Z%3≠0 := fun e => unit (Nat.dvd_of_mod_eq_zero e)
    by_cases h : Z%3=2
    · exact ⟨0,by decide,by change 3∣1*Z+1; omega⟩
    · exact ⟨1,by decide,by change 3∣2*Z+1; omega⟩
  | succ n ih =>
    obtain ⟨a,ha,y,hy⟩ := ih
    obtain ⟨w,hw⟩ := period_lift n
    have ha3 : 3 ∣ (3:ℕ)^(n+1) := by
      rw [pow_succ]
      exact dvd_mul_left _ _
    obtain ⟨k,hk,good⟩ := choose_digit ha3 hy hw
    refine ⟨a+2*3^n*k, ?_, ?_⟩
    · rw [pow_succ]
      have : 2*3^n*k ≤ 2*3^n*2 := Nat.mul_le_mul_left _ (by omega)
      omega
    · have eq : (2:ℕ)^(a+2*3^n*k)*Z = (4^(3^n))^k*(2^a*Z) := by
        rw [pow_add,pow_mul,pow_mul]
        ring
      rw [eq, pow_succ 3 (n+1), Nat.mul_comm ((3:ℕ)^(n+1)) 3]
      exact good

/-- Any ternary unit reaches −1 modulo 3^(s+2) before six full blocks
of length 3^s, with no assumption about its initial residue modulo nine. -/
theorem exists_coarse (s Z : ℕ) (unit : ¬3∣Z) :
    ∃ a : ℕ, a<6*3^s ∧ 3^(s+2)∣2^a*Z+1 := by
  obtain ⟨a,ha,ok⟩ := bounded_lift (s+1) Z unit
  rw [pow_succ] at ha
  exact ⟨a,by omega,ok⟩

/-- After a doublings, any half-length at least a+32 is large enough for
the factor 67240278*32 at the accepted original-parent interval. -/
theorem funds {a n : ℕ} (enough : a+32≤n) :
    67240278*32*2^(a+2*n) ≤ 3^(2*n) := by
  calc 67240278*32*2^(a+2*n) ≤ 2^32*2^(a+2*n) :=
         Nat.mul_le_mul_right _ (by decide)
       _ = 2^(32+(a+2*n)) := (pow_add _ _ _).symm
       _ ≤ 2^(3*n) := Nat.pow_le_pow_right (by decide) (by omega)
       _ ≤ 3^(2*n) := by
         rw [pow_mul,pow_mul]
         exact Nat.pow_le_pow_left (by decide) _

theorem exists_funded_length (a s : ℕ) :
    ∃ b : ℕ, s+2≤b ∧ 67240278*32*2^(a+b)≤3^b :=
  ⟨2*(a+s+32),by omega,funds (by omega)⟩

#print axioms exists_coarse
#print axioms exists_funded_length
end CollatzConjecture.TriplingTernaryFundingChoice

/-! The exact valuation shift in @JulianJuan's ternary-column refinement,
n-1f100be869, turns the rescaled gate numerator into a permutation of
every finite ternary residue ring. -/
namespace CollatzConjecture.TriplingTernaryRefinementLift

private theorem numerator_shift (W : ℕ → ℕ)
    (shift : ∀ k x y : ℕ, W x ≡ W y [MOD 3^(k+2)] ↔ x ≡ y [MOD 3^k])
    (a k x y : ℕ) :
    (2^a*W x+1 ≡ 2^a*W y+1 [MOD 3^(k+2)]) ↔ x ≡ y [MOD 3^k] := by
  have co : Nat.Coprime (3^(k+2)) (2^a) :=
    ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  constructor
  · intro h
    exact (shift k x y).mp
      (Nat.ModEq.cancel_left_of_coprime co (Nat.ModEq.add_right_cancel' 1 h))
  · intro h
    exact (((shift k x y).mpr h).mul_left _).add_right _

/-- A funded coarse residue extends to one and only one residue at every
higher precision. The equivalence characterizes all natural solutions,
even outside the originally specified coarse residue. -/
theorem lift (W : ℕ → ℕ)
    (shift : ∀ k x y : ℕ, W x ≡ W y [MOD 3^(k+2)] ↔ x ≡ y [MOD 3^k])
    {s t₀ a b : ℕ} (hb : s+2 ≤ b) (coarse : 3^(s+2) ∣ 2^a*W t₀+1) :
    ∃ r < 3^(b-2), r ≡ t₀ [MOD 3^s] ∧
      ∀ t : ℕ, 3^b ∣ 2^a*W t+1 ↔ t ≡ r [MOD 3^(b-2)] := by
  let F (x : ℕ) := 2^a*W x+1
  let G (x : ℕ) := F x/9
  have fs (k x y : ℕ) : F x ≡ F y [MOD 3^(k+2)] ↔ x ≡ y [MOD 3^k] :=
    numerator_shift W shift a k x y
  have small : 9 ∣ F t₀ := (pow_dvd_pow 3 (show 2 ≤ s+2 by omega)).trans coarse
  have split (x : ℕ) : 9*G x=F x := by
    apply Nat.mul_div_cancel'
    have h : F x ≡ F t₀ [MOD 9] := (fs 0 x t₀).mpr Nat.modEq_one
    exact Nat.modEq_zero_iff_dvd.mp (h.trans (Nat.modEq_zero_iff_dvd.mpr small))
  have scale (k : ℕ) : (3:ℕ)^(k+2)=9*3^k := by rw [pow_add]; ring
  have gs (k x y : ℕ) : G x ≡ G y [MOD 3^k] ↔ x ≡ y [MOD 3^k] := by
    rw [← fs k x y, scale, ← split x, ← split y]
    exact (Nat.ModEq.mul_left_cancel_iff' (by decide : 9≠0)).symm
  let k := b-2
  have hk : k+2=b := by dsimp [k]; omega
  let N := 3^k
  have pos : 0 < N := by dsimp [N]; positivity
  let digit (x : Fin N) : Fin N := ⟨G x%N,Nat.mod_lt _ pos⟩
  have inj : Function.Injective digit := by
    intro x y e
    have h : G x ≡ G y [MOD 3^k] := congrArg Fin.val e
    have xy := (gs k x y).mp h
    apply Fin.ext
    change x.val%N=y.val%N at xy
    simpa only [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using xy
  obtain ⟨r,hr⟩ := Finite.surjective_of_injective inj ⟨0,pos⟩
  have root : N ∣ G r := Nat.dvd_of_mod_eq_zero (congrArg Fin.val hr)
  have zero : F r ≡ 0 [MOD 3^b] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    obtain ⟨v,hv⟩ := root
    exact ⟨v, by rw [←split r, hv, ←hk, scale]; dsimp [N]; ring⟩
  refine ⟨r,r.isLt,?_,?_⟩
  · apply (fs s r t₀).mp
    exact (zero.of_dvd (pow_dvd_pow 3 hb)).trans (Nat.modEq_zero_iff_dvd.mpr coarse).symm
  · intro t
    change 3^b ∣ F t ↔ t ≡ r [MOD 3^k]
    have test := fs k t r
    rw [hk] at test
    constructor
    · intro h
      exact test.mp ((Nat.modEq_zero_iff_dvd.mpr h).trans zero.symm)
    · exact fun h => Nat.modEq_zero_iff_dvd.mp ((test.mpr h).trans zero)

#print axioms lift
end CollatzConjecture.TriplingTernaryRefinementLift

/-! One common ternary precision suffices for every exponential t-column of a fixed depth. -/
namespace CollatzConjecture.TriplingExponentialUniformBudget

def price : ℕ := 67240278

def uniformB (s : ℕ) : ℕ := 12*3^s+64

theorem fits_precision (s : ℕ) : s+2 ≤ uniformB s := by
  have growth := Nat.lt_two_pow_self (n:=s)
  have comp : (2:ℕ)^s ≤ 3^s := Nat.pow_le_pow_left (by decide) s
  unfold uniformB
  omega

/-- The bound uses only 9≥8 and the exact original-rank price 67240278. -/
theorem funds {s a : ℕ} (bound : a < 6*3^s) :
    price*32*2^(a+uniformB s) ≤ 3^(uniformB s) := by
  let n := 6*3^s+32
  have h : uniformB s = 2*n := by unfold uniformB; dsimp [n]; omega
  have exp : 32 + (a+uniformB s) ≤ 3*n := by rw [h]; dsimp [n]; omega
  calc price*32*2^(a+uniformB s) ≤ 2^32*2^(a+uniformB s) :=
         Nat.mul_le_mul_right _ (by decide : price*32 ≤ 2^32)
       _ = 2^(32+(a+uniformB s)) := (pow_add _ _ _).symm
       _ ≤ 2^(3*n) := Nat.pow_le_pow_right (by decide) exp
       _ = 8^n := by rw [pow_mul]; norm_num
       _ ≤ 9^n := Nat.pow_le_pow_left (by decide) n
       _ = 3^(uniformB s) := by rw [h,pow_mul]; norm_num

#print axioms fits_precision
#print axioms funds
end CollatzConjecture.TriplingExponentialUniformBudget

/-! A uniform refinement of each original exponential parameter column. -/
namespace CollatzConjecture.TriplingExponentialColumnRefinement
open TriplingExponentialPrecision TriplingExponentialUniformBudget

/-- All columns at level s use one inverse length and one refinement depth.
The fixed exponent a singles out exactly the displayed class at this precision. -/
theorem uniform_refinement (s t₀ : ℕ) :
    let b := uniformB s
    ∃ a r : ℕ, a < 6*3^s ∧ s ≤ b-2 ∧ r < 3^(b-2) ∧ r ≡ t₀ [MOD 3^s] ∧
      67240278*32*2^(a+b) ≤ 3^b ∧
      ∀ t : ℕ, 3^b ∣ 2^a*Z t+1 ↔ t ≡ r [MOD 3^(b-2)] := by
  dsimp only
  have unit : ¬3 ∣ Z t₀ := by have := Z_mod_nine t₀; omega
  obtain ⟨a,ha,coarse⟩ := TriplingTernaryFundingChoice.exists_coarse s (Z t₀) unit
  have depth := fits_precision s
  obtain ⟨r,hr,old,exactClass⟩ := TriplingTernaryRefinementLift.lift Z precision depth coarse
  exact ⟨a,r,ha,by omega,hr,old,funds ha,exactClass⟩

/-- The original existential statement, with the witness variables in t coordinates. -/
theorem funded_refinement (s t₀ : ℕ) : ∃ a b r d : ℕ, s≤d ∧ r<3^d ∧ r ≡ t₀ [MOD 3^s] ∧
    ∀ t : ℕ, 0<t → t ≡ r [MOD 3^d] →
      3^b ∣ 2^a*Z t+1 ∧ 67240278*32*2^(a+b) ≤ 3^b := by
  obtain ⟨a,r,_,sd,hr,old,budget,cls⟩ := uniform_refinement s t₀
  exact ⟨a,uniformB s,r,uniformB s-2,sd,hr,old,fun t _ ht => ⟨(cls t).mpr ht,budget⟩⟩

#print axioms uniform_refinement
#print axioms funded_refinement
end CollatzConjecture.TriplingExponentialColumnRefinement
