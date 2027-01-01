import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.Order

/-! A bound on the positive ternary specialization of ordinary reverse paths.
The state (e,p) represents p/2^e. At e=0 the same reverse edges are
ordinary predecessors for the positive shortcut map. -/
namespace CollatzConjecture.MixedPositiveShadow

inductive Back : ℕ → ℕ → ℕ → ℕ → Prop
  | doublePos (e p : ℕ) : Back (e+1) p e p
  | inversePos {e p q : ℕ} (h : p = 3*q + 2^e) : Back (e+1) p e q
  | doubleInt (p : ℕ) : Back 0 p 0 (2*p)
  | inverseInt {p q : ℕ} (h : 2*p = 3*q+1) : Back 0 p 0 q

inductive Path : ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | nil (e p : ℕ) : Path 0 e p e p
  | cons {l e p f q g z : ℕ} : Back e p f q → Path l f q g z → Path (l+1) e p g z

def T (n : ℕ) : ℕ := if n%2=0 then n/2 else (3*n+1)/2

private theorem floor_step {e p f q N : ℕ} (h : Back (e+1) p f q)
    (floor : 3^(e+1)*(N+1) ≤ p+2^(e+1)) :
    f=e ∧ 3^e*(N+1) ≤ q+2^e := by
  have hr : 2^e ≤ 3^e*(N+1) := by
    have le : 2^e ≤ 3^e := Nat.pow_le_pow_left (by decide) _
    exact le.trans (by rw [Nat.mul_add, Nat.mul_one]; omega)
  cases h with
  | doublePos =>
    constructor
    · rfl
    · rw [pow_succ,pow_succ, Nat.mul_right_comm (3^e) 3 (N+1)] at floor
      omega
  | inversePos he =>
    constructor
    · rfl
    · rw [pow_succ,pow_succ, Nat.mul_right_comm (3^e) 3 (N+1)] at floor
      omega

private theorem integer_step {p f q : ℕ} (step : Back 0 p f q) (pos : 0<p) :
    f=0 ∧ 0<q ∧ T q=p := by
  cases step with
  | doubleInt => simp [T]; omega
  | inverseInt h =>
    have odd : q%2=1 := by omega
    simp [T, odd]
    omega

private theorem integer_tail {k p e y : ℕ} (h : Path k 0 p e y) (pos : 0<p) :
    e=0 ∧ 0<y ∧ T^[k] y = p := by
  induction k generalizing p e y with
  | zero => cases h; simp [pos]
  | succ k ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨rfl,hq,ht⟩ := integer_step h1 pos
      obtain ⟨rfl,hy,hit⟩ := ih h2 hq
      exact ⟨rfl,hy,by rw [Function.iterate_succ_apply',hit,ht]⟩

/-- After j+k admissible inverse moves from the positive specialization of
j odd forward moves of N, the endpoint is a positive integer y whose k-th
ordinary iterate is at least N. The inequality is uniform in j and k. -/
theorem shadow {j k p e y N : ℕ} (pos : 0<N)
    (floor : 3^j*(N+1) ≤ p+2^j) (h : Path (j+k) j p e y) :
    e=0 ∧ 0<y ∧ N ≤ T^[k] y := by
  induction j generalizing p with
  | zero =>
    simp at floor h
    obtain ⟨he,hy,hit⟩ := integer_tail h (by omega)
    exact ⟨he,hy,by omega⟩
  | succ j ih =>
    rw [Nat.succ_add] at h
    cases h with
    | cons h1 h2 =>
      obtain ⟨rfl,bound⟩ := floor_step h1 floor
      exact ih bound h2

/-- At the positive specialization, an admissible rational has a presentation
with denominator prime to three. Every inverse of an admitted ternary step
preserves this property. -/
def PositiveThreeIntegral (z : ℚ) : Prop :=
  ∃ a b : ℕ, ¬ 3 ∣ b ∧ (b : ℚ)*z = a

private theorem removeThree {z : ℚ} (hz : PositiveThreeIntegral z)
    {t m : ℕ} (hm : 3*(t:ℚ)*z = m) : ∃ q : ℕ, m=3*q ∧ (t:ℚ)*z=q := by
  obtain ⟨a,b,hb,eq⟩ := hz
  have hq : (b:ℚ)*m = 3*((t:ℚ)*a) := by
    calc
      (b:ℚ)*m = b*(3*t*z) := by rw [hm]
      _ = 3*(t*(b*z)) := by ring
      _ = _ := by rw [eq]
  have hn : b*m=3*(t*a) := by exact_mod_cast hq
  have hd : 3 ∣ b*m := ⟨t*a, hn⟩
  obtain ⟨q,h⟩ := ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd).resolve_left hb
  refine ⟨q,h,?_⟩
  have h' : (m:ℚ)=3*(q:ℚ) := by exact_mod_cast h
  linarith only [hm,h']

/-- Rational inverse words induce the numerator steps used by the bound:
unrestricted doubling or one admissible inverse odd step. -/
theorem lift_inverse {e p : ℕ} {x y : ℚ} (hx : (2:ℚ)^e*x = p)
    (hy : PositiveThreeIntegral y) (step : y = 2*x ∨ 3*y+1=2*x) :
    ∃ q : ℕ, Back e p (e-1) q ∧ (2:ℚ)^(e-1)*y=q := by
  have hn : 0 ≤ y := by
    obtain ⟨a,b,hb,eq⟩ := hy
    have pb : 0<b := Nat.pos_of_ne_zero (fun he => hb (he ▸ dvd_zero 3))
    have nonneg : 0 ≤ (b:ℚ)*y := eq.symm ▸ (Nat.cast_nonneg a)
    exact nonneg_of_mul_nonneg_right nonneg (by exact_mod_cast pb)
  cases e with
  | zero =>
    simp at hx
    subst x
    rcases step with rfl | hi
    · exact ⟨2*p, Back.doubleInt p, by simp⟩
    · have hpos : 1 ≤ 2*p := by
        by_contra! h
        have : p=0 := by omega
        subst p
        norm_num at hi
        linarith
      have cast : ((2*p-1:ℕ):ℚ)=2*(p:ℚ)-1 := by rw [Nat.cast_sub hpos]; push_cast; ring
      obtain ⟨q,hq,eq⟩ := removeThree hy (t:=1) (m:=2*p-1) (by rw [cast]; norm_num; linarith only [hi])
      exact ⟨q,Back.inverseInt (by omega),by simpa using eq⟩
  | succ e =>
    rcases step with rfl | hi
    · exact ⟨p,Back.doublePos e p,by simpa [pow_succ,mul_assoc] using hx⟩
    · have hp : (3:ℚ)*2^e*y+2^e = p := by
        calc
          (3:ℚ)*2^e*y+2^e = 2^e*(3*y+1) := by ring
          _ = _ := by rw [hi]; simpa [pow_succ,mul_assoc] using hx
      have le : 2^e ≤ p := by
        have : (2:ℚ)^e ≤ p := by rw [←hp]; exact le_add_of_nonneg_left (by positivity)
        exact_mod_cast this
      have cast : ((p-2^e:ℕ):ℚ)=(p:ℚ)-2^e := by rw [Nat.cast_sub le]; norm_cast
      obtain ⟨q,hq,eq⟩ := removeThree hy (t:=2^e) (m:=p-2^e)
        (by rw [cast]; push_cast; linarith only [hp])
      exact ⟨q,Back.inversePos (by omega),by simpa using eq⟩

/-- Ternary integrality independent of the real sign. -/
def ThreeIntegral (z : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ 3 ∣ b ∧ (b : ℚ)*z=a

private theorem positiveThree {z : ℚ} (hz : ThreeIntegral z) (hn : 0 ≤ z) :
    PositiveThreeIntegral z := by
  obtain ⟨a,b,hb,eq⟩ := hz
  have ha : 0 ≤ (a:ℚ) := by rw [←eq]; positivity
  have ha' : 0 ≤ a := by exact_mod_cast ha
  refine ⟨a.toNat,b,hb,?_⟩
  rw [eq]
  exact_mod_cast (Int.toNat_of_nonneg ha').symm

/-- A rational path using arbitrary ordinary predecessors, with only the
ternary integrality test at each destination. Parity is deliberately relaxed. -/
inductive ReversePath : ℕ → ℚ → ℚ → Prop
  | nil (x) : ReversePath 0 x x
  | cons {l x y z} : ThreeIntegral y → (y=2*x ∨ 3*y+1=2*x) →
      ReversePath l y z → ReversePath (l+1) x z

private theorem encode_path {l e p : ℕ} {x z : ℚ} (hx : (2:ℚ)^e*x=p)
    (floor : 3^e*2 ≤ p+2^e) (h : ReversePath l x z) :
    ∃ f q, Path l e p f q ∧ (2:ℚ)^f*z=q := by
  induction h generalizing e p with
  | nil => exact ⟨e,p,.nil e p,hx⟩
  | @cons l x y z integ step _ ih =>
    have he : 2^e ≤ 3^e := Nat.pow_le_pow_left (by decide) _
    have hp : 2^e ≤ p := by omega
    have one : 1 ≤ x := by
      have cast : (2:ℚ)^e ≤ p := by exact_mod_cast hp
      rw [←hx] at cast
      exact (le_mul_iff_one_le_right (by positivity : 0<(2:ℚ)^e)).mp cast
    have yn : 0≤y := by rcases step with a|a <;> linarith
    obtain ⟨q,mv,rep⟩ := lift_inverse hx (positiveThree integ yn) step
    have next : 3^(e-1)*2 ≤ q+2^(e-1) := by
      cases e with
      | zero =>
        obtain ⟨_,hq,_⟩ := integer_step mv (by simp at hp; omega)
        simp
        omega
      | succ e => exact (floor_step (N:=1) mv floor).2
    obtain ⟨f,w,tail,eq⟩ := ih rep next
    exact ⟨f,w,.cons mv tail,eq⟩

/-- Any rational 3-integral ordinary predecessor path of length j+k from
the mixed positive integer shadow after j odd moves ends at a positive integer;
k forward shortcut steps from that endpoint return to at least N. -/
theorem rational_shadow {j k N : ℕ} {x y : ℚ} (hN : 0<N)
    (seed : (2:ℚ)^j*(x+1) = 3^j*(N+1))
    (h : ReversePath (j+k) x y) :
    ∃ m : ℕ, y=m ∧ 0<m ∧ N ≤ T^[k] m := by
  have he : 2^j ≤ 3^j := Nat.pow_le_pow_left (by decide) _
  have weak : 2 ≤ N+1 := by omega
  have le : 3^j*2 ≤ 3^j*(N+1) := Nat.mul_le_mul_left _ weak
  have pos : 2^j ≤ 3^j*(N+1) := by omega
  let p := 3^j*(N+1)-2^j
  have lower : 3^j*(N+1) = p+2^j := by dsimp [p]; omega
  have cast : (p:ℚ)=(3:ℚ)^j*(N+1)-2^j := by
    dsimp [p]
    rw [Nat.cast_sub pos]
    push_cast
    rfl
  have hx : (2:ℚ)^j*x=p := by rw [cast]; linarith only [seed]
  obtain ⟨f,m,word,rep⟩ := encode_path hx (le.trans lower.le) h
  obtain ⟨rfl,hm,hit⟩ := shadow hN lower.le word
  exact ⟨m,by simpa using rep,hm,hit⟩

#print axioms rational_shadow
#print axioms lift_inverse
#print axioms shadow
end CollatzConjecture.MixedPositiveShadow

/-! Ordinary paths and the two continuations of TriplingTowerForkRoute.Cover.fork
on mixed rational inputs. Fix any common odd denominator q for the binary
coordinates of a finite path. The three stored coordinates are q*(x₂+1),
x₃+1, and the affine slope. The first determines the shortcut parity. -/
namespace CollatzConjecture.TriplingMixedFork
open Function

@[ext] structure State where
  bin : ℤ
  ter : ℚ
  slope : ℚ

def scale (a : ℕ) (p : State) : State :=
  ⟨a * p.bin, a * p.ter, a * p.slope⟩

def step (q : ℤ) (p : State) : State :=
  if p.bin % 2 = 0 then ⟨3 * p.bin / 2, 3 * p.ter / 2, 3 * p.slope / 2⟩
  else ⟨(p.bin + q) / 2, (p.ter + 1) / 2, p.slope / 2⟩

def Meet (q : ℤ) (a b : State) : Prop :=
  ∃ i j : ℕ, (step q)^[i] a = (step q)^[j] b

theorem Meet.refl (q : ℤ) (a : State) : Meet q a a := ⟨0, 0, rfl⟩

theorem Meet.symm {q : ℤ} {a b : State} (h : Meet q a b) : Meet q b a := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,i,e.symm⟩

theorem Meet.trans {q : ℤ} {a b c : State} (h : Meet q a b) (h' : Meet q b c) :
    Meet q a c := by
  obtain ⟨i,j,e⟩ := h
  obtain ⟨k,l,e'⟩ := h'
  refine ⟨k+i,j+l,?_⟩
  rw [iterate_add_apply, e, ← iterate_add_apply, Nat.add_comm k j,
    iterate_add_apply, e', ← iterate_add_apply]

theorem meet_iter (q : ℤ) (n : ℕ) (a : State) : Meet q a ((step q)^[n] a) :=
  ⟨n,0,rfl⟩

theorem scale_mul (a b : ℕ) (p : State) : scale a (scale b p) = scale (a*b) p := by
  ext <;> simp [scale, mul_assoc]

theorem native_step (q : ℤ) (p : State) : step q (scale 2 p) = scale 3 p := by
  obtain ⟨b,t,s⟩ := p
  ext <;> simp [step, scale] <;> first | omega | ring

theorem native_run (q : ℤ) (k : ℕ) (p : State) :
    (step q)^[k] (scale (2^k) p) = scale (3^k) p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ', ← scale_mul, native_step, scale_mul,
      Nat.mul_comm 3, ← scale_mul, ih, scale_mul, pow_succ]

private theorem core {q : ℤ} (hq : q % 2 = 1) (p : State) (h : (p.bin + q) % 4 = 0) :
    Meet q p (scale 3 p) := by
  obtain ⟨b,z,s⟩ := p
  simp only at h
  have b1 : b % 2 ≠ 0 := by omega
  have b2 : (b+q)/2 % 2 = 0 := by omega
  have b3 : 3*b % 2 ≠ 0 := by omega
  have b4 : (3*b+q)/2 % 2 ≠ 0 := by omega
  refine ⟨2,2,?_⟩
  change step q (step q ⟨b,z,s⟩) = step q (step q (scale 3 ⟨b,z,s⟩))
  simp [step,scale,b1,b2,b3,b4]
  refine ⟨?_,?_,?_⟩ <;> first | omega | ring

/-- At every finite tower height, one of the two published fork continuations
is an ordinary orbit meeting, including its ternary value and affine slope. -/
theorem finite_fork {q : ℤ} (hq : q % 2 = 1) (k : ℕ) {p : State} (hu : p.bin % 2 = 1) :
    Meet q (scale (2^(k+1)) p) (scale (2^k) p) ∨
    Meet q (scale (2^(k+1)) p) (scale (2^(k+2)) p) := by
  have oddpow : ∀ i : ℕ, (3:ℤ)^i % 2 = 1 := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ,Int.mul_emod,ih]; decide
  let a := scale (3^k) p
  have enters (n : ℕ) : Meet q (scale (2^n) p) (scale (3^n) p) := by
    rw [←native_run q n p]; exact meet_iter q n _
  have mid : Meet q (scale (2^(k+1)) p) (scale 3 a) := by
    simpa [a,scale_mul,pow_succ'] using enters (k+1)
  have odda : a.bin % 2 = 1 := by
    simp [a,scale,Int.mul_emod,oddpow,hu]
  by_cases test : (a.bin+q)%4=0
  · exact Or.inl (mid.trans ((core hq a test).symm.trans (enters k).symm))
  · have other : ((scale 3 a).bin+q)%4=0 := by
      change ((3:ℤ)*a.bin+q)%4=0; omega
    apply Or.inr
    apply (mid.trans (core hq (scale 3 a) other)).trans
    have e : scale 3 (scale 3 a) = scale (3^(k+2)) p := by
      simp only [a,scale_mul]; congr 1; ring
    rw [e]; exact (enters (k+2)).symm

def lower (p : State) : State :=
  ⟨p.bin / 2, p.ter / 2, p.slope / 2⟩

private theorem odd_part (b : ℤ) (hb : b ≠ 0) :
    ∃ (k : ℕ) (u : ℤ), u % 2 = 1 ∧ b = (2:ℤ)^k * u := by
  obtain ⟨k,m,hm,e⟩ := Nat.exists_eq_two_pow_mul_odd (show b.natAbs ≠ 0 by simpa using hb)
  have he : (b.natAbs:ℤ) = (2:ℤ)^k * (m:ℤ) := by exact_mod_cast e
  have hm' : (m:ℤ) % 2 = 1 := by exact_mod_cast Nat.odd_iff.mp hm
  rw [Int.natCast_natAbs] at he
  by_cases pos : 0 ≤ b
  · exact ⟨k,m,hm',by simpa [abs_of_nonneg pos] using he⟩
  · rw [abs_of_neg (by omega : b<0)] at he
    exact ⟨k,-(m:ℤ),by omega,by rw [mul_neg]; omega⟩

/-- On every odd binary input other than −1, at least one of the two branches
of the published tower fork has a finite ordinary meeting on all coordinates. -/
theorem nonsingular_fork {q : ℤ} (hq : q % 2 = 1) (p : State)
    (even : p.bin % 2 = 0) (nz : p.bin ≠ 0) :
    Meet q p (lower p) ∨ Meet q p (scale 2 p) := by
  obtain ⟨k,u,hu,e⟩ := odd_part (p.bin/2) (by omega)
  let r : State := ⟨u, (lower p).ter / (2:ℚ)^k, (lower p).slope / (2:ℚ)^k⟩
  have lo : lower p = scale (2^k) r := by
    ext
    · simpa [r, lower, scale] using e
    · simp [scale,r,lower]; field_simp
    · simp [scale,r,lower]; field_simp
  have mid : p = scale 2 (lower p) := by
    ext <;> simp [scale,lower] <;> first | omega | ring
  have mid' : p = scale (2^(k+1)) r := by
    calc p = scale 2 (lower p) := mid
         _ = scale (2^(k+1)) r := by rw [lo,scale_mul,pow_succ']
  have hi : scale 2 p = scale (2^(k+2)) r := by rw [mid',scale_mul]; congr 1; ring
  apply (finite_fork hq k (p:=r) hu).imp
  · intro h
    simpa only [←mid',←lo] using h
  · intro h
    simpa only [←mid',←hi] using h

private theorem scale_binary_zero (p : State) (h : p.bin = 0) (n : ℕ) :
    ((scale 2)^[n] p).bin = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; simp [scale, ih]

private theorem step_binary_zero (q : ℤ) (p : State) (h : p.bin = 0) (n : ℕ) :
    ((step q)^[n] p).bin = 0 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; simp [step, ih]

private theorem commute_at_zero (q : ℤ) (p : State) (h : p.bin=0) (n : ℕ) :
    (step q)^[n] (scale 2 p) = scale 2 ((step q)^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, iterate_succ_apply']
    have h' := step_binary_zero q p h n
    ext <;> simp [step,scale,h'] <;> ring

private theorem lift_meet (q : ℤ) {a b : State} (ha : a.bin=0) (hb : b.bin=0)
    (h : Meet q a b) : Meet q (scale 2 a) (scale 2 b) := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨i,j,by rw [commute_at_zero q a ha, commute_at_zero q b hb, e]⟩

/-- The upper continuation at the singular point x₂ = −1 doubles x₃+1 and
the slope. Everywhere else the finite fork can choose an ordinary meeting. -/
inductive UpperPath (q : ℤ) (a : State) : ℕ → State → Prop
  | refl : UpperPath q a 0 a
  | ordinary {n x y} : UpperPath q a n x → Meet q x y → UpperPath q a n y
  | upper {n x} : UpperPath q a n x → x.bin = 0 → UpperPath q a (n+1) (scale 2 x)

/-- Every ordinary/fork path from x₂ = −1 is simulated by one ordinary
meeting from the original seed with both offset and slope scaled by 2^f,
when choosing the upper continuation at its f singular forks. -/
theorem upper_path_meet {q : ℤ} {a b : State} {f : ℕ} (ha : a.bin=0)
    (h : UpperPath q a f b) : Meet q ((scale 2)^[f] a) b := by
  induction h with
  | refl => exact Meet.refl _ _
  | ordinary _ hm ih => exact ih.trans hm
  | upper _ hz ih =>
    rw [iterate_succ_apply']
    exact lift_meet q (scale_binary_zero a ha _) hz ih

/-- The gate-free portion of a checked leaf. A fork carries continuations from
both affine branches. Endpoint tests can include first gate affordability,
a merge, or reduction to the interval. -/
inductive Finishes (q : ℤ) (endpoint : State → Prop) : State → Prop
  | done {x} : endpoint x → Finishes q endpoint x
  | ordinary {x y} : Meet q x y → Finishes q endpoint y → Finishes q endpoint x
  | fork {x} : x.bin % 2 = 0 →
      Finishes q endpoint (lower x) → Finishes q endpoint (scale 2 x) →
      Finishes q endpoint x

private theorem path_to_endpoint {q : ℤ} (hq : q % 2 = 1) {endpoint : State → Prop}
    {x : State} (h : Finishes q endpoint x) {a : State} {n : ℕ} (p : UpperPath q a n x) :
    ∃ z f, endpoint z ∧ UpperPath q a f z := by
  induction h generalizing n with
  | done hx => exact ⟨_,_,hx,p⟩
  | ordinary hm _ ih => exact ih (p.ordinary hm)
  | @fork x even _ _ ihlo ihhi =>
    by_cases singular : x.bin = 0
    · exact ihhi (p.upper singular)
    · obtain low|high := nonsingular_fork hq _ even singular
      · exact ihlo (p.ordinary low)
      · exact ihhi (p.ordinary high)

/-- First-contact necessity for arbitrary finite fork trees. Starting on
x₂ = −1, at least one endpoint must have an ordinary meeting with a
2^f-scaled seed. Applies under arbitrary finite nesting of the two branches. -/
theorem first_contact_necessity {q : ℤ} (hq : q % 2 = 1) {a : State} (ha : a.bin=0)
    {endpoint : State → Prop} (h : Finishes q endpoint a) :
    ∃ z f, endpoint z ∧ Meet q ((scale 2)^[f] a) z := by
  obtain ⟨z,f,accept,path⟩ := path_to_endpoint hq h (UpperPath.refl (q:=q) (a:=a))
  exact ⟨z,f,accept,upper_path_meet ha path⟩

#print axioms first_contact_necessity
#print axioms nonsingular_fork
#print axioms finite_fork
#print axioms upper_path_meet
end CollatzConjecture.TriplingMixedFork

namespace CollatzConjecture.TriplingMixedFork
open Function MixedPositiveShadow

private theorem next_threeIntegral (q : ℤ) (p : State) (h : ThreeIntegral (p.ter-1)) :
    ThreeIntegral ((step q p).ter-1) := by
  obtain ⟨a,b,unit,eq⟩ := h
  have two : ¬3 ∣ 2*b := by
    intro hd
    exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd).elim (by decide) unit
  by_cases even : p.bin%2=0
  · refine ⟨3*a+(b:ℤ),2*b,two,?_⟩
    simp [step,even]
    linarith only [eq]
  · refine ⟨a,2*b,two,?_⟩
    simp [step,even]
    linarith only [eq]

private theorem iterate_threeIntegral (q : ℤ) (p : State) (h : ThreeIntegral (p.ter-1)) (k : ℕ) :
    ThreeIntegral (((step q)^[k] p).ter-1) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [iterate_succ_apply']; exact next_threeIntegral q _ ih

/-- Reading an ordinary forward word backwards gives the rational 3-integral
path used by the positive shadow theorem. -/
theorem reverse_iterate (q : ℤ) (p : State) (h : ThreeIntegral (p.ter-1)) (k : ℕ) :
    ReversePath k (((step q)^[k] p).ter-1) (p.ter-1) := by
  induction k with
  | zero => exact .nil _
  | succ k ih =>
    rw [iterate_succ_apply']
    apply ReversePath.cons (iterate_threeIntegral q p h k) _ ih
    unfold step
    split_ifs with even
    · right; ring
    · left; ring

private theorem scaled_offset (s : State) (f : ℕ) :
    ((scale 2)^[f] s).ter=(2:ℚ)^f*s.ter := by
  induction f with
  | zero => simp
  | succ f ih => rw [iterate_succ_apply']; simp [scale,ih,pow_succ]; ring

private theorem zero_bin_after_scaling (s : State) (h : s.bin=0) (f : ℕ) :
    ((scale 2)^[f] s).bin = 0 := by
  induction f with
  | zero => exact h
  | succ f ih => rw [iterate_succ_apply']; simp [scale,ih]

private theorem odd_offset (q : ℤ) (a : State) (h : a.bin=0) (j : ℕ) :
    ((step q)^[j] a).bin=0 ∧ (2:ℚ)^j*((step q)^[j] a).ter=(3:ℚ)^j*a.ter := by
  induction j with
  | zero => simp [h]
  | succ j ih =>
    rw [iterate_succ_apply']
    obtain ⟨bin,offset⟩ := ih
    simp only [step,bin,Int.zero_emod,ite_true]
    constructor
    · norm_num
    · rw [pow_succ,pow_succ]
      linarith only [offset]

/-- A first contact with a mixed −1 seed, after taking the upper
continuation at f singular forks. In the case where the endpoint uses at
least the seed's number of forward steps, its ternary value is a positive
integer with an ordinary iterate at least 2^f*(N+1)-1. -/
theorem fork_shadow {q : ℤ} {s y : State} {f j k N : ℕ}
    (bin : s.bin=0) (ter : s.ter=(N:ℚ)+1) (pos : 0<N)
    (integral : ThreeIntegral (y.ter-1))
    (join : (step q)^[j] ((scale 2)^[f] s) = (step q)^[j+k] y) :
    ∃ m : ℕ, y.ter-1=m ∧ 0<m ∧ 2^f*(N+1)-1≤T^[k] m := by
  have hp : 0<2^f*(N+1) := by positivity
  have hh : 1<2^f*(N+1) := by
    have := Nat.mul_le_mul_right (N+1) (show 1≤2^f by exact Nat.one_le_two_pow)
    omega
  have eq := (odd_offset q _ (zero_bin_after_scaling s bin f) j).2
  rw [scaled_offset, ter, join] at eq
  apply rational_shadow (N:=2^f*(N+1)-1) (j:=j) (k:=k) (by omega) _
    (reverse_iterate q y integral (j+k))
  rw [sub_add_cancel, Nat.cast_sub (by omega : 1≤2^f*(N+1))]
  push_cast
  linarith only [eq]

#print axioms reverse_iterate
#print axioms fork_shadow

end CollatzConjecture.TriplingMixedFork

/-! Ordinary connectivity at the interval's mixed specialization n₂ = −1,
n₃ = 0. Rational reverse trajectories stay nonnegative at the ternary point,
including arbitrarily many inverse steps after they first reach an integer. -/
namespace CollatzConjecture.ZeroShadow
open MixedPositiveShadow TriplingMixedFork Function

private theorem next_nonneg {e p : ℕ} {x y : ℚ} (rep : (2:ℚ)^e*x=p)
    (floor : 3^e ≤ p+2^e) (hy : ThreeIntegral y)
    (mv : y=2*x ∨ 3*y+1=2*x) : 0 ≤ y := by
  rcases mv with dbl|inv
  · have pp : (0:ℚ) ≤ p := Nat.cast_nonneg _
    rw [←rep] at pp
    rw [dbl]
    have := nonneg_of_mul_nonneg_right pp (by positivity : 0<(2:ℚ)^e)
    positivity
  · cases e with
    | zero =>
      simp at rep
      subst x
      by_cases hp : p=0
      · subst p
        norm_num at inv
        obtain ⟨a,b,hb,eq⟩ := hy
        have rel : (3:ℚ)*a= -(b:ℚ) := by
          calc
            (3:ℚ)*a = b*(3*y) := by rw [←eq]; ring
            _ = -b := by rw [show (3:ℚ)*y= -1 by linarith]; ring
        have intrel : 3*a = -(b:ℤ) := by exact_mod_cast rel
        omega
      · have : 1 ≤ (p:ℚ) := by exact_mod_cast (show 1≤p by omega)
        linarith
    | succ e =>
      have base : 2^e ≤ 3^e := Nat.pow_le_pow_left (by decide) _
      rw [pow_succ,pow_succ] at floor
      have b : 2^e ≤ p := by omega
      have br : (2:ℚ)^e ≤ p := by exact_mod_cast b
      rw [←rep,pow_succ, mul_assoc] at br
      have one := (le_mul_iff_one_le_right (by positivity : 0<(2:ℚ)^e)).mp br
      linarith

private theorem encode {l e p : ℕ} {x z : ℚ} (rep : (2:ℚ)^e*x=p)
    (floor : 3^e ≤ p+2^e) (path : ReversePath l x z) :
    ∃ f q, f=e-l ∧ 3^f ≤ q+2^f ∧ Path l e p f q ∧ (2:ℚ)^f*z=q := by
  induction path generalizing e p with
  | nil => exact ⟨e,p,by omega,floor,.nil e p,rep⟩
  | @cons l x y z integ mv _ ih =>
    obtain ⟨q,back,eq⟩ := lift_inverse rep (positiveThree integ (next_nonneg rep floor integ mv)) mv
    have next : 3^(e-1) ≤ q+2^(e-1) := by
      cases e with
      | zero => simp
      | succ e =>
        simpa using (floor_step (N:=0) back (by simpa using floor)).2
    obtain ⟨f,w,he,low,tail,out⟩ := ih eq next
    exact ⟨f,w,by omega,low,.cons back tail,out⟩

/-- The nonnegative dyadic shadow after reversing i ordinary moves from
j odd forward moves of the zero specialization. Its denominator divides
2^(j−i), including i>j where it is an integer. -/
theorem rational_zero_shadow {j i : ℕ} {x y : ℚ}
    (seed : (2:ℚ)^j*(x+1) = 3^j) (path : ReversePath i x y) :
    ∃ m : ℕ, (2:ℚ)^(j-i)*y=m ∧ 3^(j-i) ≤ m+2^(j-i) := by
  have he : 2^j ≤ 3^j := Nat.pow_le_pow_left (by decide) _
  let p := 3^j-2^j
  have pos : 3^j = p+2^j := by dsimp [p]; omega
  have cast : (p:ℚ)=(3:ℚ)^j-2^j := by dsimp [p]; rw [Nat.cast_sub he]; norm_cast
  have rep : (2:ℚ)^j*x=p := by rw [cast]; linarith only [seed]
  obtain ⟨_,m,rfl,lo,_,eq⟩ := encode rep pos.le path
  exact ⟨m,eq,lo⟩

theorem meet_zero_shadow {q : ℤ} {s y : State} {j i : ℕ}
    (bin : s.bin=0) (ter : s.ter=1) (integral : ThreeIntegral (y.ter-1))
    (join : (step q)^[j] s = (step q)^[i] y) :
    ∃ m : ℕ, (2:ℚ)^(j-i)*(y.ter-1)=m ∧ 3^(j-i) ≤ m+2^(j-i) := by
  have eq := (odd_offset q s bin j).2
  rw [ter, mul_one,join] at eq
  apply rational_zero_shadow (j:=j) (i:=i) _ (reverse_iterate q y integral i)
  simpa using eq

theorem fork_zero_shadow {q : ℤ} {s y : State} {j k : ℕ}
    (bin : s.bin=0) (ter : s.ter=1) (integral : ThreeIntegral (y.ter-1))
    (join : (step q)^[j] s = (step q)^[j+k] y) :
    ∃ m : ℕ, y.ter-1=m := by
  obtain ⟨m,eq,_⟩ := meet_zero_shadow bin ter integral join
  exact ⟨m,by simpa using eq⟩

private def InFrame (q : ℤ) (y : State) : Prop :=
  (q:ℚ)*(y.ter-y.slope) = (y.bin:ℚ)

private theorem step_frame {q : ℤ} (hq : q%2=1) (y : State) :
    InFrame q (step q y) ↔ InFrame q y := by
  by_cases even : y.bin%2=0
  · have bz : 2*(3*y.bin/2) = 3*y.bin := by omega
    have br : (2:ℚ)*((3*y.bin/2:ℤ):ℚ)=3*(y.bin:ℚ) := by exact_mod_cast bz
    simp only [InFrame, step, ite_eq_left even]
    constructor <;> intro h <;> linarith only [br,h]
  · have bz : 2*((y.bin+q)/2) = y.bin+q := by omega
    have br : (2:ℚ)*(((y.bin+q)/2:ℤ):ℚ)=(y.bin:ℚ)+q := by exact_mod_cast bz
    simp only [InFrame, step, ite_eq_right even]
    constructor <;> intro h <;> linarith only [br,h]

private theorem iter_frame {q : ℤ} (hq : q%2=1) (y : State) (i : ℕ) :
    InFrame q ((step q)^[i] y) ↔ InFrame q y := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',step_frame hq,ih]

private theorem pos_binary {q : ℤ} (h : 0<q) {y : State} (hy : 0<y.bin) (i : ℕ) :
    0<((step q)^[i] y).bin := by
  induction i with
  | zero => exact hy
  | succ i ih =>
    rw [iterate_succ_apply']
    simp only [step]
    split <;> dsimp <;> omega

/-- Every mixed specialization ordinarily connected to the initial form has
nonnegative ternary value, binary value at most −1, and slope at least one.
Equality of slopes forces the actual identity state. -/
theorem ordinary_normal {q : ℤ} (odd : q%2=1) (pos : 0<q)
    {s y : State} (bin : s.bin=0) (ter : s.ter=1) (sl : s.slope=1)
    (integral : ThreeIntegral (y.ter-1)) (h : Meet q s y) :
    1 ≤ y.ter ∧ y.bin ≤ 0 ∧ 1 ≤ y.slope ∧ (y.slope=1 → y=s) := by
  obtain ⟨j,i,join⟩ := h
  obtain ⟨m,eq,_⟩ := meet_zero_shadow bin ter integral join
  have hn : 1 ≤ y.ter := by
    have nonneg : 0 ≤ (2:ℚ)^(j-i)*(y.ter-1) := eq ▸ Nat.cast_nonneg _
    have := nonneg_of_mul_nonneg_right nonneg (by positivity : 0<(2:ℚ)^(j-i))
    linarith
  have hb : y.bin ≤ 0 := by
    by_contra! contra
    have bad := pos_binary pos contra i
    rw [←join,(odd_offset q s bin j).1] at bad
    omega
  have start : InFrame q s := by simp [InFrame,ter,sl,bin]
  have frame := (iter_frame odd y i).mp (join ▸ (iter_frame odd s j).mpr start)
  unfold InFrame at frame
  have hbr : (y.bin:ℚ) ≤ 0 := by exact_mod_cast hb
  have pr : (0:ℚ) < q := by exact_mod_cast pos
  have order : y.ter ≤ y.slope := by
    by_contra! h
    have := mul_pos pr (sub_pos.mpr h)
    linarith
  refine ⟨hn,hb,hn.trans order,?_⟩
  intro one
  have teq : y.ter=1 := by linarith
  have beq : y.bin=0 := by simpa [teq,one] using frame.symm
  ext <;> simp [beq,teq,one,bin,ter,sl]

#print axioms ordinary_normal
#print axioms rational_zero_shadow
#print axioms fork_zero_shadow
end CollatzConjecture.ZeroShadow
