import Collatz.Community.Ledger.TriplingSparseRowZero

/-!
# Bounded affine transfers on the original sparse (2;1,4) profile

For B(k) = 10 + 144 k, consider reusing the comparison at a*k+b by joining
B(k) to B(a*k+b) and 9*B(k)-1 to 9*B(a*k+b)-1 with ordinary shortcut steps.
On the original sparse set S, one common bound on the four input-dependent
clocks exists exactly when a = 1 and b = 0, for natural a and b.

The proof constructs actual sparse parents with 27*k+2 = 2^(1+18*t), t > 0.
Their lower arm approaches zero and their upper arm approaches the signed
cycle through -10. This theorem restricts one proposed way to transfer the
comparison. The general comparison on S and the Collatz conjecture remain open.
-/

namespace CollatzConjecture.NegativeFiveSparse
open TriplingOneFamilySparseRequests

def index : ℕ → ℕ
  | 0 => 0
  | t+1 => 262144 * index t + 19418

theorem address (t : ℕ) : 27 * index t + 2 = 2 ^ (1+18*t) := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [show 1+18*(t+1)=1+18*t+18 by omega,pow_add,←ih,index]
    ring

private theorem cycle (a : ℕ) (pa : 0 < a) :
    shortcutStep (8*a-5) = 12*a-7 ∧ shortcutStep (12*a-7) = 18*a-10 ∧
    shortcutStep (18*a-10) = 9*a-5 := by
  simp only [shortcutStep,Nat.even_iff]
  constructor
  · split <;> omega
  constructor <;> split <;> omega

private theorem clear (n x : ℕ) (hx : n ≤ x) :
    decide (0 < x ∧ x < n) = false := by simp [Nat.not_lt.mpr hx]

private theorem block_live (m a n f : ℕ) (bound : n+5 ≤ 8^m*a) (hf : f ≤ 3*m) :
    drops n f (8^m*a-5) = false := by
  induction m generalizing a f with
  | zero =>
    have : f=0 := by omega
    subst f
    simp only [pow_zero,one_mul,drops] at *
    exact clear _ _ (by omega)
  | succ m ih =>
    have shape : 8^(m+1)*a = 8*(8^m*a) := by rw [pow_succ]; ring
    rw [shape] at bound ⊢
    have pos : 0 < 8^m*a := by omega
    obtain ⟨s0,s1,s2⟩ := cycle _ pos
    have c0 := clear n (8*(8^m*a)-5) (by omega)
    have c1 := clear n (12*(8^m*a)-7) (by omega)
    have c2 := clear n (18*(8^m*a)-10) (by omega)
    cases f with
    | zero => exact c0
    | succ f =>
      simp only [drops,c0,Bool.false_or,s0]
      cases f with
      | zero => exact c1
      | succ f =>
        simp only [drops,c1,Bool.false_or,s1]
        cases f with
        | zero => exact c2
        | succ f =>
          simp only [drops,c2,Bool.false_or,s2]
          have eq : 9*(8^m*a) = 8^m*(9*a) := by ring
          rw [eq]
          apply ih
          · rw [←eq]; omega
          · omega

theorem live (t : ℕ) : let n := 576*index t+39; drops n n.size n = false := by
  let k := index t
  let m := 2+6*t
  let n := 576*k+39
  change drops n n.size n = false
  have h8 : 8^m = (2:ℕ)^(3*m) := by rw [pow_mul]; norm_num
  have scale : (8:ℕ)^m = 32*(27*k+2) := by
    rw [h8,show 3*m = (1+18*t)+5 by dsimp [m]; omega,pow_add,←address]
    dsimp [k]
    ring
  have n_lt : n < 2^(3*m) := by rw [←h8,scale]; dsimp [n]; omega
  have size_le : n.size ≤ 3*m := Nat.size_le.mpr n_lt
  have step : shortcutStep n = 8^m-5 := by
    rw [scale]; dsimp [n,shortcutStep]
    simp only [Nat.even_iff]
    split <;> omega
  cases hf : n.size with
  | zero => exact clear _ _ le_rfl
  | succ f =>
    simp only [drops,lt_self_iff_false,and_false,decide_false,Bool.false_or,step]
    have h := block_live m 1 n f (by rw [scale]; dsimp [n]; omega) (by omega)
    simpa using h

theorem source_survives (t : ℕ) :
    27*index (t+1)+2 = 2^(1+18*(t+1)) ∧
    154 ≤ 10+144*index (t+1) ∧
    drops (4*(10+144*index (t+1))-1) (Nat.size (4*(10+144*index (t+1))-1))
      (4*(10+144*index (t+1))-1) = false := by
  refine ⟨address _,by simp only [index]; omega,?_⟩
  rw [show 4*(10+144*index (t+1))-1 = 576*index (t+1)+39 by omega]
  exact live _

#print axioms source_survives
end CollatzConjecture.NegativeFiveSparse

namespace CollatzConjecture.NegativeFiveSparse

theorem actual_sparse (t : ℕ) :
    27*index (t+1)+2 = 2^(1+18*(t+1)) ∧
    TriplingMersenneSupport.S (10+144*index (t+1)) := by
  obtain ⟨eqn,lower,alive⟩ := source_survives t
  exact ⟨eqn, TriplingMersenneSupport.sparse_of_row_zero _ (by omega) lower alive⟩

#print axioms actual_sparse
end CollatzConjecture.NegativeFiveSparse

namespace CollatzConjecture.NegativeFiveSparse

private theorem index_ge (t : ℕ) : t ≤ index t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih => simp only [index]; omega

/-- The exact original sparse supports occur beyond every cutoff at every dyadic precision. -/
theorem cofinal (h M : ℕ) : ∃ k, M < k ∧ 2^h ∣ 27*k+2 ∧
    TriplingMersenneSupport.S (10+144*k) := by
  obtain ⟨address,hS⟩ := actual_sparse (h+M)
  refine ⟨index (h+M+1),?_,?_,hS⟩
  · have hi := index_ge (h+M+1)
    omega
  · rw [address]
    exact Nat.pow_dvd_pow 2 (by omega)

#print axioms cofinal
end CollatzConjecture.NegativeFiveSparse


/-! A bounded-clock transfer between two different affine reindexings of the entire
(2;1,4) row would have to preserve two distinct zeros of its affine arms. -/
namespace Profile214AffineRigidity

def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3*x+1)/2

private theorem step_shift (x w : ℤ) :
    ∃ t : ℤ, T (x + 2*w) = T x + t*w := by
  by_cases h : x % 2 = 0
  · refine ⟨1, ?_⟩
    simp only [T, ite_eq_left h, ite_eq_left (show (x+2*w)%2=0 by omega), one_mul]
    omega
  · refine ⟨3, ?_⟩
    simp only [T, ite_eq_right h, ite_eq_right (show (x+2*w)%2≠0 by omega)]
    omega

private theorem shadow (i m : ℕ) (x w : ℤ) :
    ∃ t : ℤ, T^[i] (x + 2^(m+i)*w) = T^[i] x + 2^m*t := by
  induction i generalizing x w with
  | zero => exact ⟨w, by simp⟩
  | succ i ih =>
    have e : (2:ℤ)^(m+(i+1))*w = 2*(2^(m+i)*w) := by rw [← Nat.add_assoc, pow_succ]; ring
    obtain ⟨s, hs⟩ := step_shift x (2^(m+i)*w)
    obtain ⟨t, ht⟩ := ih (T x) (s*w)
    refine ⟨t, ?_⟩
    simpa only [Function.iterate_succ_apply, e, hs, mul_left_comm s ((2:ℤ)^(m+i)) w] using ht

private theorem nonzero_orbit (i : ℕ) {z : ℤ} (hz : z ≠ 0) : T^[i] z ≠ 0 := by
  induction i generalizing z with
  | zero => exact hz
  | succ i ih =>
    apply ih
    unfold T
    split <;> omega

private theorem zero_orbit (i : ℕ) : T^[i] 0 = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [Function.iterate_succ_apply, T] using ih

/-- One dyadic cylinder obstructs every clock pair up to M for x and a*x+z.
The same cylinder works for every multiplier a. -/
theorem zero_cylinder {z : ℤ} (hz : z ≠ 0) (M : ℕ) :
    ∃ N : ℕ, ∀ a x : ℤ, (2:ℤ)^N ∣ x → ∀ i ≤ M, ∀ j ≤ M,
      T^[i] x ≠ T^[j] (a*x+z) := by
  let R := (Finset.range (M+1)).sup (fun j => (T^[j] z).natAbs)
  have hlt : R < 2^(R+1) := by
    have h : ∀ n : ℕ, n < 2^(n+1) := by
      intro n
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ]; omega
    exact h R
  let m := R+1
  refine ⟨m+M, ?_⟩
  rintro a x ⟨w, rfl⟩ i hi j hj eqn
  have splitpow (h : ℕ) (hh : h ≤ M) :
      (2:ℤ)^(m+M) = 2^(m+h)*2^(M-h) := by rw [← pow_add]; congr 1; omega
  obtain ⟨u,hu⟩ := shadow i m 0 ((2:ℤ)^(M-i)*w)
  obtain ⟨v,hv⟩ := shadow j m z ((2:ℤ)^(M-j)*w*a)
  rw [zero_add, zero_orbit] at hu
  have ex : (2:ℤ)^(m+M)*w = 2^(m+i)*(2^(M-i)*w) := by rw [splitpow i hi]; ring
  have ey : a*((2:ℤ)^(m+M)*w)+z = z+2^(m+j)*(2^(M-j)*w*a) := by rw [splitpow j hj]; ring
  rw [ex, hu, zero_add] at eqn
  rw [←ex, ey, hv] at eqn
  have dv : (2:ℤ)^m ∣ T^[j] z := ⟨u-v, by linear_combination -eqn⟩
  have dvn := Int.natAbs_dvd_natAbs.mpr dv
  simp only [Int.natAbs_pow] at dvn
  have pos := Int.natAbs_pos.mpr (nonzero_orbit j hz)
  have le := Nat.le_of_dvd pos dvn
  have upper : (T^[j] z).natAbs ≤ R :=
    Finset.le_sup (f := fun t => (T^[t] z).natAbs) (Finset.mem_range.mpr (by omega : j<M+1))
  change 2^(R+1) ≤ _ at le
  omega

private theorem hit_zero (d e : ℕ) (hd : d%2=1) (n : ℕ) :
    ∃ k w : ℕ, d*k+e = 2^n*w := by
  induction n with
  | zero => exact ⟨0,e,by simp⟩
  | succ n ih =>
    obtain ⟨k,w,hw⟩ := ih
    by_cases he : w%2=0
    · refine ⟨k,w/2,?_⟩
      rw [hw,pow_succ,mul_assoc,show 2*(w/2)=w by omega]
    · refine ⟨k+2^n,(w+d)/2,?_⟩
      rw [pow_succ,mul_assoc,show 2*((w+d)/2)=w+d by omega]
      rw [Nat.mul_add, Nat.mul_add]
      nlinarith

def BoundedMeet (M : ℕ) (x y : ℤ) : Prop :=
  ∃ i ≤ M, ∃ j ≤ M, T^[i] x = T^[j] y

private theorem fixes_zero {a b d e M : ℕ} (hd : d%2=1)
    (h : ∀ k : ℕ, BoundedMeet M (d*(k:ℤ)+e) (d*(a*(k:ℤ)+b)+e)) :
    (d:ℤ)*b+e = a*e := by
  by_contra bad
  let z : ℤ := d*(b:ℤ)+e-a*e
  have hz : z ≠ 0 := by dsimp [z]; omega
  obtain ⟨n,hn⟩ := zero_cylinder hz M
  obtain ⟨k,w,hw⟩ := hit_zero d e hd n
  have dv : (2:ℤ)^n ∣ d*(k:ℤ)+e := ⟨(w:ℤ),by exact_mod_cast hw⟩
  obtain ⟨i,hi,j,hj,eqn⟩ := h k
  apply hn a _ dv i hi j hj
  convert eqn using 2
  dsimp [z]
  ring

/-- Any affine reindexing with bounded ordinary meetings on both post-prefix
arms of the full profile is the identity. The four clocks can vary with k. -/
theorem affine_rigidity {a b M : ℕ}
    (lo : ∀ k : ℕ, BoundedMeet M (27*(k:ℤ)+2) (27*(a*(k:ℤ)+b)+2))
    (hi : ∀ k : ℕ, BoundedMeet M (2187*(k:ℤ)+152) (2187*(a*(k:ℤ)+b)+152)) :
    a=1 ∧ b=0 := by
  have h := fixes_zero (d:=27) (e:=2) (a:=a) (b:=b) (by decide) (by simpa using lo)
  have g := fixes_zero (d:=2187) (e:=152) (a:=a) (b:=b) (by decide) (by simpa using hi)
  norm_num at h g
  omega

theorem lower_prefix (k : ℤ) : T^[4] (10+144*k) = 27*k+2 := by
  have a : T (10+144*k) = 5+72*k := by unfold T; split <;> omega
  have b : T (5+72*k) = 8+108*k := by unfold T; split <;> omega
  have c : T (8+108*k) = 4+54*k := by unfold T; split <;> omega
  have d : T (4+54*k) = 27*k+2 := by unfold T; split <;> omega
  change T (T (T (T (10+144*k)))) = _
  rw [a,b,c,d]

theorem upper_prefix (k : ℤ) : T^[4] (9*(10+144*k)-1) = 2187*k+152 := by
  have a : T (9*(10+144*k)-1) = 134+1944*k := by unfold T; split <;> omega
  have b : T (134+1944*k) = 67+972*k := by unfold T; split <;> omega
  have c : T (67+972*k) = 101+1458*k := by unfold T; split <;> omega
  have d : T (101+1458*k) = 2187*k+152 := by unfold T; split <;> omega
  change T (T (T (T (9*(10+144*k)-1)))) = _
  rw [a,b,c,d]

theorem advance {x y : ℤ} {M : ℕ} (h : BoundedMeet M x y) :
    BoundedMeet M (T^[4] x) (T^[4] y) := by
  obtain ⟨i,hi,j,hj,eqn⟩ := h
  refine ⟨i,hi,j,hj,?_⟩
  have comm (n : ℕ) (z : ℤ) : T^[n] (T^[4] z) = T^[4] (T^[n] z) := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
  rw [comm,comm,eqn]

/-- Exact classification on the original two physical arms. Each pair may use
different clocks at each input. M is the only uniformity assumption. -/
theorem physical_affine_iff (a b : ℕ) :
    (∃ M : ℕ, ∀ k : ℕ,
      BoundedMeet M (10+144*(k:ℤ)) (10+144*(a*(k:ℤ)+b)) ∧
      BoundedMeet M (9*(10+144*(k:ℤ))-1) (9*(10+144*(a*(k:ℤ)+b))-1)) ↔
      a=1 ∧ b=0 := by
  constructor
  · rintro ⟨M,h⟩
    apply affine_rigidity (M:=M)
    · intro k
      simpa only [lower_prefix] using advance (h k).1
    · intro k
      simpa only [upper_prefix] using advance (h k).2
  · rintro ⟨rfl,rfl⟩
    refine ⟨0, fun k => ?_⟩
    simp only [Nat.cast_one, Nat.cast_zero, one_mul, add_zero]
    exact ⟨⟨0,le_rfl,0,le_rfl,rfl⟩,⟨0,le_rfl,0,le_rfl,rfl⟩⟩

#print axioms physical_affine_iff

#print axioms zero_cylinder
#print axioms affine_rigidity
end Profile214AffineRigidity

namespace NegativeTenCylinder

/-- The three residues of the shortcut orbit starting at -10. -/
private def phase (r : ℕ) : ℤ :=
  if r=0 then -10 else if r=1 then -5 else -7

private def coeff (r : ℕ) : ℤ :=
  if r=0 then 8 else if r=1 then 4 else 6

private theorem partial_lap {T : ℤ → ℤ}
    (law : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (u : ℤ) (r : ℕ) (hr : r < 3) :
    T^[r] (-10+8*u) = phase r + coeff r*u := by
  have t0 : T (-10+8*u) = -5+4*u := by rw [law]; split <;> omega
  have t1 : T (-5+4*u) = -7+6*u := by rw [law]; split <;> omega
  interval_cases r
  · rfl
  · exact t0
  · exact (congrArg T t0).trans t1

private theorem lap {T : ℤ → ℤ}
    (law : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (u : ℤ) : T^[3] (-10+8*u) = -10+9*u := by
  have h := partial_lap law u 2 (by decide)
  change T^[2] (-10+8*u) = -7+6*u at h
  change T (T^[2] (-10+8*u)) = _
  rw [h,law]
  split <;> omega

private theorem laps {T : ℤ → ℤ}
    (law : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    (t : ℕ) (u : ℤ) : T^[3*t] (-10+8^t*u) = -10+9^t*u := by
  induction t generalizing u with
  | zero => simp
  | succ t ih =>
    have sh : (8:ℤ)^(t+1)*u = 8*(8^t*u) := by rw [pow_succ]; ring
    rw [Nat.mul_succ,Function.iterate_add_apply,sh,lap law]
    rw [show (9:ℤ)*(8^t*u)=8^t*(9*u) by ring,ih,pow_succ]
    ring

private theorem unequal_laps {a : ℤ} {u v : ℕ}
    (eqn : (9:ℤ)^u * 8^v = a * 9^v * 8^u) : a=1 := by
  rcases le_total v u with hv | hu
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hv
    rw [pow_add,pow_add] at eqn
    have h : ((9:ℤ)^d-a*8^d)*(9^v*8^v) = 0 := by linear_combination eqn
    have poweq := (mul_eq_zero.mp h).resolve_right (by positivity)
    cases d with
    | zero => simp at poweq; omega
    | succ d =>
      have all_odd (n : ℕ) : (9:ℤ)^n%2=1 := by
        induction n with
        | zero => decide
        | succ n ih => rw [pow_succ]; omega
      have odd := all_odd (d+1)
      rw [pow_succ (8:ℤ)] at poweq
      have even : (9:ℤ)^(d+1) = 8 * (a*8^d) := by linear_combination poweq
      rw [even] at odd
      omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [pow_add,pow_add] at eqn
    have h : ((8:ℤ)^d-a*9^d)*(9^u*8^u) = 0 := by linear_combination eqn
    have poweq := (mul_eq_zero.mp h).resolve_right (by positivity)
    cases d with
    | zero => simp at poweq; omega
    | succ d =>
      have hd : (3:ℤ) ∣ 8^(d+1) := ⟨a*3*9^d, by rw [pow_succ (9:ℤ)] at poweq; linear_combination poweq⟩
      have prime3 : Prime (3:ℤ) := by norm_num
      exact False.elim ((show ¬ (3:ℤ) ∣ 8 by decide) (prime3.dvd_of_dvd_pow hd))

/-- One cylinder excludes every nonidentity integer multiplier, even with
independently chosen clocks up to M. The displacement s may have either sign. -/
theorem multiplier_eq_one {T : ℤ → ℤ}
    (law : ∀ x, T x = if x % 2 = 0 then x / 2 else (3*x+1)/2)
    {M i j : ℕ} {a s : ℤ} (hs : s ≠ 0) (hi : i ≤ M) (hj : j ≤ M)
    (meet : T^[i] (-10 + 8^(M+2)*s) = T^[j] (-10 + 8^(M+2)*(a*s))) : a=1 := by
  let D (u : ℕ) := (8:ℤ)^(M-u)*9^u
  have calc_arm (h : ℕ) (hh : h ≤ M) (w : ℤ) :
      T^[h] (-10 + 8^(M+2)*w) = phase (h%3) + coeff (h%3)*(8*D (h/3)*w) := by
    have hu := Nat.div_le_self h 3
    have ex : M+2 = h/3+(M-h/3+2) := by omega
    conv_lhs =>
      rw [show h=h%3+3*(h/3) from (Nat.mod_add_div h 3).symm, Function.iterate_add_apply]
    rw [ex,pow_add,mul_assoc,laps law]
    have factor : (9:ℤ)^(h/3)*(8^(M-h/3+2)*w) = 8*(8*D (h/3)*w) := by
      dsimp [D]
      rw [pow_add]
      ring
    rw [factor,partial_lap law _ _ (Nat.mod_lt _ (by decide))]
  rw [calc_arm i hi,calc_arm j hj] at meet
  have phase_eq : i%3=j%3 := by
    have h1 := Nat.mod_lt i (by decide : 0<3)
    have h2 := Nat.mod_lt j (by decide : 0<3)
    rcases (show i%3=0 ∨ i%3=1 ∨ i%3=2 by omega) with hi'|hi'|hi' <;>
      rcases (show j%3=0 ∨ j%3=1 ∨ j%3=2 by omega) with hj'|hj'|hj' <;>
      simp only [hi',hj',phase,coeff] at meet ⊢ <;> norm_num at meet ⊢ <;> ring_nf at meet <;> omega
  rw [phase_eq] at meet
  have cd : coeff (j%3) ≠ 0 := by unfold coeff; split <;> (try split) <;> decide
  have equ : (D (i/3)-a*D (j/3))*(coeff (j%3)*8*s) = 0 := by linear_combination meet
  have heq := (mul_eq_zero.mp equ).resolve_right (mul_ne_zero (mul_ne_zero cd (by decide)) hs)
  have pos : (8:ℤ)^M ≠ 0 := by positivity
  apply unequal_laps (u:=i/3) (v:=j/3)
  apply mul_right_cancel₀ pos
  have exp_id (u : ℕ) (hu : u ≤ M) : (8:ℤ)^(M-u)*8^u = 8^M := by
    rw [←pow_add,Nat.sub_add_cancel hu]
  dsimp [D] at heq
  linear_combination heq * (8:ℤ)^(i/3) * 8^(j/3) -
    (exp_id (i/3) (le_trans (Nat.div_le_self _ _) hi)) * (9:ℤ)^(i/3)*8^(j/3) +
    (exp_id (j/3) (le_trans (Nat.div_le_self _ _) hj)) * a * (9:ℤ)^(j/3)*8^(i/3)

#print axioms multiplier_eq_one

end NegativeTenCylinder

namespace Profile214AffineRigidity

/-- Bounded transport of both ordinary arms from index k to index a*k+b.
All four clocks are independently chosen after k is known. -/
def Transport (M a b k : ℕ) : Prop :=
  BoundedMeet M (10+144*(k:ℤ)) (10+144*(a*(k:ℤ)+b)) ∧
  BoundedMeet M (9*(10+144*(k:ℤ))-1) (9*(10+144*(a*(k:ℤ)+b))-1)

/-- It suffices for the tested set of indices to approach the single
dyadic center 27*k+2 = 0, to arbitrary precision. -/
theorem cofinal_affine_iff (G : ℕ → Prop)
    (dense : ∀ n : ℕ, ∃ k : ℕ, G k ∧ (2:ℤ)^n ∣ 27*(k:ℤ)+2) (a b : ℕ) :
    (∃ M, ∀ k, G k → Transport M a b k) ↔ a=1 ∧ b=0 := by
  constructor
  · rintro ⟨M,meet⟩
    let z : ℤ := 27*(b:ℤ)+2-2*a
    have hz : z=0 := by
      by_contra bad
      obtain ⟨N,obs⟩ := zero_cylinder bad M
      obtain ⟨k,hk,hd⟩ := dense N
      have lower := advance (meet k hk).1
      rw [lower_prefix,lower_prefix] at lower
      obtain ⟨i,hi,j,hj,h⟩ := lower
      apply obs a _ hd i hi j hj
      rw [show (a:ℤ)*(27*(k:ℤ)+2)+z = 27*(a*(k:ℤ)+b)+2 by dsimp [z]; ring]
      exact h
    obtain ⟨k,hk,hd⟩ := dense (3*(M+2))
    rw [pow_mul] at hd
    obtain ⟨w,hw⟩ := hd
    have hw' : 27*(k:ℤ)+2 = 8^(M+2)*w := by simpa using hw
    have nw : w ≠ 0 := by intro h; rw [h,mul_zero] at hw'; omega
    have upper := advance (meet k hk).2
    rw [upper_prefix,upper_prefix] at upper
    obtain ⟨i,hi,j,hj,h⟩ := upper
    have u : 2187*(k:ℤ)+152 = -10+8^(M+2)*(81*w) := by linear_combination 81*hw'
    have v : 2187*((a:ℤ)*k+b)+152 = -10+8^(M+2)*(a*(81*w)) := by
      dsimp [z] at hz
      linear_combination 81*(a:ℤ)*hw' + 81*hz
    rw [u,v] at h
    have ha := NegativeTenCylinder.multiplier_eq_one (T:=T) (fun _ => rfl)
      (mul_ne_zero (by decide : (81:ℤ) ≠ 0) nw) hi hj h
    dsimp [z] at hz
    omega
  · rintro ⟨rfl,rfl⟩
    refine ⟨0,fun k _ => ?_⟩
    simp only [Transport,Nat.cast_one,Nat.cast_zero,one_mul,add_zero]
    exact ⟨⟨0,le_rfl,0,le_rfl,rfl⟩,⟨0,le_rfl,0,le_rfl,rfl⟩⟩

#print axioms cofinal_affine_iff
end Profile214AffineRigidity


/-! Bounded ordinary transfer between corresponding arms of the actual sparse
(2;1,4) row, at the physical starting values and the project shortcut map. -/
namespace CollatzConjecture.SparseAffineTransfer

open Profile214AffineRigidity

private theorem cast_step (n : ℕ) : T (n:ℤ) = (shortcutStep n : ℤ) := by
  simp only [T, shortcutStep, Nat.even_iff]
  split <;> split <;> omega

private theorem cast_iter (i n : ℕ) : T^[i] (n:ℤ) = (shortcutStep^[i] n : ℤ) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply,cast_step,ih]

/-- The number of shortcut steps on either arm may depend on the index. -/
def MeetWithin (M x y : ℕ) : Prop :=
  ∃ i ≤ M, ∃ j ≤ M, shortcutStep^[i] x = shortcutStep^[j] y

private theorem cast_meet (M x y : ℕ) : MeetWithin M x y ↔ BoundedMeet M (x:ℤ) (y:ℤ) := by
  simp only [MeetWithin,BoundedMeet,cast_iter,Int.natCast_inj]

/-- Reuse the comparison at index a*k+b by joining each original arm to its
corresponding arm there using only ordinary shortcut iterations. -/
def TransfersAt (M a b k : ℕ) : Prop :=
  let B := 10+144*k
  let C := 10+144*(a*k+b)
  MeetWithin M B C ∧ MeetWithin M (9*B-1) (9*C-1)

private theorem cast_transport (M a b k : ℕ) : TransfersAt M a b k ↔ Transport M a b k := by
  have upper (k : ℕ) : ((9*(10+144*k)-1 : ℕ) : ℤ) = 9*(10+144*(k:ℤ))-1 := by omega
  simp only [TransfersAt,Transport,cast_meet,upper,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]

/-- Exact classification on the actual positive sparse parents. All four
clocks may vary with k; the original S predicate is used without a SourceRule
assumption. No sparsity or price requirement is imposed on the destination. -/
theorem sparse_affine_transfer_iff (a b : ℕ) :
    (∃ M, ∀ k, TriplingMersenneSupport.S (10+144*k) → TransfersAt M a b k) ↔
    a=1 ∧ b=0 := by
  simp_rw [cast_transport]
  apply cofinal_affine_iff
  intro n
  obtain ⟨k,_,⟨w,hw⟩,hk⟩ := NegativeFiveSparse.cofinal n 0
  exact ⟨k,hk,(w:ℤ),by exact_mod_cast hw⟩

#print axioms sparse_affine_transfer_iff
end CollatzConjecture.SparseAffineTransfer
