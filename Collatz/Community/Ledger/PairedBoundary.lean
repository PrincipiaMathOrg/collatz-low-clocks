import Collatz.Community.Ledger.PairedCollisionData
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Size


/-! Initial clocks and residue separation for the boundary family. -/

namespace CollatzConjecture.BoundaryFirst
open Function

def X (q : ℕ) : ℕ := 525403 + 497664*q
def M (q : ℕ) : ℕ := 14185887 + 13436928*q
def W (q : ℕ) : ℕ := 7153*1683193 + 39921 + 7153*1594323*q

def step (z : ℕ) : ℕ := if z%2=0 then z/2 else (3*z-7153)/2

private def left : ℕ × ℕ := (525403,497664)
private def right : ℕ × ℕ := (14185887,13436928)
private def val (p : ℕ × ℕ) (q : ℕ) := p.1+p.2*q
private def nextRay (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1%2=0 then (p.1/2,p.2/2) else ((3*p.1+1)/2,3*(p.2/2))

private theorem advance {p : ℕ × ℕ} (q : ℕ) (even : p.2%2=0) :
    shortcutStep (val p q) = val (nextRay p) q := by
  obtain ⟨a,b⟩ := p
  change b%2=0 at even
  obtain ⟨c,rfl⟩ := Nat.dvd_of_mod_eq_zero even
  simp only [val,nextRay,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  split
  · change shortcutStep (a+2*c*q) = a/2+c*q
    rw [shortcutStep_of_mod_two_eq_zero (by rw [mul_assoc]; omega), mul_assoc]
    omega
  · rw [shortcutStep_of_mod_two_eq_one (by rw [mul_assoc]; omega),
        mul_assoc 2, mul_assoc 3]
    omega

private abbrev Good (p : ℕ × ℕ) :=
  ∀ i : Fin 11, (nextRay^[i.val] p).2%2=0 ∧
    p.1 ≤ (nextRay^[i.val] p).1 ∧ p.2 ≤ (nextRay^[i.val] p).2

private theorem goodLeft : Good left := by decide +kernel
private theorem goodRight : Good right := by decide +kernel

private theorem formula {p : ℕ × ℕ} (check : Good p) (q : ℕ) {i : ℕ} (hi : i ≤ 11) :
    shortcutStep^[i] (val p q) = val (nextRay^[i] p) q := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iterate_succ_apply', ih (by omega), iterate_succ_apply' nextRay]
    exact advance q (check ⟨i,hi⟩).1

theorem startX (q : ℕ) : 7153*shortcutStep^[11] (X q) + 39921 = W q := by
  change 7153*shortcutStep^[11] (val left q) + 39921 = W q
  rw [formula goodLeft q le_rfl,
      show nextRay^[11] left = (1683193,1594323) by decide +kernel]
  unfold val W
  dsimp
  omega

theorem startM (q : ℕ) : 7153*shortcutStep^[11] (M q) + 5622703 = 81*W q := by
  change 7153*shortcutStep^[11] (val right q) + 5622703 = 81*W q
  rw [formula goodRight q le_rfl,
      show nextRay^[11] right = (136338299,129140163) by decide +kernel]
  unfold val W
  dsimp
  omega

private theorem early {p : ℕ × ℕ} (check : Good p) (q : ℕ) {i : ℕ} (hi : i < 11)
    (bound : 7153*2^11*val p q < 3^40*W q) :
    val p q ≤ shortcutStep^[i] (val p q) ∧
      7153*shortcutStep^[i] (val p q) < 3^40*W q := by
  constructor
  · rw [formula check q hi.le]
    exact Nat.add_le_add (check ⟨i,hi⟩).2.1 (Nat.mul_le_mul_right _ (check ⟨i,hi⟩).2.2)
  · apply lt_of_le_of_lt _ bound
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((shortcutIterate_le_two_pow_mul i _).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi.le)))

theorem earlyX (q : ℕ) {i : ℕ} (hi : i < 11) :
    X q ≤ shortcutStep^[i] (X q) ∧ 7153*shortcutStep^[i] (X q) < 3^40*W q := by
  apply early goodLeft q hi
  change 7153*2^11*X q < 3^40*W q
  unfold X W
  norm_num
  omega

theorem earlyM (q : ℕ) {i : ℕ} (hi : i < 11) :
    M q ≤ shortcutStep^[i] (M q) ∧ 7153*shortcutStep^[i] (M q) < 3^40*W q := by
  apply early goodRight q hi
  change 7153*2^11*M q < 3^40*W q
  unfold M W
  norm_num
  omega

theorem margins (q : ℕ) :
    7153*X q + 129147316 ≤ W q ∧
      2048*(7153*M q + 10646800) ≤ 81*243*W q := by
  unfold X M W
  omega

/-- The integral form uses the common upper bound for both signed offsets. -/
theorem marginM (q : ℕ) : 7153*M q + 129147316 ≤ 9*W q := by
  unfold M W
  omega

theorem size_bounds {q H : ℕ} (lift : 2^H*47393 = W q) :
    X q < 4*2^H ∧ M q < 64*2^H := by
  unfold X M
  unfold W at lift
  omega

theorem binary_bounds {q H : ℕ} (lift : 2^H*47393 = W q) :
    (X q).size ≤ H+2 ∧ (M q).size ≤ H+6 := by
  obtain ⟨x,m⟩ := size_bounds lift
  rw [Nat.size_le,Nat.size_le,pow_add,pow_add (2:ℕ) H 6]
  norm_num
  omega

/-- The height condition fixes the cofactor modulo the auxiliary modulus. -/
theorem q_residue {q : ℕ} (dv : 47393 ∣ W q) : q ≡ 2361 [MOD 47393] := by
  have h : W q ≡ W 2361 [MOD 47393] :=
    (Nat.modEq_zero_iff_dvd.mpr dv).trans (by decide +kernel : 0 ≡ W 2361 [MOD 47393])
  unfold W at h
  exact Nat.ModEq.cancel_left_of_coprime (by decide +kernel)
    (Nat.ModEq.add_left_cancel' _ h)

/-- A separating predicate on the scaled residues. The table need only
    separate the two lists, so its entries carry no external hypotheses. -/
private def marked (a : ℕ) : Bool :=
  [92,692,2738,3415,5476,8699,8876,15690,16625,17064,17752,25248,26589,
   27411,28311,31380,32009,39701,40587,43460,43547,44693,45070,45470,46043].contains a

def onM (v : ℕ) : Bool := marked (7153*v%47393)

private def negResidue (z : ℕ) : ℕ := (47393 - z%47393)%47393

private theorem initial_residue {p : ℕ × ℕ} (check : Good p)
    {q i : ℕ} (dv : 47393 ∣ W q) (hi : i < 11) :
    onM (shortcutStep^[i] (val p q)) = onM (val (nextRay^[i] p) 2361) := by
  rw [formula check q hi.le]
  have h : val (nextRay^[i] p) q ≡ val (nextRay^[i] p) 2361 [MOD 47393] :=
    ((q_residue dv).mul_left _).add_left _
  exact congrArg marked (h.mul_left 7153)

private theorem signed_residue {v z : ℕ} (dv : 47393 ∣ 7153*v+z) :
    onM v = marked (negResidue z) := by
  apply congrArg marked
  have h := Nat.mod_eq_zero_of_dvd dv
  rw [Nat.add_mod] at h
  unfold negResidue
  omega

private theorem firstLeft :
    ∀ i : Fin 11, onM (val (nextRay^[i.val] left) 2361) = false := by decide +kernel
private theorem firstRight :
    ∀ i : Fin 11, onM (val (nextRay^[i.val] right) 2361) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem laterLeft :
    ∀ i : Fin 116, marked (negResidue (step^[i.val] 39921)) = false := by decide +kernel

private theorem laterRight :
    ∀ i : Fin 19, marked (negResidue (step^[i.val] 5622703)) = true := by decide +kernel

theorem initialX {q i : ℕ} (dv : 47393 ∣ W q) (hi : i < 11) :
    onM (shortcutStep^[i] (X q)) = false :=
  (initial_residue goodLeft dv hi).trans (firstLeft ⟨i,hi⟩)

theorem initialM {q i : ℕ} (dv : 47393 ∣ W q) (hi : i < 11) :
    onM (shortcutStep^[i] (M q)) = true :=
  (initial_residue goodRight dv hi).trans (firstRight ⟨i,hi⟩)

theorem signedX {v i : ℕ} (hi : i < 116) (dv : 47393 ∣ 7153*v + step^[i] 39921) :
    onM v = false :=
  (signed_residue dv).trans (laterLeft ⟨i,hi⟩)

theorem signedM {v i : ℕ} (hi : i < 19) (dv : 47393 ∣ 7153*v + step^[i] 5622703) :
    onM v = true :=
  (signed_residue dv).trans (laterRight ⟨i,hi⟩)

theorem separated {x m : ℕ} (hx : onM x = false) (hm : onM m = true) : x ≠ m := by
  rintro rfl
  simp [hx] at hm

/-- Unified separation for any independent pair of clocks, each either
    in the initial eleven steps or in its finite list of signed phases. -/
theorem disjoint {q x m : ℕ} (dv : 47393 ∣ W q)
    (hx : (∃ i < 11, x = shortcutStep^[i] (X q)) ∨
      (∃ i < 116, 47393 ∣ 7153*x + step^[i] 39921))
    (hm : (∃ i < 11, m = shortcutStep^[i] (M q)) ∨
      (∃ i < 19, 47393 ∣ 7153*m + step^[i] 5622703)) : x ≠ m := by
  apply separated
  · rcases hx with ⟨i,hi,rfl⟩ | ⟨i,hi,h⟩
    · exact initialX dv hi
    · exact signedX hi h
  · rcases hm with ⟨i,hi,rfl⟩ | ⟨i,hi,h⟩
    · exact initialM dv hi
    · exact signedM hi h

#print axioms startX
#print axioms startM
#print axioms earlyX
#print axioms earlyM
#print axioms margins
#print axioms marginM
#print axioms binary_bounds
#print axioms disjoint

end CollatzConjecture.BoundaryFirst



namespace CollatzConjecture.BoundarySeparation

private theorem scaled_bound {E u : ℕ} {a : ℤ}
    (hu : u ≤ E) (ha : |a| < 3^(E+17)) :
    |(2:ℤ)^u*a| < 3^(2*E+17) := by
  have le : (2:ℤ)^u ≤ 3^E :=
    (pow_le_pow_left₀ (by decide) (by decide : (2:ℤ) ≤ 3) u).trans
      (pow_le_pow_right₀ (by decide) hu)
  calc
    _ = (2:ℤ)^u*|a| := by rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℤ)^u)]
    _ < (2:ℤ)^u*3^(E+17) := mul_lt_mul_of_pos_left ha (by positivity)
    _ ≤ 3^E*3^(E+17) := mul_le_mul_of_nonneg_right le (by positivity)
    _ = 3^(2*E+17) := by rw [← pow_add, show E+(E+17) = 2*E+17 by omega]

-- The leading terms disappear modulo 3^(4*E+40). The cleared offsets
-- are small enough that congruence implies equality over the integers.
private theorem cleared {E u v : ℕ} {a b : ℤ}
    (hu : u ≤ E) (hv : v ≤ E) (ha : |a| < 3^(E+17)) (hb : |b| < 3^(E+17))
    (dvd : (3:ℤ)^(4*E+40) ∣ 2^v*a - 2^u*b) :
    (2:ℤ)^v*a = 2^u*b := by
  have h₁ := abs_lt.mp (scaled_bound hv ha)
  have h₂ := abs_lt.mp (scaled_bound hu hb)
  have gap : (3:ℤ)^(2*E+17+1) ≤ 3^(4*E+40) :=
    pow_le_pow_right₀ (by decide) (by omega)
  rw [pow_succ] at gap
  have bd : |(2:ℤ)^v*a - 2^u*b| < 3^(4*E+40) := abs_lt.mpr (by constructor <;> omega)
  rw [Int.abs_eq_natAbs] at bd
  apply sub_eq_zero.mp
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega)

private theorem no_longer {u v : ℕ} {a b : ℤ}
    (lt : u < v) (odd : b%2=1) (eq : (2:ℤ)^v*a = 2^u*b) : False := by
  have cancel : (2:ℤ)^(v-u-1+1)*a=b := by
    apply mul_left_cancel₀ (show (2:ℤ)^u ≠ 0 by positivity)
    rw [← mul_assoc, ← pow_add, show u+(v-u-1+1) = v by omega]
    exact eq
  rw [pow_succ, mul_right_comm] at cancel
  omega

/-- Two independent clocks cannot meet once one clock is in the extension
and both leading powers of three exceed the offset bound. -/
theorem separate {E u v k j i l x y : ℕ} {a b : ℤ}
    (hu : u ≤ E) (hv : v ≤ E) (pos : 0 < u ∨ 0 < v)
    (hk : 4*E+40 ≤ k) (hj : 4*E+40 ≤ j)
    (ha : |a| < 3^(E+17)) (hb : |b| < 3^(E+17))
    (oa : 0 < u → a%2=1) (ob : 0 < v → b%2=1)
    (hi : 0 < u → i=0) (hl : 0 < v → l=0)
    (diff : u=v → k≠j)
    (ex : (2:ℤ)^u*(7153*x)+a = 3^k*2^i*47393)
    (ey : (2:ℤ)^v*(7153*y)+b = 3^j*2^l*47393) : x ≠ y := by
  rintro rfl
  have dvd : (3:ℤ)^(4*E+40) ∣ 2^v*a - 2^u*b := by
    rw [show (2:ℤ)^v*a - 2^u*b =
        2^v*(3^k*2^i*47393) - 2^u*(3^j*2^l*47393) by rw [← ex, ← ey]; ring]
    apply dvd_sub
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (pow_dvd_pow 3 hk) _) _) _
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (pow_dvd_pow 3 hj) _) _) _
  have ab := cleared hu hv ha hb dvd
  have uv : u=v := by
    rcases lt_trichotomy u v with h | h | h
    · exact (no_longer h (ob (by omega)) ab).elim
    · exact h
    · exact (no_longer h (oa (by omega)) ab.symm).elim
  apply diff uv
  subst v
  have eq : a=b := mul_left_cancel₀ (by positivity) ab
  rw [eq, hi (by omega), pow_zero, mul_one] at ex
  rw [hl (by omega), pow_zero, mul_one] at ey
  exact (pow_right_strictMono₀ (by decide : (1:ℤ) < 3)).injective
    (mul_right_cancel₀ (by decide : (47393:ℤ) ≠ 0) (ex.symm.trans ey))

end CollatzConjecture.BoundarySeparation



/-! Simultaneous congruences for the boundary family. The large fixed
exponents appear only in calls to modular exponentiation in the checks. -/

namespace CollatzConjecture.BoundaryLift

/-- Squaring moves the first nonzero bit of a−1 up exactly one place. -/
private theorem squaring {a : ℕ} (start : a % 64 = 33) (j : ℕ) :
    ∃ k : ℕ, a^(2^j) = 1 + 2^(5+j)*(2*k+1) := by
  induction j with
  | zero =>
    refine ⟨a/64, ?_⟩
    rw [pow_zero, pow_one]
    omega
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 2^(3+j)*(2*k+1)^2, ?_⟩
    rw [pow_succ 2 j, pow_mul, hk, ← Nat.add_assoc 5 j 1,
      pow_succ 2 (5+j), pow_add 2 5 j, pow_add 2 3 j]
    ring

/-- Two possible representatives above a fixed residue modulo d.
Multiplying by 1+d*(2k+1) switches them when x is odd. -/
private theorem next_bit {x y d : ℕ} (res : x ≡ y [MOD d]) (odd : x%2 = 1) (k : ℕ) :
    x ≡ y [MOD d*2] ∨ x*(1+d*(2*k+1)) ≡ y [MOD d*2] := by
  have common {i : ℕ} (h : i ≡ y/d [MOD 2]) :
      x%d+d*i ≡ y [MOD d*2] := by
    have e := (h.mul_left' d).add_left (x%d)
    rw [show x%d = y%d from res, Nat.mod_add_div] at e
    rw [show x%d = y%d from res]
    exact e
  by_cases h : x/d ≡ y/d [MOD 2]
  · left
    simpa only [Nat.mod_add_div] using common h
  · right
    have flip : x/d + x*(2*k+1) ≡ y/d [MOD 2] := by
      unfold Nat.ModEq at h ⊢
      rw [Nat.add_mod, Nat.mul_mod x, odd, one_mul]
      omega
    have e := common flip
    rw [mul_add d, ← add_assoc, Nat.mod_add_div] at e
    rw [show x*(1+d*(2*k+1)) = x+d*(x*(2*k+1)) by ring]
    exact e

private theorem lift_from_five {a b y : ℕ} (start : a%64 = 33)
    (seed : b ≡ y [MOD 32]) (odd : y%2 = 1) (j L : ℕ) :
    ∃ r : ℕ, L ≤ r ∧ b*a^r ≡ y [MOD 2^(5+j)] := by
  induction j with
  | zero =>
    have one : a ≡ 1 [MOD 32] := by unfold Nat.ModEq; omega
    refine ⟨L, le_rfl, ?_⟩
    change b*a^L ≡ y [MOD 32]
    simpa only [one_pow, mul_one] using seed.mul (one.pow L)
  | succ j ih =>
    obtain ⟨r, lr, res⟩ := ih
    have parity : b*a^r ≡ y [MOD 2] :=
      res.of_dvd (by simpa only [pow_one] using Nat.pow_dvd_pow 2 (by omega : 1 ≤ 5+j))
    obtain ⟨k, hk⟩ := squaring start j
    rw [← Nat.add_assoc 5 j 1, pow_succ 2 (5+j)]
    rcases next_bit res (Eq.trans parity odd) k with h | h
    · exact ⟨r, lr, h⟩
    · refine ⟨r+2^j, lr.trans (Nat.le_add_right _ _), ?_⟩
      rw [pow_add a r, hk, ← mul_assoc]
      exact h

private theorem power_lift {K P V y : ℕ}
    (step : Nat.powMod 3 P 64 = 33)
    (seed : (Nat.powMod 3 K 32*V)%32 = y%32)
    (odd : y%2 = 1) (E L : ℕ) :
    ∃ r : ℕ, L ≤ r ∧ (3^(K+P*r)*V)%2^E = y%2^E := by
  rw [Nat.powMod_def] at step
  rw [Nat.powMod_def, Nat.mod_mul_mod] at seed
  obtain ⟨r, lr, h⟩ := lift_from_five step (show 3^K*V ≡ y [MOD 32] from seed) odd E L
  refine ⟨r, lr, ?_⟩
  rw [pow_add, pow_mul, mul_right_comm]
  exact h.of_dvd (Nat.pow_dvd_pow 2 (by omega : E ≤ 5+E))

/-- The boundary parity condition admits arbitrarily large parameters. -/
theorem unbounded (E L : ℕ) :
    ∃ r : ℕ, L ≤ r ∧ (3^(75094325118456+12*11889934807410*r)*47393)%2^E =
      (4323058-7153)%2^E :=
  power_lift (K := 75094325118456) (P := 12*11889934807410) (V := 47393)
    (y := 4323058-7153) (by decide +kernel) (by decide +kernel) (by decide) E L

private theorem phase_lift {P H V R N : ℕ}
    (step : Nat.powMod 2 P (N*6561) = 1%(N*6561))
    (seed : (Nat.powMod 2 H (N*6561)*V)%(N*6561) = R+N*4552)
    (r : ℕ) :
    ∃ q : ℕ, q%6561 = 4552 ∧ 2^(H+19*P*r)*V = R+N*q := by
  rw [Nat.powMod_def] at step
  rw [Nat.powMod_def, Nat.mod_mul_mod] at seed
  have ha : 2^P ≡ 1 [MOD N*6561] := step
  have he : 2^(H+19*P*r)*V ≡ 2^H*V [MOD N*6561] := by
    rw [Nat.mul_comm 19 P, mul_assoc P 19 r, pow_add, pow_mul]
    simpa only [one_pow, mul_one] using ((ha.pow (19*r)).mul_left (2^H)).mul_right V
  let W := 2^(H+19*P*r)*V
  have hw : W%(N*6561) = R+N*4552 := Eq.trans he seed
  refine ⟨4552+6561*(W/(N*6561)), by omega, ?_⟩
  rw [mul_add N, ← add_assoc, ← mul_assoc N 6561, ← hw, Nat.mod_add_div]

/-- The same parameter simultaneously fixes the height and the ternary residue. -/
theorem height (r : ℕ) :
    ∃ q : ℕ, q%6561 = 4552 ∧
      2^(118899348104215+19*11889934807410*r)*47393 =
        7153*1683193+39921+7153*1594323*q :=
  phase_lift (P := 11889934807410) (H := 118899348104215) (V := 47393)
    (R := 7153*1683193+39921) (N := 7153*1594323)
    (by decide +kernel) (by decide +kernel) r

private theorem growth {H r q : ℕ} (period : H = 118899348104215+19*11889934807410*r)
    (eq : 2^H*47393 = 7153*1683193+39921+7153*1594323*q) : r ≤ q := by
  have bound : H < 2^H := Nat.lt_two_pow_self
  omega

/-- Both congruences hold together with unbounded parameters and enough
height to accommodate the extra E steps. -/
theorem simultaneous (E L : ℕ) :
    ∃ r q : ℕ, L ≤ r ∧ L ≤ q ∧
      10^6*(E+1) ≤ 118899348104215+19*11889934807410*r ∧
      4*E+40 < 75094325118456+12*11889934807410*r-2 ∧
      (3^(75094325118456+12*11889934807410*r)*47393)%2^E = (4323058-7153)%2^E ∧
      q%6561 = 4552 ∧ 2^(118899348104215+19*11889934807410*r)*47393 =
        7153*1683193+39921+7153*1594323*q := by
  obtain ⟨r, bound, res⟩ := unbounded E (L+E)
  have lr : L ≤ r := by omega
  have high : 10^6*(E+1) ≤ 118899348104215+19*11889934807410*r := by omega
  have big : 4*E+40 < 75094325118456+12*11889934807410*r-2 := by omega
  obtain ⟨q, modq, eq⟩ := height r
  exact ⟨r,q,lr,lr.trans (growth rfl eq),high,big,res,modq,eq⟩

#print axioms unbounded
#print axioms height
#print axioms simultaneous
end CollatzConjecture.BoundaryLift



namespace CollatzConjecture.BoundaryClock
open Function

def step (z : ℕ) : ℕ := if z%2=0 then z/2 else (3*z-7153)/2

def seed (b : Bool) := if b then 5622703 else 39921

def z (b : Bool) (i : ℕ) := step^[i] (seed b)

def k (b : Bool) : ℕ → ℕ
  | 0 => if b then 4 else 0
  | i+1 => k b i + z b i % 2

def start (b : Bool) := if b then 0 else 97
def rate (b : Bool) := if b then 9 else 1

theorem z_next (b : Bool) (i : ℕ) : z b (i+1) = step (z b i) :=
  iterate_succ_apply' step i (seed b)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

theorem cycle (b : Bool) (i : ℕ) (hi : start b ≤ i) :
    z b (i+19) = z b i ∧ k b (i+19) = k b i + 12 := by
  induction i, hi using Nat.le_induction with
  | base => cases b <;> decide +kernel
  | succ j _ ih =>
    rw [show j+1+19=j+19+1 by omega,z_next,z_next b j,k,show k b (j+1)=k b j + z b j%2 by rw [k],ih.1,ih.2]
    exact ⟨rfl,by omega⟩

theorem reduced (b : Bool) (i : ℕ) :
    ∃ f d : ℕ, f < start b + 19 ∧ i = f + 19*d ∧
      z b i = z b f ∧ k b i = k b f + 12*d := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i < start b+19
    · exact ⟨i,0,h,by omega,rfl,by omega⟩
    obtain ⟨f,d,hf,ei,ez,ek⟩ := ih (i-19) (by omega)
    obtain ⟨a,bh⟩ := cycle b (i-19) (by omega)
    rw [Nat.sub_add_cancel (show 19 ≤ i by omega)] at a bh
    exact ⟨f,d+1,hf,by omega,a.trans ez,by omega⟩

theorem check (b : Bool) {f : ℕ} (hf : f < start b+19) :
    7153 ≤ z b f ∧ z b f ≤ 129147316 ∧ rate b * 2^f ≤ 3^(k b f) := by
  have aux : ∀ c : Bool, ∀ j : Fin (start c+19),
      7153 ≤ z c j ∧ z c j ≤ 129147316 ∧ rate c * 2^j.val ≤ 3^(k c j) := by
    decide +kernel
  exact aux b ⟨f,hf⟩

theorem z_range (b : Bool) (i : ℕ) : 7153 ≤ z b i ∧ z b i ≤ 129147316 := by
  obtain ⟨f,_,hf,_,e,_⟩ := reduced b i
  rw [e]
  exact ⟨(check b hf).1,(check b hf).2.1⟩

theorem lap_bound (d : ℕ) : 2^(19*d)*2^(d/64) ≤ 3^(12*d) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h : d < 64
    · rw [Nat.div_eq_of_lt h,pow_zero,mul_one,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    obtain ⟨n,rfl⟩ : ∃ n, d=n+64 := ⟨d-64,by omega⟩
    have e := Nat.mul_le_mul (ih n (by omega))
      (show (2:ℕ)^(19*64)*2 ≤ 3^(12*64) by decide +kernel)
    rw [Nat.mul_add,Nat.mul_add,show (n+64)/64 = n/64+1 by omega,
      pow_add,pow_succ (2:ℕ) (n/64),pow_add,mul_mul_mul_comm]
    exact e

theorem growth (b : Bool) (i : ℕ) :
    rate b * 2^i * 2^((i-116)/1216) ≤ 3^(k b i) := by
  obtain ⟨f,d,hf,ei,_,ek⟩ := reduced b i
  have bound : f < 116 := by unfold start at hf; split at hf <;> omega
  have h : 2^((i-116)/1216) ≤ 2^(d/64) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ rate b * 2^i * 2^(d/64) := Nat.mul_le_mul_left _ h
    _ = rate b * 2^f * (2^(19*d)*2^(d/64)) := by rw [ei,pow_add]; ring
    _ ≤ 3^(k b f) * 3^(12*d) := Nat.mul_le_mul (check b hf).2.2 (lap_bound d)
    _ = _ := by rw [ek,pow_add]

theorem phase (b : Bool) (r : ℕ) :
    z b (107+19*r) = (if b then 994561 else 4323058) ∧
    k b (107+19*r) = (if b then 70 else 72) + 12*r := by
  induction r with
  | zero => cases b <;> decide +kernel
  | succ r ih =>
    have h : start b ≤ 107+19*r := by unfold start; split <;> omega
    have step := cycle b _ h
    rw [show 107+19*(r+1) = (107+19*r)+19 by omega,step.1,step.2,ih.1,ih.2]
    exact ⟨rfl,by omega⟩

theorem tick {x z n : ℕ} (bound : 7153 ≤ z) (eq : 7153*x + z = n*2) :
    7153*shortcutStep x + step z = 3^(z%2)*n := by
  unfold step
  split
  next h =>
    rw [shortcutStep_of_mod_two_eq_zero (by omega),h,pow_zero,one_mul]
    omega
  next h =>
    rw [shortcutStep_of_mod_two_eq_one (by omega),show z%2=1 by omega,pow_one]
    omega

theorem clock {H x : ℕ} {b : Bool}
    (init : 7153*x + seed b = 3^(k b 0)*2^H*47393) {i : ℕ} (hi : i ≤ H) :
    7153*shortcutStep^[i] x + z b i = 3^(k b i)*2^(H-i)*47393 := by
  induction i with
  | zero => exact init
  | succ i ih =>
    have h := ih (by omega)
    rw [show H-i=H-(i+1)+1 by omega,pow_succ,show
      3^(k b i)*(2^(H-(i+1))*2)*47393 = 3^(k b i)*2^(H-(i+1))*47393*2 by ring] at h
    rw [iterate_succ_apply',z_next,tick (z_range b i).1 h,k,pow_add]
    ring

theorem lower_bound {H x : ℕ} {b : Bool}
    (init : 7153*x + seed b = 3^(k b 0)*2^H*47393) {i : ℕ} (hi : i ≤ H) :
    rate b * (2^H*47393) * 2^((i-116)/1216) ≤
      7153*shortcutStep^[i] x + 129147316 := by
  calc
    _ = rate b * 2^i * 2^((i-116)/1216) * (2^(H-i)*47393) := by
      rw [show 2^H = (2:ℕ)^i * 2^(H-i) by rw [← pow_add,Nat.add_sub_of_le hi]]
      ring
    _ ≤ 3^(k b i) * (2^(H-i)*47393) := Nat.mul_le_mul_right _ (growth b i)
    _ ≤ _ := by
      rw [← mul_assoc,← clock init hi]
      have := (z_range b i).2
      omega

end CollatzConjecture.BoundaryClock


namespace CollatzConjecture.BoundaryTail
open Function

theorem lift_run {E x k : ℕ}
    (eq : 7153*x + 4323058 = 3^k*47393)
    (cong : (3^k*47393)%2^E = (4323058-7153)%2^E) :
    ∀ i < E, shortcutStep^[i] x % 2 = 1 := by
  have h : 2^E ∣ x+1 := by
    have cop : Nat.Coprime (2^E) 7153 := Nat.Coprime.pow_left E (by decide)
    apply cop.dvd_of_dvd_mul_left
    rw [←eq] at cong
    have c : 7153*x + 4323058 ≡ 4323058-7153 [MOD 2^E] := cong
    rw [show 7153*x+4323058=4323058-7153+7153*(x+1) by omega] at c
    have z : 7153*(x+1) ≡ 0 [MOD 2^E] :=
      Nat.ModEq.add_left_cancel' (4323058-7153) (by simpa only [add_zero] using c)
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using z)
  suffices ∀ (n y : ℕ), 2^n ∣ y+1 → ∀ i < n, shortcutStep^[i] y % 2 = 1 from this E x h
  intro n
  induction n with
  | zero => intro y h i hi; omega
  | succ n ih =>
    intro y hd i hi
    obtain ⟨d,hd⟩ := hd
    rw [pow_succ,mul_right_comm] at hd
    have odd : y%2=1 := by omega
    cases i with
    | zero => exact odd
    | succ j =>
      rw [iterate_succ_apply]
      refine ih _ ⟨3*d,?_⟩ j (by omega)
      rw [shortcutStep_of_mod_two_eq_one odd,show 2^n*(3*d)=2^n*d*3 by ring]
      omega

theorem tail {x z k u : ℕ} (init : 7153*x + z = 3^k*47393)
    (small : z < 11000000) :
    ∃ w : ℕ, w ≤ u ∧ ((∀ i < u, shortcutStep^[i] x % 2 = 1) → w=u) ∧
      ∃ a : ℤ, |a| + 7153*2^u < 3^(u+17) ∧
        (2:ℤ)^u*(7153*(shortcutStep^[u] x : ℕ))+a = 3^(k+w)*47393 := by
  induction u with
  | zero =>
    refine ⟨0,le_rfl,fun _ => rfl,z,?_,?_⟩
    · rw [abs_of_nonneg (by omega : 0 ≤ (z:ℤ)),pow_zero]
      norm_num
      omega
    · simp only [pow_zero,one_mul,add_zero]
      exact_mod_cast init
  | succ u ih =>
    obtain ⟨w,hw,odd,a,ha,h⟩ := ih
    let y := shortcutStep^[u] x
    have bp : 0 < (2:ℤ)^u := by positivity
    have bd := abs_lt.mp (show |a| < 3^(u+17)-7153*2^u by omega)
    have un : (2:ℤ)^u*(7153*(y:ℤ))+a=3^(k+w)*47393 := h
    rw [iterate_succ_apply']
    by_cases ev : y%2=0
    · refine ⟨w,by omega,fun f => ?_,a,?_,?_⟩
      · have := f u (by omega)
        change y%2=1 at this
        omega
      · rw [show u+1+17=u+17+1 by omega,pow_succ (2:ℤ) u,pow_succ (3:ℤ)]
        omega
      · have eq : (2:ℤ)*shortcutStep y=y := by
          rw [shortcutStep_of_mod_two_eq_zero ev]
          omega
        change (2:ℤ)^(u+1)*(7153*(shortcutStep y : ℤ))+a = _
        rw [show (2:ℤ)^(u+1)*(7153*(shortcutStep y : ℤ)) =
          (2:ℤ)^u*(7153*(2*shortcutStep y)) by ring,eq]
        exact un
    · refine ⟨w+1,by omega,fun f => ?_,3*a-7153*2^u,?_,?_⟩
      · rw [odd (fun i hi => f i (by omega))]
      · rw [show u+1+17=u+17+1 by omega,pow_succ (2:ℤ) u,pow_succ (3:ℤ)]
        rw [← lt_sub_iff_add_lt,abs_lt]
        constructor <;> omega
      · have eq : (2:ℤ)*shortcutStep y=3*y+1 := by
          rw [shortcutStep_of_mod_two_eq_one (by omega : y%2=1)]
          omega
        change (2:ℤ)^(u+1)*(7153*(shortcutStep y : ℤ)) + _ = _
        rw [show (2:ℤ)^(u+1)*(7153*(shortcutStep y : ℤ)) =
          (2:ℤ)^u*(7153*(2*shortcutStep y)) by ring,eq,←Nat.add_assoc,pow_succ (3:ℤ)]
        linarith only [un]

theorem odd_offset {a : ℤ} {u k x : ℕ} (hu : 0 < u)
    (e : (2:ℤ)^u*(7153*x)+a=3^k*47393) : a%2=1 := by
  obtain ⟨v,rfl⟩ : ∃ v, u=v+1 := ⟨u-1,by omega⟩
  rw [pow_succ,mul_right_comm] at e
  have h : (3:ℤ)^k%2=1 := by
    clear e
    induction k with
    | zero => rfl
    | succ j ih => rw [pow_succ]; omega
  omega

end CollatzConjecture.BoundaryTail



namespace CollatzConjecture.BoundaryObstruction
open Function BoundaryFirst BoundaryClock BoundaryTail

theorem scale {H E : ℕ} (high : 10^6*(E+1) ≤ H) :
    2^E*3^(4*E+40)+2 ≤ 2^((H-116)/1216) := by
  have a : 3^(4*E+40) ≤ (2^2)^(4*E+40) := Nat.pow_le_pow_left (by decide) _
  rw [← pow_mul] at a
  have b := Nat.mul_le_mul_left (2^E) a
  rw [← pow_add] at b
  let n := E+2*(4*E+40)
  have h : 2^E * 3^(4*E+40) ≤ 2^n := b
  have le : (2:ℕ)^(n+1) ≤ 2^((H-116)/1216) :=
    Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  have lo : 2^1 ≤ (2:ℕ)^n := Nat.pow_le_pow_right (by decide) (by unfold n; omega)
  rw [pow_succ] at le
  omega

theorem cheap (n i : ℕ) : n ≤ 2^i * shortcutStep^[i] n := by
  induction i with
  | zero => simp
  | succ i ih =>
    have a (x : ℕ) : x ≤ 2 * shortcutStep x := by
      by_cases h : x%2=0
      · rw [shortcutStep_of_mod_two_eq_zero h]; omega
      · rw [shortcutStep_of_mod_two_eq_one (by omega)]; omega
    rw [pow_succ,mul_assoc,iterate_succ_apply']
    exact ih.trans (Nat.mul_le_mul_left _ (a _))

theorem huge {q H E x u : ℕ} {b : Bool}
    (high : 10^6*(E+1) ≤ H) (lift : 2^H*47393 = W q)
    (init : 7153*x + seed b = 3^(k b 0)*2^H*47393)
    (hu : u ≤ E) :
    3^(4*E+40)*W q < 7153*shortcutStep^[u] (shortcutStep^[H] x) := by
  have h := lower_bound init (le_refl H)
  rw [lift] at h
  have r : 1 ≤ rate b := by cases b <;> decide
  have g : 2^((H-116)/1216)*W q ≤ 7153*shortcutStep^[H] x + 129147316 := by
    refine le_trans ?_ h
    rw [mul_comm]
    exact Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_right (W q) r)
  have small : 129147316 < W q := by unfold W; omega
  have mh := Nat.mul_le_mul_right (W q) (scale high)
  rw [add_mul,mul_assoc] at mh
  have mx : 2^E * (3^(4*E+40)*W q) < 7153*shortcutStep^[H] x := by omega
  have lh := cheap (shortcutStep^[H] x) u
  have cmp := lh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hu))
  have gt := mx.trans_le (Nat.mul_le_mul_left _ cmp)
  rw [mul_left_comm 7153] at gt
  exact lt_of_mul_lt_mul_left gt (Nat.zero_le _)

def Datum (E K u : ℕ) (b : Bool) (x : ℕ) : Prop :=
  ∃ k i : ℕ, ∃ a : ℤ, 4*E+40 ≤ k ∧ |a| < 3^(E+17) ∧
    (0 < u → a%2=1) ∧ (0 < u → i=0) ∧
    (0 < u → (if b then k < K+u else k = K+u)) ∧
    (2:ℤ)^u * (7153*x) + a = 3^k * 2^i * 47393

def Arm (b : Bool) (q : ℕ) := if b then M q else X q

structure Conditions (q H K E : ℕ) : Prop where
  lift : 2^H*47393 = W q
  high : 10^6*(E+1) ≤ H
  cost : 4*E+40 < K-2
  modK : (3^K*47393)%2^E = (4323058-7153)%2^E
  phaseX : BoundaryClock.z false H = 4323058 ∧ BoundaryClock.k false H = K
  phaseM : BoundaryClock.z true H = 994561 ∧ BoundaryClock.k true H = K-2

structure Info (q H K E i : ℕ) (b : Bool) (x : ℕ) : Prop where
  survive : Arm b q ≤ x
  tag : i ≤ 11+H → onM x = b
  high : 11+H < i → 3^(4*E+40)*W q < 7153*x
  data : 0 < E → 3^(4*E+40)*W q < 7153*x → Datum E K (i-(11+H)) b x

variable {q H K E : ℕ}
theorem beginning (c : Conditions q H K E) (b : Bool) :
    7153*shortcutStep^[11] (Arm b q) + seed b = 3^(k b 0)*2^H*47393 := by
  cases b
  · rw [mul_assoc,c.lift]
    simpa [Arm,seed,k] using startX q
  · rw [mul_assoc,c.lift]
    simpa [Arm,seed,k] using startM q

theorem margin (q : ℕ) (b : Bool) :
    7153 * Arm b q + 129147316 ≤ rate b * W q := by
  cases b
  · simpa [Arm,rate] using (margins q).1
  · exact marginM q

theorem first (c : Conditions q H K E) (b : Bool) {i : ℕ} (hi : i < 11) :
    Info q H K E i b (shortcutStep^[i] (Arm b q)) := by
  have h : Arm b q ≤ shortcutStep^[i] (Arm b q) ∧
      7153*shortcutStep^[i] (Arm b q) < 3^40*W q := by
    cases b
    · exact earlyX q hi
    · exact earlyM q hi
  have dv : 47393 ∣ W q := ⟨_,c.lift.symm.trans (Nat.mul_comm _ _)⟩
  refine ⟨h.1,fun _ => ?_,fun e => by omega,?_⟩
  · cases b
    · exact initialX dv hi
    · exact initialM dv hi
  · intro _ e
    have hk : (3:ℕ)^40 ≤ 3^(4*E+40) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (e.not_ge (h.2.le.trans (Nat.mul_le_mul_right _ hk))).elim

theorem middle (c : Conditions q H K E) (b : Bool) {i : ℕ} (hi : i ≤ H) :
    Info q H K E (11+i) b (shortcutStep^[i] (shortcutStep^[11] (Arm b q))) := by
  let x := shortcutStep^[i] (shortcutStep^[11] (Arm b q))
  have h := clock (beginning c b) hi
  have lo := lower_bound (beginning c b) hi
  rw [c.lift] at lo
  have mm := margin q b
  have one : 1 ≤ (2:ℕ)^((i-116)/1216) := Nat.one_le_pow _ _ (by decide)
  have le : rate b * W q ≤ rate b * W q * 2^((i-116)/1216) := by
    simpa only [mul_one] using Nat.mul_le_mul_left (rate b * W q) one
  refine ⟨by omega,?_,fun h => by omega,?_⟩
  · intro _
    obtain ⟨f,d,hf,_,hz,_⟩ := reduced b i
    have dv : 47393 ∣ 7153*x + BoundaryClock.z b f := by
      rw [← hz]
      exact ⟨_,h.trans (Nat.mul_comm _ _)⟩
    cases b
    · exact signedX (i:=f) hf dv
    · exact signedM (i:=f) hf dv
  · intro ep big
    have hk : 4*E+40 ≤ k b i := by
      by_contra no
      have pw : 3^(k b i) ≤ 3^(4*E+40) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp : 2^(H-i) ≤ 2^H := Nat.pow_le_pow_right (by decide) (by omega)
      have e := Nat.mul_le_mul_right 47393 (Nat.mul_le_mul pw hp)
      rw [mul_assoc (3^(4*E+40)),c.lift] at e
      omega
    rw [Nat.sub_eq_zero_of_le (show 11+i ≤ 11+H by omega)]
    refine ⟨k b i,H-i,(BoundaryClock.z b i : ℤ),hk,?_,by omega,by omega,by omega,?_⟩
    · have zhi := (z_range b i).2
      have a : (3:ℤ)^18 ≤ 3^(E+17) := pow_le_pow_right₀ (by decide) (by omega)
      rw [abs_of_nonneg (by positivity)]
      have e : (129147316:ℤ) < 3^18 := by decide
      omega
    · rw [pow_zero,one_mul]
      exact_mod_cast h

theorem later (c : Conditions q H K E) (b : Bool) {u : ℕ} (hu : u ≤ E) (pos : 0 < u) :
    Info q H K E (11+H+u) b
      (shortcutStep^[u] (shortcutStep^[H] (shortcutStep^[11] (Arm b q)))) := by
  let y := shortcutStep^[H] (shortcutStep^[11] (Arm b q))
  have big := huge c.high c.lift (beginning c b) hu
  have mm := margin q b
  have low : 7153*Arm b q ≤ 3^(4*E+40)*W q := by
    have pw : (3:ℕ)^2 ≤ 3^(4*E+40) := Nat.pow_le_pow_right (by decide) (by omega)
    have r : rate b ≤ 3^2 := by cases b <;> decide
    exact le_trans (by omega) (Nat.mul_le_mul_right _ (r.trans pw))
  refine ⟨by omega,fun h => by omega,fun _ => big,?_⟩
  intro _ _
  have phase0 := clock (beginning c b) (le_refl H)
  rw [Nat.sub_self,pow_zero,mul_one] at phase0
  have start : 7153*y + BoundaryClock.z b H = 3^(k b H)*47393 := phase0
  have small : BoundaryClock.z b H < 11000000 := by
    cases b
    · rw [c.phaseX.1]; decide
    · rw [c.phaseM.1]; decide
  obtain ⟨w,hw,odd,a,ha,h⟩ := tail (u:=u) start small
  rw [Nat.add_sub_cancel_left]
  refine ⟨k b H+w,0,a,?_,?_,fun p => odd_offset p h,fun _ => rfl,?_,?_⟩
  · have := c.cost
    cases b
    · rw [c.phaseX.2]; omega
    · rw [c.phaseM.2]; omega
  · have h0 : (0:ℤ) < 7153*2^u := by positivity
    exact lt_of_lt_of_le (by omega : |a| < 3^(u+17))
      (pow_le_pow_right₀ (by decide) (by omega))
  · intro _
    cases b
    · rw [c.phaseX.1,c.phaseX.2] at start
      have run := lift_run start c.modK
      rw [c.phaseX.2,odd (fun i hi => run _ (hi.trans_le hu))]
      rfl
    · rw [c.phaseM.2]
      have := c.cost
      simp only [ite_true]
      omega
  · rw [pow_zero,mul_one]
    exact h

theorem info (c : Conditions q H K E) (b : Bool) {i : ℕ} (hi : i ≤ 11+H+E) :
    Info q H K E i b (shortcutStep^[i] (Arm b q)) := by
  by_cases early : i < 11
  · exact first c b early
  by_cases mid : i ≤ 11+H
  · obtain ⟨j,rfl⟩ : ∃ j, i=11+j := ⟨i-11,by omega⟩
    rw [show shortcutStep^[11+j] (Arm b q) =
      shortcutStep^[j] (shortcutStep^[11] (Arm b q)) by
        rw [Nat.add_comm 11,iterate_add_apply]]
    exact middle c b (by omega)
  obtain ⟨u,rfl⟩ : ∃ u, i=11+H+u := ⟨i-(11+H),by omega⟩
  rw [show shortcutStep^[11+H+u] (Arm b q) =
    shortcutStep^[u] (shortcutStep^[H] (shortcutStep^[11] (Arm b q))) by
      rw [Nat.add_comm (11+H),iterate_add_apply,Nat.add_comm 11,iterate_add_apply]]
  exact later c b (by omega) (by omega)

theorem apart {i j x m : ℕ} (a : Info q H K E i false x)
    (b : Info q H K E j true m) (hi : i ≤ 11+H+E) (hj : j ≤ 11+H+E) : x ≠ m := by
  intro e
  subst m
  by_cases pre : i ≤ 11+H ∧ j ≤ 11+H
  · exact separated (a.tag pre.1) (b.tag pre.2) rfl
  have big : 3^(4*E+40)*W q < 7153*x := by
    by_cases h : 11+H < i
    · exact a.high h
    · exact b.high (by omega)
  have ep : 0 < E := by omega
  obtain ⟨k,l,u,hk,bu,ou,lu,du,eu⟩ := a.data ep big
  obtain ⟨r,s,v,hr,bv,ov,lv,dv,ev⟩ := b.data ep big
  have pu : 0 < i-(11+H) ∨ 0 < j-(11+H) := by omega
  refine BoundarySeparation.separate (by omega : i-(11+H) ≤ E)
    (by omega : j-(11+H) ≤ E) pu hk hr bu bv ou ov lu lv ?_ eu ev rfl
  intro d
  have ka := du (by omega)
  have rb := dv (by omega)
  simp only [Bool.false_eq_true,ite_false,ite_true] at ka rb
  omega

/-- For every additive extension, arbitrarily large examples stay
above their own starting values and stay disjoint at independent clocks. -/
theorem unbounded (E L : ℕ) :
    ∃ q : ℕ, L ≤ q ∧ q%6561=4552 ∧
      (∀ i ≤ (X q).size+E, X q ≤ shortcutStep^[i] (X q)) ∧
      (∀ j ≤ (M q).size+E, M q ≤ shortcutStep^[j] (M q)) ∧
      ∀ i ≤ (X q).size+E, ∀ j ≤ (M q).size+E,
        shortcutStep^[i] (X q) ≠ shortcutStep^[j] (M q) := by
  obtain ⟨r,q,_,l,high,cap,cong,modq,lift⟩ := BoundaryLift.simultaneous E L
  let H := 118899348104215+19*11889934807410*r
  let K := 75094325118456+12*11889934807410*r
  let d := 6257860426532+11889934807410*r
  have eh : H = 107+19*d := by unfold H d; omega
  have ek : K = 72+12*d := by unfold K d; omega
  have data : Conditions q H K E := by
    refine ⟨lift,high,cap,cong,?_,?_⟩
    · rw [eh,ek]
      exact phase false d
    · rw [eh,show K-2=70+12*d by omega]
      exact phase true d
  obtain ⟨hx,hm⟩ := binary_bounds data.lift
  refine ⟨q,l,modq,?_,?_,?_⟩
  · intro i hi
    exact (info data false (i:=i) (by omega)).survive
  · intro j hj
    exact (info data true (i:=j) (by omega)).survive
  · intro i hi j hj
    have ai : i ≤ 11+H+E := by omega
    have aj : j ≤ 11+H+E := by omega
    exact apart (info data false ai) (info data true aj) ai aj

#print axioms unbounded
end CollatzConjecture.BoundaryObstruction
