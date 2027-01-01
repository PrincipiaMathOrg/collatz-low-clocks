import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.MixedResiduesMore
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Row314ArmCofactorTernary

Row-314 initial arm crossing geometry, odd-cofactor return at S12, the ray-4 self meeting and the power-window ternary restriction (bundled landing).
Sections: Row314InitialArmCrossing, OddCofactorReturnS12, Row314Ray4SelfMeeting, Row314PowerWindowTernary.
Each section keeps its own namespace `CollatzConjecture.<Section>`.
-/

/-! ## Part Row314InitialArmCrossing -/
namespace CollatzConjecture.Row314InitialArmCrossing
open Function

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 5000

private def upper (x : ℕ) := 9*x-1
private def line (a d w : ℕ) := a+d*w

private theorem upper_affine {a d w : ℕ} (pos : 0<a) :
    upper (line a d w)=line (upper a) (9*d) w := by
  unfold upper line
  rw [show 9*(a+d*w)=9*a+9*d*w by ring]
  omega

private theorem iterate_affine {a d j : ℕ} (div : 2^j ∣ d) (w : ℕ) :
    shortcutStep^[j] (line a d w) =
      line (shortcutStep^[j] a) (shortcutSlope j a*(d/2^j)) w := by
  unfold line
  have shape : a+d*w=a+2^j*(d/2^j*w) := by
    rw [← Nat.mul_assoc, Nat.mul_div_cancel' div]
  rw [shape, shortcutIterate_add_pow]
  ring

private structure Chart where
  c : ℕ
  dc : ℕ
  b : ℕ
  db : ℕ
  L : ℕ
  j : ℕ
  deriving DecidableEq

private def Valid (a : Chart) : Prop :=
  0<a.c ∧ a.c<a.b ∧ a.dc<a.db ∧
  a.c%576=82 ∧ a.b%576=82 ∧ a.dc%576=0 ∧ a.db%576=0 ∧
  2^a.L ∣ 9*a.dc ∧ 2^(a.L+a.j) ∣ a.dc ∧ 2^a.j ∣ 9*a.db ∧
  shortcutStep^[a.L] (upper a.c)=a.b ∧
  shortcutSlope a.L (upper a.c)*(9*a.dc/2^a.L)=a.db ∧
  shortcutStep^[a.L+a.j] a.c=shortcutStep^[a.j] (upper a.b) ∧
  shortcutSlope (a.L+a.j) a.c*(a.dc/2^(a.L+a.j)) =
    shortcutSlope a.j (upper a.b)*(9*a.db/2^a.j)

private instance (a : Chart) : Decidable (Valid a) := by unfold Valid; infer_instance

private theorem contacts {a : Chart} (h : Valid a) (w : ℕ) :
    shortcutStep^[a.L] (upper (line a.c a.dc w))=line a.b a.db w ∧
    shortcutStep^[a.L+a.j] (line a.c a.dc w) =
      shortcutStep^[a.j] (upper (line a.b a.db w)) := by
  rcases h with ⟨cp, cb, db, _, _, _, _, d1, d2, d3, base1, drift1, base2, drift2⟩
  constructor
  · rw [upper_affine cp, iterate_affine d1, base1, drift1]
  · rw [upper_affine (lt_trans cp cb), iterate_affine d2, iterate_affine d3, base2, drift2]

theorem direct_ray_five_chart_16 (w : ℕ) :
    let c := 46422583570+363087263602825104457728*w
    let b := 317627589394+2484276475105963879170048*w
    shortcutStep^[21] (9*c-1)=b ∧
    shortcutStep^[64] c=shortcutStep^[43] (9*b-1) := by
  let a : Chart := ⟨46422583570,363087263602825104457728,317627589394,2484276475105963879170048,21,43⟩
  exact contacts (a:=a) (by decide +kernel) w

theorem direct_ray_five_chart_1985 (w : ℕ) :
    let c := 5126226340114+354577405862133891072*w
    let b := 23382741615058+1617367496813778567168*w
    shortcutStep^[20] (9*c-1)=b ∧
    shortcutStep^[54] c=shortcutStep^[34] (9*b-1) := by
  let a : Chart := ⟨5126226340114,354577405862133891072,23382741615058,1617367496813778567168,20,34⟩
  exact contacts (a:=a) (by decide +kernel) w

theorem direct_ray_five_chart_2497 (w : ℕ) :
    let c := 6447130110226+2770135983297921024*w
    let b := 29407905059986+12635683568857645056*w
    shortcutStep^[20] (9*c-1)=b ∧
    shortcutStep^[47] c=shortcutStep^[27] (9*b-1) := by
  let a : Chart := ⟨6447130110226,2770135983297921024,29407905059986,12635683568857645056,20,27⟩
  exact contacts (a:=a) (by decide +kernel) w

theorem direct_ray_five_chart_2653 (w : ℕ) :
    let c := 6849592977682+3045796724156767493854932762624*w
    let b := 35149159178002+15629716134964267083387673509888*w
    shortcutStep^[23] (9*c-1)=b ∧
    shortcutStep^[87] c=shortcutStep^[64] (9*b-1) := by
  let a : Chart := ⟨6849592977682,3045796724156767493854932762624,35149159178002,15629716134964267083387673509888,23,64⟩
  exact contacts (a:=a) (by decide +kernel) w

theorem direct_ray_five_chart_3009 (w : ℕ) :
    let c := 7768033880338+5673238493794142257152*w
    let b := 35433068504914+25877879949020457074688*w
    shortcutStep^[20] (9*c-1)=b ∧
    shortcutStep^[58] c=shortcutStep^[38] (9*b-1) := by
  let a : Chart := ⟨7768033880338,5673238493794142257152,35433068504914,25877879949020457074688,20,38⟩
  exact contacts (a:=a) (by decide +kernel) w

theorem direct_ray_five_chart_4033 (w : ℕ) :
    let c := 10409841420562+2904698108822600835661824*w
    let b := 47483395394770+13249474533898474022240256*w
    shortcutStep^[20] (9*c-1)=b ∧
    shortcutStep^[67] c=shortcutStep^[47] (9*b-1) := by
  let a : Chart := ⟨10409841420562,2904698108822600835661824,47483395394770,13249474533898474022240256,20,47⟩
  exact contacts (a:=a) (by decide +kernel) w

theorem direct_ray_five_chart_4891 (w : ℕ) :
    let c := 12623387191570+48732747586508279901678924201984*w
    let b := 81984381279634+316501751733026408438600388575232*w
    shortcutStep^[29] (9*c-1)=b ∧
    shortcutStep^[91] c=shortcutStep^[62] (9*b-1) := by
  let a : Chart := ⟨12623387191570,48732747586508279901678924201984,81984381279634,316501751733026408438600388575232,29,62⟩
  exact contacts (a:=a) (by decide +kernel) w


#print axioms direct_ray_five_chart_16
#print axioms direct_ray_five_chart_2497
#print axioms direct_ray_five_chart_4891
end CollatzConjecture.Row314InitialArmCrossing

/-! ## Part OddCofactorReturnS12 -/
/-!
# Odd-cofactor return at `s = 12`: the 1090 accepted classes mod 4096

Spec: part lean-35dff132e038, note n-b575ed1a45. For the ledger shortcut map
`T` and odd `x`, put `A = x - 1`, `B = 3x - 1`.

* `Acc r`: `T^[12] (r-1) = T^[12] (3r-1)` and `oddcount₁₂(A) = oddcount₁₂(B) + 1`.
* `card_acc`: exactly 1090 odd residues `r < 4096` satisfy `Acc`.
* `value_only_iff`, `not_acc_five`: the value-only test (no odd-count
  condition) accepts exactly `Acc ∪ {5}`, and `r = 5` fails the slope
  condition. `card_value_only`: 1091.
* `uniform`: if `Acc r` and `x ≡ r (mod 4096)`, then
  `T^[12] (x-1) = T^[12] (3x-1)` and `oddcount₁₂(x-1) = oddcount₁₂(3x-1) + 1`,
  because the 12-step patterns depend only on `x mod 4096` (`shift`).
-/

namespace CollatzConjecture.OddCofactorReturnS12

/-- The 12-step acceptance test at a residue. -/
def Acc (r : ℕ) : Prop :=
  r % 2 = 1 ∧ shortcutStep^[12] (r-1) = shortcutStep^[12] (3*r-1) ∧
    shortcutOddCount 12 (r-1) = shortcutOddCount 12 (3*r-1) + 1

instance (r : ℕ) : Decidable (Acc r) := by unfold Acc; infer_instance

/-- The value-only test. -/
def ValueOnly (r : ℕ) : Prop :=
  r % 2 = 1 ∧ shortcutStep^[12] (r-1) = shortcutStep^[12] (3*r-1)

instance (r : ℕ) : Decidable (ValueOnly r) := by unfold ValueOnly; infer_instance

theorem card_acc : ((Finset.range 4096).filter Acc).card = 1090 := by decide +kernel

theorem card_value_only : ((Finset.range 4096).filter ValueOnly).card = 1091 := by
  decide +kernel

theorem value_only_all :
    (List.range 4096).all (fun r => decide (ValueOnly r) == (decide (Acc r) || r == 5)) = true := by
  decide +kernel

theorem value_only_iff (r : ℕ) (hr : r < 4096) : ValueOnly r ↔ Acc r ∨ r = 5 := by
  have h := List.all_eq_true.mp value_only_all r (List.mem_range.mpr hr)
  by_cases h1 : ValueOnly r <;> by_cases h2 : Acc r <;> by_cases h3 : r = 5 <;>
    simp_all

theorem not_acc_five : ValueOnly 5 ∧ ¬ Acc 5 := by decide +kernel

theorem step_even {a : ℕ} (X : ℕ) (h : Even a) :
    shortcutStep (a + 2*X) = shortcutStep a + X := by
  have h2 : Even (a + 2*X) := h.add (even_two_mul X)
  delta shortcutStep
  rw [if_pos h2, if_pos h]; omega

theorem step_odd {a : ℕ} (X : ℕ) (h : ¬ Even a) :
    shortcutStep (a + 2*X) = shortcutStep a + 3*X := by
  have h2 : ¬ Even (a + 2*X) := by simp [Nat.even_add, h]
  delta shortcutStep
  rw [if_neg h2, if_neg h]; omega

theorem step_shift (k a w : ℕ) :
    shortcutStep (a + 2^(k+1)*w) =
      shortcutStep a + 2^k * (if Even a then w else 3*w) ∧
    (Even (a + 2^(k+1)*w) ↔ Even a) := by
  have e1 : 2^(k+1)*w = 2*(2^k*w) := by ring
  rw [e1]
  refine ⟨?_, by simp [Nat.even_add]⟩
  by_cases ha : Even a
  · simp only [ha, ↓reduceIte]; exact step_even _ ha
  · simp only [ha, ↓reduceIte]; rw [step_odd _ ha]; ring

/-- Shifting by `2^k w` adds `3^(odd count) w` after `k` steps and keeps the
parity pattern. -/
theorem shift (k : ℕ) : ∀ a w : ℕ,
    shortcutStep^[k] (a + 2^k*w) = shortcutStep^[k] a + 3^(shortcutOddCount k a) * w ∧
    shortcutOddCount k (a + 2^k*w) = shortcutOddCount k a := by
  induction k with
  | zero => intro a w; simp [shortcutOddCount]
  | succ k ih =>
    intro a w
    obtain ⟨hs, hp⟩ := step_shift k a w
    simp only [Function.iterate_succ_apply, shortcutOddCount, hs, hp]
    by_cases ha : Even a
    · simp only [ha, ↓reduceIte, add_zero]
      exact ih (shortcutStep a) w
    · simp only [ha, ↓reduceIte]
      obtain ⟨h1, h2⟩ := ih (shortcutStep a) (3*w)
      refine ⟨?_, by rw [h2]⟩
      rw [h1, pow_succ]; ring

theorem uniform {r x : ℕ} (hacc : Acc r) (hx : x % 4096 = r) :
    shortcutStep^[12] (x-1) = shortcutStep^[12] (3*x-1) ∧
      shortcutOddCount 12 (x-1) = shortcutOddCount 12 (3*x-1) + 1 := by
  obtain ⟨hodd, hval, hcnt⟩ := hacc
  have hxq : x = r + 4096*(x/4096) := by omega
  generalize x/4096 = q at hxq
  subst hxq
  have hA : r + 4096*q - 1 = (r-1) + 2^12*q := by omega
  have hB : 3*(r + 4096*q) - 1 = (3*r-1) + 2^12*(3*q) := by omega
  obtain ⟨a1, a2⟩ := shift 12 (r-1) q
  obtain ⟨b1, b2⟩ := shift 12 (3*r-1) (3*q)
  rw [hA, hB, a1, b1, a2, b2, hval, hcnt]
  refine ⟨?_, rfl⟩
  rw [pow_succ]; ring

end CollatzConjecture.OddCofactorReturnS12

/-! ## Part Row314Ray4SelfMeeting -/
/-!
# Ray-4 port: a strict self-meeting progression at clock 123

Spec: part lean-9220a34334af, notes n-23d71f1349, n-38b5c63d85.

For the shortcut map `T`:

* `port`: `T^[31] (R t) = z t` for every `t`, where
  `R t = 14750664850 + 19327352832 t` and `z t = 32853323 + 3^16 t`.
* `word_positions`, `word_constant`: from `z t₀`, the length-92 parity word has
  odd positions `0,12,18,19,30,31,37,48,49,60,63,72,75,79,85,91` (16 odd
  steps). Its constant `c_w` satisfies `2^92 T^[92] x = 3^16 x + c_w`, and
  `c_w ≡ 42297443 = 2^92 · 32853323 (mod 3^16)`.
* `self_meeting`: for `t = t₀ + 2^92 u`,
  `T^[123] (R t) = T^[31] (R (2841801 + 3^16 u))`,
  and `index_lt`: the target index is strictly smaller.
-/

namespace CollatzConjecture.Row314Ray4SelfMeeting

/-- Affine iterate data: `aff k a = (A, M)` with `T^[k] (a + 2^k w) = A + M w`. -/
def aff : ℕ → ℕ → ℕ × ℕ
  | 0, a => (a, 1)
  | k+1, a =>
    if a % 2 = 0 then aff k (a/2)
    else ((aff k ((3*a+1)/2)).1, 3*(aff k ((3*a+1)/2)).2)

theorem step_aff (k a w : ℕ) :
    shortcutStep (a + 2^(k+1)*w) =
      if a % 2 = 0 then a/2 + 2^k*w else (3*a+1)/2 + 2^k*(3*w) := by
  have e1 : 2^(k+1)*w = 2*(2^k*w) := by ring
  have e2 : 2^k*(3*w) = 3*(2^k*w) := by ring
  rw [e1, e2]
  generalize 2^k*w = s
  delta shortcutStep
  simp only [Nat.even_iff]
  split_ifs <;> omega

theorem iter_aff (k : ℕ) : ∀ a w : ℕ,
    shortcutStep^[k] (a + 2^k*w) = (aff k a).1 + (aff k a).2 * w := by
  induction k with
  | zero => intro a w; simp [aff]
  | succ k ih =>
    intro a w
    rw [Function.iterate_succ_apply, step_aff]
    by_cases ha : a % 2 = 0
    · simp only [ha, ↓reduceIte]; rw [ih]; simp [aff, ha]
    · simp only [ha, ↓reduceIte]; rw [ih]; simp [aff, ha]; ring

/-- Odd positions of the length-`k` parity word of `a`. -/
def oddPos : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k+1, i, a => if a % 2 = 0 then oddPos k (i+1) (a/2) else i :: oddPos k (i+1) ((3*a+1)/2)

/-- The ray. -/
def R (t : ℕ) : ℕ := 14750664850 + 19327352832*t
/-- The port line. -/
def z (t : ℕ) : ℕ := 32853323 + 3^16*t
/-- The base parameter of the self-meeting progression. -/
def t₀ : ℕ := 326898783893801382582398858

theorem aff_R : aff 31 14750664850 = (32853323, 3^14) := by decide

theorem port (t : ℕ) : shortcutStep^[31] (R t) = z t := by
  have e : R t = 14750664850 + 2^31*(9*t) := by unfold R; ring
  rw [e, iter_aff, aff_R]; unfold z; ring

theorem aff_z : aff 92 (z t₀) = (32853323 + 3^16*2841801, 3^16) := by decide

theorem word_positions :
    oddPos 92 0 (z t₀) = [0,12,18,19,30,31,37,48,49,60,63,72,75,79,85,91] := by decide

/-- The word constant `c_w = Σ_j 3^(15-j) 2^(p_j)` over the odd positions `p_j`. -/
def cw : ℕ :=
  ((List.range 16).zip [0,12,18,19,30,31,37,48,49,60,63,72,75,79,85,91]).foldl
    (fun s q => s + 3^(15 - q.1) * 2^q.2) 0

theorem word_constant :
    2^92 * (aff 92 (z t₀)).1 = 3^16 * z t₀ + cw ∧ cw % 3^16 = 42297443 ∧
      (2^92 * 32853323) % 3^16 = 42297443 := by
  refine ⟨?_, by decide, by decide⟩
  rw [aff_z]; decide

theorem self_meeting (u : ℕ) :
    shortcutStep^[123] (R (t₀ + 2^92*u)) = shortcutStep^[31] (R (2841801 + 3^16*u)) := by
  rw [show 123 = 92 + 31 from rfl, Function.iterate_add_apply, port, port]
  have e : z (t₀ + 2^92*u) = z t₀ + 2^92*(3^16*u) := by unfold z; ring
  rw [e, iter_aff, aff_z]; unfold z; ring

theorem index_lt (u : ℕ) : 2841801 + 3^16*u < t₀ + 2^92*u := by
  have h : 3^16*u ≤ 2^92*u := Nat.mul_le_mul_right _ (by norm_num)
  unfold t₀; omega

end CollatzConjecture.Row314Ray4SelfMeeting

/-! ## Part Row314PowerWindowTernary -/
namespace CollatzConjecture.Row314PowerWindowTernary

def stepPeriod : ℕ := 11118121133111046

instance primeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem period_valuation {m : ℕ} (hm : m ≠ 0) :
    multiplicity (3 : ℕ) (2 ^ (stepPeriod*m) - 1) = 34 + multiplicity (3 : ℕ) m := by
  let n := 3^33 * m
  have hn : n ≠ 0 := Nat.mul_ne_zero (by positivity) hm
  have h := Nat.multiplicity_pow_sub_pow (p := 3) (x := 4) (y := 1)
    (by decide) (by decide) (by decide) (by decide) hn
  simp only [one_pow] at h
  have hs : multiplicity (3 : ℕ) 3 = 1 := Nat.multiplicity_self (by decide)
  have hnval : multiplicity (3 : ℕ) n = 33 + multiplicity (3 : ℕ) m := by
    have h3 : multiplicity (3 : ℕ) ((3 : ℕ) ^ 33) = 33 := by
      simpa only [hs, mul_one] using (Nat.multiplicity_pow (p:=3) 3 33)
    change multiplicity (3 : ℕ) (3 ^ 33 * m) = _
    trans multiplicity (3 : ℕ) ((3 : ℕ) ^ 33) + multiplicity 3 m
    · exact Nat.multiplicity_mul (by positivity) hm
    · rw [h3]
  have hpow : 2 ^ (stepPeriod*m) = (4:ℕ)^n := by
    unfold n
    rw [show stepPeriod = 2*3^33 by decide, Nat.mul_assoc, pow_mul]
    rfl
  rw [hpow,h,hnval,show (4:ℕ)-1=3 by decide,hs]
  omega

/-- If two phase-one helpers have the fixed affine numerator, their q separation
must carry the indicated additional three-power. The hypothesis is the difference
divisibility obtained from the two literal integrality-and-unit conditions. -/
theorem phase_separation {m s e : ℕ} (hm : m ≠ 0)
    (phase : 3 ^ (e+2) ∣ 2^s * (2 ^ (stepPeriod*m) - 1)) :
    e+2 ≤ 34 + multiplicity (3 : ℕ) m := by
  have cop : Nat.Coprime (3 ^ (e+2)) (2 ^ s) :=
    (show Nat.Coprime 3 2 by decide).pow _ _
  have h := cop.dvd_of_dvd_mul_left phase
  have hp : 1 < (2 : ℕ) ^ (stepPeriod*m) := one_lt_pow₀ (by decide)
    (Nat.mul_ne_zero (by decide) hm)
  have hn : (2:ℕ) ^ (stepPeriod*m) - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp
  have he := (multiplicity_dvd_iff_le hn).1 h
  rwa [period_valuation hm] at he

theorem full_progression_width {e s : ℕ}
    (phase : 3 ^ (e+2) ∣ 2^s * (2 ^ stepPeriod - 1)) : e ≤ 32 := by
  have h := phase_separation (m:=1) (s:=s) (e:=e) (by decide) (by simpa using phase)
  simpa using h

set_option exponentiation.threshold 2048 in
theorem protected_469 : (2 : ℚ)^312 * (2/3)^469 > 2^30 * (2^36/3^18) := by
  norm_num

set_option exponentiation.threshold 2048 in
theorem row224_69 : (2 : ℚ)^78 * (2/3)^69 > 2^30 * (2^36/3^18) := by
  norm_num

set_option exponentiation.threshold 2048 in
theorem ordinary_slope_limit : (178 : ℚ) * (1-2^(-96 : ℤ)) > 2^36/3^18 := by
  norm_num

/-! ### One unit-phase class modulo `3^(e-32)` across the witness progression

The witness is `C(q) = 2^(H + stepPeriod*q)` (with `H = k₀ - 4`). The helper
`(2^s C + b)/3^e` is an integer congruent to `1 mod 9` exactly when
`3^(e+2) ∣ 2^s C + b - 3^e`. -/

/-- The literal unit-phase condition at witness index `q`. -/
def UnitPhase (H s e : ℕ) (b : ℤ) (q : ℕ) : Prop :=
  (3 : ℤ) ^ (e+2) ∣ 2^s * 2^(H + stepPeriod*q) + b - 3^e

theorem phase_diff (H s e : ℕ) (b : ℤ) (q m : ℕ) :
    (2:ℤ)^s * 2^(H + stepPeriod*(q+m)) + b - 3^e
      = (2^s * 2^(H + stepPeriod*q) + b - 3^e)
        + ((2^(s + (H + stepPeriod*q)) * (2^(stepPeriod*m) - 1) : ℕ) : ℤ) := by
  have h1 : 1 ≤ 2^(stepPeriod*m) := Nat.one_le_two_pow
  push_cast [Nat.cast_sub h1]
  rw [mul_add, pow_add, pow_add, pow_add, pow_add]
  ring

/-- Two indices satisfying the unit phase differ by a multiple of `3^(e-32)`. -/
theorem one_class {H s e : ℕ} {b : ℤ} {q q' : ℕ} (hq : q ≤ q')
    (h : UnitPhase H s e b q) (h' : UnitPhase H s e b q') :
    3 ^ (e - 32) ∣ q' - q := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [Nat.add_sub_cancel_left]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact dvd_zero _
  unfold UnitPhase at h h'
  rw [phase_diff] at h'
  have hd := (Int.dvd_add_right h).mp h'
  have hn : 3 ^ (e+2) ∣ 2^(s + (H + stepPeriod*q)) * (2^(stepPeriod*m) - 1) := by
    exact_mod_cast hd
  have := phase_separation hm.ne' hn
  exact pow_dvd_of_le_multiplicity (by omega)

/-- Conversely the class is a full residue class: the condition is periodic. -/
theorem periodic {H s e : ℕ} {b : ℤ} {q m : ℕ} (hdiv : 3 ^ (e - 32) ∣ m)
    (h : UnitPhase H s e b q) : UnitPhase H s e b (q + m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using h
  unfold UnitPhase at h ⊢
  rw [phase_diff]
  refine dvd_add h ?_
  have hle : e - 32 ≤ multiplicity 3 m :=
    (Nat.finiteMultiplicity_iff.mpr ⟨by decide, hm⟩).le_multiplicity_of_pow_dvd hdiv
  have h3 : 3 ^ (e+2) ∣ 2 ^ (stepPeriod*m) - 1 :=
    pow_dvd_of_le_multiplicity (by rw [period_valuation hm.ne']; omega)
  have h4 : 3 ^ (e+2) ∣ 2^(s + (H + stepPeriod*q)) * (2^(stepPeriod*m) - 1) :=
    Dvd.dvd.mul_left h3 _
  exact_mod_cast h4

/-! ### Exact price thresholds for slopes `α ≥ (2/3)^e` -/

set_option exponentiation.threshold 2048 in
/-- Protected price `K·2^312·c` against the original `K·2^30·B`: a cheap template
with slope at least `(2/3)^e` needs `e ≥ 470`. -/
theorem protected_threshold {e : ℕ} {α : ℚ} (hα : (2/3 : ℚ)^e ≤ α)
    (cheap : (2:ℚ)^312 * α ≤ 2^30 * (2^36/3^18)) : 470 ≤ e := by
  by_contra h
  have hp : (2/3 : ℚ)^469 ≤ (2/3)^e :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have := mul_le_mul_of_nonneg_left (hp.trans hα) (by positivity : (0:ℚ) ≤ 2^312)
  linarith [protected_469]

set_option exponentiation.threshold 2048 in
/-- Live row-224 price `K·2^78·c`: a cheap template needs `e ≥ 70`. -/
theorem row224_threshold {e : ℕ} {α : ℚ} (hα : (2/3 : ℚ)^e ≤ α)
    (cheap : (2:ℚ)^78 * α ≤ 2^30 * (2^36/3^18)) : 70 ≤ e := by
  by_contra h
  have hp : (2/3 : ℚ)^69 ≤ (2/3)^e :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have := mul_le_mul_of_nonneg_left (hp.trans hα) (by positivity : (0:ℚ) ≤ 2^78)
  linarith [row224_69]

/-- A cheap protected template acts on one class modulo `3^438`; a cheap live
row-224 template on one class modulo `3^38`. -/
theorem protected_class_width {e : ℕ} (he : 470 ≤ e) : 3 ^ 438 ∣ 3 ^ (e - 32) :=
  pow_dvd_pow 3 (by omega)

theorem row224_class_width {e : ℕ} (he : 70 ≤ e) : 3 ^ 38 ∣ 3 ^ (e - 32) :=
  pow_dvd_pow 3 (by omega)

set_option exponentiation.threshold 2048 in
/-- Ordinary fee: with `c ≥ α(C-(3/2)^e)`, `e ≤ 32`, `C ≥ 2^128` and `c` below
`2^36 C/3^18`, the helper slope is below `178`. -/
theorem ordinary_alpha {e : ℕ} {α C c : ℚ} (hα : 0 ≤ α) (he : e ≤ 32)
    (hC : 2^128 ≤ C) (hc : α * (C - (3/2)^e) ≤ c) (hcB : c < 2^36 * C / 3^18) :
    α < 178 := by
  have h1 : (3/2 : ℚ)^e ≤ (3/2)^32 := pow_le_pow_right₀ (by norm_num) he
  have h2 : (3/2 : ℚ)^32 * 2^96 ≤ 2^128 := by norm_num
  have hCpos : (0:ℚ) < C := lt_of_lt_of_le (by positivity) hC
  have h3 : C * (1 - 1/2^96) ≤ C - (3/2)^e := by
    have : (3/2 : ℚ)^e ≤ C / 2^96 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    linarith [show C * (1 - 1/2^96) = C - C/2^96 by ring]
  have h4 : α * (C * (1 - 1/2^96)) ≤ c := le_trans (mul_le_mul_of_nonneg_left h3 hα) hc
  by_contra hcon
  push Not at hcon
  have h5 : 178 * (C * (1 - 1/2^96)) ≤ α * (C * (1 - 1/2^96)) :=
    mul_le_mul_of_nonneg_right hcon (by positivity)
  have h6 : (2:ℚ)^36 / 3^18 < 178 * (1 - 1/2^96) := by norm_num
  have h7 := mul_lt_mul_of_pos_right h6 hCpos
  have e1 : (2:ℚ)^36 / 3^18 * C = 2^36 * C / 3^18 := by ring
  have e2 : 178 * (1 - 1/2^96) * C = 178 * (C * (1 - 1/(2:ℚ)^96)) := by ring
  linarith

#print axioms period_valuation
#print axioms phase_separation
#print axioms full_progression_width
#print axioms protected_469
#print axioms row224_69
#print axioms ordinary_slope_limit
#print axioms one_class
#print axioms periodic
#print axioms protected_threshold
#print axioms row224_threshold
#print axioms ordinary_alpha

end CollatzConjecture.Row314PowerWindowTernary
