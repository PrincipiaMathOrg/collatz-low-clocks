import Collatz.Ledger.MixedResiduesMore
import Collatz.Ledger.TriplingRevisedRank
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq

/-!
# Forward stopping-time lower bounds on the even 3n+5 rows

The physical rows and five signed phases are from Findings n-52a751ec0d,
with the stride correction n-6a6746f1f0. The cycle invariant uses the
minimum multiplier from each phase, represented over the denominator 1024.
-/

namespace CollatzConjecture.EvenThreePlusFiveStopping

open Function

private inductive Phase
  | neg1
  | neg7
  | neg10
  | neg5
  | neg17
  | neg25
  | neg37
  | neg55
  | neg82
  | neg41
  | neg61
  | neg91
  | neg136
  | neg68
  | neg34

private def Phase.offset : Phase → ℕ
  | .neg1 => 1
  | .neg7 => 7
  | .neg10 => 10
  | .neg5 => 5
  | .neg17 => 17
  | .neg25 => 25
  | .neg37 => 37
  | .neg55 => 55
  | .neg82 => 82
  | .neg41 => 41
  | .neg61 => 61
  | .neg91 => 91
  | .neg136 => 136
  | .neg68 => 68
  | .neg34 => 34

private def Phase.next : Phase → Phase
  | .neg1 => .neg1
  | .neg7 => .neg10
  | .neg10 => .neg5
  | .neg5 => .neg7
  | .neg17 => .neg25
  | .neg25 => .neg37
  | .neg37 => .neg55
  | .neg55 => .neg82
  | .neg82 => .neg41
  | .neg41 => .neg61
  | .neg61 => .neg91
  | .neg91 => .neg136
  | .neg136 => .neg68
  | .neg68 => .neg34
  | .neg34 => .neg17

private def Phase.rate : Phase → ℕ
  | .neg1 => 1024
  | .neg7 => 768
  | .neg10 => 512
  | .neg5 => 1024
  | .neg17 => 1024
  | .neg25 => 729
  | .neg37 => 486
  | .neg55 => 324
  | .neg82 => 216
  | .neg41 => 432
  | .neg61 => 288
  | .neg91 => 192
  | .neg136 => 128
  | .neg68 => 256
  | .neg34 => 512

private def Phase.factor (p : Phase) : ℕ := if Even p.offset then 1 else 3

private def Phase.expensive (p : Phase) (B U : ℕ) : Prop :=
  1024 * B < 4 * p.rate * U

private theorem Phase.rate_le (p : Phase) : p.rate ≤ 1024 := by
  cases p <;> decide

private theorem Phase.offset_le (p : Phase) : p.offset ≤ 136 := by
  cases p <;> decide

private theorem Phase.above (p : Phase) (B U : ℕ) (price : p.expensive B U) :
    B < 4 * U := by
  have cap := Nat.mul_le_mul_right U (Nat.mul_le_mul_left 4 p.rate_le)
  have scaled : 1024 * B < 1024 * (4 * U) := price.trans_le (by
    convert cap using 1
    ring)
  exact Nat.lt_of_mul_lt_mul_left scaled

private theorem Phase.next_expensive (p : Phase) (B a : ℕ)
    (price : p.expensive B (2 * a)) : p.next.expensive B (p.factor * a) := by
  cases p <;> norm_num [Phase.expensive, Phase.next, Phase.factor, Phase.rate,
    Phase.offset, Nat.even_iff, Nat.mul_assoc] at * <;> omega

private theorem Phase.discrete (p : Phase) :
    (p.offset % 2 = 0 ∧ p.factor = 1 ∧ p.offset = 2 * p.next.offset) ∨
      (p.offset % 2 = 1 ∧ p.factor = 3 ∧ 3 * p.offset = 2 * p.next.offset + 1) := by
  cases p <;> decide

private theorem Phase.step (p : Phase) (B a : ℕ) (big : 4000 < B)
    (price : p.expensive B (2 * a)) :
    shortcutStep (2 * a - p.offset) = p.factor * a - p.next.offset := by
  have lower := p.above B _ price
  have small := p.offset_le
  rcases p.discrete with ⟨parity, factor, rel⟩ | ⟨parity, factor, rel⟩
  · have even : Even (2 * a - p.offset) := Nat.even_iff.mpr (by omega)
    rw [shortcutStep, ite_eq_left even, factor, one_mul]
    omega
  · have odd : ¬ Even (2 * a - p.offset) := by rw [Nat.even_iff]; omega
    rw [shortcutStep, ite_eq_right odd, factor]
    omega

private theorem Phase.through_precision (p : Phase) (B H a : ℕ) (big : 4000 < B)
    (price : p.expensive B (2 ^ H * a)) (i : ℕ) (hi : i ≤ H) :
    B < 4 * shortcutStep^[i] (2 ^ H * a - p.offset) + 544 := by
  induction H generalizing p a i with
  | zero =>
    have : i = 0 := by omega
    subst i
    have lower := p.above B _ price
    have offset := p.offset_le
    change B < 4 * (2 ^ 0 * a - p.offset) + 544
    omega
  | succ H ih =>
    cases i with
    | zero =>
      have lower := p.above B _ price
      have offset := p.offset_le
      change B < 4 * (2 ^ (H + 1) * a - p.offset) + 544
      omega
    | succ i =>
      have shift : 2 ^ (H + 1) * a = 2 * (2 ^ H * a) := by rw [pow_succ]; ring
      rw [shift] at price
      have assoc : p.factor * (2 ^ H * a) = 2 ^ H * (p.factor * a) := by ring
      rw [iterate_succ_apply, shift, p.step B _ big price, assoc]
      have update := p.next_expensive B _ price
      rw [assoc] at update
      exact ih p.next (p.factor * a) update i (by omega)

private theorem half (n : ℕ) : n ≤ 2 * shortcutStep n := by
  simp only [shortcutStep, Nat.even_iff]
  split <;> omega

private theorem half_iterate (j n : ℕ) : n ≤ 2 ^ j * shortcutStep^[j] n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', pow_succ, Nat.mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (half _))

/-- The five physical row-and-cycle choices in the even sector. -/
inductive Point
  | nSeven | qOne | oOne | oSeventeen | oTwentyFive

private inductive Row where
  | n | q | o

private def Point.row : Point → Row
  | .nSeven => .n
  | .qOne => .q
  | .oOne | .oSeventeen | .oTwentyFive => .o

private def Point.phase : Point → Phase
  | .nSeven => .neg7
  | .qOne | .oOne => .neg1
  | .oSeventeen => .neg17
  | .oTwentyFive => .neg25

private def Row.baseIntercept : Row → ℕ
  | .n => 3467068111997395134219712531
  | .q => 5584593033329071143417182227
  | .o => 2320075446276070629237749779

private def Row.baseStride : Row → ℕ
  | .n => 2 ^ 71 * 3 ^ 14
  | .q => 2 ^ 71 * 3 ^ 14
  | .o => 2 ^ 69 * 3 ^ 14

private def Row.upperIntercept : Row → ℕ
  | .n => 2891997311067609405926905739
  | .q => 1552765190844983739674169041
  | .o => 2580336559252621231777939985

private def Row.upperPower : Row → ℕ
  | .n => 58
  | .q => 57
  | .o => 57

/-- The translated parent of the original ranked induction. -/
def Point.parent (p : Point) (t : ℕ) : ℕ :=
  p.row.baseIntercept + p.row.baseStride * t

/-- The initial value 3n+5 after substituting the physical even row. -/
def Point.upper (p : Point) (t : ℕ) : ℕ :=
  p.row.upperIntercept + 2 * 3 ^ p.row.upperPower * t

/-- The magnitude of the negative signed phase. -/
def Point.offset (p : Point) : ℕ := p.phase.offset

private theorem Point.parent_large (p : Point) (t : ℕ) : 4000 < p.parent t :=
  (show 4000 < p.row.baseIntercept by cases p <;> decide +kernel).trans_le (Nat.le_add_right _ _)

private theorem affine_mod {a d m : ℕ} (zero : d % m = 0) (t : ℕ) :
    (a + d * t) % m = a % m := by
  have stride : (d * t) % m = 0 := by rw [Nat.mul_mod, zero, zero_mul, Nat.zero_mod]
  rw [Nat.add_mod, stride, add_zero, Nat.mod_mod]

/-- Each physical parent has its numerical size as its original rank. -/
theorem light_parent (p : Point) (t : ℕ) {W : ℕ → ℕ}
    (compatible : TriplingRaisedWeightCompatible W) : W (p.parent t) = p.parent t := by
  let B := p.parent t
  have bin : B % 1099511627776 = 271484352531 :=
    (affine_mod (by cases p <;> decide +kernel) t).trans
      (by cases p <;> decide +kernel)
  have ter : B % 4782969 = 4782934 :=
    (affine_mod (by cases p <;> decide +kernel) t).trans
      (by cases p <;> decide +kernel)
  have residue (m : ℕ) (factor : m ∣ 1099511627776) : B % m = 271484352531 % m := by
    rw [← Nat.mod_mod_of_dvd B factor, bin]
  have bin4 : B % 4 = 3 := residue 4 (by decide)
  have bin16 : B % 16 = 3 := residue 16 (by decide)
  have bin8192 : B % 8192 = 6163 := residue 8192 (by decide)
  have bin262144 : B % 262144 = 161811 := residue 262144 (by decide)
  have base : extendedTriplingWeight B = B := by
    simp [extendedTriplingWeight, bin, ter, bin16, bin8192]
  have lower := compatible.1 B
  rw [base] at lower
  exact le_antisymm (compatible.2.2 B base (Or.inl (by rw [bin4]; decide))
    (by rw [bin262144]; decide)) lower

private theorem Point.initial_price (p : Point) (t : ℕ) :
    p.phase.expensive (p.parent t) (p.upper t + p.offset) := by
  have intercept : 1024 * p.row.baseIntercept <
      4 * p.phase.rate * (p.row.upperIntercept + p.offset) := by
    cases p <;> decide +kernel
  have stride : 1024 * p.row.baseStride ≤ 4 * p.phase.rate * (2 * 3 ^ p.row.upperPower) := by
    cases p <;> decide +kernel
  have total := Nat.add_lt_add_of_lt_of_le intercept (Nat.mul_le_mul_right t stride)
  dsimp [Phase.expensive, Point.parent, Point.upper]
  convert total using 1 <;> ring

/-- The interval at the original price is missed through three steps past
the binary precision of the signed comparison. -/
theorem misses_interval (p : Point) (t H i : ℕ) {W : ℕ → ℕ}
    (compatible : TriplingRaisedWeightCompatible W)
    (divides : 2 ^ H ∣ p.upper t + p.offset) (hi : i ≤ H + 3) :
    W (p.parent t) < 38 * shortcutStep^[i] (p.upper t) := by
  let B := p.parent t
  let y := p.upper t
  obtain ⟨a, ha⟩ := divides
  have start : y = 2 ^ H * a - p.phase.offset := by
    change y + p.phase.offset = 2 ^ H * a at ha
    omega
  have price := p.initial_price t
  rw [ha] at price
  let j := min i H
  have hJ : j ≤ H := Nat.min_le_right _ _
  have jle : j ≤ i := Nat.min_le_left _ _
  have tail : i - j ≤ 3 := by dsimp [j]; omega
  have large := p.parent_large t
  have lower := p.phase.through_precision B H a large price j hJ
  rw [← start] at lower
  have rest := half_iterate (i - j) (shortcutStep^[j] y)
  have sum : i - j + j = i := by omega
  rw [← iterate_add_apply, sum] at rest
  have powBound : (2 : ℕ) ^ (i - j) ≤ 8 := Nat.pow_le_pow_right (by decide) tail
  have bound := rest.trans (Nat.mul_le_mul_right (shortcutStep^[i] y) powBound)
  rw [light_parent p t compatible]
  change B < 38 * shortcutStep^[i] y
  omega

private theorem odd_stride_exact (d e H M : ℕ) (positive : 1 ≤ H) :
    ∃ t ≥ M, (2 * (d + 3 ^ e * t)) % 2 ^ (H + 1) = 2 ^ H := by
  let modulus := (2 : ℕ) ^ H
  let halfTarget := (2 : ℕ) ^ (H - 1)
  let target := halfTarget + modulus - (d % modulus)
  have modPos : 0 < modulus := by dsimp [modulus]; positivity
  have coprime : Nat.Coprime (3 ^ e) modulus :=
    Nat.coprime_pow_primes _ _ (by decide) (by decide) (by decide)
  obtain ⟨t0, -, solution⟩ := Nat.exists_mul_mod_eq_of_coprime target coprime modPos.ne'
  let t := t0 + modulus * M
  have tLarge : M ≤ t := (Nat.le_mul_of_pos_left M modPos).trans (Nat.le_add_left _ _)
  have tMod : t ≡ t0 [MOD modulus] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have eval : 3 ^ e * t ≡ target [MOD modulus] :=
    (tMod.mul_left _).trans (show 3 ^ e * t0 ≡ target [MOD modulus] from solution)
  have reduced : d + 3 ^ e * t ≡ halfTarget [MOD modulus] := by
    have congruence := (Nat.mod_modEq d modulus).symm.add eval
    have dd := Nat.mod_lt d modPos
    have targetSum : d % modulus + target = halfTarget + modulus := by
      unfold target
      rw [Nat.add_comm, Nat.sub_add_cancel (dd.le.trans (Nat.le_add_left _ _))]
    rw [targetSum] at congruence
    exact congruence.trans (Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl)
  have scaled := reduced.mul_left' 2
  have halfEq : 2 * halfTarget = (2 : ℕ) ^ H := by
    dsimp [halfTarget]
    conv_rhs => rw [show H = (H - 1) + 1 by omega, pow_succ]
    ring
  have modEq : 2 * modulus = (2 : ℕ) ^ (H + 1) := by dsimp [modulus]; rw [pow_succ]; ring
  rw [halfEq, modEq] at scaled
  have lt : (2 : ℕ) ^ H < 2 ^ (H + 1) := by
    have p : 0 < (2 : ℕ) ^ H := by positivity
    rw [pow_succ]
    omega
  exact ⟨t, tLarge, (show _ % _ = _ % _ from scaled).trans (Nat.mod_eq_of_lt lt)⟩

/-- Every exact depth is realized by arbitrarily large physical inputs. -/
theorem exact_depth (p : Point) (H M : ℕ) (positive : 1 ≤ H) :
    ∃ t ≥ M, (p.upper t + p.offset) % 2 ^ (H + 1) = 2 ^ H := by
  have intercept : p.row.upperIntercept + p.offset =
      2 * ((p.row.upperIntercept + p.offset) / 2) := by
    cases p <;> decide +kernel
  obtain ⟨t, large, eq⟩ :=
    odd_stride_exact ((p.row.upperIntercept + p.offset) / 2) p.row.upperPower H M positive
  refine ⟨t, large, ?_⟩
  have expansion : p.upper t + p.offset =
      2 * ((p.row.upperIntercept + p.offset) / 2 + 3 ^ p.row.upperPower * t) := by
    unfold Point.upper
    calc
      _ = (p.row.upperIntercept + p.offset) + 2 * (3 ^ p.row.upperPower * t) := by ring
      _ = 2 * ((p.row.upperIntercept + p.offset) / 2) + 2 * (3 ^ p.row.upperPower * t) :=
        congrArg (fun n => n + 2 * (3 ^ p.row.upperPower * t)) intercept
      _ = _ := by rw [Nat.mul_add]
  rw [expansion]
  exact eq

end CollatzConjecture.EvenThreePlusFiveStopping

#print axioms CollatzConjecture.EvenThreePlusFiveStopping.light_parent
#print axioms CollatzConjecture.EvenThreePlusFiveStopping.misses_interval
#print axioms CollatzConjecture.EvenThreePlusFiveStopping.exact_depth
