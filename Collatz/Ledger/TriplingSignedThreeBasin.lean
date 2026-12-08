import Collatz.Ledger.TriplingShallowAdaptive

namespace CollatzConjecture

open Function

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 600

/-- A positive lift of the negative reference `-offset`. -/
structure TriplingSignedLift where
  offset : ℕ
  twos : ℕ
  threes : ℕ

namespace TriplingSignedLift

def stride (a : TriplingSignedLift) : ℕ := 2 ^ a.twos * 3 ^ a.threes

def value (a : TriplingSignedLift) (t : ℕ) : ℕ := a.stride * t - a.offset

def upper (a : TriplingSignedLift) : TriplingSignedLift :=
  ⟨9 * a.offset + 1, a.twos, a.threes + 2⟩

private theorem linear (a : TriplingSignedLift) (h : a.offset ≤ a.stride) (k : ℕ) :
    a.value (k + 1) = a.value 1 + a.stride * k := by
  unfold value
  rw [Nat.mul_succ, Nat.mul_one]
  omega

theorem upper_value (a : TriplingSignedLift) (t : ℕ) :
    a.upper.value t = 9 * a.value t - 1 := by
  have hstride : a.upper.stride = 9 * a.stride := by simp only [stride, upper, pow_add]; ring
  unfold value
  rw [hstride, mul_assoc, Nat.mul_sub]
  simp only [upper]
  omega

end TriplingSignedLift

/-- The smallest positive lift by a multiple of two to the clock length
certifies the entire signed word, including its odd count. -/
abbrev TriplingSignedClock (a z clock odds : ℕ) : Prop :=
  let k := a / 2 ^ clock + 1
  z ≤ 3 ^ odds * k ∧
    shortcutStep^[clock] (2 ^ clock * k - a) = 3 ^ odds * k - z ∧
    shortcutSlope clock (2 ^ clock * k - a) = 3 ^ odds

/-- Replay a signed word at any positive lift with sufficient binary precision. -/
theorem triplingSignedClock_replay {a z clock odds w : ℕ} (h : TriplingSignedClock a z clock odds)
    (hw : a < 2 ^ clock * w) :
    shortcutStep^[clock] (2 ^ clock * w - a) = 3 ^ odds * w - z := by
  let k := a / 2 ^ clock + 1
  have ha : a ≤ 2 ^ clock * k := by
    have hp : 0 < (2 : ℕ) ^ clock := by positivity
    have hm := Nat.mod_lt a hp
    have hs := Nat.mod_add_div a (2 ^ clock)
    dsimp only [k]
    rw [Nat.mul_succ]
    omega
  have hk : k ≤ w := by
    have hp : 0 < (2 : ℕ) ^ clock := by positivity
    have hd : a / 2 ^ clock < w := (Nat.div_lt_iff_lt_mul hp).mpr (by rwa [mul_comm])
    exact hd
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨hz, hstep, hcount⟩ := h
  change z ≤ 3 ^ odds * k at hz
  change shortcutStep^[clock] (2 ^ clock * k - a) = 3 ^ odds * k - z at hstep
  change shortcutSlope clock (2 ^ clock * k - a) = 3 ^ odds at hcount
  rw [hr, mul_add, show 2 ^ clock * k + 2 ^ clock * r - a =
    (2 ^ clock * k - a) + 2 ^ clock * r by omega, shortcutIterate_add_pow, hstep, hcount]
  rw [Nat.mul_add (3 ^ odds) k r]
  omega

/-- A signed landing records the binary and ternary precision after the
certified clock. It applies to every positive cofactor of the lift. -/
abbrev TriplingSignedLanding (a z : TriplingSignedLift) (clock odds : ℕ) : Prop :=
  a.offset < a.stride ∧ a.twos = clock + z.twos ∧ z.threes = a.threes + odds ∧
    TriplingSignedClock a.offset z.offset clock odds

theorem triplingSignedLanding_replay {a z : TriplingSignedLift} {clock odds t : ℕ}
    (h : TriplingSignedLanding a z clock odds) (ht : 0 < t) :
    shortcutStep^[clock] (a.value t) = z.value t := by
  obtain ⟨ha, hbin, hter, htrace⟩ := h
  let w := 2 ^ z.twos * 3 ^ a.threes * t
  have hstart : a.stride * t = 2 ^ clock * w := by
    simp only [TriplingSignedLift.stride, hbin, pow_add, w]
    ring
  have hfinish : z.stride * t = 3 ^ odds * w := by
    simp only [TriplingSignedLift.stride, hter, pow_add, w]
    ring
  rw [TriplingSignedLift.value, TriplingSignedLift.value, hstart, hfinish]
  apply triplingSignedClock_replay htrace
  exact hstart ▸ ha.trans_le (Nat.le_mul_of_pos_right _ ht)

/-- A paid lift is admissible and cheaper at every positive cofactor. -/
def TriplingSignedBudget (W : ℕ → ℕ) (b c : TriplingSignedLift) : Prop :=
  ∀ t : ℕ, 0 < t → 0 < c.value t ∧ c.value t % 9 = 1 ∧ W (c.value t) < W (b.value t)

/-- A common signed landing gives a free edge. A paid edge uses the
inductive comparison at a strictly cheaper admissible lift. -/
inductive TriplingSignedPath (W : ℕ → ℕ) (b : TriplingSignedLift) :
    TriplingSignedLift → TriplingSignedLift → Prop
  | merge {x y z : TriplingSignedLift} {cl ol cr or : ℕ}
      (hx : TriplingSignedLanding x z cl ol) (hy : TriplingSignedLanding y z cr or) :
      TriplingSignedPath W b x y
  | pay {c : TriplingSignedLift} (hc : TriplingSignedBudget W b c) :
      TriplingSignedPath W b c c.upper
  | flip {x y : TriplingSignedLift} (h : TriplingSignedPath W b x y) :
      TriplingSignedPath W b y x
  | join {x y z : TriplingSignedLift} (h₁ : TriplingSignedPath W b x y)
      (h₂ : TriplingSignedPath W b y z) : TriplingSignedPath W b x z

private theorem triplingSignedPath_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} {b x y : TriplingSignedLift} {t : ℕ} (ht : 0 < t)
    (hbelow : TriplingAgreementBelowWith W P (b.value t)) (h : TriplingSignedPath W b x y) :
    P (x.value t) ↔ P (y.value t) := by
  have label (n a : ℕ) : P a ↔ P (shortcutStep^[n] a) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  induction h with
  | @merge a c z cl ol cr or hx hy =>
    have h₁ := label cl (a.value t)
    have h₂ := label cr (c.value t)
    rw [triplingSignedLanding_replay hx ht] at h₁
    rw [triplingSignedLanding_replay hy ht] at h₂
    exact h₁.trans h₂.symm
  | pay hc =>
    obtain ⟨hpos, hmod, hcost⟩ := hc t ht
    rw [TriplingSignedLift.upper_value]
    exact hbelow _ hpos hmod hcost
  | flip _ ih => exact ih.symm
  | join _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Conditional descent along an arbitrary signed lift path with verified
clocks, matching landings and uniformly justified cheaper comparisons. -/
theorem triplingAgreement_of_signedLiftPath {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} {b : TriplingSignedLift} {t : ℕ} (ht : 0 < t)
    (hpath : TriplingSignedPath W b b b.upper)
    (hbelow : TriplingAgreementBelowWith W P (b.value t)) :
    P (b.value t) ↔ P (9 * b.value t - 1) := by
  rw [← TriplingSignedLift.upper_value]
  exact triplingSignedPath_label hp ht hbelow hpath

private theorem shortEqual_avoid {x m d r : ℕ} (hdiv : d ∣ m) (h : x % d ≠ r % d) :
    x % m ≠ r := by
  intro he
  apply h
  rw [← Nat.mod_mod_of_dvd x hdiv, he]

private theorem shortEqual_protected {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {x : ℕ}
    (hb : x % 32 = 2 ∨ x % 32 = 6) (ht : x % 81 = 19 ∨ x % 81 = 55) : W x ≤ x := by
  have hmod (m r : ℕ) (hm : 32 ∣ m) (h₂ : r % 32 ≠ 2) (h₆ : r % 32 ≠ 6) :
      x % m ≠ r := by
    apply shortEqual_avoid hm
    rcases hb with h | h <;> omega
  have h16 : x % 16 ≠ 1 := by
    rw [← Nat.mod_mod_of_dvd x (by decide : 16 ∣ 32)]
    rcases hb with h | h <;> rw [h] <;> decide
  have h1 : x % 4782969 ≠ 1 := by
    apply shortEqual_avoid (by decide : 81 ∣ 4782969)
    rcases ht with h | h <;> rw [h] <;> decide
  have h17 : x % 4782969 ≠ 4782952 := by
    apply shortEqual_avoid (by decide : 81 ∣ 4782969)
    rcases ht with h | h <;> rw [h] <;> decide
  apply hw.2.2 x
  · simp only [extendedTriplingWeight, h16, h1, h17,
      hmod 8192 2031 (by decide) (by decide) (by decide),
      hmod 1099511627776 1099511627759 (by decide) (by decide) (by decide),
      hmod 1099511627776 1099511627768 (by decide) (by decide) (by decide),
      hmod 1099511627776 1099511627775 (by decide) (by decide) (by decide),
      hmod 1099511627776 0 (by decide) (by decide) (by decide), ite_false, one_mul]
  · left
    rw [← Nat.mod_mod_of_dvd x (by decide : 4 ∣ 32)]
    rcases hb with h | h <;> rw [h] <;> decide
  · exact hmod 262144 194543 (by decide) (by decide) (by decide)

private abbrev ShortEqualProtectedPrice (b c : TriplingSignedLift) : Prop :=
  b.offset ≤ b.stride ∧ 0 < c.value 1 ∧ c.value 1 < b.value 1 ∧ c.stride ≤ b.stride ∧
    c.stride % 32 = 0 ∧ c.stride % 81 = 0 ∧
    (c.value 1 % 32 = 2 ∨ c.value 1 % 32 = 6) ∧ (c.value 1 % 81 = 19 ∨ c.value 1 % 81 = 55)

private theorem shortEqual_budget {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {b c : TriplingSignedLift} (h : ShortEqualProtectedPrice b c) : TriplingSignedBudget W b c := by
  obtain ⟨hb, hpos, hfirst, hslope, hs₃₂, hs₈₁, hr₃₂, hr₈₁⟩ := h
  have hc : c.offset ≤ c.stride := by
    have h : 0 < c.stride - c.offset := by simpa only [TriplingSignedLift.value, Nat.mul_one] using hpos
    omega
  intro t ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hceq := c.linear hc k
  have hbeq := b.linear hb k
  have hresidue (m : ℕ) (hm : c.stride % m = 0) :
      c.value (k + 1) % m = c.value 1 % m := by
    rw [hceq, Nat.add_mod, Nat.mul_mod, hm, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
  have ht₃₂ : c.value (k + 1) % 32 = 2 ∨ c.value (k + 1) % 32 = 6 := by
    rwa [hresidue 32 hs₃₂]
  have ht₈₁ : c.value (k + 1) % 81 = 19 ∨ c.value (k + 1) % 81 = 55 := by
    rwa [hresidue 81 hs₈₁]
  refine ⟨by rw [hceq]; omega, ?_, ?_⟩
  · rw [← Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 81)]
    rcases ht₈₁ with he | he <;> rw [he]
  · apply (shortEqual_protected hw ht₃₂ ht₈₁).trans_lt
    apply lt_of_lt_of_le _ ((extendedTriplingWeight_ge _).trans (hw.1 _))
    rw [hceq, hbeq]
    exact Nat.add_lt_add_of_lt_of_le hfirst (Nat.mul_le_mul_right k hslope)
/-- Signed shifts store gains and losses separately, so the size comparison
uses only natural powers and an exact numerator and denominator. -/
structure TriplingSignedShift where
  twoGain : ℕ
  twoLoss : ℕ
  threeGain : ℕ
  threeLoss : ℕ

namespace TriplingSignedShift

def numerator (s : TriplingSignedShift) : ℕ := 2 ^ s.twoGain * 3 ^ s.threeGain

def denominator (s : TriplingSignedShift) : ℕ := 2 ^ s.twoLoss * 3 ^ s.threeLoss

def phaseOffset (s : TriplingSignedShift) (K L : ℕ) : ℤ :=
  (K : ℤ) * ((s.twoGain : ℤ) - s.twoLoss) + (L : ℤ) * ((s.threeGain : ℤ) - s.threeLoss)

def helper (s : TriplingSignedShift) (a H P : ℕ) : TriplingSignedLift :=
  ⟨a, H + s.twoGain - s.twoLoss, P + s.threeGain - s.threeLoss⟩

end TriplingSignedShift

private theorem signedShift_growth {x y : ℕ} (hxy : x < y) (n : ℕ) :
    (x + n) * x ^ n ≤ y ^ (n + 1) := by
  induction n with
  | zero => simpa using hxy.le
  | succ n ih =>
    have hstep : (x + (n + 1)) * x + n = (x + n) * (x + 1) := by ring
    have hm : (x + (n + 1)) * x ≤ (x + n) * y := calc
      _ ≤ (x + (n + 1)) * x + n := Nat.le_add_right _ _
      _ = (x + n) * (x + 1) := hstep
      _ ≤ _ := Nat.mul_le_mul_left _ (show x + 1 ≤ y from hxy)
    calc
      _ = ((x + (n + 1)) * x) * x ^ n := by rw [pow_succ']; ring
      _ ≤ ((x + n) * y) * x ^ n := Nat.mul_le_mul_right _ hm
      _ = ((x + n) * x ^ n) * y := by ring
      _ ≤ y ^ (n + 1) * y := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ y (n + 1)).symm

private theorem signedShift_eventualContraction {x y : ℕ} (hx : 0 < x) (hxy : x < y) (C : ℕ) :
    ∃ n : ℕ, C * x ^ n < y ^ n := by
  let m := C * x
  refine ⟨m + 1, ?_⟩
  rw [pow_succ']
  calc
    _ = (C * x) * x ^ m := by ring
    _ < (x + m) * x ^ m := by
      apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
      dsimp only [m]
      omega
    _ ≤ _ := signedShift_growth hxy m

/-- Every representable signed phase offset has a realization whose exact
slope costs less than half the target even with the full weight cap. -/
theorem triplingSignedShift_exists {K L : ℕ} (hcycle : (2 : ℕ) ^ L < 3 ^ K)
    (A B : ℤ) :
    ∃ s : TriplingSignedShift, s.phaseOffset K L = (K : ℤ) * A + (L : ℤ) * B ∧
      2097152 * s.numerator < s.denominator := by
  let a : TriplingSignedShift := ⟨A.toNat, (-A).toNat, B.toNat, (-B).toNat⟩
  have hA : (a.twoGain : ℤ) - a.twoLoss = A := by dsimp only [a]; omega
  have hB : (a.threeGain : ℤ) - a.threeLoss = B := by dsimp only [a]; omega
  obtain ⟨n, hn⟩ := signedShift_eventualContraction (by positivity) hcycle (2097152 * a.numerator)
  let s : TriplingSignedShift := ⟨a.twoGain + L * n, a.twoLoss, a.threeGain, a.threeLoss + K * n⟩
  refine ⟨s, ?_, ?_⟩
  · simp only [TriplingSignedShift.phaseOffset, s]
    push_cast
    linear_combination (K : ℤ) * hA + (L : ℤ) * hB
  · calc
      _ = (2097152 * a.numerator) * ((2 : ℕ) ^ L) ^ n := by
        simp only [TriplingSignedShift.numerator, s, pow_add, pow_mul]
        ring
      _ < ((3 : ℕ) ^ K) ^ n := hn
      _ ≤ s.denominator := by
        simp only [TriplingSignedShift.denominator, s, pow_add, pow_mul]
        rw [← mul_assoc]
        exact Nat.le_mul_of_pos_left _ (by positivity)

private theorem signedShift_helperPrecision (s : TriplingSignedShift) (a H P : ℕ)
    (hh : s.twoLoss ≤ H) (hp : s.threeLoss ≤ P) :
    (s.helper a H P).twos + s.twoLoss = H + s.twoGain ∧
    (s.helper a H P).threes + s.threeLoss = P + s.threeGain := by
  dsimp only [TriplingSignedShift.helper]
  omega

theorem triplingSignedShift_index (s : TriplingSignedShift) (a H P K L : ℕ)
    (hh : s.twoLoss ≤ H) (hp : s.threeLoss ≤ P) :
    ((K * (s.helper a H P).twos + L * (s.helper a H P).threes : ℕ) : ℤ) =
      ((K * H + L * P : ℕ) : ℤ) + s.phaseOffset K L := by
  obtain ⟨h₂, h₃⟩ := signedShift_helperPrecision s a H P hh hp
  have h₂' : ((s.helper a H P).twos : ℤ) + s.twoLoss = (H : ℤ) + s.twoGain := by exact_mod_cast h₂
  have h₃' : ((s.helper a H P).threes : ℤ) + s.threeLoss = (P : ℤ) + s.threeGain := by exact_mod_cast h₃
  unfold TriplingSignedShift.phaseOffset
  push_cast
  linear_combination (K : ℤ) * h₂' + (L : ℤ) * h₃'

/-- From exact slope contraction and a fixed admissible helper reference,
every sufficiently precise positive lift is a paid comparison. -/
theorem triplingSignedBudget_of_contractedShift {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (s : TriplingSignedShift) (hsmall : 2097152 * s.numerator < s.denominator)
    {a c H P : ℕ} (hadm : c % 9 = 8)
    (hh : 2 * a + c + s.twoLoss ≤ H) (hp : 2 + s.threeLoss ≤ P) :
    TriplingSignedBudget W ⟨a, H, P⟩ (s.helper c H P) := by
  let source : TriplingSignedLift := ⟨a, H, P⟩
  let helper := s.helper c H P
  obtain ⟨h₂, h₃⟩ := signedShift_helperPrecision s c H P (by omega) (by omega)
  change helper.twos + s.twoLoss = H + s.twoGain at h₂
  change helper.threes + s.threeLoss = P + s.threeGain at h₃
  have htwos : (2 : ℕ) ^ s.twoLoss * 2 ^ helper.twos = 2 ^ s.twoGain * 2 ^ H := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hthrees : (3 : ℕ) ^ s.threeLoss * 3 ^ helper.threes = 3 ^ s.threeGain * 3 ^ P := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  have hexact : s.denominator * helper.stride = s.numerator * source.stride := by
    simp only [TriplingSignedShift.denominator, TriplingSignedShift.numerator, TriplingSignedLift.stride, source]
    calc
      _ = (2 ^ s.twoLoss * 2 ^ helper.twos) * (3 ^ s.threeLoss * 3 ^ helper.threes) := by ring
      _ = _ := by rw [htwos, hthrees]; ring
  have hstrict : 2097152 * helper.stride < source.stride := by
    have hden : s.denominator * (2097152 * helper.stride) < s.denominator * source.stride := calc
      _ = 2097152 * (s.denominator * helper.stride) := by ring
      _ = (2097152 * s.numerator) * source.stride := by rw [hexact, mul_assoc]
      _ < _ := Nat.mul_lt_mul_of_pos_right hsmall (by simp only [TriplingSignedLift.stride]; positivity)
    exact Nat.lt_of_mul_lt_mul_left hden
  have hsource : 2 * a ≤ source.stride := by
    exact ((show 2 * a ≤ H by omega).trans Nat.lt_two_pow_self.le).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hhelper : c < helper.stride := by
    have h0 : c ≤ helper.twos := by omega
    exact (h0.trans_lt Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_right _ (by positivity))
  have h3 : 2 ≤ helper.threes := by omega
  intro t ht
  change 0 < helper.value t ∧ helper.value t % 9 = 1 ∧ W (helper.value t) < W (source.value t)
  have hhelperPos : c < helper.stride * t := hhelper.trans_le (Nat.le_mul_of_pos_right _ ht)
  refine ⟨Nat.sub_pos_of_lt hhelperPos, ?_, ?_⟩
  · have hd : (9 : ℕ) ∣ 3 ^ helper.threes := Nat.pow_dvd_pow 3 h3
    have he : (9 : ℕ) ∣ helper.stride * t := dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
    have hmod := Nat.mod_eq_zero_of_dvd he
    have hc : helper.value t + c = helper.stride * t := Nat.sub_add_cancel hhelperPos.le
    have hm := congrArg (· % 9) hc
    rw [Nat.add_mod, hadm, hmod] at hm
    omega
  · have hwide := hsource.trans (Nat.le_mul_of_pos_right source.stride ht)
    have hscaled := Nat.mul_lt_mul_of_pos_right hstrict ht
    rw [show (2097152 : ℕ) * helper.stride * t = 2 * (1048576 * (helper.stride * t)) by ring] at hscaled
    have hc : 1048576 * helper.value t ≤ 1048576 * (helper.stride * t) :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hcheap : 1048576 * helper.value t < source.value t := by
      change 1048576 * helper.value t < source.stride * t - a
      omega
    exact (hw.2.1 _).trans_lt (hcheap.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))

/-- A phase offset in either mixed basin can be matched with a uniformly cheaper
admissible lift once both precisions exceed explicit thresholds. -/
theorem triplingSignedMixedBudget_exists {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {K L : ℕ} (hcycle : (K = 2 ∧ L = 3) ∨ (K = 7 ∧ L = 11))
    {a c : ℕ} (hadm : c % 9 = 8) (I : ℤ) :
    ∃ s : TriplingSignedShift, s.phaseOffset K L = I ∧
      ∀ {H P : ℕ}, 2 * a + c + s.twoLoss ≤ H → 2 + s.threeLoss ≤ P →
        TriplingSignedBudget W ⟨a, H, P⟩ (s.helper c H P) := by
  rcases hcycle with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨s, he, hs⟩ := triplingSignedShift_exists (K := 2) (L := 3) (by decide) (-I) I
    exact ⟨s, he.trans (by norm_num; ring), fun hb hp => triplingSignedBudget_of_contractedShift hw s hs hadm hb hp⟩
  · obtain ⟨s, he, hs⟩ := triplingSignedShift_exists (K := 7) (L := 11) (by decide) (-3 * I) (2 * I)
    exact ⟨s, he.trans (by norm_num; ring), fun hb hp => triplingSignedBudget_of_contractedShift hw s hs hadm hb hp⟩

/-- The three negative cycles used for signed returns. -/
inductive TriplingSignedBasin
  | minusOne
  | minusFive
  | minusSeventeen

namespace TriplingSignedBasin

def offset : TriplingSignedBasin → ℕ
  | .minusOne => 1
  | .minusFive => 5
  | .minusSeventeen => 17

def clock : TriplingSignedBasin → ℕ
  | .minusOne => 1
  | .minusFive => 3
  | .minusSeventeen => 11

def odds : TriplingSignedBasin → ℕ
  | .minusOne => 1
  | .minusFive => 2
  | .minusSeventeen => 7

theorem profile (s : TriplingSignedBasin) :
    TriplingSignedClock s.offset s.offset s.clock s.odds := by
  cases s <;> decide

theorem coprime (s : TriplingSignedBasin) : Nat.Coprime s.clock s.odds := by
  cases s <;> decide

theorem clock_pos (s : TriplingSignedBasin) : 0 < s.clock := by
  cases s <;> decide

theorem offset_le (s : TriplingSignedBasin) : s.offset ≤ 17 := by
  cases s <;> decide

def index (s : TriplingSignedBasin) (h q : ℕ) : ℕ := s.odds * h + s.clock * q

end TriplingSignedBasin

private theorem signedIterateLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {n a z : ℕ} (h : shortcutStep^[n] a = z) : P a ↔ P z := by
  subst z
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem signedStride_gt_offset {a h p : ℕ} (hpos : a ≤ h) :
    a < (TriplingSignedLift.mk a h p).stride :=
  (hpos.trans_lt Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_right _ (by positivity))

private theorem signedLandingLabel {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {a z ℓ m h p t : ℕ} (hclock : TriplingSignedClock a z ℓ m) (hℓ : ℓ ≤ h)
    (ha : a < (TriplingSignedLift.mk a h p).stride) (ht : 0 < t) :
    P ((TriplingSignedLift.mk a h p).value t) ↔
      P ((TriplingSignedLift.mk z (h - ℓ) (p + m)).value t) := by
  have hcert : TriplingSignedLanding ⟨a, h, p⟩ ⟨z, h - ℓ, p + m⟩ ℓ m :=
    ⟨ha, (Nat.add_sub_of_le hℓ).symm, rfl, hclock⟩
  exact signedIterateLabel hp (triplingSignedLanding_replay hcert ht)

private theorem signedCycle_run {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (s : TriplingSignedBasin) (n h q t : ℕ) (hq : s.offset < 3 ^ q) (ht : 0 < t) :
    P ((TriplingSignedLift.mk s.offset (h + s.clock * n) q).value t) ↔
      P ((TriplingSignedLift.mk s.offset h (q + s.odds * n)).value t) := by
  induction n generalizing q with
  | zero => simp only [mul_zero, add_zero]
  | succ n ih =>
    have hbin : h + s.clock * (n + 1) = s.clock + (h + s.clock * n) := by rw [Nat.mul_succ]; omega
    have h₀ : s.offset < (TriplingSignedLift.mk s.offset (h + s.clock * (n + 1)) q).stride :=
      hq.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
    have h₁ : TriplingSignedLanding ⟨s.offset, h + s.clock * (n + 1), q⟩
        ⟨s.offset, h + s.clock * n, q + s.odds⟩ s.clock s.odds :=
      ⟨h₀, hbin, rfl, s.profile⟩
    have h₂ := ih (q + s.odds) (hq.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [show q + s.odds * (n + 1) = (q + s.odds) + s.odds * n by rw [Nat.mul_succ]; omega]
    exact (signedIterateLabel hp (triplingSignedLanding_replay h₁ ht)).trans h₂

private theorem signedIndex_factor {K L h h' q q' : ℕ} (hco : Nat.Coprime L K) (hL : 0 < L)
    (hb : h' ≤ h) (he : K * h + L * q = K * h' + L * q') :
    ∃ n : ℕ, h = h' + L * n ∧ q' = q + K * n := by
  have hmul : K * h' ≤ K * h := Nat.mul_le_mul_left K hb
  have hs : K * (h - h') + L * q = L * q' := by rw [Nat.mul_sub]; omega
  have hmul' : L * q ≤ L * q' := by omega
  have hd : L ∣ K * (h - h') := ⟨q' - q, by rw [Nat.mul_sub, Nat.mul_sub]; omega⟩
  obtain ⟨n, hn⟩ := hco.dvd_of_dvd_mul_left hd
  have hp : L * (q + K * n) = L * q' := by
    rw [Nat.mul_add, show L * (K * n) = K * (L * n) by ring, ← hn]
    omega
  exact ⟨n, by omega, (Nat.eq_of_mul_eq_mul_left hL hp).symm⟩

/-- Two sufficiently positive lifts into the same signed cycle with equal
phase index have the same shortcut-invariant label. -/
theorem triplingSignedBasin_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (s : TriplingSignedBasin) {h h' q q' t : ℕ} (ht : 0 < t) (hq : 3 ≤ q) (hq' : 3 ≤ q')
    (he : s.index h q = s.index h' q') :
    P ((TriplingSignedLift.mk s.offset h q).value t) ↔
      P ((TriplingSignedLift.mk s.offset h' q').value t) := by
  have hq0 (p : ℕ) (hp : 3 ≤ p) : s.offset < 3 ^ p :=
    (s.offset_le.trans_lt (by decide : 17 < 3 ^ 3)).trans_le (Nat.pow_le_pow_right (by decide) hp)
  have hl := s.clock_pos
  have hc := s.coprime
  rcases le_total h' h with hbin | hbin
  · obtain ⟨n, hh, hq⟩ := signedIndex_factor hc hl hbin he
    rw [hh, hq]
    exact signedCycle_run hp s n h' q t (hq0 q ‹3 ≤ q›) ht
  · obtain ⟨n, hh, hq'⟩ := signedIndex_factor hc hl hbin he.symm
    rw [hh, hq']
    exact (signedCycle_run hp s n h q' t (hq0 q' ‹3 ≤ q'›) ht).symm

private theorem signedMinusOne_label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (h q t : ℕ) (ht : 0 < t) :
    P ((TriplingSignedLift.mk 1 h q).value t) ↔ P (3 ^ (h + q) * t - 1) := by
  have htrace := adaptive_odd_shift h (3 ^ q * t) (by positivity)
  have he : (3 : ℕ) ^ h * (3 ^ q * t) = 3 ^ (h + q) * t := by rw [pow_add, mul_assoc]
  rw [he] at htrace
  exact signedIterateLabel hp (by simpa only [TriplingSignedLift.value, TriplingSignedLift.stride, mul_assoc] using htrace)

private def signedPhasePoint (H p : ℕ) (R : ℤ) (t : ℕ) : ℕ :=
  3 ^ ((H : ℤ) + p + R).toNat * t - 1

private theorem signedMinusOne_match {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {H p h q t : ℕ} {R : ℤ} (ht : 0 < t) (hi : ((h + q : ℕ) : ℤ) = (H : ℤ) + p + R) :
    P ((TriplingSignedLift.mk 1 h q).value t) ↔ P (signedPhasePoint H p R t) := by
  have he : h + q = ((H : ℤ) + p + R).toNat := by
    exact (show h + q = (Int.ofNat (h + q)).toNat from rfl).trans (congrArg Int.toNat hi)
  simpa only [he, signedPhasePoint] using signedMinusOne_label hp h q t ht

private theorem signed_indexAfterReplay (s : TriplingSignedBasin) {h p ℓ m : ℕ} (hℓ : ℓ ≤ h) :
    (s.index (h - ℓ) (p + m) : ℤ) =
      (s.index h p : ℤ) + (s.clock : ℤ) * m - (s.odds : ℤ) * ℓ := by
  simp only [TriplingSignedBasin.index, Nat.cast_add, Nat.cast_mul, Int.ofNat_sub hℓ]
  ring

private theorem signedUpperIndex (s : TriplingSignedShift) (c H p m : ℕ) {ℓ : ℕ}
    (hH : s.twoLoss ≤ H) (hp : s.threeLoss ≤ p) (hℓ : ℓ ≤ (s.helper c H p).twos) :
    (((s.helper c H p).twos - ℓ + ((s.helper c H p).threes + 2 + m) : ℕ) : ℤ) =
      (H : ℤ) + p + (s.phaseOffset 1 1 + 2 + m - ℓ) := by
  have hi := triplingSignedShift_index s c H p 1 1 hH hp
  simp only [one_mul, Nat.cast_add] at hi
  simp only [Nat.cast_add, Int.ofNat_sub hℓ]
  omega

private theorem signedPaidLandingLabels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {W : ℕ → ℕ} {base c : TriplingSignedLift} {z ll lo rl ro t : ℕ} (ht : 0 < t)
    (hl : TriplingSignedClock c.offset z ll lo) (hr : TriplingSignedClock c.upper.offset 1 rl ro)
    (hc : c.upper.offset ≤ c.twos) (hll : ll ≤ c.twos) (hrl : rl ≤ c.twos)
    (hcost : TriplingSignedBudget W base c) (hbelow : TriplingAgreementBelowWith W P (base.value t)) :
    P ((TriplingSignedLift.mk z (c.twos - ll) (c.threes + lo)).value t) ↔
      P ((TriplingSignedLift.mk 1 (c.twos - rl) (c.threes + 2 + ro)).value t) := by
  have hsrc : c.offset ≤ c.twos := by
    have hh : 9 * c.offset + 1 ≤ c.twos := hc
    omega
  have hleft := signedLandingLabel hp (p := c.threes) hl hll (signedStride_gt_offset hsrc) ht
  have hright := signedLandingLabel hp (p := c.threes + 2) hr hrl (signedStride_gt_offset hc) ht
  obtain ⟨hpos, hmod, hsmall⟩ := hcost t ht
  have hcLabel := hbelow _ hpos hmod hsmall
  rw [← TriplingSignedLift.upper_value c] at hcLabel
  exact hleft.symm.trans (hcLabel.trans hright)

private theorem signedMixedShift (s : TriplingSignedBasin) (hs : s ≠ .minusOne) (I : ℤ) :
    ∃ shift : TriplingSignedShift, shift.phaseOffset s.odds s.clock = I ∧
      2097152 * shift.numerator < shift.denominator := by
  cases s
  · exact (hs rfl).elim
  · obtain ⟨w, he, hc⟩ := triplingSignedShift_exists (K := 2) (L := 3) (by decide) (-I) I
    exact ⟨w, he.trans (by norm_num; ring), hc⟩
  · obtain ⟨w, he, hc⟩ := triplingSignedShift_exists (K := 7) (L := 11) (by decide) (-3 * I) (2 * I)
    exact ⟨w, he.trans (by norm_num; ring), hc⟩

private def SignedArmReturn (a origin extra : ℕ) : Prop :=
  ∃ R : ℤ, ∃ H₀ p₀ : ℕ, ∀ {H p t : ℕ}, H₀ ≤ H → p₀ ≤ p → 0 < t →
    ∀ {W : ℕ → ℕ} {P : ℕ → Prop}, TriplingRaisedWeightCompatible W →
      (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith W P ((TriplingSignedLift.mk a H p).value t) →
      (P ((TriplingSignedLift.mk origin H (p + extra)).value t) ↔ P (signedPhasePoint H p R t))

private theorem signedArmReturn_one (a origin extra : ℕ) {ℓ m : ℕ}
    (hclock : TriplingSignedClock origin 1 ℓ m) : SignedArmReturn a origin extra := by
  refine ⟨(extra : ℤ) + m - ℓ, origin + ℓ, 0, ?_⟩
  intro H p t hH _ ht W P _ hp _
  have hℓ : ℓ ≤ H := by omega
  refine (signedLandingLabel hp hclock hℓ (signedStride_gt_offset (by omega)) ht).trans ?_
  apply signedMinusOne_match hp ht
  simp only [Nat.cast_add, Int.ofNat_sub hℓ]
  ring

private theorem signedArmReturn_mixed (s : TriplingSignedBasin) (hs : s ≠ .minusOne)
    {origin extra ℓ m c lc mc rc oc : ℕ} (a : ℕ) (hc9 : c % 9 = 8)
    (hclock : TriplingSignedClock origin s.offset ℓ m)
    (hcl : TriplingSignedClock c s.offset lc mc) (hcr : TriplingSignedClock (9 * c + 1) 1 rc oc) :
    SignedArmReturn a origin extra := by
  let I : ℤ := (s.clock : ℤ) * (extra + m) - (s.odds : ℤ) * ℓ + (s.odds : ℤ) * lc - (s.clock : ℤ) * mc
  obtain ⟨shift, hI, hcost⟩ := signedMixedShift s hs I
  let R : ℤ := shift.phaseOffset 1 1 + 2 + oc - rc
  let H₀ := 2 * a + 10 * c + origin + ℓ + lc + rc + 2 + shift.twoLoss
  let p₀ := 3 + shift.threeLoss
  refine ⟨R, H₀, p₀, ?_⟩
  intro H p t hH hp₀ ht W P hw hp hbelow
  dsimp only [H₀] at hH
  dsimp only [p₀] at hp₀
  let helper := shift.helper c H p
  have hℓ : ℓ ≤ H := by omega
  have hHloss : shift.twoLoss ≤ H := by omega
  have hploss : shift.threeLoss ≤ p := by omega
  obtain ⟨hbin, hter⟩ := signedShift_helperPrecision shift c H p hHloss hploss
  change helper.twos + shift.twoLoss = H + shift.twoGain at hbin
  change helper.threes + shift.threeLoss = p + shift.threeGain at hter
  have hlc : lc ≤ helper.twos := by omega
  have hrc : rc ≤ helper.twos := by omega
  have hindex₀ := triplingSignedShift_index shift c H p s.odds s.clock hHloss hploss
  change ((s.index helper.twos helper.threes : ℕ) : ℤ) = (s.index H p : ℤ) + shift.phaseOffset s.odds s.clock at hindex₀
  have hindex : s.index (H - ℓ) (p + extra + m) = s.index (helper.twos - lc) (helper.threes + mc) := by
    have he : (s.index (H - ℓ) (p + extra + m) : ℤ) =
        (s.index (helper.twos - lc) (helper.threes + mc) : ℤ) := by
      rw [signed_indexAfterReplay s (p := p + extra) (m := m) hℓ,
        signed_indexAfterReplay s (p := helper.threes) (m := mc) hlc, hindex₀, hI]
      simp only [TriplingSignedBasin.index, Nat.cast_add, Nat.cast_mul, I]
      ring
    exact_mod_cast he
  have hpaid := triplingSignedBudget_of_contractedShift hw shift hcost hc9 (H := H) (P := p)
    (a := a) (by omega) (by omega)
  have hcmp := signedPaidLandingLabels hp ht (c := helper) (ll := lc) (rl := rc) hcl hcr
    (by change 9 * c + 1 ≤ helper.twos; omega) hlc hrc hpaid hbelow
  have haLabel := signedLandingLabel hp (p := p + extra) hclock hℓ (signedStride_gt_offset (by omega)) ht
  have hconnect := triplingSignedBasin_label hp s ht (by omega) (by omega) hindex
  have hn := signedMinusOne_match hp (H := H) (p := p) (R := R) ht
    (signedUpperIndex shift c H p oc hHloss hploss hrc)
  exact haLabel.trans (hconnect.trans (hcmp.trans hn))

private theorem signedArmReturn (a origin extra : ℕ) {ℓ m : ℕ} (s : TriplingSignedBasin)
    (hclock : TriplingSignedClock origin s.offset ℓ m) : SignedArmReturn a origin extra := by
  cases s
  · exact signedArmReturn_one a origin extra hclock
  · exact signedArmReturn_mixed .minusFive (by intro h; cases h) a
      (c := 26) (lc := 7) (mc := 3) (rc := 11) (oc := 2) (by decide) hclock (by decide) (by decide)
  · exact signedArmReturn_mixed .minusSeventeen (by intro h; cases h) a
      (c := 62) (lc := 5) (mc := 2) (rc := 17) (oc := 5) (by decide) hclock (by decide) (by decide)

private def SignedIndexAgreement (a : ℕ) (R S : ℤ) : Prop :=
  ∃ H₀ p₀ : ℕ, ∀ {H p t : ℕ}, H₀ ≤ H → p₀ ≤ p → 0 < t →
    ∀ {W : ℕ → ℕ} {P : ℕ → Prop}, TriplingRaisedWeightCompatible W →
      (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith W P ((TriplingSignedLift.mk a H p).value t) →
      (P (signedPhasePoint H p R t) ↔ P (signedPhasePoint H p S t))

private theorem signedAdjacentIndex (a : ℕ) (R : ℤ) : SignedIndexAgreement a R (R + 1) := by
  obtain ⟨u, hu, hcostu⟩ := triplingSignedShift_exists (K := 1) (L := 1) (by decide) (R + 7) 0
  have hu' : u.phaseOffset 1 1 = R + 7 := by simpa using hu
  let v : TriplingSignedShift := ⟨u.twoGain + 3, u.twoLoss, u.threeGain, u.threeLoss + 2⟩
  have hv' : v.phaseOffset 1 1 = R + 1 + 7 := by
    simp only [TriplingSignedShift.phaseOffset, v, Nat.cast_add, Nat.cast_ofNat] at hu' ⊢
    omega
  have hvCycle : v.phaseOffset 2 3 = u.phaseOffset 2 3 := by
    simp only [TriplingSignedShift.phaseOffset, v, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hvNum : v.numerator = 8 * u.numerator := by
    simp only [TriplingSignedShift.numerator, v, pow_add]
    ring
  have hvDen : v.denominator = 9 * u.denominator := by
    simp only [TriplingSignedShift.denominator, v, pow_add]
    ring
  have hcostv : 2097152 * v.numerator < v.denominator := by
    rw [hvNum, hvDen, show (2097152 : ℕ) * (8 * u.numerator) = 8 * (2097152 * u.numerator) by ring]
    exact (Nat.mul_lt_mul_of_pos_left hcostu (by decide)).trans_le (Nat.mul_le_mul_right _ (by decide))
  refine ⟨2 * a + 300 + u.twoLoss + v.twoLoss, 3 + u.threeLoss + v.threeLoss, ?_⟩
  intro H p t hH hP ht W P hw hp hbelow
  let x := u.helper 26 H p
  let y := v.helper 26 H p
  obtain ⟨hx₂, hx₃⟩ := signedShift_helperPrecision u 26 H p (by omega) (by omega)
  obtain ⟨hy₂, hy₃⟩ := signedShift_helperPrecision v 26 H p (by omega) (by omega)
  change x.twos + u.twoLoss = H + u.twoGain at hx₂
  change x.threes + u.threeLoss = p + u.threeGain at hx₃
  change y.twos + v.twoLoss = H + v.twoGain at hy₂
  change y.threes + v.threeLoss = p + v.threeGain at hy₃
  have hxCost := triplingSignedBudget_of_contractedShift hw u hcostu (c := 26) (a := a)
    (H := H) (P := p) (by decide) (by omega) (by omega)
  have hyCost := triplingSignedBudget_of_contractedShift hw v hcostv (c := 26) (a := a)
    (H := H) (P := p) (by decide) (by omega) (by omega)
  have hl : TriplingSignedClock 26 5 7 3 := by decide
  have hr : TriplingSignedClock 235 1 11 2 := by decide
  have hxLabel := signedPaidLandingLabels hp ht (c := x) hl hr (by change 235 ≤ x.twos; omega)
    (by omega) (by omega) hxCost hbelow
  have hyLabel := signedPaidLandingLabels hp ht (c := y) hl hr (by change 235 ≤ y.twos; omega)
    (by omega) (by omega) hyCost hbelow
  have huI := triplingSignedShift_index u 26 H p 2 3 (by omega) (by omega)
  have hvI := triplingSignedShift_index v 26 H p 2 3 (by omega) (by omega)
  change ((TriplingSignedBasin.minusFive.index x.twos x.threes : ℕ) : ℤ) =
    (TriplingSignedBasin.minusFive.index H p : ℤ) + u.phaseOffset 2 3 at huI
  change ((TriplingSignedBasin.minusFive.index y.twos y.threes : ℕ) : ℤ) =
    (TriplingSignedBasin.minusFive.index H p : ℤ) + v.phaseOffset 2 3 at hvI
  have hindex : TriplingSignedBasin.minusFive.index (x.twos - 7) (x.threes + 3) =
      TriplingSignedBasin.minusFive.index (y.twos - 7) (y.threes + 3) := by
    have he : (TriplingSignedBasin.minusFive.index (x.twos - 7) (x.threes + 3) : ℤ) =
        (TriplingSignedBasin.minusFive.index (y.twos - 7) (y.threes + 3) : ℤ) := by
      rw [signed_indexAfterReplay .minusFive (p := x.threes) (m := 3) (by omega : 7 ≤ x.twos),
        signed_indexAfterReplay .minusFive (p := y.threes) (m := 3) (by omega : 7 ≤ y.twos),
        huI, hvI, hvCycle]
    exact_mod_cast he
  have hconnect := triplingSignedBasin_label hp .minusFive ht (by omega) (by omega) hindex
  have hxI := signedUpperIndex u 26 H p 2 (by omega) (by omega) (by omega : 11 ≤ x.twos)
  have hyI := signedUpperIndex v 26 H p 2 (by omega) (by omega) (by omega : 11 ≤ y.twos)
  have hxEnd := signedMinusOne_match hp (H := H) (p := p) (R := R) ht
    (hxI.trans (by rw [hu']; push_cast; ring))
  have hyEnd := signedMinusOne_match hp (H := H) (p := p) (R := R + 1) ht
    (hyI.trans (by rw [hv']; push_cast; ring))
  exact hxEnd.symm.trans (hxLabel.symm.trans (hconnect.trans (hyLabel.trans hyEnd)))

private theorem signedIndex_trans {a : ℕ} {R S T : ℤ}
    (h₁ : SignedIndexAgreement a R S) (h₂ : SignedIndexAgreement a S T) : SignedIndexAgreement a R T := by
  obtain ⟨H₁, p₁, h₁⟩ := h₁
  obtain ⟨H₂, p₂, h₂⟩ := h₂
  refine ⟨max H₁ H₂, max p₁ p₂, ?_⟩
  intro H p t hH hp₀ ht W P hw hp hbelow
  exact (h₁ ((le_max_left _ _).trans hH) ((le_max_left _ _).trans hp₀) ht hw hp hbelow).trans
    (h₂ ((le_max_right _ _).trans hH) ((le_max_right _ _).trans hp₀) ht hw hp hbelow)

private theorem signedIndex_symm {a : ℕ} {R S : ℤ}
    (h : SignedIndexAgreement a R S) : SignedIndexAgreement a S R := by
  obtain ⟨H₀, p₀, h⟩ := h
  refine ⟨H₀, p₀, ?_⟩
  intro H p t hh hp ht W P hw hP hb
  exact (h hh hp ht hw hP hb).symm

private theorem signedIndex_connect (a : ℕ) (R S : ℤ) : SignedIndexAgreement a R S := by
  have hchain (r : ℤ) (n : ℕ) : SignedIndexAgreement a r (r + n) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      refine ⟨0, 0, ?_⟩
      intro H p t _ _ _ W P _ _ _
      exact Iff.rfl
    | succ n ih =>
      rw [show (r + (n + 1 : ℕ) : ℤ) = r + n + 1 by push_cast; ring]
      exact signedIndex_trans ih (signedAdjacentIndex a (r + n))
  rcases le_total R S with h | h
  · have he : S = R + ((S - R).toNat : ℤ) := by omega
    rw [he]
    exact hchain R (S - R).toNat
  · have he : R = S + ((R - S).toNat : ℤ) := by omega
    rw [he]
    exact signedIndex_symm (hchain S (R - S).toNat)

/-- For any negative reference whose two signed arms reach the three
specified cycles, all sufficiently precise positive lifts admit descent
under the existing compatible weight. The thresholds depend on the two
signed clocks and the reference, and apply to every positive cofactor. -/
theorem triplingAgreement_of_signedThreeBasin {a ll lo rl ro : ℕ}
    (s t : TriplingSignedBasin)
    (hleft : TriplingSignedClock a s.offset ll lo)
    (hright : TriplingSignedClock (9 * a + 1) t.offset rl ro) :
    ∃ H₀ p₀ : ℕ, ∀ {H p u : ℕ}, H₀ ≤ H → p₀ ≤ p → 0 < u →
      ∀ {W : ℕ → ℕ} {P : ℕ → Prop}, TriplingRaisedWeightCompatible W →
        (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith W P ((TriplingSignedLift.mk a H p).value u) →
        (P ((TriplingSignedLift.mk a H p).value u) ↔ P (9 * (TriplingSignedLift.mk a H p).value u - 1)) := by
  obtain ⟨R, H₁, p₁, h₁⟩ := signedArmReturn a a 0 s hleft
  obtain ⟨S, H₂, p₂, h₂⟩ := signedArmReturn a (9 * a + 1) 2 t hright
  obtain ⟨H₃, p₃, h₃⟩ := signedIndex_connect a R S
  refine ⟨max H₁ (max H₂ H₃), max p₁ (max p₂ p₃), ?_⟩
  intro H p u hH hp₀ hu W P hw hp hbelow
  have h₁ := h₁ ((le_max_left _ _).trans hH) ((le_max_left _ _).trans hp₀) hu hw hp hbelow
  have h₂ := h₂ ((le_max_of_le_right (le_max_left _ _)).trans hH)
    ((le_max_of_le_right (le_max_left _ _)).trans hp₀) hu hw hp hbelow
  have h₃ := h₃ ((le_max_of_le_right (le_max_right _ _)).trans hH)
    ((le_max_of_le_right (le_max_right _ _)).trans hp₀) hu hw hp hbelow
  simp only [Nat.add_zero] at h₁
  change P ((TriplingSignedLift.mk a H p).upper.value u) ↔ P (signedPhasePoint H p S u) at h₂
  rw [TriplingSignedLift.upper_value] at h₂
  exact h₁.trans (h₃.trans h₂.symm)


private def shortEqualTarget (d : ℕ) : TriplingSignedLift := ⟨2 ^ d, d + 400, 50⟩

private theorem shortEqual_path9 {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) :
    TriplingSignedPath W (shortEqualTarget 9) (shortEqualTarget 9) (shortEqualTarget 9).upper := by
  let helper0 : TriplingSignedLift := ⟨26, 414, 42⟩
  let helper1 : TriplingSignedLift := ⟨26, 417, 40⟩
  let helper2 : TriplingSignedLift := ⟨62, 415, 44⟩
  refine .join (.merge (y := helper1.upper) (z := ⟨1, 400, 50⟩) (cl := 9) (ol := 0) (cr := 17) (or := 8) (by decide) (by decide)) ?_
  refine .join (.flip (.pay (shortEqual_budget hw (c := helper1) (by decide)))) ?_
  refine .join (.merge (y := helper0) (z := ⟨5, 407, 45⟩) (cl := 10) (ol := 5) (cr := 7) (or := 3) (by decide) (by decide)) ?_
  refine .join (.pay (shortEqual_budget hw (c := helper0) (by decide))) ?_
  refine .join (.merge (y := helper2.upper) (z := ⟨1, 398, 51⟩) (cl := 16) (ol := 7) (cr := 17) (or := 5) (by decide) (by decide)) ?_
  refine .join (.flip (.pay (shortEqual_budget hw (c := helper2) (by decide)))) ?_
  exact .merge (y := (shortEqualTarget 9).upper) (z := ⟨17, 355, 81⟩) (cl := 60) (ol := 37) (cr := 54) (or := 29) (by decide) (by decide)

private theorem shortEqual_path15 {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) :
    TriplingSignedPath W (shortEqualTarget 15) (shortEqualTarget 15) (shortEqualTarget 15).upper := by
  let helper0 : TriplingSignedLift := ⟨62, 419, 41⟩
  refine .join (.merge (y := helper0.upper) (z := ⟨1, 400, 50⟩) (cl := 15) (ol := 0) (cr := 19) (or := 7) (by decide) (by decide)) ?_
  refine .join (.flip (.pay (shortEqual_budget hw (c := helper0) (by decide)))) ?_
  exact .merge (y := (shortEqualTarget 15).upper) (z := ⟨17, 271, 134⟩) (cl := 148) (ol := 93) (cr := 144) (or := 82) (by decide) (by decide)

private theorem shortEqual_path21 {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) :
    TriplingSignedPath W (shortEqualTarget 21) (shortEqualTarget 21) (shortEqualTarget 21).upper := by
  let helper0 : TriplingSignedLift := ⟨26, 415, 42⟩
  let helper1 : TriplingSignedLift := ⟨26, 418, 40⟩
  let helper2 : TriplingSignedLift := ⟨62, 423, 38⟩
  refine .join (.merge (y := helper0.upper) (z := ⟨1, 400, 50⟩) (cl := 21) (ol := 0) (cr := 15) (or := 6) (by decide) (by decide)) ?_
  refine .join (.flip (.pay (shortEqual_budget hw (c := helper0) (by decide)))) ?_
  refine .join (.merge (y := helper1) (z := ⟨5, 408, 45⟩) (cl := 7) (ol := 3) (cr := 10) (or := 5) (by decide) (by decide)) ?_
  refine .join (.pay (shortEqual_budget hw (c := helper1) (by decide))) ?_
  refine .join (.merge (y := helper2.upper) (z := ⟨1, 406, 45⟩) (cl := 12) (ol := 3) (cr := 17) (or := 5) (by decide) (by decide)) ?_
  refine .join (.flip (.pay (shortEqual_budget hw (c := helper2) (by decide)))) ?_
  exact .merge (y := (shortEqualTarget 21).upper) (z := ⟨17, 187, 187⟩) (cl := 236) (ol := 149) (cr := 234) (or := 135) (by decide) (by decide)

private theorem shortEqual_path27 {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) :
    TriplingSignedPath W (shortEqualTarget 27) (shortEqualTarget 27) (shortEqualTarget 27).upper := by
  let helper0 : TriplingSignedLift := ⟨26, 429, 28⟩
  refine .join (.merge (y := helper0.upper) (z := ⟨1, 400, 50⟩) (cl := 27) (ol := 0) (cr := 29) (or := 20) (by decide) (by decide)) ?_
  refine .join (.flip (.pay (shortEqual_budget hw (c := helper0) (by decide)))) ?_
  exact .merge (y := (shortEqualTarget 27).upper) (z := ⟨5, 236, 155⟩) (cl := 193) (ol := 127) (cr := 191) (or := 103) (by decide) (by decide)

private theorem shortEqual_path33 {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) :
    TriplingSignedPath W (shortEqualTarget 33) (shortEqualTarget 33) (shortEqualTarget 33).upper := by
  let helper0 : TriplingSignedLift := ⟨26, 453, 4⟩
  refine .join (.merge (y := helper0.upper) (z := ⟨1, 400, 50⟩) (cl := 33) (ol := 0) (cr := 53) (or := 44) (by decide) (by decide)) ?_
  refine .join (.flip (.pay (shortEqual_budget hw (c := helper0) (by decide)))) ?_
  exact .merge (y := (shortEqualTarget 33).upper) (z := ⟨5, 11, 297⟩) (cl := 442) (ol := 293) (cr := 422) (or := 245) (by decide) (by decide)

private theorem shortEqual_path39 {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) :
    TriplingSignedPath W (shortEqualTarget 39) (shortEqualTarget 39) (shortEqualTarget 39).upper := by
  let helper0 : TriplingSignedLift := ⟨26, 414, 42⟩
  let helper1 : TriplingSignedLift := ⟨26, 417, 40⟩
  let helper2 : TriplingSignedLift := ⟨26, 413, 42⟩
  let helper3 : TriplingSignedLift := ⟨26, 416, 40⟩
  let helper4 : TriplingSignedLift := ⟨62, 416, 42⟩
  refine .join (.merge (y := helper1.upper) (z := ⟨1, 400, 50⟩) (cl := 39) (ol := 0) (cr := 17) (or := 8) (by decide) (by decide)) ?_
  refine .join (.flip (.pay (shortEqual_budget hw (c := helper1) (by decide)))) ?_
  refine .join (.merge (y := helper0) (z := ⟨5, 407, 45⟩) (cl := 10) (ol := 5) (cr := 7) (or := 3) (by decide) (by decide)) ?_
  refine .join (.pay (shortEqual_budget hw (c := helper0) (by decide))) ?_
  refine .join (.merge (y := helper3.upper) (z := ⟨1, 403, 46⟩) (cl := 11) (ol := 2) (cr := 13) (or := 4) (by decide) (by decide)) ?_
  refine .join (.flip (.pay (shortEqual_budget hw (c := helper3) (by decide)))) ?_
  refine .join (.merge (y := helper2) (z := ⟨5, 406, 45⟩) (cl := 10) (ol := 5) (cr := 7) (or := 3) (by decide) (by decide)) ?_
  refine .join (.pay (shortEqual_budget hw (c := helper2) (by decide))) ?_
  refine .join (.merge (y := helper4.upper) (z := ⟨1, 399, 49⟩) (cl := 14) (ol := 5) (cr := 17) (or := 5) (by decide) (by decide)) ?_
  refine .join (.flip (.pay (shortEqual_budget hw (c := helper4) (by decide)))) ?_
  exact .merge (y := (shortEqualTarget 39).upper) (z := ⟨17, 103, 240⟩) (cl := 313) (ol := 198) (cr := 336) (or := 188) (by decide) (by decide)

/-- Six short equal-run phases with sufficiently precise lifts of the negative reference.
The earlier adaptive cases retain their own guards. -/
def TriplingShortEqualSignedCovered (b : ℕ) : Prop :=
  ¬ TriplingShallowAdaptiveCovered b ∧
    ∃ d h p u : ℕ, (d = 9 ∨ d = 15 ∨ d = 21 ∨ d = 27 ∨ d = 33 ∨ d = 39) ∧
      400 ≤ h ∧ 50 ≤ p ∧ 0 < u ∧ b = 2 ^ d * (2 ^ h * 3 ^ p * u - 1)

/-- The signed return prices are unchanged when either lifting precision is increased. -/
theorem triplingAgreement_of_shortEqualSignedCovered {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {b : ℕ} (hcovered : TriplingShortEqualSignedCovered b) (hbelow : TriplingAgreementBelowWith W P b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨_, d, h, p, u, hd, hh, hp', hu, hb⟩ := hcovered
  let t := 2 ^ (h - 400) * 3 ^ (p - 50) * u
  have ht : 0 < t := by dsimp only [t]; positivity
  have hfactor : 2 ^ 400 * 3 ^ 50 * t = 2 ^ h * 3 ^ p * u := by
    have h₂ : (2 : ℕ) ^ 400 * 2 ^ (h - 400) = 2 ^ h := by
      rw [← pow_add, Nat.add_sub_of_le hh]
    have h₃ : (3 : ℕ) ^ 50 * 3 ^ (p - 50) = 3 ^ p := by
      rw [← pow_add, Nat.add_sub_of_le hp']
    calc
      _ = (2 ^ 400 * 2 ^ (h - 400)) * (3 ^ 50 * 3 ^ (p - 50)) * u := by
        dsimp only [t]
        ac_rfl
      _ = _ := by rw [h₂, h₃]
  have hvalue : (shortEqualTarget d).value t = b := by
    change 2 ^ (d + 400) * 3 ^ 50 * t - 2 ^ d = b
    calc
      _ = 2 ^ d * (2 ^ 400 * 3 ^ 50 * t) - 2 ^ d := by simp only [pow_add, mul_assoc]
      _ = _ := by rw [hfactor, hb, Nat.mul_sub, Nat.mul_one]
  rw [← hvalue] at hbelow ⊢
  apply triplingAgreement_of_signedLiftPath hp ht _ hbelow
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
  · exact shortEqual_path9 hw
  · exact shortEqual_path15 hw
  · exact shortEqual_path21 hw
  · exact shortEqual_path27 hw
  · exact shortEqual_path33 hw
  · exact shortEqual_path39 hw

#print axioms triplingSignedClock_replay
#print axioms triplingSignedLanding_replay
#print axioms triplingAgreement_of_signedLiftPath
#print axioms triplingSignedShift_exists
#print axioms triplingSignedShift_index
#print axioms triplingSignedBudget_of_contractedShift
#print axioms triplingSignedMixedBudget_exists
#print axioms triplingSignedBasin_label
#print axioms triplingAgreement_of_signedThreeBasin
#print axioms triplingAgreement_of_shortEqualSignedCovered

end CollatzConjecture
