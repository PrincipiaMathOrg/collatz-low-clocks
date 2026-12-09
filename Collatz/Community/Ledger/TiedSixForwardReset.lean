import Collatz.Community.Ledger.TiedSixForwardContact
import Collatz.Ledger.TriplingRevisedRank
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.ModEq

/-!
# Forward contact through a width-six reset

The four affine prefix traces and signed landing formulas originate in
Principia Findings n-f8d1cbecd9. The early clock uses the verified
`TiedSixForwardContact` prefixes, and a four-phase invariant covers the
remaining variable clock.
The CRT constructions include light parents admissible for tripling induction.
-/

namespace CollatzConjecture.TiedSixForwardReset

open Function

private def root : ℕ → ℕ
  | 57 => 4869875723844598811624947789223951776809776927369611
  | 59 => 1002582995008578898616591051664922793739797652110678515
  | 66 => 95373460736927191817620034421898540475218454833065887168825
  | 72 => 507845722752669670811366146483652878719263303750258106887363325281
  | _ => 0

/-- The exponent at the end of the fixed prefix. -/
def gain : ℕ → ℕ
  | 57 => 141
  | 59 => 149
  | 66 => 164
  | 72 => 121
  | _ => 0

/-- The signed cycle reached by the fixed prefix is either −1 or −7. -/
def cycleOffset (h : ℕ) : ℕ := if h = 72 then 7 else 1

private def fixedClock (h : ℕ) : ℕ := 4 * h - 5
private def rootParent (h : ℕ) : ℕ := (32 * 2 ^ h * root h - 37) / 9
private def rootReset (h : ℕ) : ℕ := (3 ^ h * root h - 1) / 2 ^ (3 * h)
private def rootUpper (h : ℕ) : ℕ := 243 * 2 ^ (h - 5) * root h - 7
private def parentStride (h : ℕ) : ℕ := 32 * 2 ^ (4 * h)

private structure RowChecks (h : ℕ) : Prop where
  root_lt : root h < 9 * 2 ^ (3 * h)
  root_half : 2 ^ (h - 1) * root h ≡ 1 [MOD 9]
  root_reset : 3 ^ h * root h = 1 + 2 ^ (3 * h) * rootReset h
  root_parent : 9 * rootParent h + 37 = 32 * 2 ^ h * root h
  upper_pos : 7 ≤ 243 * 2 ^ (h - 5) * root h
  final_seed : shortcutStep^[fixedClock h] (rootUpper h) =
    3 ^ gain h * rootReset h - cycleOffset h
  final_slope : shortcutSlope (fixedClock h) (rootUpper h) * 2187 = 3 ^ gain h * (9 * 3 ^ h)
  final_pos : cycleOffset h ≤ 3 ^ gain h * rootReset h
  intercept_price : 36 * rootParent h + 40 < 3 * (3 ^ gain h * rootReset h)
  stride_price : 36 * parentStride h ≤ 3 * (3 ^ gain h * (9 * 3 ^ h))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem checks {h : ℕ} (height : h = 57 ∨ h = 59 ∨ h = 66 ∨ h = 72) :
    RowChecks h := by
  rcases height with rfl | rfl | rfl | rfl <;> constructor <;> decide +kernel

private theorem row_parameters {h t v S : ℕ} (hh : 5 ≤ h)
    (c : RowChecks h) (shape : 2 + 18 * t = 2 ^ h * v)
    (reset : 3 ^ h * v = 1 + 2 ^ (3 * h) * S) :
    ∃ q : ℕ, v = root h + (9 * 2 ^ (3 * h)) * q ∧
      S = rootReset h + (9 * 3 ^ h) * q ∧
      3 + 64 * t = rootParent h + parentStride h * q ∧
      243 * 2 ^ (h - 5) * v - 7 = rootUpper h + 2 ^ fixedClock h * (2187 * q) := by
  have hhalfPow : (2 : ℕ) ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [show h = (h - 1) + 1 by omega, pow_succ]
    ring
  have half : 2 ^ (h - 1) * v = 1 + 9 * t := by
    rw [hhalfPow, Nat.mul_assoc] at shape
    omega
  have coprimeHalf : Nat.Coprime 9 (2 ^ (h - 1)) :=
    Nat.coprime_pow_primes (p := 3) (q := 2) 2 _ (by decide) (by decide) (by decide)
  have coprimeReset : Nat.Coprime (2 ^ (3 * h)) (3 ^ h) :=
    Nat.coprime_pow_primes _ _ (by decide) (by decide) (by decide)
  have coprimePeriod : Nat.Coprime 9 (2 ^ (3 * h)) :=
    Nat.coprime_pow_primes (p := 3) (q := 2) 2 _ (by decide) (by decide) (by decide)
  have vmod9 : v ≡ root h [MOD 9] := by
    apply Nat.ModEq.cancel_left_of_coprime coprimeHalf
    rw [half]
    exact (Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl).trans c.root_half.symm
  have vmod2 : v ≡ root h [MOD 2 ^ (3 * h)] := by
    apply Nat.ModEq.cancel_left_of_coprime coprimeReset
    rw [reset, c.root_reset]
    exact Nat.add_modulus_mul_modEq_iff.mpr (Nat.modEq_add_modulus_mul_iff.mpr Nat.ModEq.rfl)
  have vmod := (Nat.modEq_and_modEq_iff_modEq_mul coprimePeriod).mp ⟨vmod9, vmod2⟩
  have rem : v % (9 * 2 ^ (3 * h)) = root h :=
    (show v % (9 * 2 ^ (3 * h)) = root h % (9 * 2 ^ (3 * h)) from vmod).trans
      (Nat.mod_eq_of_lt c.root_lt)
  let q := v / (9 * 2 ^ (3 * h))
  have vrow : v = root h + (9 * 2 ^ (3 * h)) * q := by
    have div := Nat.mod_add_div v (9 * 2 ^ (3 * h))
    rw [rem] at div
    exact div.symm
  have scaledS : 2 ^ (3 * h) * S = 2 ^ (3 * h) * (rootReset h + (9 * 3 ^ h) * q) := by
    calc
      2 ^ (3 * h) * S = 3 ^ h * v - 1 := by rw [reset]; omega
      _ = (3 ^ h * root h + 2 ^ (3 * h) * ((9 * 3 ^ h) * q)) - 1 := by
        rw [vrow]
        congr 1
        ring
      _ = _ := by
        rw [c.root_reset, Nat.mul_add]
        omega
  have Srow := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ (3 * h)) scaledS
  have Bphysical : 9 * (3 + 64 * t) + 37 = 32 * 2 ^ h * v := by
    calc
      9 * (3 + 64 * t) + 37 = 32 * (2 + 18 * t) := by ring
      _ = _ := by rw [shape]; ring
  have stridePower : (2 : ℕ) ^ (4 * h) = 2 ^ h * 2 ^ (3 * h) := by
    rw [← pow_add, show 4 * h = h + 3 * h by omega]
  have Bcompare : 9 * (3 + 64 * t) + 37 = 9 * (rootParent h + parentStride h * q) + 37 := by
    rw [Bphysical, vrow]
    calc
      32 * 2 ^ h * (root h + (9 * 2 ^ (3 * h)) * q) =
          32 * 2 ^ h * root h + 9 * (parentStride h * q) := by
        unfold parentStride
        rw [stridePower]
        ring
      _ = _ := by rw [← c.root_parent]; ring
  have upperPower : (2 : ℕ) ^ fixedClock h = 2 ^ (h - 5) * 2 ^ (3 * h) := by
    rw [← pow_add]
    congr 1
    unfold fixedClock
    omega
  have Ysum : 243 * 2 ^ (h - 5) * v =
      243 * 2 ^ (h - 5) * root h + 2 ^ fixedClock h * (2187 * q) := by
    rw [vrow, upperPower]
    ring
  refine ⟨q, vrow, Srow, by omega, ?_⟩
  rw [Ysum]
  unfold rootUpper
  have upper_pos := c.upper_pos
  omega

/-- The actual fixed-prefix landing and its original-price bound. -/
theorem fixed_landing {h t v S : ℕ} (height : h = 57 ∨ h = 59 ∨ h = 66 ∨ h = 72)
    (shape : 2 + 18 * t = 2 ^ h * v) (reset : 3 ^ h * v = 1 + 2 ^ (3 * h) * S) :
    shortcutStep^[4 * h - 5] (243 * 2 ^ (h - 5) * v - 7) =
      3 ^ gain h * S - cycleOffset h ∧ 36 * (3 + 64 * t) + 40 < 3 * (3 ^ gain h * S) := by
  have c := checks height
  obtain ⟨q, -, Srow, Brow, Yrow⟩ := row_parameters (by omega) c shape reset
  constructor
  · change shortcutStep^[fixedClock h] _ = _
    rw [Yrow, shortcutIterate_add_pow, c.final_seed, ← Nat.mul_assoc, c.final_slope, Srow,
      Nat.mul_add, ← Nat.sub_add_comm c.final_pos]
    congr 1
    ring
  · rw [Brow, Srow, Nat.mul_add (3 ^ gain h), ← Nat.mul_assoc]
    have slope := Nat.mul_le_mul_right q c.stride_price
    calc
      36 * (rootParent h + parentStride h * q) + 40 =
          (36 * rootParent h + 40) + (36 * parentStride h) * q := by ring
      _ < 3 * (3 ^ gain h * rootReset h) + (3 * (3 ^ gain h * (9 * 3 ^ h))) * q :=
        Nat.add_lt_add_of_lt_of_le c.intercept_price slope
      _ = _ := by ring

private inductive Phase
  | negOne | negSeven | negTen | negFive

private def Phase.offset : Phase → ℕ
  | .negOne => 1
  | .negSeven => 7
  | .negTen => 10
  | .negFive => 5

private def Phase.next : Phase → Phase
  | .negOne => .negOne
  | .negSeven => .negTen
  | .negTen => .negFive
  | .negFive => .negSeven

private def Phase.factor : Phase → ℕ
  | .negTen => 1
  | _ => 3

private def Phase.expensive (p : Phase) (B U : ℕ) : Prop :=
  match p with
  | .negOne => 9 * B + 1 < U
  | .negSeven => 36 * B + 40 < 3 * U
  | .negTen => 18 * B + 20 < U
  | .negFive => 9 * B + 10 < U

private theorem Phase.above (p : Phase) (B U : ℕ) (price : p.expensive B U) :
    9 * B < U - p.offset := by
  cases p <;> simp only [Phase.expensive, Phase.offset] at * <;> omega

private theorem Phase.next_expensive (p : Phase) (B a : ℕ)
    (price : p.expensive B (2 * a)) : p.next.expensive B (p.factor * a) := by
  cases p <;> simp only [Phase.expensive, Phase.next, Phase.factor] at * <;> omega

private theorem Phase.step (p : Phase) (B a : ℕ) (price : p.expensive B (2 * a)) :
    shortcutStep (2 * a - p.offset) = p.factor * a - p.next.offset := by
  cases p <;>
    simp only [Phase.expensive, Phase.offset, Phase.factor, Phase.next, shortcutStep,
      Nat.even_iff] at * <;>
    split <;> omega

private theorem expensive_tail (B j : ℕ) (a : ℕ) (p : Phase)
    (price : p.expensive B (2 ^ j * a)) (i : ℕ) (hi : i ≤ j) :
    9 * B < shortcutStep^[i] (2 ^ j * a - p.offset) := by
  induction j generalizing a p i with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact p.above B _ price
  | succ j ih =>
    cases i with
    | zero => exact p.above B _ price
    | succ i =>
      have he : 2 ^ (j + 1) * a = 2 * (2 ^ j * a) := by rw [pow_succ]; ring
      rw [he] at price
      rw [iterate_succ_apply, he, p.step B _ price,
        show p.factor * (2 ^ j * a) = 2 ^ j * (p.factor * a) by ring]
      have hnext := p.next_expensive B _ price
      rw [show p.factor * (2 ^ j * a) = 2 ^ j * (p.factor * a) by ring] at hnext
      exact ih (p.factor * a) p.next hnext i (by omega)

/-- For a divisible perturbation of either signed cycle, no step through
the available binary precision enters the first `9 * B` positive integers. -/
theorem signed_tail {B j U m : ℕ} (offset : m = 1 ∨ m = 7)
    (divides : 2 ^ j ∣ U) (price : 36 * B + 40 < 3 * U) {i : ℕ} (hi : i ≤ j) :
    9 * B < shortcutStep^[i] (U - m) := by
  obtain ⟨a, rfl⟩ := divides
  rcases offset with rfl | rfl
  · exact expensive_tail B j a .negOne (by dsimp [Phase.expensive]; omega) i hi
  · exact expensive_tail B j a .negSeven price i hi

private theorem through_reset_of_prefix {h t v k s : ℕ}
    (height : h = 57 ∨ h = 59 ∨ h = 66 ∨ h = 72)
    (shape : 2 + 18 * t = 2 ^ h * v) (reset : 3 ^ h * v = 1 + 2 ^ k * s)
    (long : 3 * h ≤ k)
    (prefixBound : ∀ i ≤ 4 * h - 5,
      3 + 64 * t < shortcutStep^[i] (243 * 2 ^ (h - 5) * v - 7) ∧
        (9 * (3 + 64 * t) < shortcutStep^[i] (243 * 2 ^ (h - 5) * v - 7) ∨
          shortcutStep^[i] (243 * 2 ^ (h - 5) * v - 7) % 81 ≠ 8)) :
    ∀ i ≤ k + h - 5,
      3 + 64 * t < shortcutStep^[i] (243 * 2 ^ (h - 5) * v - 7) ∧
        (9 * (3 + 64 * t) < shortcutStep^[i] (243 * 2 ^ (h - 5) * v - 7) ∨
          shortcutStep^[i] (243 * 2 ^ (h - 5) * v - 7) % 81 ≠ 8) := by
  intro i hi
  by_cases early : i ≤ 4 * h - 5
  · exact prefixBound i early
  · let j := k - 3 * h
    let l := i - (4 * h - 5)
    let S := 2 ^ j * s
    have hl : l ≤ j := by dsimp [l, j]; omega
    have splitClock : i = l + (4 * h - 5) := by dsimp [l]; omega
    have reset' : 3 ^ h * v = 1 + 2 ^ (3 * h) * S := by
      rw [reset]
      dsimp [S, j]
      rw [← Nat.mul_assoc, ← pow_add, show 3 * h + (k - 3 * h) = k by omega]
    obtain ⟨landing, price⟩ := fixed_landing height shape reset'
    have divides : 2 ^ j ∣ 3 ^ gain h * S := by
      refine ⟨3 ^ gain h * s, ?_⟩
      dsimp [S]
      ring
    have offset : cycleOffset h = 1 ∨ cycleOffset h = 7 := by
      unfold cycleOffset
      split <;> simp
    have big := signed_tail offset divides price hl
    rw [splitClock, iterate_add_apply, landing]
    exact ⟨by omega, Or.inl big⟩

set_option exponentiation.threshold 300 in
/-- No forward comparison touches either affordable arm through the full variable reset. -/
theorem through_reset {h t v k s : ℕ} (height : h = 57 ∨ h = 59 ∨ h = 66 ∨ h = 72)
    (shape : 2 + 18 * t = 2 ^ h * v) (reset : 3 ^ h * v = 1 + 2 ^ k * s)
    (_odd : Odd s) (long : 3 * h ≤ k) :
    ∀ i ≤ k + h - 5,
      3 + 64 * t < shortcutStep^[i] (243 * 2 ^ (h - 5) * v - 7) ∧
        (9 * (3 + 64 * t) < shortcutStep^[i] (243 * 2 ^ (h - 5) * v - 7) ∨
          shortcutStep^[i] (243 * 2 ^ (h - 5) * v - 7) % 81 ≠ 8) := by
  apply through_reset_of_prefix height shape reset long
  have c := checks height
  have reset' : 3 ^ h * v = 1 + 2 ^ (3 * h) * (2 ^ (k - 3 * h) * s) := by
    rw [reset, ← Nat.mul_assoc, ← pow_add, show 3 * h + (k - 3 * h) = k by omega]
  obtain ⟨q, -, -, Brow, Yrow⟩ := row_parameters (by omega) c shape reset'
  intro i hi
  rw [Brow, Yrow, ← Nat.mul_assoc]
  rcases height with rfl | rfl | rfl | rfl
  · exact TiedSixForwardContact.prefix57 q i hi
  · exact TiedSixForwardContact.prefix59 q i hi
  · exact TiedSixForwardContact.prefix66 q i hi
  · exact TiedSixForwardContact.prefix72 q i hi

private theorem physical_family (h k l c u : ℕ) (hh : 1 ≤ h) (hu : 0 < u)
    (residue : 2 ^ (h - 1) * u ≡ 1 + 9 * c [MOD 3 ^ (l + 2)]) :
    ∃ t v s : ℕ, 2 + 18 * t = 2 ^ h * v ∧ 3 ^ h * v = 1 + 2 ^ k * s ∧
      (t ≡ c [MOD 3 ^ l]) ∧ Odd s ∧ s < 2 * 3 ^ (h + (l + 2)) := by
  let M : ℕ := 3 ^ (h + (l + 2))
  have factors : 3 ^ h * 3 ^ (l + 2) = M := (pow_add _ _ _).symm
  have H : 0 < 3 ^ h := by positivity
  have coprime : (2 ^ k : ℕ).Coprime M :=
    Nat.coprime_pow_primes _ _ (by decide) (by decide) (by decide)
  have Mne : M ≠ 0 := by dsimp [M]; positivity
  have Modd : Odd M := (show Odd (3 : ℕ) by decide).pow
  obtain ⟨r, rlt, rmod⟩ := Nat.exists_mul_mod_eq_of_coprime (3 ^ h * u - 1) coprime Mne
  let s := if r % 2 = 1 then r else r + M
  have sres : s ≡ r [MOD M] := by
    dsimp [s]
    split
    · exact Nat.ModEq.rfl
    · exact Nat.add_modulus_modEq_iff.mpr Nat.ModEq.rfl
  have sOdd : Odd s := by
    rw [Nat.odd_iff] at Modd ⊢
    dsimp [s]
    split <;> omega
  have slt : s < 2 * M := by dsimp [s]; split <;> omega
  have resetMod : 1 + 2 ^ k * s ≡ 3 ^ h * u [MOD M] := by
    have hyp := (sres.mul_left (2 ^ k)).trans (show 2 ^ k * r ≡ 3 ^ h * u - 1 [MOD M] from rmod)
    have pu : 0 < 3 ^ h * u := Nat.mul_pos H hu
    simpa only [show 1 + (3 ^ h * u - 1) = 3 ^ h * u by omega] using hyp.add_left 1
  have hdiv : 3 ^ h ∣ 1 + 2 ^ k * s := by
    have lower := resetMod.of_dvd (show 3 ^ h ∣ M from ⟨3 ^ (l + 2), factors.symm⟩)
    exact Nat.modEq_zero_iff_dvd.mp (lower.trans (Nat.dvd_mul_right _ _).modEq_zero_nat)
  obtain ⟨v, hv⟩ := hdiv
  rw [hv, ← factors] at resetMod
  have vres := resetMod.mul_left_cancel' H.ne'
  have tMod := (vres.mul_left (2 ^ (h - 1))).trans residue
  have modfac : (3 : ℕ) ^ (l + 2) = 9 * 3 ^ l := by rw [pow_add]; ring
  rw [modfac] at tMod
  have rem := tMod.of_dvd (Nat.dvd_mul_right 9 (3 ^ l))
  have vMod : (2 ^ (h - 1) * v) % 9 = 1 := by
    have remEq : (2 ^ (h - 1) * v) % 9 = (1 + 9 * c) % 9 := rem
    exact remEq.trans (by omega)
  let t := (2 ^ (h - 1) * v) / 9
  have half : 2 ^ (h - 1) * v = 1 + 9 * t := by dsimp [t]; omega
  rw [half] at tMod
  have tres := (Nat.ModEq.add_left_cancel' 1 tMod).mul_left_cancel' (by decide : 9 ≠ 0)
  have whole : 2 + 18 * t = 2 ^ h * v := by
    rw [show h = (h - 1) + 1 by omega, pow_succ]
    calc
      2 + 18 * t = 2 * (1 + 9 * t) := by ring
      _ = 2 ^ (h - 1) * 2 * v := by rw [← half]; ring
  exact ⟨t, v, s, whole, hv.symm, tres, sOdd, slt⟩

private theorem light_weight (B : ℕ) {W : ℕ → ℕ} (compatible : TriplingRaisedWeightCompatible W)
    (binary : B % 64 = 3) (ternary : B % 3 = 0 ∨ B % 27 = 19) : W B = B := by
  have base : extendedTriplingWeight B = B := by
    rcases ternary with h | h <;> unfold extendedTriplingWeight <;> split_ifs <;> omega
  have lower := compatible.1 B
  rw [base] at lower
  exact le_antisymm (compatible.2.2 B base (Or.inl (by omega)) (by omega)) lower

/-- A light parent with `3 ∣ t` can be realized at every prescribed reset clock. -/
theorem exists_light_parent (h k : ℕ) (height : h = 57 ∨ h = 59 ∨ h = 66 ∨ h = 72)
    (_long : 3 * h ≤ k) :
    ∃ t v s : ℕ, 2 + 18 * t = 2 ^ h * v ∧ 3 ^ h * v = 1 + 2 ^ k * s ∧
      3 ∣ t ∧ Odd s ∧ s < 2 * 3 ^ (h + 3) ∧
      ∀ W, TriplingRaisedWeightCompatible W → W (3 + 64 * t) = 3 + 64 * t := by
  obtain ⟨u, hu, huMod⟩ : ∃ u : ℕ, 0 < u ∧ 2 ^ (h - 1) * u ≡ 1 + 9 * 0 [MOD 3 ^ (1 + 2)] := by
    rcases height with rfl | rfl | rfl | rfl
    · exact ⟨7, by decide, by decide +kernel⟩
    · exact ⟨22, by decide, by decide +kernel⟩
    · exact ⟨20, by decide, by decide +kernel⟩
    · exact ⟨2, by decide, by decide +kernel⟩
  obtain ⟨t, v, s, shape, reset, tres, odd, bound⟩ :=
    physical_family h k 1 0 u (by omega) hu huMod
  have ht : 3 ∣ t := Nat.modEq_zero_iff_dvd.mp tres
  exact ⟨t, v, s, shape, reset, ht, odd, bound, fun _ hw =>
    light_weight _ hw (by omega) (Or.inl (by omega))⟩

/-- The obstruction also has bounded-cofactor light parents that are admissible
for tripling induction. Here we enforce `t ≡ 7 (mod 27)`. -/
theorem exists_admitted_light_parent (h k : ℕ) (height : h = 57 ∨ h = 59 ∨ h = 66 ∨ h = 72)
    (_long : 3 * h ≤ k) :
    ∃ t v s : ℕ, 2 + 18 * t = 2 ^ h * v ∧ 3 ^ h * v = 1 + 2 ^ k * s ∧
      t % 27 = 7 ∧ (3 + 64 * t) % 9 = 1 ∧ Odd s ∧ s < 2 * 3 ^ (h + 5) ∧
      ∀ W, TriplingRaisedWeightCompatible W → W (3 + 64 * t) = 3 + 64 * t := by
  obtain ⟨u, hu, huMod⟩ : ∃ u : ℕ, 0 < u ∧ 2 ^ (h - 1) * u ≡ 1 + 9 * 7 [MOD 3 ^ (3 + 2)] := by
    rcases height with rfl | rfl | rfl | rfl
    · exact ⟨178, by decide, by decide +kernel⟩
    · exact ⟨166, by decide, by decide +kernel⟩
    · exact ⟨119, by decide, by decide +kernel⟩
    · exact ⟨74, by decide, by decide +kernel⟩
  obtain ⟨t, v, s, shape, reset, tres, odd, bound⟩ :=
    physical_family h k 3 7 u (by omega) hu huMod
  have ht : t % 27 = 7 := tres
  exact ⟨t, v, s, shape, reset, ht, by omega, odd, bound, fun _ hw =>
    light_weight _ hw (by omega) (Or.inr (by omega))⟩

end CollatzConjecture.TiedSixForwardReset

#print axioms CollatzConjecture.TiedSixForwardReset.fixed_landing
#print axioms CollatzConjecture.TiedSixForwardReset.through_reset
#print axioms CollatzConjecture.TiedSixForwardReset.exists_light_parent
#print axioms CollatzConjecture.TiedSixForwardReset.exists_admitted_light_parent
