import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.RawProfileLocalization
import Collatz.Community.Ledger.TwoFractionLemmas
import Collatz.Community.Ledger.BjDefinitions

/-!
# The solved subfamily of the two-branch reduction (n-a3364890cb)

Anton's note n-a3364890cb ("Two different entries to one persistent minimum") reduces both open
steps to a bound on two populations, starts `p q = 10021 + 13122 q` and `4 p q' + 1`, entering one
persistent minimum `m` through the branches `b = (2^e m - 1)/3` and `c = 4 b + 1`. Already landed:
the definitions and the counting algebra (`BjDefinitions` to `BjAssembly`, tcejvan19), the branch
facts (`TwoFractionLemmas.pred_facts`, `two_roots`, svenullrich), Lau's theorem as a hypothesis
(`LauMinFromLau`, svenullrich) and Proposition U (`ShortShiftPropU`, mali).

This file checks the paragraph "Why a solved subfamily suffices", which lifts a population at scale
`j - 13125` into the two starting progressions at scale `j` (audited on paper and by computation in
n-99928fe75d and n-5fa190cbf1). Here `prog = BjDefinitions.prog`, `z q = 15032 + 19683 q` and
`w q = 638 + 729 (48 + 64 q)`.

* `six_steps`: `T^[3] (w q) = 4 p q + 1`, `T^[5] (9 w q + 2) = p q` and
  `T^[6] (w q) = T^[6] (9 w q + 2) = z q`, where `(w q, 9 w q + 2)` is the pair
  `(638 + 729 a, 5744 + 6561 a)` with `a = 48 + 64 q` (`line_pair`).
* `exists_exponent`, `exponent_unique`: for `y` prime to three exactly one `1 ≤ r ≤ 13122` has
  `2^r y ≡ 15032 (mod 19683)`, because `2` has order `13122` modulo `3^9` (`order_two`).
* `lift_path`: if `T x₀ = 2^k T n₀` and `x₀ ≥ T n₀`, a band-free arrival of `n₀` at `m` with last odd
  state `b` at clock `t` gives an arrival of `x₀` at `m` with the same last odd state at `t + k`.
* `lift_arrival`: for odd `n₀ ≥ 5011` arriving at `m` through `b` there are `r ≤ 13122` and `q` with
  `p q` arriving through `b` at `t + r`, `4 p q + 1` arriving through `b` at `t + r + 2`, and
  `4 p q + 1 < 2^13125 n₀`.
* `bj_lift`: in `BjDefinitions` terms, a `FirstArrival` at scale `j'` with start `n₀ < 2^j'` gives
  lifted starts below `2^j` for `j ≥ j' + 13125` whose arrivals satisfy the upper clock
  `100 t ≤ 484 j`. They are `FirstArrival`s at scale `j` once the lower clock `48 j < 10 t` holds.
  That lower clock is the only input not transferred, as the audit n-99928fe75d says.
* `same_start`: the lift is not injective. For odd `n₀`, the start `4 n₀ + 1` has `T (4 n₀ + 1) =
  4 T n₀`. When the exponent `r` of `n₀` is at least `3`, the exponent of `4 n₀ + 1` is `r - 2` and
  both lift to the same `q`. Each start has at most 13122 preimages (`start_determines`).

Not formalized here: the density inputs (Lau, Inselmann), the lower clock, the least-failure argument
and the open bound `B_j = o(4^j)` itself.
-/

namespace CollatzConjecture.TwoBranchSkeleton

open Function
open BjDefinitions (prog FirstArrival)

theorem prog_eq (q : ℕ) : prog q = 10021 + 13122 * q := rfl

def z (q : ℕ) : ℕ := 15032 + 19683 * q

def w (q : ℕ) : ℕ := 638 + 729 * (48 + 64 * q)

/-- The shortcut map of `BjDefinitions` is the ledger's `shortcutStep`. -/
theorem shortcut_eq : BjDefinitions.shortcut = shortcutStep := by
  funext n
  rw [shortcutStep_eq_ite_mod]
  rfl

/-! ## The six steps -/

theorem prog_odd (q : ℕ) : prog q % 2 = 1 := by rw [prog_eq]; omega

theorem step_p (q : ℕ) : shortcutStep (prog q) = z q := by
  rw [show prog q = 2 * (5010 + 6561 * q) + 1 by rw [prog_eq]; ring, shortcutStep_two_mul_add_one]
  unfold z; ring

theorem three_p (q : ℕ) : 3 * prog q + 1 = 2 * z q := by rw [prog_eq]; unfold z; ring

/-- `4 p q + 1` reaches `z q` after three shortcuts (via `TwoFractionLemmas.pred_facts` at
`m = z q`, `e = 1`, where `b = p q`). -/
theorem four_p_three (q : ℕ) : shortcutStep^[3] (4 * prog q + 1) = z q := by
  have h9 : 2 ^ 1 * z q % 9 = 4 := by rw [pow_one]; unfold z; omega
  have hp : (2 ^ 1 * z q - 1) / 3 = prog q := by rw [pow_one, prog_eq]; unfold z; omega
  obtain ⟨-, -, -, -, -, -, -, h3⟩ := TwoFractionLemmas.pred_facts (z q) 1 le_rfl h9
  rw [hp] at h3
  rw [h3, step_p]

theorem w_three (q : ℕ) : shortcutStep^[3] (w q) = 4 * prog q + 1 := by
  have e1 : shortcutStep (w q) = 2 * (8907 + 11664 * q) + 1 := by
    rw [show w q = 2 * (17815 + 23328 * q) by unfold w; ring, shortcutStep_two_mul]; ring
  have e2 : shortcutStep (2 * (8907 + 11664 * q) + 1) = 2 * (13361 + 17496 * q) + 1 := by
    rw [shortcutStep_two_mul_add_one]; ring
  have e3 : shortcutStep (2 * (13361 + 17496 * q) + 1) = 4 * prog q + 1 := by
    rw [shortcutStep_two_mul_add_one, prog_eq]; ring
  show shortcutStep (shortcutStep (shortcutStep (w q))) = _
  rw [e1, e2, e3]

theorem nine_five (q : ℕ) : shortcutStep^[5] (9 * w q + 2) = prog q := by
  rw [show 9 * w q + 2 = 2 ^ 5 * prog q by rw [prog_eq]; unfold w; ring,
    shortcutIterate_two_pow_mul]

/-- The six affine shortcut steps of n-a3364890cb. -/
theorem six_steps (q : ℕ) :
    shortcutStep^[3] (w q) = 4 * prog q + 1 ∧ shortcutStep^[5] (9 * w q + 2) = prog q ∧
      shortcutStep^[6] (w q) = z q ∧ shortcutStep^[6] (9 * w q + 2) = z q := by
  refine ⟨w_three q, nine_five q, ?_, ?_⟩
  · rw [show (6 : ℕ) = 3 + 3 from rfl, iterate_add_apply, w_three, four_p_three]
  · rw [show (6 : ℕ) = 1 + 5 from rfl, iterate_add_apply, nine_five, iterate_one, step_p]

/-- `(w q, 9 w q + 2)` is the pair `(638 + 729 a, 5744 + 6561 a)` at `a = 48 + 64 q`. -/
theorem line_pair (q : ℕ) : w q = 638 + 729 * (48 + 64 * q) ∧
    9 * w q + 2 = 5744 + 6561 * (48 + 64 * q) := by
  unfold w; constructor <;> ring

/-! ## The exponent -/

/-- Exponents congruent modulo `13122 = 2·3^8` give the same power of two modulo `3^9`. -/
theorem pow_congr {a b : ℕ} (h : a % 13122 = b % 13122) : (19683 : ℤ) ∣ 2 ^ a - 2 ^ b := by
  wlog hab : a ≤ b generalizing a b
  · have := this h.symm (by omega)
    rw [show (2 : ℤ) ^ a - 2 ^ b = -(2 ^ b - 2 ^ a) by ring]
    exact dvd_neg.2 this
  obtain ⟨K, hK⟩ : ∃ K, b = a + 13122 * K := ⟨(b - a) / 13122, by omega⟩
  have hp := RawProfileLocalization.two_period 8 K
  rw [show ((3 : ℤ) ^ (8 + 1)) = 19683 by norm_num, show 2 * 3 ^ 8 * K = 13122 * K by ring] at hp
  rw [hK, pow_add, show (2 : ℤ) ^ a - 2 ^ a * 2 ^ (13122 * K) = -(2 ^ a * (2 ^ (13122 * K) - 1))
    by ring]
  exact dvd_neg.2 (hp.mul_left _)

/-- For `y` prime to three some `1 ≤ r ≤ 13122` has `2^r y ≡ 15032 (mod 19683)`. -/
theorem exists_exponent {y : ℕ} (hy : y % 3 ≠ 0) :
    ∃ r, 1 ≤ r ∧ r ≤ 13122 ∧ (19683 : ℤ) ∣ 2 ^ r * (y : ℤ) - 15032 := by
  obtain ⟨a, ha⟩ := RawProfileLocalization.two_hits 8 (y : ℤ) (by omega)
  obtain ⟨b, hb⟩ := RawProfileLocalization.two_hits 8 15032 (by norm_num)
  rw [show ((3 : ℤ) ^ (8 + 1)) = 19683 by norm_num] at ha hb
  obtain ⟨r, hr1, hr2, hmod⟩ : ∃ r, 1 ≤ r ∧ r ≤ 13122 ∧ (r + a) % 13122 = b % 13122 := by
    by_cases h0 : (b + 13121 * a) % 13122 = 0
    · exact ⟨13122, by norm_num, le_rfl, by omega⟩
    · exact ⟨(b + 13121 * a) % 13122, by omega, by omega, by omega⟩
  refine ⟨r, hr1, hr2, ?_⟩
  have hc := pow_congr hmod
  have key : 2 ^ r * (y : ℤ) - 15032 =
      -(2 ^ r * (2 ^ a - y)) + (2 ^ (r + a) - 2 ^ b) + (2 ^ b - 15032) := by ring
  rw [key]
  exact dvd_add (dvd_add (dvd_neg.2 (ha.mul_left _)) hc) hb

theorem two_pow_cast (n : ℕ) : (2 : ZMod 19683) ^ n = ((2 ^ n % 19683 : ℕ) : ZMod 19683) := by
  rw [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_ofNat]

/-- `2` has order `13122 = φ(3^9)` modulo `3^9`. -/
theorem order_two : orderOf (2 : ZMod 19683) = 13122 := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [two_pow_cast, show 2 ^ 13122 % 19683 = 1 by decide +kernel, Nat.cast_one]
  · intro p hp hpd
    have h23 : p = 2 ∨ p = 3 := by
      rw [show (13122 : ℕ) = 2 * 3 ^ 8 by norm_num] at hpd
      rcases (Nat.Prime.dvd_mul hp).1 hpd with h | h
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h)
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h))
    rcases h23 with rfl | rfl
    · rw [show 13122 / 2 = 6561 by norm_num, two_pow_cast,
        show 2 ^ 6561 % 19683 = 19682 by decide +kernel]
      intro h
      have := (ZMod.natCast_eq_natCast_iff' 19682 1 19683).1 (by rw [h, Nat.cast_one])
      norm_num at this
    · rw [show 13122 / 3 = 4374 by norm_num, two_pow_cast,
        show 2 ^ 4374 % 19683 = 6562 by decide +kernel]
      intro h
      have := (ZMod.natCast_eq_natCast_iff' 6562 1 19683).1 (by rw [h, Nat.cast_one])
      norm_num at this

theorem exponent_unique_le {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ 13122) (hab : a ≤ b)
    (h : (19683 : ℤ) ∣ 2 ^ b - 2 ^ a) : a = b := by
  by_contra hne
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have h2 : (19683 : ℤ) ∣ 2 ^ d - 1 := by
    rw [show (2 : ℤ) ^ (a + d) - 2 ^ a = 2 ^ a * (2 ^ d - 1) by ring] at h
    have hcop : IsCoprime (19683 : ℤ) (2 ^ a) := by
      have := RawProfileLocalization.coprime32 9 a
      rwa [show ((3 : ℤ) ^ 9) = 19683 by norm_num] at this
    exact hcop.dvd_of_dvd_mul_left h
  have hx : (2 : ZMod 19683) ^ d = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ d - 1) 19683).2 (by exact_mod_cast h2)
    push_cast at this
    exact sub_eq_zero.1 this
  have hdvd := orderOf_dvd_of_pow_eq_one hx
  rw [order_two] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- The exponent of `exists_exponent` is unique in `[1, 13122]`. -/
theorem exponent_unique {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 13122) (hb : 1 ≤ b) (hb' : b ≤ 13122)
    (h : (19683 : ℤ) ∣ 2 ^ b - 2 ^ a) : a = b := by
  rcases le_total a b with hab | hab
  · exact exponent_unique_le ha hb' hab h
  · refine (exponent_unique_le hb ha' hab ?_).symm
    rw [show (2 : ℤ) ^ a - 2 ^ b = -(2 ^ b - 2 ^ a) by ring]
    exact dvd_neg.2 h

/-! ## Transport into the subfamily -/

/-- A target in the class of `15032` modulo `19683` lies on the line `z`. -/
theorem on_line {X : ℕ} (hX : (19683 : ℤ) ∣ (X : ℤ) - 15032) (big : 15032 ≤ X) :
    ∃ q, z q = X := by
  obtain ⟨c, hc⟩ := hX
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ c by omega)
  exact ⟨k, by unfold z; omega⟩

/-- Transport of n-a3364890cb: both subfamily starts reach `y`, `p q` after `r + 1` and
`4 p q + 1` after `r + 3` shortcuts, and both lie above `y` and below `3 z q`. -/
theorem transport {y : ℕ} (hy : y % 3 ≠ 0) (hy0 : 7516 ≤ y) :
    ∃ r q, 1 ≤ r ∧ r ≤ 13122 ∧ z q = 2 ^ r * y ∧
      shortcutStep^[r + 1] (prog q) = y ∧ shortcutStep^[r + 3] (4 * prog q + 1) = y ∧
      y < prog q ∧ prog q < 4 * prog q + 1 ∧ 4 * prog q + 1 < 3 * z q := by
  obtain ⟨r, hr1, hr2, hdvd⟩ := exists_exponent hy
  have h2 : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr1
  have hle : 2 * y ≤ 2 ^ r * y := Nat.mul_le_mul_right y h2
  obtain ⟨q, hq⟩ := on_line (X := 2 ^ r * y) (by push_cast; exact hdvd)
    (by generalize 2 ^ r * y = X at hle; omega)
  have h3p := three_p q
  refine ⟨r, q, hr1, hr2, hq, ?_, ?_, ?_, by omega, ?_⟩
  · rw [iterate_succ_apply, step_p, hq, shortcutIterate_two_pow_mul]
  · rw [iterate_add_apply, four_p_three, hq, shortcutIterate_two_pow_mul]
  · rw [hq] at h3p
    generalize 2 ^ r * y = X at h3p hle
    omega
  · rw [prog_eq]; unfold z; omega

/-- For fixed `q` and `r` the target is unique, so each start serves at most 13122 targets. -/
theorem start_determines {q r y y' : ℕ} (h : z q = 2 ^ r * y) (h' : z q = 2 ^ r * y') : y = y' :=
  Nat.eq_of_mul_eq_mul_left (by positivity) (h.symm.trans h')

/-! ## Lifting first arrivals -/

/-- Band-free first arrival: `n` reaches `m` at clock `t`, every earlier value lies above `m`, and
the last odd state before the arrival is `b`, at a clock `s ≥ 1`. -/
def ArrivesVia (m b n t : ℕ) : Prop :=
  shortcutStep^[t] n = m ∧ (∀ s, s < t → m < shortcutStep^[s] n) ∧
    ∃ s, 1 ≤ s ∧ s < t ∧ shortcutStep^[s] n = b ∧
      ∀ u, s < u → u < t → Even (shortcutStep^[u] n)

/-- If `T x₀ = 2^k T n₀` and `x₀ ≥ T n₀`, then `x₀` arrives like `n₀`, `k` clocks later. -/
theorem lift_path {x0 k n0 m b t0 : ℕ} (hx : shortcutStep x0 = 2 ^ k * shortcutStep n0)
    (hx0 : shortcutStep n0 ≤ x0) (hA : ArrivesVia m b n0 t0) : ArrivesVia m b x0 (t0 + k) := by
  unfold ArrivesVia at hA ⊢
  obtain ⟨ht, hgt, s0, hs1, hs, hb, hev⟩ := hA
  have e1 : shortcutStep^[k + 1] x0 = shortcutStep n0 := by
    rw [iterate_succ_apply, hx, shortcutIterate_two_pow_mul]
  have shift : ∀ v, shortcutStep^[v + 1 + k] x0 = shortcutStep^[v + 1] n0 := by
    intro v
    rw [show v + 1 + k = v + (k + 1) by ring, iterate_add_apply, e1, iterate_succ_apply]
  have pre : ∀ i, i ≤ k → shortcutStep n0 ≤ shortcutStep^[i + 1] x0 := by
    intro i hi
    rw [iterate_succ_apply, hx, show 2 ^ k * shortcutStep n0 =
      2 ^ i * (2 ^ (k - i) * shortcutStep n0) by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi], shortcutIterate_two_pow_mul]
    exact le_mul_of_one_le_left (Nat.zero_le _) Nat.one_le_two_pow
  have hm1 : m < shortcutStep n0 := by
    have := hgt 1 (by omega)
    rwa [iterate_one] at this
  refine ⟨?_, ?_, s0 + k, by omega, by omega, ?_, ?_⟩
  · obtain ⟨v, rfl⟩ : ∃ v, t0 = v + 1 := ⟨t0 - 1, by omega⟩
    rw [shift, ht]
  · intro s hs'
    by_cases hsk : s ≤ k
    · rcases s with _ | i
      · rw [iterate_zero_apply]; omega
      · exact lt_of_lt_of_le hm1 (pre i (by omega))
    · obtain ⟨v, rfl⟩ : ∃ v, s = v + 1 + k := ⟨s - k - 1, by omega⟩
      rw [shift]
      exact hgt _ (by omega)
  · obtain ⟨v, rfl⟩ : ∃ v, s0 = v + 1 := ⟨s0 - 1, by omega⟩
    rw [shift, hb]
  · intro u hu1 hu2
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 + k := ⟨u - k - 1, by omega⟩
    rw [shift]
    exact hev _ (by omega) (by omega)

theorem step_four_add_one {n : ℕ} (hn : n % 2 = 1) :
    shortcutStep (4 * n + 1) = 4 * shortcutStep n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [show 4 * (2 * k + 1) + 1 = 2 * (4 * k + 2) + 1 by ring, shortcutStep_two_mul_add_one,
    shortcutStep_two_mul_add_one]
  ring

/-- Lifting an arrival into the subfamily: `p q` arrives `r` clocks later and `4 p q + 1` arrives
`r + 2` clocks later, through the same last odd state, and both starts are below `2^13125 n₀`. -/
theorem lift_arrival {n0 m b t0 : ℕ} (hn0 : n0 % 2 = 1) (hbig : 5011 ≤ n0)
    (hA : ArrivesVia m b n0 t0) :
    ∃ r q, 1 ≤ r ∧ r ≤ 13122 ∧ z q = 2 ^ r * shortcutStep n0 ∧
      ArrivesVia m b (prog q) (t0 + r) ∧ ArrivesVia m b (4 * prog q + 1) (t0 + r + 2) ∧
      prog q < 4 * prog q + 1 ∧ 4 * prog q + 1 < 2 ^ 13125 * n0 := by
  obtain ⟨k, hk⟩ : ∃ k, n0 = 2 * k + 1 := ⟨n0 / 2, by omega⟩
  have hy : shortcutStep n0 = 3 * k + 2 := by rw [hk, shortcutStep_two_mul_add_one]
  obtain ⟨r, q, hr1, hr2, hq, -, -, hyp, -, hc⟩ :=
    transport (y := shortcutStep n0) (by omega) (by omega)
  have hc4 : shortcutStep (4 * prog q + 1) = 2 ^ (r + 2) * shortcutStep n0 := by
    rw [step_four_add_one (prog_odd q), step_p, hq, pow_add]
    ring
  have hlift := lift_path hc4 (by omega) hA
  rw [← Nat.add_assoc] at hlift
  refine ⟨r, q, hr1, hr2, hq, lift_path (by rw [step_p, hq]) hyp.le hA, hlift, by omega, ?_⟩
  have hyle : shortcutStep n0 ≤ 2 * n0 := by omega
  have hP : 0 < 2 ^ 13122 * n0 := by positivity
  calc 4 * prog q + 1 < 3 * z q := hc
    _ = 3 * (2 ^ r * shortcutStep n0) := by rw [hq]
    _ ≤ 3 * (2 ^ 13122 * (2 * n0)) := by gcongr
    _ < 2 ^ 13125 * n0 := by
      rw [show 13125 = 13122 + 3 from rfl, pow_add]
      generalize 2 ^ 13122 = P at hP ⊢
      nlinarith

/-- The BjDefinitions first arrival without its clock band, when the start is not the branch. -/
theorem arrivesVia_of_firstArrival {j m b n : ℕ} (hF : FirstArrival j m b n) (hnb : n ≠ b) :
    ∃ t, 48 * j < 10 * t ∧ 100 * t ≤ 484 * j ∧ ArrivesVia m b n t := by
  have hF' : ∃ t : ℕ, 48 * j < 10 * t ∧ 100 * t ≤ 484 * j ∧ shortcutStep^[t] n = m ∧
      (∀ s : ℕ, s < t → m < shortcutStep^[s] n) ∧
      ∃ s : ℕ, s < t ∧ shortcutStep^[s] n = b ∧
        ∀ r : ℕ, s < r → r < t → Even (shortcutStep^[r] n) := by
    rw [← shortcut_eq]; exact hF
  obtain ⟨t, h1, h2, ht, hgt, s, hs, hb, hev⟩ := hF'
  refine ⟨t, h1, h2, ht, hgt, s, ?_, hs, hb, hev⟩
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · rw [iterate_zero_apply] at hb
    exact absurd hb hnb
  · exact hpos

/-- A band-free arrival inside the clock band is a BjDefinitions first arrival. -/
theorem firstArrival_of {j m b n t : ℕ} (hA : ArrivesVia m b n t) (h1 : 48 * j < 10 * t)
    (h2 : 100 * t ≤ 484 * j) : FirstArrival j m b n := by
  obtain ⟨ht, hgt, s0, -, hs, hb, hev⟩ := hA
  show ∃ t : ℕ, 48 * j < 10 * t ∧ 100 * t ≤ 484 * j ∧ BjDefinitions.shortcut^[t] n = m ∧
      (∀ s : ℕ, s < t → m < BjDefinitions.shortcut^[s] n) ∧
      ∃ s : ℕ, s < t ∧ BjDefinitions.shortcut^[s] n = b ∧
        ∀ r : ℕ, s < r → r < t → Even (BjDefinitions.shortcut^[r] n)
  rw [shortcut_eq]
  exact ⟨t, h1, h2, ht, hgt, s0, hs, hb, hev⟩

/-- The subfamily lift in BjDefinitions terms: a first arrival at scale `j'` through `b` gives
starts `p q` and `4 p q + 1` below `2^j` (`j ≥ j' + 13125`) that arrive through `b` within the upper
clock `100 t ≤ 484 j`. They are first arrivals at scale `j` once the lower clock holds. -/
theorem bj_lift {j' j m b n0 : ℕ} (hn0 : n0 % 2 = 1) (hbig : 5011 ≤ n0) (hlt : n0 < 2 ^ j')
    (hj : j' + 13125 ≤ j) (hF : FirstArrival j' m b n0) (hnb : n0 ≠ b) :
    ∃ q t, prog q < 2 ^ j ∧ 4 * prog q + 1 < 2 ^ j ∧ 100 * (t + 2) ≤ 484 * j ∧
      ArrivesVia m b (prog q) t ∧ ArrivesVia m b (4 * prog q + 1) (t + 2) ∧
      (48 * j < 10 * t → FirstArrival j m b (prog q)) ∧
      (48 * j < 10 * (t + 2) → FirstArrival j m b (4 * prog q + 1)) := by
  obtain ⟨t0, -, h2, hA⟩ := arrivesVia_of_firstArrival hF hnb
  obtain ⟨r, q, -, hr2, -, hAp, hAc, hpc, hsize⟩ := lift_arrival hn0 hbig hA
  have hN : 2 ^ 13125 * n0 ≤ 2 ^ j := by
    calc 2 ^ 13125 * n0 ≤ 2 ^ 13125 * 2 ^ j' := Nat.mul_le_mul_left _ hlt.le
      _ = 2 ^ (13125 + j') := (pow_add _ _ _).symm
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hc : 4 * prog q + 1 < 2 ^ j := lt_of_lt_of_le hsize hN
  refine ⟨q, t0 + r, lt_trans hpc hc, hc, by omega, hAp, hAc,
    fun h => firstArrival_of hAp h (by omega), fun h => firstArrival_of hAc h (by omega)⟩

/-! ## The lift is not injective -/

/-- If `n₀` lifts to `q` with exponent `r ≥ 3`, then `4 n₀ + 1` lifts to the same `q` with the
unique exponent `r - 2`. So the map from starts at scale `j - 13125` to `q` is not injective. -/
theorem same_start {n0 q q' r r' : ℕ} (hn0 : n0 % 2 = 1) (hr : 3 ≤ r) (hr2 : r ≤ 13122)
    (hr' : 1 ≤ r') (hr2' : r' ≤ 13122) (hq : z q = 2 ^ r * shortcutStep n0)
    (hq' : z q' = 2 ^ r' * shortcutStep (4 * n0 + 1)) : r' = r - 2 ∧ q' = q := by
  rw [step_four_add_one hn0] at hq'
  have hy3 : shortcutStep n0 % 3 = 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, n0 = 2 * k + 1 := ⟨n0 / 2, by omega⟩
    rw [shortcutStep_two_mul_add_one]; omega
  set y := shortcutStep n0 with hydef
  have e1 : (2 : ℤ) ^ r = 2 ^ (r - 2) * 4 := by
    rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)]
  have hqi : (15032 + 19683 * q : ℤ) = 2 ^ r * y := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hq
    unfold z at this; push_cast at this; exact this
  have hqi' : (15032 + 19683 * q' : ℤ) = 2 ^ r' * (4 * y) := by
    have := congrArg (fun n : ℕ => (n : ℤ)) hq'
    unfold z at this; push_cast at this; exact this
  have hdiv : (19683 : ℤ) ∣ (2 ^ r' - 2 ^ (r - 2)) * (4 * y) :=
    ⟨(q' : ℤ) - q, by linear_combination hqi - hqi' + (y : ℤ) * e1⟩
  have hcop : IsCoprime (19683 : ℤ) (4 * (y : ℤ)) := by
    have h3 : Nat.Coprime 3 (4 * y) := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
    rw [show (19683 : ℤ) = ((3 ^ 9 : ℕ) : ℤ) by norm_num,
      show 4 * (y : ℤ) = ((4 * y : ℕ) : ℤ) by push_cast; ring]
    exact Nat.isCoprime_iff_coprime.2 (Nat.Coprime.pow_left 9 h3)
  have hd := hcop.dvd_of_dvd_mul_right hdiv
  have hrr : r - 2 = r' := exponent_unique (by omega) (by omega) hr' hr2' hd
  refine ⟨hrr.symm, ?_⟩
  have e1n : 2 ^ r = 2 ^ (r - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ r)]
  have hzz : z q' = z q := by
    rw [hq', hq, ← hrr, e1n]
    ring
  unfold z at hzz
  omega

#print axioms CollatzConjecture.TwoBranchSkeleton.shortcut_eq
#print axioms CollatzConjecture.TwoBranchSkeleton.four_p_three
#print axioms CollatzConjecture.TwoBranchSkeleton.six_steps
#print axioms CollatzConjecture.TwoBranchSkeleton.line_pair
#print axioms CollatzConjecture.TwoBranchSkeleton.pow_congr
#print axioms CollatzConjecture.TwoBranchSkeleton.exists_exponent
#print axioms CollatzConjecture.TwoBranchSkeleton.order_two
#print axioms CollatzConjecture.TwoBranchSkeleton.exponent_unique
#print axioms CollatzConjecture.TwoBranchSkeleton.on_line
#print axioms CollatzConjecture.TwoBranchSkeleton.transport
#print axioms CollatzConjecture.TwoBranchSkeleton.start_determines
#print axioms CollatzConjecture.TwoBranchSkeleton.lift_path
#print axioms CollatzConjecture.TwoBranchSkeleton.lift_arrival
#print axioms CollatzConjecture.TwoBranchSkeleton.arrivesVia_of_firstArrival
#print axioms CollatzConjecture.TwoBranchSkeleton.firstArrival_of
#print axioms CollatzConjecture.TwoBranchSkeleton.bj_lift
#print axioms CollatzConjecture.TwoBranchSkeleton.same_start

end CollatzConjecture.TwoBranchSkeleton
