import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! # Gap-six merger cylinders

For the pair `(X, X - 6)` under `shortcutStep`:

* `uniform_merger_same_clock`: an affine merger `T^[t1](r + 2^N k) = T^[t2](s + 2^N k)` valid
  for every `k` (with `t1, t2 ≤ N`) forces equal clocks `t1 = t2` and equal slopes
  (`3^o1 2^(N-t1) = 3^o2 2^(N-t2)` and unique factorisation).
* `mergers`: the 85 minimal uniform merger cylinders `X ≡ r mod 2^t` with `t ≤ 12`
  (`t = 7`: 26; `t = 8`: 48, 75, 186; `t = 9`: 11, 122, 202, 204, 368; 11 classes at `t = 10`,
  23 at `t = 11`, 42 at `t = 12`; none for `t ≤ 6`).
* `merger`: on each, `T^[t] X = T^[t] (X - 6)` for every lift `X = r + 2^t k`.
* `mergers_exact`: for every `t ≤ 12` and `r < 2^t`, the class `r mod 2^t` (base `r`, or `r + 2^t`
  if `r < 6`) is a uniform equal-clock merger iff it lies in a listed cylinder of depth `≤ t`.
* `census_4096`: the listed cylinders cover exactly 252 residues mod 4096;
  `not_601`: the class 601 mod 1024 is not covered at depth `≤ 10`.
Source: n-be4ec75c53. -/

namespace CollatzConjecture.GapSixMergerCylinders

open Function

/-- `3^a 2^b = 3^c 2^d` forces `a = c` and `b = d`. -/
theorem slope_rigid {a b c d : ℕ} (h : 3 ^ a * 2 ^ b = 3 ^ c * 2 ^ d) : a = c ∧ b = d := by
  have f32 : (Nat.factorization 3) 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have f23 : (Nat.factorization 2) 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by norm_num)
  have f22 : (Nat.factorization 2) 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
  have f33 : (Nat.factorization 3) 3 = 1 := Nat.Prime.factorization_self Nat.prime_three
  have h2 := congrArg (fun n => Nat.factorization n 2) h
  have h3 := congrArg (fun n => Nat.factorization n 3) h
  simp [Nat.factorization_mul, Nat.factorization_pow, f32, f23, f22, f33] at h2 h3
  exact ⟨h3, h2⟩

/-- The shortcut slope is a power of three. -/
theorem slope_pow3 (t r : ℕ) : ∃ o, o ≤ t ∧ shortcutSlope t r = 3 ^ o := by
  induction t generalizing r with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ t ih =>
    obtain ⟨o, ho, h⟩ := ih (shortcutStep r)
    rw [shortcutSlope, h]
    split
    · exact ⟨o, by omega, by ring⟩
    · exact ⟨o + 1, by omega, by ring⟩

/-- A uniform affine merger on a dyadic class has equal clocks and equal slopes. -/
theorem uniform_merger_same_clock {t1 t2 N r s : ℕ} (h1 : t1 ≤ N) (h2 : t2 ≤ N)
    (hm : ∀ k, shortcutStep^[t1] (r + 2 ^ N * k) = shortcutStep^[t2] (s + 2 ^ N * k)) :
    t1 = t2 ∧ shortcutSlope t1 r = shortcutSlope t2 s := by
  have e : ∀ t, t ≤ N → ∀ x k, shortcutStep^[t] (x + 2 ^ N * k) =
      shortcutStep^[t] x + shortcutSlope t x * 2 ^ (N - t) * k := by
    intro t ht x k
    rw [show x + 2 ^ N * k = x + 2 ^ t * (2 ^ (N - t) * k) by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le ht], shortcutIterate_add_pow]
    ring
  have h0 := hm 0
  have h1' := hm 1
  rw [e t1 h1, e t2 h2] at h0 h1'
  simp only [mul_zero, add_zero, mul_one] at h0 h1'
  rw [h0] at h1'
  have hs := Nat.add_left_cancel h1'
  obtain ⟨o1, -, hs1⟩ := slope_pow3 t1 r
  obtain ⟨o2, -, hs2⟩ := slope_pow3 t2 s
  rw [hs1, hs2] at hs
  obtain ⟨ho, hb⟩ := slope_rigid hs
  exact ⟨by omega, by rw [hs1, hs2, ho]⟩

/-- The 85 minimal uniform gap-six merger cylinders `(t, r)`: `X ≡ r mod 2^t`. -/
def mergers : List (ℕ × ℕ) :=
  [(7, 26), (8, 48), (8, 75), (8, 186), (9, 11), (9, 122), (9, 202), (9, 204), (9, 368),
   (10, 23), (10, 240), (10, 400), (10, 441), (10, 586), (10, 588), (10, 651), (10, 744),
   (10, 762), (10, 818), (10, 819), (11, 266), (11, 268), (11, 488), (11, 506), (11, 521),
   (11, 697), (11, 800), (11, 842), (11, 844), (11, 952), (11, 1074), (11, 1075), (11, 1168),
   (11, 1174), (11, 1303), (11, 1419), (11, 1478), (11, 1520), (11, 1634), (11, 1635),
   (11, 1735), (11, 1835), (11, 1887), (12, 9), (12, 28), (12, 29), (12, 178), (12, 179),
   (12, 528), (12, 562), (12, 563), (12, 630), (12, 778), (12, 780), (12, 782), (12, 966),
   (12, 1008), (12, 1090), (12, 1091), (12, 1223), (12, 1323), (12, 1375), (12, 1680),
   (12, 1686), (12, 1894), (12, 1896), (12, 1898), (12, 2001), (12, 2146), (12, 2147),
   (12, 2233), (12, 2336), (12, 2350), (12, 2356), (12, 2378), (12, 2380), (12, 2455),
   (12, 2457), (12, 2839), (12, 3048), (12, 3066), (12, 3512), (12, 3720), (12, 3820),
   (12, 3979)]

/-- Equal value and equal slope at clock `t` for the pair `(r, r - 6)`. -/
def Valid (c : ℕ × ℕ) : Bool :=
  decide (6 ≤ c.2) && (shortcutStep^[c.1] c.2 == shortcutStep^[c.1] (c.2 - 6)) &&
    (shortcutSlope c.1 c.2 == shortcutSlope c.1 (c.2 - 6))

/-- The class `r mod 2^t` lies in a listed cylinder of depth at most `t`. -/
def Covered (t r : ℕ) : Bool := mergers.any fun c => decide (c.1 ≤ t) && r % 2 ^ c.1 == c.2

theorem mergers_valid : mergers.all Valid = true := by decide +kernel

/-- On every listed cylinder the pair merges at clock `t` for every lift. -/
theorem merger (c : ℕ × ℕ) (hc : c ∈ mergers) (k : ℕ) :
    shortcutStep^[c.1] (c.2 + 2 ^ c.1 * k) = shortcutStep^[c.1] (c.2 + 2 ^ c.1 * k - 6) := by
  have hv := List.all_eq_true.mp mergers_valid c hc
  simp only [Valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨h6, hb⟩, hs⟩ := hv
  rw [show c.2 + 2 ^ c.1 * k - 6 = (c.2 - 6) + 2 ^ c.1 * k by omega,
    shortcutIterate_add_pow, shortcutIterate_add_pow, hb, hs]

set_option maxRecDepth 100000 in
/-- Exactness and minimality up to depth 12 (in particular nothing at depth `≤ 6`). -/
theorem mergers_exact : ((List.range 13).all fun t => (List.range (2 ^ t)).all fun r =>
    Valid (t, if r < 6 then r + 2 ^ t else r) == Covered t r) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem census_4096 : ((List.range 4096).filter fun x => Covered 12 x).length = 252 := by
  decide +kernel

theorem not_601 : Covered 10 601 = false := by decide +kernel

#print axioms uniform_merger_same_clock
#print axioms merger

end CollatzConjecture.GapSixMergerCylinders
