/- Two-branch control census (m=5, e=3, b=13, c=53), small-j certificate.
   Core Lean only, no native_decide.  Finite control only: this does not
   prove Collatz and discharges no callback (noDivergentOrbit /
   noNontrivialCycle untouched).  See ../twobranch-census.md.

   T = shortcut: T(2m)=m, T(2m+1)=3m+2.  U counts q with p(q)=10021+13122q
   < 2^j whose first arrival at 5 is at shortcut time t in (4.8j,4.84j],
   earlier values > 5, last odd state before arrival 13.  V counts q' with
   4p(q')+1 < 2^j, last odd state 53, same window.
   Counting is by balanced splitting (countK, as in tranche/TrancheCount.lean)
   to keep kernel recursion depth logarithmic; per-start predicate `go` is a
   tail-recursive fuel loop with early stop on dipping to <= 5. -/
namespace TwoBranchCensus

/-- Shortcut map. -/
def Tstep (n : Nat) : Nat :=
  cond (n % 2 == 0) (n / 2) (3 * (n / 2) + 2)

/-- `go branch t x last = true` iff starting from `x` (with `last` the last
    odd state seen so far), the first arrival at 5 is in exactly `t` further
    shortcut steps, all values before arrival are > 5, and the last odd
    state before arrival is `branch`. -/
def go (branch : Nat) : Nat -> Nat -> Nat -> Bool
  | 0, x, last => (x == 5) && (last == branch)
  | t + 1, x, last =>
      cond (Nat.ble x 5) false
        (go branch t (Tstep x) (cond (x % 2 == 1) x last))

/-- Balanced count of `q in [lo, lo + 2^k)` with `q < M` and `Q q = true`. -/
def countK (M : Nat) (Q : Nat -> Bool) : Nat -> Nat -> Nat
  | 0, lo => cond (Nat.ble (lo + 1) M && Q lo) 1 0
  | k + 1, lo => countK M Q k lo + countK M Q k (lo + 2 ^ k)

theorem countK_eq_filter_range (M : Nat) (Q : Nat -> Bool) :
    ∀ k lo, countK M Q k lo
      = ((List.range (2 ^ k)).filter
          (fun t => decide (lo + t < M) && Q (lo + t))).length
  | 0, lo => by
      by_cases hlt : lo < M
      · have hb : Nat.ble (lo + 1) M = true := Nat.ble_eq_true_of_le (by omega)
        cases hQ : Q lo <;> simp [countK, hb, hQ, hlt]
      · have hb : Nat.ble (lo + 1) M = false := by
          cases hb : Nat.ble (lo + 1) M with
          | false => rfl
          | true => exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
        simp [countK, hb, hlt]
  | k + 1, lo => by
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]; omega
      rw [countK, countK_eq_filter_range M Q k lo,
        countK_eq_filter_range M Q k (lo + 2 ^ k), hpow, List.range_add,
        List.filter_append, List.length_append]
      congr 1
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro t _
      have : lo + (2 ^ k + t) = lo + 2 ^ k + t := by omega
      simp only [Function.comp_apply, this]

theorem filter_range_guard (Q : Nat -> Bool) {a b : Nat} (h : a ≤ b) :
    ((List.range b).filter (fun t => decide (t < a) && Q t)).length
      = ((List.range a).filter Q).length := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  have hempty : (List.range c).filter
      ((fun t => decide (t < a) && Q t) ∘ fun x => a + x) = [] := by
    rw [List.filter_eq_nil_iff]
    intro t _ htrue
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq] at htrue
    omega
  rw [hempty]
  simp only [List.length_nil, Nat.add_zero]
  congr 1
  apply List.filter_congr
  intro t ht
  simp [List.mem_range.mp ht]

/-- Generic packaging: a `countK` value is the filter-length over `range M`. -/
theorem countK_filter (M K : Nat) (Q : Nat -> Bool) (hM : M ≤ 2 ^ K) :
    countK M Q K 0 = ((List.range M).filter Q).length := by
  have h := countK_eq_filter_range M Q K 0
  simp only [Nat.zero_add] at h
  rw [filter_range_guard _ hM] at h
  exact h



/-- j = 24 analogue, U arm: window t = 116, 1278 starts, U = 6. -/
theorem countU24 :
    countK 1278 (fun q => go 13 116 (10021 + 13122 * q) 0) 11 0 = 6 := by
  decide +kernel

/-- j = 24 analogue, V arm: window t = 116, 319 starts, V = 3. -/
theorem countV24 :
    countK 319 (fun q => go 53 116 (4 * (10021 + 13122 * q) + 1) 0) 9 0 = 3 := by
  decide +kernel

/-- Filter-over-range form of `countU24`. -/
theorem countU24_filter :
    ((List.range 1278).filter
      (fun q => go 13 116 (10021 + 13122 * q) 0)).length = 6 := by
  rw [← countK_filter 1278 11 _ (by decide)]
  exact countU24

/-- Filter-over-range form of `countV24`. -/
theorem countV24_filter :
    ((List.range 319).filter
      (fun q => go 53 116 (4 * (10021 + 13122 * q) + 1) 0)).length = 3 := by
  rw [← countK_filter 319 9 _ (by decide)]
  exact countV24

#print axioms countU24_filter
#print axioms countV24_filter


end TwoBranchCensus
