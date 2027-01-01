import Mathlib

/-!
# Pruning / transfers / `oa = 0` impossibility (abstract core)

Part `lean-5805bfcf0f75`.  Abstract algebra for the exact `L_min`
table / pairing skeleton in Step-on-S single-class pricing toward
`noDivergentOrbit`/`noNontrivialCycle`:

* `oa = 0` impossible for `d ≥ 2`: the C lower bound
  `Cb ≥ 2 * 3^d - 2^(d+1)` (i.e. `2 * (3^d - 2^d)`) exceeds the class
  value `3^d - 1`, since `3^d + 1 > 2^(d+1)` for `d ≥ 2`.
* Position-1 transfer algebra: toggling the position-1 odd in `b`
  (`Cb' = Cb ± 2 * 3^(ob-1)`-form contributions, given as explicit
  hypotheses) moves the class parameter `d ↔ d + 1`; toggling in `a`
  moves `d → d + 1` (remove) / `d - 1` (insert), same `L`.
* `L_min` corollary: if every `(2k+1)`-class at length `L` transfers
  to a `2k`-class at the same `L` (explicit hypothesis), then
  `L_min (2k+1) ≤ L_min (2k)` whenever the latter is attained.

Pruning path bound and realizability iff are NOT proved here; they
remain explicit remaining goals (coin-path definition lives in the
source notes).  `mu`/`Gamma` paper-only.  Collatz is not proved.
-/

namespace PruningTransfers

/-- Key numeric inequality: `2^(d+1) < 3^d + 1` for `d ≥ 2`. -/
theorem pow_ineq {d : ℕ} (hd : 2 ≤ d) : 2 ^ (d + 1) < 3 ^ d + 1 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h3 : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h4 : (2 : ℕ) ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
    have h5 : (3 : ℕ) ^ (n + 1) = 3 * 3 ^ n := by
      rw [pow_succ']
    omega

/-- `oa = 0` impossible for `d ≥ 2` given the C lower bound
`2 * (3^d - 2^d) ≤ Cb` and class equation `Cb = 3^d - 1`
(`Ca = 0` when `oa = 0`). -/
theorem oa_zero_impossible {Cb d : ℕ} (hd : 2 ≤ d)
    (hbound : 2 * (3 ^ d - 2 ^ d) ≤ Cb) (hclass : Cb = 3 ^ d - 1) :
    False := by
  have h1 := pow_ineq hd
  have h2 : 2 ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
  have h3 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
  have hbound' : 2 * 3 ^ d ≤ Cb + 2 * 2 ^ d := by omega
  have h6 : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  omega

/-- Position-1 toggle in `b`, insert direction: if
`Cb - Ca = 3^oa * (3^d - 1)` and inserting the position-1 odd adds
`3^oa * 3^d * 2` to `Cb` (explicit contribution hypothesis, `ob = oa + d`
bookkeeping in the source note), the new pair is a `(d+1)`-class up to
the stated correction; here the exact algebra: new difference equals
`3^oa * (3^(d+1) - 1)` iff the added contribution is
`3^oa * (3^(d+1) - 3^d)`. -/
theorem transfer_b_insert {Ca Cb Cb' : ℤ} {oa d : ℕ}
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (hadd : Cb' - Cb = 3 ^ oa * (3 ^ (d + 1) - 3 ^ d)) :
    Cb' - Ca = 3 ^ oa * (3 ^ (d + 1) - 1) := by
  have e1 : (3 : ℤ) ^ oa * (3 ^ (d + 1) - 1)
      = 3 ^ oa * (3 ^ d - 1) + 3 ^ oa * (3 ^ (d + 1) - 3 ^ d) := by ring
  linarith [hdiff, hadd, e1]

/-- Position-1 toggle in `b`, remove direction: `(d+1)`-class becomes
`d`-class when the removed contribution matches. -/
theorem transfer_b_remove {Ca Cb Cb' : ℤ} {oa d : ℕ}
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ (d + 1) - 1))
    (hsub : Cb - Cb' = 3 ^ oa * (3 ^ (d + 1) - 3 ^ d)) :
    Cb' - Ca = 3 ^ oa * (3 ^ d - 1) := by
  have e1 : (3 : ℤ) ^ oa * (3 ^ (d + 1) - 1)
      = 3 ^ oa * (3 ^ d - 1) + 3 ^ oa * (3 ^ (d + 1) - 3 ^ d) := by ring
  linarith [hdiff, hsub, e1]

/-- Position-1 toggle in `a`, remove direction: removing the
position-1 odd from `a` (contribution hypothesis) moves `d → d + 1`
with `oa → oa - 1` bookkeeping given by `3^oa = 3 * 3^(oa-1)`. -/
theorem transfer_a_remove {Ca Cb Ca' : ℤ} {oa d : ℕ} (hoa : 1 ≤ oa)
    (hdiff : Cb - Ca = 3 ^ oa * (3 ^ d - 1))
    (hsub : Ca - Ca' = 3 ^ (oa - 1) * (3 ^ (d + 1) - 3 ^ d)
      - 2 * 3 ^ (oa - 1) * (3 ^ d - 1)) :
    Cb - Ca' = 3 ^ (oa - 1) * (3 ^ (d + 1) - 1) := by
  have hpow : (3 : ℤ) ^ oa = 3 * 3 ^ (oa - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, oa = m + 1 := ⟨oa - 1, by omega⟩
    rw [show m + 1 - 1 = m from rfl, pow_succ]
    ring
  have e1 : (3 : ℤ) ^ oa * (3 ^ d - 1)
      = 3 ^ (oa - 1) * (3 ^ (d + 1) - 1)
        - (3 ^ (oa - 1) * (3 ^ (d + 1) - 3 ^ d)
          - 2 * 3 ^ (oa - 1) * (3 ^ d - 1)) := by
    rw [hpow]; ring
  linarith [hdiff, hsub, e1]

/-- `L_min` corollary, abstract form: if `Lmin` is a length function
and every length attained at `2k` is also attained at `2k + 1`
(transfer hypothesis), then `Lmin (2k + 1) ≤ Lmin (2k)` provided
`Lmin (2k + 1)` is the minimum of attained lengths at `2k + 1`. -/
theorem lmin_corollary {attained : ℕ → ℕ → Prop} {Lmin : ℕ → ℕ} {k : ℕ}
    (htransfer : ∀ L, attained (2 * k) L → attained (2 * k + 1) L)
    (hatt : attained (2 * k) (Lmin (2 * k)))
    (hmin : ∀ L, attained (2 * k + 1) L → Lmin (2 * k + 1) ≤ L) :
    Lmin (2 * k + 1) ≤ Lmin (2 * k) :=
  hmin _ (htransfer _ hatt)

end PruningTransfers
