import Mathlib

/-!
# Separating completions for the v-prime cut (lean-c, `lean-5c527b294b14`)

Fixed mod-16 key `(g, ba, fa, d, ss, ra, rh, da16, dh16)`
`= (2, 26, 17, 0, 1, 5, 14, 1, 11)`, `T0 = 20`, L = 4 block tree
generalized to mod 256 (note `n-1c3801d2b9` sec. 1).  Here
`bmin 41 = bmin 40 = 26`, so terminal slacks are `sa' = oa`,
`sh' = oh`, and no path is pruned (`ba = bh = 26`).  A good terminal
has `g' = 1`, i.e. `oh + 1 = oa`, with `oa ≥ 2`, `oh ≥ 2`.  Its leaf
weight `alpha * (1 + (oa - 4p) / m)` at fixed `m` depends only on
`(oa, oh)`, so the share statement is proved for an arbitrary weight
function `w oa oh` with `0 < w 3 2`: both completions have exactly
one good terminal, of type `(oa, oh) = (3, 2)`, hence identical good
weight `w 3 2`; but the terminal residues are `(10, 0)` for
`(xa, xh) = (5, 14)` and `(15, 7)` for `(xa, xh) = (245, 254)`, so
the `v' > 2` cut (`xa' = xh'` mod 8) has weight `0` in the first
completion and full weight `w 3 2` in the second.  The two
completions agree mod 16.  Exact check:
`audit/verify_lean_c_separating.py` ALL PASS.

Connection: the v-prime cut is not determined by the mod-16 law, so
tau regeneration needs mod-256 law or a correlation scalar; this is
one half of `lean-5c527b294b14` feeding uniform `cond_g`, `F'` floor
and iterable `rho < 1` toward `StepOnS`.  Supports only; Collatz is
not proved, and census realizability of the extreme completions is
not claimed.
-/

namespace VPrimeCutSeparating

/-- Terminal list of the L = 4 tree: entries `(oa, oh, xa', xh')`.
`go n mod xa xh da dh oa oh` runs `n` further block steps at the
given modulus, branching on `c ∈ {0, 1}` with `xa + c * da`. -/
def go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | 0, _, xa, xh, _, _, oa, oh => [(oa, oh, xa, xh)]
  | n + 1, mod, xa, xh, da, dh, oa, oh =>
      [0, 1].flatMap fun c =>
        let xac := (xa + c * da) % mod
        let xhc := (xh + c * dh) % mod
        let bita := xac % 2
        let bith := xhc % 2
        let mod2 := mod / 2
        let ya := (if bita = 1 then (3 * xac + 1) / 2 else xac / 2) % mod2
        let yh := (if bith = 1 then (3 * xhc + 1) / 2 else xhc / 2) % mod2
        go n mod2 ya yh (da * (if bita = 1 then 3 else 1) % mod2)
          (dh * (if bith = 1 then 3 else 1) % mod2) (oa + bita) (oh + bith)

/-- Good terminal: `g' = 1` and both terminal slacks at least 2. -/
def good (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (t.2.1 + 1 == t.1) && (2 ≤ t.1) && (2 ≤ t.2.1)

/-- Good terminal in the v-prime cut: residues equal mod 8. -/
def cut (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  good t && (t.2.2.1 % 8 == t.2.2.2 % 8)

/-- The two completions agree mod 16 (same mod-16 key). -/
theorem completions_agree_mod16 : 245 % 16 = 5 ∧ 254 % 16 = 14 := by
  decide

/-- Completion `(5, 14)`: exactly one good terminal, residues
`(10, 0)`, unequal mod 8, so the v-prime cut share is 0. -/
theorem good_filter_five :
    (go 4 256 5 14 1 11 0 0).filter good = [(3, 2, 10, 0)] := by
  decide

/-- Completion `(245, 254)`: exactly one good terminal, residues
`(15, 7)`, equal mod 8, so the v-prime cut share is 1. -/
theorem good_filter_245 :
    (go 4 256 245 254 1 11 0 0).filter good = [(3, 2, 15, 7)] := by
  decide

/-- Total weight of a terminal list under a weight `w oa oh`. -/
def weight (w : ℕ → ℕ → ℝ) (ts : List (ℕ × ℕ × ℕ × ℕ)) : ℝ :=
  (ts.map fun t => w t.1 t.2.1).sum

/-- Separating statement: identical good weight `w 3 2 > 0` for both
completions, but cut weight `0` versus full `w 3 2`. -/
theorem separating (w : ℕ → ℕ → ℝ) (_hw : 0 < w 3 2) :
    weight w ((go 4 256 5 14 1 11 0 0).filter good) = w 3 2
      ∧ weight w ((go 4 256 245 254 1 11 0 0).filter good) = w 3 2
      ∧ weight w ((go 4 256 5 14 1 11 0 0).filter cut) = 0
      ∧ weight w ((go 4 256 245 254 1 11 0 0).filter cut) = w 3 2 := by
  have h1 : (go 4 256 5 14 1 11 0 0).filter cut = [] := by decide
  have h2 : (go 4 256 245 254 1 11 0 0).filter cut = [(3, 2, 15, 7)] := by
    decide
  rw [good_filter_five, good_filter_245, h1, h2]
  simp [weight]

end VPrimeCutSeparating
