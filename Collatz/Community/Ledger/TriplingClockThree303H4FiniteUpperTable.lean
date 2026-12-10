import Mathlib

/-!
# 303 height four: kernel check of the −17 finite candidate table (n-57d3883b20)

A line-by-line port of `finite_upper.py` from findings n-57d3883b20 (attachment SHA-256
`715e25c0dc59af3ff921accca57af8646808df00d34fdfc0a2c6d441d425201e`), the finite table behind
the H = 4 slice of the tripling profile (3;0,3): `B = 1531 + 2304*j`, `v = 5167 + 7776*j`,
upper start `(x, y, α) = (-17, 307, 27/8)`. Requested as Lean part lean-b6d25a47f84b
(from @williamblount's thinking part "303 H=4: break the −17 upper prefix at strictly less
than the original parent").

Everything is evaluated by the kernel (`decide +kernel`); there is no `native_decide`, no
well-founded recursion and no rational arithmetic: every rational `2^p 3^q` is a pair of
naturals `snum p q / sden p q`, every signed point is `b / 3^k` in lowest terms, and every
comparison of the script is cross-multiplied by positive denominators.

Port of the script, by line numbers of `finite_upper.py`:
* 10–23  `lambda_margin`, `seed_summary`: every seed `1..864` reaches `1` inside the
  109-step loop; the running maxima are `peak = 125252`, `length = 108`.
* 24–29  `neg_seeds`: every seed `-16..-1` reaches `-1` or `-5` within 500 steps.
* 30–32  `lambda_bounds`: `(324 λ^125)^2 > (peak+17)^2 (16+11·125+10)/16` and
  `λ^2 > (16+11·126+10)/(16+11·125+10)`, `λ = 2187/2048`.
* 34–42  `cycle_build`: the eleven-step signed cycle from `(-17, p, q) = (-17, -3, 3)`
  returns to `(-17, -14, 10)` (shift `(p,q) ↦ (p-11, q+7)`) with eleven distinct vertices.
* 44–62  `reachLoop` is `reachable` verbatim (1501 iterations); `reachFast` adds the exit
  "a nonnegative integer never reaches a negative cycle", proved equal (`reachFast_eq`).
* 64–77  `progression p` is `positive_progression(p)`: the exponents `q` with
  `1/96 ≤ 2^p 3^q ≤ 9`, found by the same three loops (fuel exhaustion is checked away by
  `progressions_ok`).
* 87–102  `fracCands`: the fractional-`y` R candidates.
* 104–121  `intCands`: the integral-`y` R, G and interval candidates.
* 123–125  `cands_length`, `cand_counts`, `survivors_eq`.

A candidate is `(kind, at_cap, b, k, p, q)`: kind `0` fractional R, `1` integral R,
`2` integral G, `3` integral interval; `x = b / 3^k` is its signed point (the script's
`x.numerator / x.denominator`), and `a = 2^p 3^q`. The script's totals
`{fractionalR: 6216, intG: 1206, intR: 1303, intInterval: 24}` (8,749 in all, exactly one
G and one R at the cap) and its single survivor are reproduced:

`survivors_eq : cands.filter reachCand = [(1, true, -46, 0, 0, 2)]`,

that is R at `(x, y, p, q) = (-46, 818, 0, 2)` with `a = 9`, whose helper costs exactly
`(1, 0)`, i.e. `B` (`(x+1)/9 = -5 = B₂`, `(y+1)/9 = 91 = B₃`; `survivor_cost`).

Scope. This certifies the finite computation of n-57d3883b20 exactly as scripted; the
reduction of the unbounded word problem to this table (the bounds `f ≤ 1374`, inverse
length `≤ 1480`, `p ∈ [-1377, 105]`) is the note's pen-and-paper argument and is not
formalised here.
-/

namespace CollatzConjecture.TriplingClockThree303H4FiniteUpperTable

/-- Python's `shortcut(x) = (3*x+1)//2 if x%2 else x//2` on `ℤ` (`Int` division by a
positive literal is floor division and `%` is the nonnegative remainder, as in Python). -/
def sc (x : ℤ) : ℤ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-! ## Lines 10–32: the numerical side conditions -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Line 10: `(2187-2048)*16 > 2048`. -/
theorem lambda_margin : (2187 - 2048) * 16 > 2048 := by decide

/-- The loop `for j in range(109): if y==1: break; y=shortcut(y); top=max(top,y)`.
`seedLoop f j y top` runs the remaining `f` iterations from index `j` and returns
`(j, y, top)` with Python's value of `j` after the loop. -/
def seedLoop : ℕ → ℕ → ℤ → ℤ → ℕ × ℤ × ℤ
  | 0, j, y, top => (j - 1, y, top)
  | f + 1, j, y, top =>
    if y = 1 then (j, y, top) else seedLoop f (j + 1) (sc y) (max top (sc y))

/-- One seed of lines 13–20, starting from `y = top = seed`. -/
def seedRun (seed : ℕ) : ℕ × ℤ × ℤ := seedLoop 109 0 seed seed

/-- Seeds `1..n`: (every final `y` is `1`, `peak`, `length`). -/
def seedSummary : ℕ → Bool × ℤ × ℕ
  | 0 => (true, 0, 0)
  | n + 1 =>
    let s := seedSummary n
    let r := seedRun (n + 1)
    (s.1 && decide (r.2.1 = 1), max s.2.1 r.2.2, max s.2.2 r.1)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Lines 11–23: `assert y==1` for every seed and `assert (peak,length)==(125252,108)`. -/
theorem seed_summary : seedSummary 864 = (true, 125252, 108) := by decide +kernel

/-- The loop of lines 25–28. -/
def negLoop : ℕ → ℤ → ℤ
  | 0, x => x
  | f + 1, x => if x = -1 ∨ x = -5 then x else negLoop f (sc x)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Lines 24–29: the seeds `-16..-1` reach `-1` or `-5` within 500 steps. -/
theorem neg_seeds :
    (List.range 16).all (fun s => decide (negLoop 500 (-1 - (s : ℤ)) = -1 ∨
      negLoop 500 (-1 - (s : ℤ)) = -5)) = true := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Lines 30–32, cross-multiplied: `(324 λ^125)^2 > (125252+17)^2 · 1401/16` and
`λ^2 > 1412/1401` with `λ = 2187/2048`. -/
theorem lambda_bounds :
    (125252 + 17) ^ 2 * (16 + 11 * 125 + 10) * 2048 ^ 250 < 324 ^ 2 * 16 * 2187 ^ 250 ∧
      (16 + 11 * 126 + 10) * 2048 ^ 2 < (16 + 11 * 125 + 10) * 2187 ^ 2 := by
  decide +kernel

/-! ## Lines 34–42: the signed −17 cycle -/

/-- `cycle`: the vertex `x` with its `(p, q)`, in cycle order. -/
def cycleTable : List (ℤ × ℤ × ℤ) :=
  [(-17, -3, 3), (-25, -4, 4), (-37, -5, 5), (-55, -6, 6), (-82, -7, 7), (-41, -8, 7),
   (-61, -9, 8), (-91, -10, 9), (-136, -11, 10), (-68, -12, 10), (-34, -13, 10)]

/-- The loop of lines 36–40: records `(x, p, q)`, then `p -= 1; q += x%2; x = shortcut(x)`. -/
def cycleBuild : ℕ → ℤ → ℤ → ℤ → List (ℤ × ℤ × ℤ) × (ℤ × ℤ × ℤ)
  | 0, x, p, q => ([], (x, p, q))
  | n + 1, x, p, q =>
    let r := cycleBuild n (sc x) (p - 1) (q + x % 2)
    ((x, p, q) :: r.1, r.2)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Lines 34–42: the loop produces `cycleTable`, ends at `(-17, -14, 10)`, and the eleven
vertices are distinct. -/
theorem cycle_build :
    cycleBuild 11 (-17) (-3) 3 = (cycleTable, (-17, -14, 10)) ∧
      (cycleTable.map (·.1)).Nodup := by
  decide +kernel

/-- `cycle[b]`: the `(p, q)` recorded at the vertex `b`, if `b` is on the cycle. -/
def cycleLookup (b : ℤ) : Option (ℤ × ℤ) :=
  (cycleTable.find? (fun e => decide (e.1 = b))).map (fun e => (e.2.1, e.2.2))

/-! ## Lines 44–62: `reachable` -/

/-- `reachable` of lines 44–62 on `x = b / 3^k` in lowest terms (`d = 3^k`), with `f`
iterations of the `for` loop left. An odd step with `d > 1` is
`b = (3b+d)//2; b //= 3; d //= 3`, which is `(b + 3^(k-1)) / 2` over `3^(k-1)`. -/
def reachLoop : ℕ → ℤ → ℕ → ℤ → ℤ → Bool
  | 0, _, _, _, _ => false
  | f + 1, b, 0, p, q =>
    match cycleLookup b with
    | some (pp, qq) => decide ((p - pp) % 11 = 0) && decide (7 * (pp - p) = 11 * (q - qq))
    | none => if b = -1 ∨ b = -5 then false else reachLoop f (sc b) 0 (p - 1) (q + b % 2)
  | f + 1, b, k + 1, p, q =>
    if b % 2 = 1 then reachLoop f ((b + 3 ^ k) / 2) k (p - 1) (q + 1)
    else reachLoop f (b / 2) (k + 1) (p - 1) q

/-- `reachLoop` with one extra exit: a nonnegative integer `b` returns `false`. -/
def reachFast : ℕ → ℤ → ℕ → ℤ → ℤ → Bool
  | 0, _, _, _, _ => false
  | f + 1, b, 0, p, q =>
    match cycleLookup b with
    | some (pp, qq) => decide ((p - pp) % 11 = 0) && decide (7 * (pp - p) = 11 * (q - qq))
    | none =>
      if 0 ≤ b then false
      else if b = -1 ∨ b = -5 then false else reachFast f (sc b) 0 (p - 1) (q + b % 2)
  | f + 1, b, k + 1, p, q =>
    if b % 2 = 1 then reachFast f ((b + 3 ^ k) / 2) k (p - 1) (q + 1)
    else reachFast f (b / 2) (k + 1) (p - 1) q

theorem cycleTable_neg : ∀ e ∈ cycleTable, e.1 < 0 := by decide

theorem cycleLookup_eq_none {b : ℤ} (hb : 0 ≤ b) : cycleLookup b = none := by
  unfold cycleLookup
  cases h : cycleTable.find? (fun e => decide (e.1 = b)) with
  | none => rfl
  | some e =>
    have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    have hneg := cycleTable_neg e hm
    simp only [decide_eq_true_eq] at hp
    omega

theorem sc_nonneg {b : ℤ} (hb : 0 ≤ b) : 0 ≤ sc b := by
  unfold sc
  split <;> omega

/-- Nonnegative integers stay nonnegative integers, so the loop runs out without meeting
the cycle, `-1` or `-5`. -/
theorem reachLoop_nonneg : ∀ (f : ℕ) (b p q : ℤ), 0 ≤ b → reachLoop f b 0 p q = false
  | 0, _, _, _, _ => by simp [reachLoop]
  | f + 1, b, p, q, hb => by
    have h1 : b ≠ -1 := by omega
    have h2 : b ≠ -5 := by omega
    simp only [reachLoop, cycleLookup_eq_none hb, h1, h2, or_self, ite_false]
    exact reachLoop_nonneg f (sc b) (p - 1) (q + b % 2) (sc_nonneg hb)

theorem reachFast_eq :
    ∀ (f : ℕ) (b : ℤ) (k : ℕ) (p q : ℤ), reachFast f b k p q = reachLoop f b k p q
  | 0, _, _, _, _ => by simp [reachFast, reachLoop]
  | f + 1, b, 0, p, q => by
    by_cases hb : 0 ≤ b
    · rw [reachLoop_nonneg (f + 1) b p q hb]
      simp [reachFast, cycleLookup_eq_none hb, hb]
    · simp only [reachFast, reachLoop, hb, ite_false, reachFast_eq f]
  | f + 1, b, k + 1, p, q => by
    simp only [reachFast, reachLoop, reachFast_eq f]

/-! ## Lines 64–77: `positive_progression` -/

/-- Numerator of `2^p 3^q`. -/
def snum (p q : ℤ) : ℕ := 2 ^ p.toNat * 3 ^ q.toNat

/-- Denominator of `2^p 3^q` (coprime to `snum p q`). -/
def sden (p q : ℤ) : ℕ := 2 ^ (-p).toNat * 3 ^ (-q).toNat

/-- `2^p 3^q ≥ 1/96`. -/
def ge96 (p q : ℤ) : Bool := decide (sden p q ≤ 96 * snum p q)

/-- `2^p 3^q ≤ 9`. -/
def le9 (p q : ℤ) : Bool := decide (snum p q ≤ 9 * sden p q)

/-- `while a/3 >= 1/96: a /= 3; q -= 1` (`none` if the fuel runs out). -/
def progDown : ℕ → ℤ → ℤ → Option ℤ
  | 0, _, _ => none
  | f + 1, p, q => if ge96 p (q - 1) then progDown f p (q - 1) else some q

/-- `while a < 1/96: a *= 3; q += 1`. -/
def progUp : ℕ → ℤ → ℤ → Option ℤ
  | 0, _, _ => none
  | f + 1, p, q => if ge96 p q then some q else progUp f p (q + 1)

/-- `while a <= 9: yield q,a; a *= 3; q += 1`. -/
def progCollect : ℕ → ℤ → ℤ → Option (List ℤ)
  | 0, _, _ => none
  | f + 1, p, q => if le9 p q then (progCollect f p (q + 1)).map (q :: ·) else some []

/-- `positive_progression(p)`, starting from `q = (-p*2)//3`. -/
def progression (p : ℤ) : Option (List ℤ) :=
  match progDown 200 p ((-p * 2) / 3) with
  | none => none
  | some q1 =>
    match progUp 200 p q1 with
    | none => none
    | some q2 => progCollect 20 p q2

/-- The exponents `q` produced for `p` (empty if a loop ran out of fuel, which
`progressions_ok` excludes). -/
def progs (p : ℤ) : List ℤ := (progression p).getD []

/-! ## Lines 79–121: the candidates -/

/-- A candidate `(kind, at_cap, b, k, p, q)`; see the module docstring. -/
abbrev Cand := ℕ × Bool × ℤ × ℕ × ℤ × ℤ

/-- Numerator of `delta = 96·2^p 3^q = 2^(p+5) 3^(q+1)` in lowest terms. -/
def dnum (p q : ℤ) : ℕ := snum (p + 5) (q + 1)

/-- Denominator of `delta`. -/
def dden (p q : ℤ) : ℕ := sden (p + 5) (q + 1)

/-- `rem(n/d, 81)`: the residue `r < 81` with `r·d ≡ n (mod 81)` (unique for the
denominators `2^m` met below, where Python uses `pow(d,-1,81)`). -/
def rem81 (n d : ℕ) : ℕ := ((List.range 81).find? (fun r => decide ((r * d) % 81 = n % 81))).getD 0

/-- Lines 90–102 at one `(p, q)`: the fractional-`y` R candidates. -/
def fracCands (p q : ℤ) : List Cand :=
  let an : ℤ := snum p q
  let ad : ℤ := sden p q
  let dn : ℤ := dnum p q
  let dd : ℤ := dden p q
  if q < -1 ∨ dn < 162 * dd then []
  else
    let r : ℤ := (8 - (rem81 (dnum p q) (dden p q) : ℤ)) % 81
    let start : ℤ := -864 + (r + 864) % 81
    ((List.range 11).map (fun i => start + 81 * (i : ℤ))).filterMap fun x =>
      if -16 ≤ x then none
      else if x * dd + dn < 145 * dd then none
      else
        let lt := decide (an < 9 * ad)
        let eq := decide (an = 9 * ad)
        let c2 := (x + 1) * ad + 5 * an
        if lt || (eq && decide (c2 ≤ 0)) then some (0, eq && decide (c2 = 0), x, 0, p, q)
        else none

/-- Lines 111–121 for one `y = v` of kind `1` (R), `2` (G) or `3` (interval):
`x = v - delta = b / 3^m`, kept when `x ≤ -1` and the cost is at most `(1, 0)`. -/
def intMk (p q : ℤ) (kind : ℕ) (v : ℤ) : Option Cand :=
  let an : ℤ := snum p q
  let ad : ℤ := sden p q
  let dn : ℤ := dnum p q
  let dd : ℤ := dden p q
  let m : ℕ := (-(q + 1)).toNat
  let b := v * dd - dn
  if -dd < b then none
  else
    let lt : Bool :=
      if kind = 1 then decide (an < 9 * ad) else if kind = 2 then decide (an < ad)
      else decide (38 * an < ad)
    let eq : Bool :=
      if kind = 1 then decide (an = 9 * ad) else if kind = 2 then decide (an = ad)
      else decide (38 * an = ad)
    let c2 : ℤ := if kind = 1 then (b + dd) * ad + 5 * an * dd else b * ad + 5 * an * dd
    if lt || (eq && decide (c2 ≤ 0)) then some (kind, eq && decide (c2 = 0), b, m, p, q)
    else none

/-- Lines 107–121 at one `(p, q)`: `range(8,865,81)` (R), `range(1,97,9)` (G),
`range(1,4)` (interval). -/
def intCands (p q : ℤ) : List Cand :=
  ((List.range 11).map (fun i => (8 : ℤ) + 81 * i)).filterMap (intMk p q 1) ++
  ((List.range 11).map (fun i => (1 : ℤ) + 9 * i)).filterMap (intMk p q 2) ++
  ((List.range 3).map (fun i => (1 : ℤ) + i)).filterMap (intMk p q 3)

/-- `range(lo, lo+n)`. -/
def pRange (lo : ℤ) (n : ℕ) : List ℤ := (List.range n).map (fun i => lo + i)

/-- `range(-1377,-5)`. -/
def fracPs : List ℤ := pRange (-1377) 1372

/-- `range(-5,106)`. -/
def intPs : List ℤ := pRange (-5) 111

def fracAt (p : ℤ) : List Cand := (progs p).flatMap (fracCands p)

def intAt (p : ℤ) : List Cand := (progs p).flatMap (intCands p)

/-- All candidates, in the script's order. -/
def cands : List Cand := fracPs.flatMap fracAt ++ intPs.flatMap intAt

/-- `reachable(x, p, q)` of a candidate. -/
def reachCand (c : Cand) : Bool := reachLoop 1501 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2

/-- The script's `totals[(kind, at_cap)]`. -/
def countOf (kind : ℕ) (cap : Bool) : ℕ :=
  (cands.filter (fun c => c.1 == kind && c.2.1 == cap)).length

/-! ## Lines 123–125: the table -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- No loop of `positive_progression` runs out of fuel. -/
theorem progressions_ok :
    (fracPs ++ intPs).all (fun p => (progression p).isSome) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- 8,749 candidates. -/
theorem cands_length : cands.length = 8749 := by
  simp only [cands, List.length_append, List.length_flatMap]
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- The script's `totals`: fractional R 6216 (none at the cap), integral R 1302 + 1 at the
cap, integral G 1205 + 1 at the cap, interval 24 (none at the cap). -/
theorem cand_counts :
    [countOf 0 false, countOf 0 true, countOf 1 false, countOf 1 true,
      countOf 2 false, countOf 2 true, countOf 3 false, countOf 3 true] =
      [6216, 0, 1302, 1, 1205, 1, 24, 0] := by
  simp only [countOf, cands, List.filter_append, List.length_append, List.filter_flatMap,
    List.length_flatMap]
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- Line 125: the only candidate whose signed point reaches the −17 cycle with matching
slope is R at `(x, y, p, q) = (-46, 818, 0, 2)`, at the cap. -/
theorem survivors_eq : cands.filter reachCand = [(1, true, -46, 0, 0, 2)] := by
  have h : reachCand = fun c => reachFast 1501 c.2.2.1 c.2.2.2.1 c.2.2.2.2.1 c.2.2.2.2.2 := by
    funext c
    exact (reachFast_eq _ _ _ _ _).symm
  rw [h]
  decide +kernel

/-- The survivor: `a = 2^0 3^2 = 9`, `y = x + 96a = 818`, helper cost
`(a/9, (x+1)/9 + 5a/9) = (1, 0)`, i.e. exactly `B`, with `(x+1)/9 = -5 = B₂` and
`(y+1)/9 = 91 = B₃`. -/
theorem survivor_cost :
    snum 0 2 = 9 ∧ sden 0 2 = 1 ∧ (-46 : ℤ) + 96 * 9 = 818 ∧
      ((-46 : ℤ) + 1) / 9 = -5 ∧ ((818 : ℤ) + 1) / 9 = 91 ∧ ((-46 : ℤ) + 1) + 5 * 9 = 0 := by
  decide +kernel

end CollatzConjecture.TriplingClockThree303H4FiniteUpperTable
