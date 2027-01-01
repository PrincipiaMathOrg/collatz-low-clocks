import Mathlib

/-!
# 303 H=4: kernel check of the −17 mixed-point candidate table

This file is a kernel-checked port of `finite_upper.py` from findings note n-57d3883b20 ("303 H=4: complete
finite-word gate exclusion at the −17 mixed point", @williamblount). It checks the finite part of that note:

* `forward_table`, `peak_attained`, `length_attained`: every integer `1 ≤ s ≤ 864` reaches `1` under the
  shortcut map within 108 steps and never exceeds 125252. Both bounds are attained, at seed 703.
* `negative_table`: every integer `-16 ≤ s ≤ -1` reaches `-1` or `-5` within 500 steps.
* `lambda_margin`, `lambda_bound_125`, `lambda_ratio`: the three numerical inequalities for `λ = 2187/2048`.
* `cycleData_eq`: the signed −17 cycle with its slope bookkeeping, starting from `(x,p,q)=(-17,-3,3)` and
  shifting by `(p,q) ↦ (p-11,q+7)` per lap.
* `fractional_table`: every fractional-`y` R candidate (`p ∈ [-1377,-6]`) fails the native membership test
  `reach`. `fracCount_eq` counts 6,216 such candidates.
* `integral_R`, `integral_G`, `integral_interval`: every integral-`y` candidate (`p ∈ [-5,105]`) fails `reach`,
  except the single R candidate `(x,y,p,q)=(-46,818,0,2)`. `intCounts_eq` gives 1,302+1 R, 1,205+1 G and 24
  interval candidates. Together with the fractional ones that is 8,749 candidates.
* `survivor_reachable`, `survivor_at_cap`, `survivor_coordinates`: the survivor passes the test. Its cost is
  exactly `(1,0)`, so its helper is `B` itself, and `(x+1)/9=-5=B₂`, `(y+1)/9=91=B₃`.
* `gate_identities`: on the whole band `B=1531+2304j`, `v=5167+7776j`, the word DID takes `v` to `9B-1`, with
  the ternary guards, and R returns exactly `B`. The signed and ternary centres are also checked here.

`reach` is the script's `reachable` unchanged: 1501 moves, the cycle test, then the `-1`/`-5` test. The kernel
runs the equivalent `reachF`, which also stops once the state is a nonnegative integer. Such an orbit stays
nonnegative and cannot meet the negative cycles. `reachF_eq` proves the two functions agree on every input.

Scope: this proves the finite table and nothing more. The reduction of the unbounded word grammar to this table
(the bounds `f ≤ 1374` and inverse length `≤ 1480`) is a separate part. So is the semantic H=4 comparison.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

namespace CollatzConjecture.Tripling303MinusSeventeenTable

/-- The signed shortcut map on `ℤ` (Python `shortcut`): `(3x+1)/2` for odd `x`, `x/2` for even `x`. -/
def sc (x : ℤ) : ℤ := if x % 2 = 1 then (3 * x + 1) / 2 else x / 2

/-! ## Forward table on `1..864` -/

/-- Within `n` steps the orbit of `y` reaches `1`, and it stays `≤ cap` until then. -/
def hitsOne : ℕ → ℤ → ℤ → Bool
  | 0, cap, y => y == 1 && decide (y ≤ cap)
  | n + 1, cap, y => decide (y ≤ cap) && (y == 1 || hitsOne n cap (sc y))

theorem hitsOne_spec (n : ℕ) (cap y : ℤ) (h : hitsOne n cap y = true) :
    ∃ j ≤ n, sc^[j] y = 1 ∧ ∀ i ≤ j, sc^[i] y ≤ cap := by
  induction n generalizing y with
  | zero =>
    simp only [hitsOne, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    refine ⟨0, le_rfl, h.1, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst this
    simpa using h.2
  | succ n ih =>
    simp only [hitsOne, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨hcap, h1 | h2⟩ := h
    · refine ⟨0, by omega, h1, fun i hi => ?_⟩
      have : i = 0 := by omega
      subst this
      simpa using hcap
    · obtain ⟨j, hj, hj1, hjc⟩ := ih (sc y) h2
      refine ⟨j + 1, by omega, by rw [Function.iterate_succ_apply]; exact hj1, fun i hi => ?_⟩
      cases i with
      | zero => simpa using hcap
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact hjc i (by omega)

def forwardCheck : Bool := (List.range 864).all fun k => hitsOne 108 125252 ((k : ℤ) + 1)

theorem forwardCheck_true : forwardCheck = true := by decide +kernel

/-- Every seed `1 ≤ s ≤ 864` reaches `1` within 108 shortcut steps and stays `≤ 125252` on the way. -/
theorem forward_table (s : ℤ) (h1 : 1 ≤ s) (h2 : s ≤ 864) :
    ∃ j ≤ 108, sc^[j] s = 1 ∧ ∀ i ≤ j, sc^[i] s ≤ 125252 := by
  have h := forwardCheck_true
  simp only [forwardCheck, List.all_eq_true, List.mem_range] at h
  have hk := h (s - 1).toNat (by omega)
  have he : (((s - 1).toNat : ℕ) : ℤ) + 1 = s := by omega
  rw [he] at hk
  exact hitsOne_spec _ _ _ hk

/-- Both bounds of the script's `assert (peak,length)==(125252,108)` are attained, at seed 703. -/
theorem peak_attained : sc^[48] (703 : ℤ) = 125252 := by decide +kernel

theorem length_attained : sc^[108] (703 : ℤ) = 1 ∧ ∀ i < 108, sc^[i] (703 : ℤ) ≠ 1 := by
  decide +kernel

/-! ## Negative seeds `-16..-1` -/

def hitsNeg : ℕ → ℤ → Bool
  | 0, x => x == -1 || x == -5
  | n + 1, x => x == -1 || x == -5 || hitsNeg n (sc x)

theorem hitsNeg_spec (n : ℕ) (x : ℤ) (h : hitsNeg n x = true) :
    ∃ j ≤ n, sc^[j] x = -1 ∨ sc^[j] x = -5 := by
  induction n generalizing x with
  | zero =>
    simp only [hitsNeg, Bool.or_eq_true, beq_iff_eq] at h
    exact ⟨0, le_rfl, by simpa using h⟩
  | succ n ih =>
    simp only [hitsNeg, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · exact ⟨0, by omega, Or.inl (by simpa using h)⟩
    · exact ⟨0, by omega, Or.inr (by simpa using h)⟩
    · obtain ⟨j, hj, hj'⟩ := ih _ h
      exact ⟨j + 1, by omega, by simpa only [Function.iterate_succ_apply] using hj'⟩

theorem negCheck_true : ((List.range 16).all fun k => hitsNeg 500 (-(k : ℤ) - 1)) = true := by
  decide +kernel

/-- Every integer `-16 ≤ s ≤ -1` reaches `-1` or `-5` within 500 shortcut steps. -/
theorem negative_table (s : ℤ) (h1 : -16 ≤ s) (h2 : s ≤ -1) :
    ∃ j ≤ 500, sc^[j] s = -1 ∨ sc^[j] s = -5 := by
  have h := negCheck_true
  simp only [List.all_eq_true, List.mem_range] at h
  have hk := h (-s - 1).toNat (by omega)
  have he : -(((-s - 1).toNat : ℕ) : ℤ) - 1 = s := by omega
  rw [he] at hk
  exact hitsNeg_spec _ _ hk

/-! ## The `λ = 2187/2048` inequalities -/

theorem lambda_margin : (2187 - 2048) * 16 > 2048 := by norm_num

theorem lambda_bound_125 :
    ((125252 : ℚ) + 17) ^ 2 * ((16 + 11 * 125 + 10) / 16) < (324 * (2187 / 2048) ^ 125) ^ 2 := by
  norm_num

theorem lambda_ratio : ((16 + 11 * 126 + 10 : ℚ) / (16 + 11 * 125 + 10)) < (2187 / 2048) ^ 2 := by
  norm_num

/-! ## The signed −17 cycle -/

/-- `(x, p, q)` for the eleven phases of the signed cycle, as built by the script. -/
def cycleData : List (ℤ × ℤ × ℤ) :=
  [(-17, -3, 3), (-25, -4, 4), (-37, -5, 5), (-55, -6, 6), (-82, -7, 7), (-41, -8, 7),
   (-61, -9, 8), (-91, -10, 9), (-136, -11, 10), (-68, -12, 10), (-34, -13, 10)]

/-- The script's construction: `p -= 1`, `q += x % 2`, `x = shortcut(x)`. -/
def cycleGen : ℕ → ℤ → ℤ → ℤ → List (ℤ × ℤ × ℤ)
  | 0, _, _, _ => []
  | n + 1, x, p, q => (x, p, q) :: cycleGen n (sc x) (p - 1) (q + x % 2)

/-- The final state after 11 moves: the cycle closes, with slope shift `(p,q) ↦ (p-11, q+7)`. -/
def cycleEnd : ℕ → ℤ → ℤ → ℤ → ℤ × ℤ × ℤ
  | 0, x, p, q => (x, p, q)
  | n + 1, x, p, q => cycleEnd n (sc x) (p - 1) (q + x % 2)

theorem cycleData_eq :
    cycleData = cycleGen 11 (-17) (-3) 3 ∧ cycleEnd 11 (-17) (-3) 3 = (-17, -14, 10) := by
  decide +kernel

def cycleLookup (b : ℤ) : Option (ℤ × ℤ) :=
  match cycleData.find? (fun e => e.1 == b) with
  | some e => some e.2
  | none => none

theorem cycleLookup_eq_none_of_nonneg {b : ℤ} (hb : 0 ≤ b) : cycleLookup b = none := by
  have h : cycleData.find? (fun e => e.1 == b) = none := by
    rw [List.find?_eq_none]
    intro e he
    simp only [cycleData, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp <;> omega
  unfold cycleLookup
  rw [h]

/-! ## The native membership test (`reachable`) -/

/-- The stopping tests of one loop iteration of `reachable`. -/
def stopVal (b d p q : ℤ) : Option Bool :=
  if d = 1 then
    match cycleLookup b with
    | some v => some ((p - v.1) % 11 == 0 && 7 * (v.1 - p) == 11 * (q - v.2))
    | none => if b = -1 ∨ b = -5 then some false else none
  else none

/-- One move of `reachable`: `b=(3*b+d)//2; q+=1; if d>1: b//=3; d//=3` on odd `b`, `b//=2` on even `b`. -/
def stepB (b d : ℤ) : ℤ :=
  if b % 2 = 1 then (if 1 < d then (3 * b + d) / 2 / 3 else (3 * b + d) / 2) else b / 2

def stepD (b d : ℤ) : ℤ := if b % 2 = 1 ∧ 1 < d then d / 3 else d

def stepQ (b q : ℤ) : ℤ := if b % 2 = 1 then q + 1 else q

/-- `reachable(b/d, p, q)` of `finite_upper.py` with `n` loop iterations (the script uses 1501). -/
def reach : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, _, _, _ => false
  | n + 1, b, d, p, q =>
    (stopVal b d p q).getD (reach n (stepB b d) (stepD b d) (p - 1) (stepQ b q))

/-- The same test, stopping early once the state is a nonnegative integer (`reachF_eq`). -/
def reachF : ℕ → ℤ → ℤ → ℤ → ℤ → Bool
  | 0, _, _, _, _ => false
  | n + 1, b, d, p, q =>
    if d = 1 ∧ 0 ≤ b then false
    else (stopVal b d p q).getD (reachF n (stepB b d) (stepD b d) (p - 1) (stepQ b q))

theorem reach_nonneg (n : ℕ) {b : ℤ} (hb : 0 ≤ b) (p q : ℤ) : reach n b 1 p q = false := by
  induction n generalizing b p q with
  | zero => rfl
  | succ n ih =>
    have hs : stopVal b 1 p q = none := by
      have h1 : ¬ (b = -1 ∨ b = -5) := by omega
      unfold stopVal
      rw [if_pos rfl, cycleLookup_eq_none_of_nonneg hb]
      simp only [if_neg h1]
    have hstep : 0 ≤ stepB b 1 := by
      unfold stepB
      split_ifs <;> omega
    have hd : stepD b 1 = 1 := by
      unfold stepD
      split_ifs with h
      · omega
      · rfl
    simp only [reach, hs, Option.getD_none, hd]
    exact ih hstep _ _

theorem reachF_eq (n : ℕ) (b d p q : ℤ) : reachF n b d p q = reach n b d p q := by
  induction n generalizing b d p q with
  | zero => rfl
  | succ n ih =>
    by_cases h : d = 1 ∧ 0 ≤ b
    · obtain ⟨rfl, hb⟩ := h
      rw [reach_nonneg (n + 1) hb p q]
      simp [reachF, hb]
    · simp only [reachF, reach, if_neg h, ih]

/-! ## Fractional-`y` candidates (`p = -P`, `P ∈ [6,1377]`)

Here `α = 2^p 3^q` with `q ≥ 0` (`q = -1` gives `96α < 1`), `x = -a` is an integer, and
`y = x + 96α = -a + 3^(Q+1)/2^(P-5)`. The script's conditions are `96α ≥ 162`, `α ≤ 9`, `-864 ≤ x ≤ -17`,
`y ≡ 8 mod 81` (ternary residue), and `y ≥ 145`. Its cost test `(α/9, …) ≤ (1,0)` always holds, since
`α < 9` (`3^Q ≠ 9·2^P`). -/

def findLgo (P : ℕ) : ℕ → ℕ → ℕ
  | 0, q => q
  | f + 1, q => if 16 * 3 ^ q < 27 * 2 ^ P then findLgo P f (q + 1) else q

/-- The least `q` with `96·2^(-P)·3^q ≥ 162`, found from a floor estimate of `P·log₃2` (checked by `lOk`). -/
def findL (P : ℕ) : ℕ := findLgo P 5 (P * 6309 / 10000)

def lOk (P : ℕ) : Bool :=
  decide (27 * 2 ^ P ≤ 16 * 3 ^ findL P) &&
    (findL P == 0 || decide (16 * 3 ^ (findL P - 1) < 27 * 2 ^ P))

/-- All candidates at `(P, Q)`. They are `a ≡ ra (mod 81)` with `17 ≤ a ≤ 864`, where `ra` solves
`2^(P-5)(a+8) ≡ 3^(Q+1)` via `41 = 2⁻¹ mod 81`. -/
def fracPQ (P Q : ℕ) : Bool :=
  if 3 ^ Q ≤ 9 * 2 ^ P then
    (List.range 11).all fun k =>
      let a := 17 + (((41 ^ (P - 5) % 81) * (3 ^ (Q + 1) % 81) + 73) % 81 + 64) % 81 + 81 * k
      if a ≤ 864 ∧ (145 + a) * 2 ^ (P - 5) ≤ 3 ^ (Q + 1) then
        reachF 1501 (-(a : ℤ)) 1 (-(P : ℤ)) Q == false
      else true
  else true

def fracBlock (lo cnt : ℕ) : Bool :=
  (List.range cnt).all fun i =>
    lOk (lo + i) && fracPQ (lo + i) (findL (lo + i)) && fracPQ (lo + i) (findL (lo + i) + 1)

theorem fracBlock_spec {lo cnt : ℕ} (h : fracBlock lo cnt = true) (P : ℕ) (h1 : lo ≤ P)
    (h2 : P < lo + cnt) :
    lOk P = true ∧ fracPQ P (findL P) = true ∧ fracPQ P (findL P + 1) = true := by
  simp only [fracBlock, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have := h (P - lo) (by omega)
  rw [show lo + (P - lo) = P by omega] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem fracBlock_1 : fracBlock 6 344 = true := by decide +kernel
theorem fracBlock_2 : fracBlock 350 350 = true := by decide +kernel
theorem fracBlock_3 : fracBlock 700 350 = true := by decide +kernel
theorem fracBlock_4 : fracBlock 1050 328 = true := by decide +kernel

theorem fracAll (P : ℕ) (h1 : 6 ≤ P) (h2 : P ≤ 1377) :
    lOk P = true ∧ fracPQ P (findL P) = true ∧ fracPQ P (findL P + 1) = true := by
  rcases Nat.lt_or_ge P 350 with h | h
  · exact fracBlock_spec fracBlock_1 P h1 (by omega)
  rcases Nat.lt_or_ge P 700 with h' | h'
  · exact fracBlock_spec fracBlock_2 P h (by omega)
  rcases Nat.lt_or_ge P 1050 with h'' | h''
  · exact fracBlock_spec fracBlock_3 P h' (by omega)
  · exact fracBlock_spec fracBlock_4 P h'' (by omega)

theorem Q_cases {P Q L : ℕ} (hL1 : 27 * 2 ^ P ≤ 16 * 3 ^ L)
    (hL2 : L = 0 ∨ 16 * 3 ^ (L - 1) < 27 * 2 ^ P)
    (hlo : 27 * 2 ^ P ≤ 16 * 3 ^ Q) (hhi : 3 ^ Q ≤ 9 * 2 ^ P) : Q = L ∨ Q = L + 1 := by
  have hpos : 0 < 2 ^ P := by positivity
  rcases Nat.lt_or_ge Q L with hlt | hge
  · rcases hL2 with h0 | h2
    · omega
    · have : 3 ^ Q ≤ 3 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · by_contra hne
    have hQ : L + 2 ≤ Q := by omega
    have h3 : 3 ^ (L + 2) ≤ 3 ^ Q := Nat.pow_le_pow_right (by norm_num) hQ
    have h9 : 3 ^ (L + 2) = 9 * 3 ^ L := by ring
    omega

theorem residue_lemma {m a T : ℕ} (h : 2 ^ m * (a + 8) ≡ T [MOD 81]) :
    a % 81 = ((41 ^ m % 81) * (T % 81) + 73) % 81 := by
  have h82 : 82 ^ m ≡ 1 [MOD 81] := by
    have := (show 82 ≡ 1 [MOD 81] by decide).pow m
    simpa using this
  have h1 : 41 ^ m * (2 ^ m * (a + 8)) ≡ 41 ^ m * T [MOD 81] := h.mul_left _
  have h2 : 41 ^ m * (2 ^ m * (a + 8)) = 82 ^ m * (a + 8) := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  rw [h2] at h1
  have h3 : 82 ^ m * (a + 8) ≡ 1 * (a + 8) [MOD 81] := h82.mul_right _
  have h4 : a + 8 ≡ 41 ^ m * T [MOD 81] := by
    simpa using h3.symm.trans h1
  unfold Nat.ModEq at h4
  rw [Nat.mul_mod] at h4
  generalize (41 ^ m % 81 * (T % 81)) = Z at h4 ⊢
  omega

/-- **Fractional table.** Every fractional-`y` R candidate of `finite_upper.py` fails the native membership
test. The parameters are `p = -P`, `q = Q`, `x = -a`, with `α = 2^p 3^q` and `y = x + 96α`. -/
theorem fractional_table (P Q a : ℕ) (hP1 : 6 ≤ P) (hP2 : P ≤ 1377)
    (hlo : 27 * 2 ^ P ≤ 16 * 3 ^ Q) (hhi : 3 ^ Q ≤ 9 * 2 ^ P)
    (ha1 : 17 ≤ a) (ha2 : a ≤ 864)
    (hres : 2 ^ (P - 5) * (a + 8) ≡ 3 ^ (Q + 1) [MOD 81])
    (hy : (145 + a) * 2 ^ (P - 5) ≤ 3 ^ (Q + 1)) :
    reach 1501 (-(a : ℤ)) 1 (-(P : ℤ)) Q = false := by
  obtain ⟨hl, h0, h1⟩ := fracAll P hP1 hP2
  simp only [lOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hl
  have hfin : fracPQ P Q = true := by
    rcases Q_cases hl.1 hl.2 hlo hhi with rfl | rfl
    · exact h0
    · exact h1
  unfold fracPQ at hfin
  rw [if_pos hhi] at hfin
  simp only [List.all_eq_true, List.mem_range] at hfin
  have hra := residue_lemma hres
  generalize ((41 ^ (P - 5) % 81) * (3 ^ (Q + 1) % 81) + 73) % 81 = ra at hra hfin
  have hk := hfin ((a - (17 + (ra + 64) % 81)) / 81) (by omega)
  rw [show 17 + (ra + 64) % 81 + 81 * ((a - (17 + (ra + 64) % 81)) / 81) = a by omega] at hk
  rw [if_pos ⟨ha2, hy⟩, beq_iff_eq] at hk
  rw [← reachF_eq]
  exact hk

/-- The number of fractional candidates enumerated by `fracPQ`. -/
def fracCountPQ (P Q : ℕ) : ℕ :=
  if 3 ^ Q ≤ 9 * 2 ^ P then
    ((List.range 11).filter fun k =>
      let a := 17 + (((41 ^ (P - 5) % 81) * (3 ^ (Q + 1) % 81) + 73) % 81 + 64) % 81 + 81 * k
      decide (a ≤ 864 ∧ (145 + a) * 2 ^ (P - 5) ≤ 3 ^ (Q + 1))).length
  else 0

def fracCount : ℕ :=
  ((List.range 1372).map fun i =>
    fracCountPQ (6 + i) (findL (6 + i)) + fracCountPQ (6 + i) (findL (6 + i) + 1)).sum

theorem fracCount_eq : fracCount = 6216 := by decide +kernel

/-! ## Integral-`y` candidates (`p ∈ [-5,105]`)

Write `e = p + 5` and `96α = 2^e 3^t / 3^s` with `t = 0 ∨ s = 0`, so `q = t - s - 1`. Then
`x = y - 96α = b/d` with `d = 3^s` and `b = y·3^s - 2^e 3^t`. The script's `positive_progression`
gives `1/96 ≤ α ≤ 9`, i.e. `3^s ≤ 2^e 3^t ≤ 864·3^s`. -/

def intParamOk (e s t : ℕ) : Bool :=
  (t == 0 || s == 0) && decide (3 ^ s ≤ 2 ^ e * 3 ^ t) && decide (2 ^ e * 3 ^ t ≤ 864 * 3 ^ s)

/-- R gate (`c=(x+1)/9`, cost `(α/9, c+5α/9)`), `y ∈ {8, 89, …, 818}`. -/
def rCand (e s t y : ℕ) : Bool :=
  decide ((y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ) ≤ -((3 ^ s : ℕ) : ℤ) ∧
    (((2 ^ e * 3 ^ t : ℕ) : ℤ) < 864 * ((3 ^ s : ℕ) : ℤ) ∨
      (((2 ^ e * 3 ^ t : ℕ) : ℤ) = 864 * ((3 ^ s : ℕ) : ℤ) ∧
        (y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ) + 46 * ((3 ^ s : ℕ) : ℤ) ≤ 0)))

def rCap (e s t y : ℕ) : Bool :=
  decide (((2 ^ e * 3 ^ t : ℕ) : ℤ) = 864 * ((3 ^ s : ℕ) : ℤ) ∧
    (y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ) + 46 * ((3 ^ s : ℕ) : ℤ) = 0)

/-- G gate (`c=x`, cost `(α, x+5α)`), `y ∈ {1, 10, …, 91}`. -/
def gCand (e s t y : ℕ) : Bool :=
  decide ((y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ) ≤ -((3 ^ s : ℕ) : ℤ) ∧
    (((2 ^ e * 3 ^ t : ℕ) : ℤ) < 96 * ((3 ^ s : ℕ) : ℤ) ∨
      (((2 ^ e * 3 ^ t : ℕ) : ℤ) = 96 * ((3 ^ s : ℕ) : ℤ) ∧
        (y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ) + 5 * ((3 ^ s : ℕ) : ℤ) ≤ 0)))

def gCap (e s t y : ℕ) : Bool :=
  decide (((2 ^ e * 3 ^ t : ℕ) : ℤ) = 96 * ((3 ^ s : ℕ) : ℤ) ∧
    (y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ) + 5 * ((3 ^ s : ℕ) : ℤ) = 0)

/-- original-38 interval (cost `(38α, 38(x+5α))`), `y ∈ {1, 2, 3}`. -/
def iCand (e s t y : ℕ) : Bool :=
  decide ((y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ) ≤ -((3 ^ s : ℕ) : ℤ) ∧
    (19 * ((2 ^ e * 3 ^ t : ℕ) : ℤ) < 48 * ((3 ^ s : ℕ) : ℤ) ∨
      (19 * ((2 ^ e * 3 ^ t : ℕ) : ℤ) = 48 * ((3 ^ s : ℕ) : ℤ) ∧
        96 * ((y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ)) +
          5 * ((2 ^ e * 3 ^ t : ℕ) : ℤ) ≤ 0)))

/-- The membership test at the candidate `x = b/d`, `p = e-5`, `q = t-s-1`. -/
def intReach (e s t y : ℕ) : Bool :=
  reachF 1501 ((y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ)) ((3 ^ s : ℕ) : ℤ)
    ((e : ℤ) - 5) ((t : ℤ) - (s : ℤ) - 1)

def intCheck : Bool :=
  (List.range 111).all fun e => (List.range 71).all fun s => (List.range 8).all fun t =>
    if intParamOk e s t then
      ((List.range 11).all fun k =>
        !rCand e s t (8 + 81 * k) || !intReach e s t (8 + 81 * k) ||
          (e == 5 && s == 0 && t == 3 && 8 + 81 * k == 818)) &&
      ((List.range 11).all fun k => !gCand e s t (1 + 9 * k) || !intReach e s t (1 + 9 * k)) &&
      ((List.range 3).all fun k => !iCand e s t (1 + k) || !intReach e s t (1 + k))
    else true

theorem intCheck_true : intCheck = true := by decide +kernel

theorem int_bounds {e s t : ℕ} (he : e ≤ 110) (hts : t = 0 ∨ s = 0)
    (hlo : 3 ^ s ≤ 2 ^ e * 3 ^ t) (hhi : 2 ^ e * 3 ^ t ≤ 864 * 3 ^ s) : s < 71 ∧ t < 8 := by
  have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  rcases hts with rfl | rfl
  · refine ⟨?_, by omega⟩
    by_contra hcon
    have h1 : 3 ^ 71 ≤ 3 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ e ≤ 2 ^ 110 := Nat.pow_le_pow_right (by norm_num) he
    have h3 : (2 : ℕ) ^ 110 < 3 ^ 71 := by norm_num
    simp only [pow_zero, mul_one] at hlo
    omega
  · refine ⟨by omega, ?_⟩
    by_contra hcon
    have h1 : 3 ^ 8 ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 3 ^ t ≤ 2 ^ e * 3 ^ t := Nat.le_mul_of_pos_left _ (by omega)
    simp only [pow_zero, mul_one] at hhi
    have h4 : (3 : ℕ) ^ 8 = 6561 := by norm_num
    omega

theorem intCheck_at {e s t : ℕ} (he : e ≤ 110) (hts : t = 0 ∨ s = 0)
    (hlo : 3 ^ s ≤ 2 ^ e * 3 ^ t) (hhi : 2 ^ e * 3 ^ t ≤ 864 * 3 ^ s) :
    (∀ k < 11, (!rCand e s t (8 + 81 * k) || !intReach e s t (8 + 81 * k) ||
        (e == 5 && s == 0 && t == 3 && 8 + 81 * k == 818)) = true) ∧
      (∀ k < 11, (!gCand e s t (1 + 9 * k) || !intReach e s t (1 + 9 * k)) = true) ∧
      (∀ k < 3, (!iCand e s t (1 + k) || !intReach e s t (1 + k)) = true) := by
  obtain ⟨hs, ht⟩ := int_bounds he hts hlo hhi
  have h := intCheck_true
  simp only [intCheck, List.all_eq_true, List.mem_range] at h
  have h' := h e (by omega) s hs t ht
  have hp : intParamOk e s t = true := by
    simp only [intParamOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨⟨hts, hlo⟩, hhi⟩
  rw [if_pos hp] at h'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

/-- **Integral R table.** Every integral-`y` R candidate fails the membership test, except
`(e,s,t,y) = (5,0,3,818)`, that is `(x,y,p,q) = (-46,818,0,2)`. -/
theorem integral_R (e s t y : ℕ) (he : e ≤ 110) (hts : t = 0 ∨ s = 0)
    (hlo : 3 ^ s ≤ 2 ^ e * 3 ^ t) (hhi : 2 ^ e * 3 ^ t ≤ 864 * 3 ^ s)
    (hy1 : y % 81 = 8) (hy2 : y ≤ 864) (hc : rCand e s t y = true) :
    reach 1501 ((y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ)) ((3 ^ s : ℕ) : ℤ)
        ((e : ℤ) - 5) ((t : ℤ) - (s : ℤ) - 1) = false ∨
      (e = 5 ∧ s = 0 ∧ t = 3 ∧ y = 818) := by
  have hk := (intCheck_at he hts hlo hhi).1 (y / 81) (by omega)
  rw [show 8 + 81 * (y / 81) = y by omega, hc] at hk
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    beq_iff_eq] at hk
  rw [← reachF_eq]
  rcases hk with hk | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact Or.inl hk
  · exact Or.inr ⟨h1, h2, h3, h4⟩

/-- **Integral G table.** Every integral-`y` G candidate fails the membership test. -/
theorem integral_G (e s t y : ℕ) (he : e ≤ 110) (hts : t = 0 ∨ s = 0)
    (hlo : 3 ^ s ≤ 2 ^ e * 3 ^ t) (hhi : 2 ^ e * 3 ^ t ≤ 864 * 3 ^ s)
    (hy1 : y % 9 = 1) (hy2 : y ≤ 96) (hc : gCand e s t y = true) :
    reach 1501 ((y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ)) ((3 ^ s : ℕ) : ℤ)
        ((e : ℤ) - 5) ((t : ℤ) - (s : ℤ) - 1) = false := by
  have hk := (intCheck_at he hts hlo hhi).2.1 (y / 9) (by omega)
  rw [show 1 + 9 * (y / 9) = y by omega, hc] at hk
  simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hk
  rw [← reachF_eq]
  exact hk

/-- **Integral interval table.** Every original-38 interval candidate fails the membership test. -/
theorem integral_interval (e s t y : ℕ) (he : e ≤ 110) (hts : t = 0 ∨ s = 0)
    (hlo : 3 ^ s ≤ 2 ^ e * 3 ^ t) (hhi : 2 ^ e * 3 ^ t ≤ 864 * 3 ^ s)
    (hy1 : 1 ≤ y) (hy2 : y ≤ 3) (hc : iCand e s t y = true) :
    reach 1501 ((y : ℤ) * ((3 ^ s : ℕ) : ℤ) - ((2 ^ e * 3 ^ t : ℕ) : ℤ)) ((3 ^ s : ℕ) : ℤ)
        ((e : ℤ) - 5) ((t : ℤ) - (s : ℤ) - 1) = false := by
  have hk := (intCheck_at he hts hlo hhi).2.2 (y - 1) (by omega)
  rw [show 1 + (y - 1) = y by omega, hc] at hk
  simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true'] at hk
  rw [← reachF_eq]
  exact hk

/-! ## Counts -/

def intParams : List (ℕ × ℕ × ℕ) :=
  (List.range 111).flatMap fun e => (List.range 71).flatMap fun s =>
    (List.range 8).filterMap fun t => if intParamOk e s t then some (e, s, t) else none

def countBy (f : ℕ → ℕ → ℕ → ℕ → Bool) (ys : List ℕ) : ℕ :=
  (intParams.map fun x => (ys.filter fun y => f x.1 x.2.1 x.2.2 y).length).sum

def rYs : List ℕ := (List.range 11).map fun k => 8 + 81 * k
def gYs : List ℕ := (List.range 11).map fun k => 1 + 9 * k
def iYs : List ℕ := [1, 2, 3]

/-- The script's `ordinary candidates` line for the integral family: R `(1302 + 1 at cap)`,
G `(1205 + 1 at cap)`, interval `24`. With the 6216 fractional R candidates that is 8749. -/
theorem intCounts_eq :
    countBy (fun e s t y => rCand e s t y && !rCap e s t y) rYs = 1302 ∧
    countBy rCap rYs = 1 ∧
    countBy (fun e s t y => gCand e s t y && !gCap e s t y) gYs = 1205 ∧
    countBy gCap gYs = 1 ∧
    countBy iCand iYs = 24 := by
  decide +kernel

theorem total_count : 6216 + (1302 + 1) + (1205 + 1) + 24 = 8749 := by norm_num

/-! ## The survivor and the equality gate -/

/-- The sole survivor passes the membership test. -/
theorem survivor_reachable : reach 1501 (-46) 1 0 2 = true := by decide +kernel

/-- It is an R candidate whose cost is exactly `(1,0)`: its helper is `B` itself. -/
theorem survivor_at_cap : rCand 5 0 3 818 = true ∧ rCap 5 0 3 818 = true := by decide +kernel

/-- `x = 818 - 864 = -46`, `α = 2^0·3^2 = 9`, `96α = 2^5·3^3`, `(x+1)/9 = -5 = B₂`, `(y+1)/9 = 91 = B₃`. -/
theorem survivor_coordinates :
    (818 : ℤ) * 3 ^ 0 - 2 ^ 5 * 3 ^ 3 = -46 ∧ ((-46 : ℤ) + 1) / 9 = -5 ∧ ((818 : ℤ) + 1) / 9 = 91 ∧
      (96 : ℤ) * (2 ^ 0 * 3 ^ 2) = 2 ^ 5 * 3 ^ 3 := by
  norm_num

/-- The equality gate on the whole band `B = 1531+2304j`, `v = 5167+7776j`. `D(v) = 2v ≡ 2 (mod 3)`,
`I(2v) = (4v-1)/3`, and `D` of that is `9B-1 ≡ 8 (mod 81)`, so `R` returns `B`. The second line gives the
signed and ternary centres `(B₂,v₂)=(-5,-17)`, `(B₃,v₃)=(91,307)`, and binary height `4`. -/
theorem gate_identities (j : ℤ) :
    (2 * (5167 + 7776 * j)) % 3 = 2 ∧
    (2 * (2 * (5167 + 7776 * j)) - 1) % 3 = 0 ∧
    2 * ((2 * (2 * (5167 + 7776 * j)) - 1) / 3) = 9 * (1531 + 2304 * j) - 1 ∧
    (9 * (1531 + 2304 * j) - 1) % 81 = 8 ∧
    ((9 * (1531 + 2304 * j) - 1) + 1) / 9 = 1531 + 2304 * j ∧
    (1531 + 2304 * j) + 5 = 768 * (3 * j + 2) ∧ (5167 + 7776 * j) + 17 = 2592 * (3 * j + 2) ∧
    (1531 + 2304 * j) - 91 = 288 * (8 * j + 5) ∧ (5167 + 7776 * j) - 307 = 972 * (8 * j + 5) ∧
    (5167 + 7776 * j) + 1 = 16 * (323 + 486 * j) ∧ (323 + 486 * j) % 2 = 1 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

#print axioms forward_table
#print axioms peak_attained
#print axioms length_attained
#print axioms negative_table
#print axioms lambda_bound_125
#print axioms lambda_ratio
#print axioms cycleData_eq
#print axioms reachF_eq
#print axioms fractional_table
#print axioms fracCount_eq
#print axioms integral_R
#print axioms integral_G
#print axioms integral_interval
#print axioms intCounts_eq
#print axioms survivor_reachable
#print axioms survivor_at_cap
#print axioms gate_identities

end CollatzConjecture.Tripling303MinusSeventeenTable
