import Collatz.Community.Ledger.ForwardLinkOnEG

/-!
# Enlarged-move helper transfers and unbounded-clock parametric crest closures on `EG`

Works on Anton's Four-Bit Rule / Coverage Games steer for the one-step link rule
`G P v : P (4*v - 1) → P (8*v - 1)` over `ForwardLinkOnEG.EG` (building on `ForwardLinkOnEG`,
`ForwardFreeHalving`, and generalizing `LinkHelperClasses` per @mali `n-047a5ec84a` §4(2)–(3)).

Three new moves beyond `LinkHelperClasses`:
1. **3-adic minimal-rank helper descent** (`link_pow_three`): `G P (3^a * w) ↔ G P (2^a * w)`
   via `ForwardLinkOnEG.link_two_three`, relaxing descent from `g < v` to `2^a * w < v`.
2. **Backward odd steps** (`Op.backOdd m`): `P x ↔ P ((2 * (2^m * x) - 1) / 3)` whenever
   `2^m * x ≡ 2 (mod 3)`, giving reversible `× (2/3)` orbit transitions.
3. **Unbounded-clock parametric crest / tower closures** (`freeCrest_merge`, `towerG_of_covered`):
   - `FreeCrest x`: writing `x + 1 = 2^k * u` (`u` odd), whenever `3^(k+1) * u ≡ 1 (mod 4)`,
     `shortcutStep^[k + 2] x = shortcutStep^[k + 2] (3 * x + 2)` (density `1/2` of any odd-slope
     affine progression, with unbounded clock `k + 2`).
   - `TowerCovered v x`: extends `FreeCrest x` for `P x → P (3*x + 2)` to all `x ≡ 3 (mod 4)`
     with `x + 1 < 4*v` (unbounded clock `k = v_2(x+1) ≥ 2` via `link_pow_three`), plus `k = 1`
     when `3 ∣ x+1` and `x + 1 < 6*v`, and `k = 0` when `9 ∣ x+1` and `x + 1 < 9*v`.

Main results:
* `ParamCert.sound` and `collatz_iff_link_on_EG_off`: Collatz is equivalent to the link rule
  for `ReachesOne` on `EG_off L`, removing every member covered by a validated certificate list `L`.
* `certs381`: 381 pairwise-prefix-disjoint certificates (depth `p ≤ 14`: 35 exact, 233 `FreeCrest`,
  113 `TowerCovered`; 104 using 3-adic rank descent, 136 using backward odd steps), certified via
  `decide +kernel` (`certs381_valid`, `certs381_disjoint`), with exact certified 2-adic measure
  `5480 / 131072 = 685 / 16384 ≈ 4.181%` of all `v` (`> 4%`, `certs381_measure_num`).
* Explicit strictness witnesses in `EG \ EG_off certs381`: `1025` (`k=0`), `641` (`k=1`),
  `385` (`k=2`), `901` (3-adic `a3=2` + `FreeCrest`), and `1865` (backward odd + `TowerCovered`
  at `k=4`, outside `FreeCrest`).
-/

namespace CollatzConjecture.LinkParametricCrest

open ForwardLinkOnEG (G EG)

/-! ## Elementary shortcut-step and 3-adic rank helpers -/

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  rw [step_def, ite_eq_left (Nat.even_iff.mpr h)]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  rw [step_def, ite_eq_right (by rw [Nat.even_iff]; omega)]

section Invariant
variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem iter_iff (s : ℕ) (n : ℕ) : P n ↔ P (shortcutStep^[s] n) :=
  OneFamilyChainEndToEnd.label_iterate inv s n

theorem double_iff (m n : ℕ) : P n ↔ P (2 ^ m * n) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : shortcutStep (2 ^ (m + 1) * n) = 2 ^ m * n := by
      have he : (2 ^ (m + 1) * n) % 2 = 0 := by
        rw [pow_succ, mul_assoc, mul_comm (2 ^ m), mul_assoc]
        omega
      rw [step_even he, pow_succ]
      have : 2 ^ m * 2 * n = 2 * (2 ^ m * n) := by ring
      rw [this, Nat.mul_div_right _ (by decide)]
    exact ih.trans (by rw [inv (2 ^ (m + 1) * n), hstep])

theorem G_iff (v : ℕ) (hv : 0 < v) : G P v ↔ (P (9 * v - 1) → P (27 * v - 1)) := by
  have a1 : shortcutStep (4 * v - 1) = 6 * v - 1 := by rw [step_odd (by omega)]; omega
  have a2 : shortcutStep (6 * v - 1) = 9 * v - 1 := by rw [step_odd (by omega)]; omega
  have b1 : shortcutStep (8 * v - 1) = 12 * v - 1 := by rw [step_odd (by omega)]; omega
  have b2 : shortcutStep (12 * v - 1) = 18 * v - 1 := by rw [step_odd (by omega)]; omega
  have b3 : shortcutStep (18 * v - 1) = 27 * v - 1 := by rw [step_odd (by omega)]; omega
  unfold G
  rw [inv (4 * v - 1), a1, inv (6 * v - 1), a2,
      inv (8 * v - 1), b1, inv (12 * v - 1), b2, inv (18 * v - 1), b3]

/-- **3-adic minimal-rank descent**: `G P (3^a * w) ↔ G P (2^a * w)` for every `w > 0`. -/
theorem link_pow_three : ∀ (a w : ℕ), 0 < w → (G P (3 ^ a * w) ↔ G P (2 ^ a * w))
  | 0, w, _ => by simp
  | a + 1, w, hw => by
    have h1 : 3 ^ (a + 1) * w = 3 * (3 ^ a * w) := by ring
    have h2 : 2 ^ (a + 1) * w = 2 ^ a * (2 * w) := by ring
    have h3 : 2 * (3 ^ a * w) = 3 ^ a * (2 * w) := by ring
    have hpos : 0 < 3 ^ a * w := Nat.mul_pos (pow_pos (by decide) a) hw
    rw [h1, ForwardLinkOnEG.link_two_three inv (3 ^ a * w) hpos, h3,
      link_pow_three a (2 * w) (by omega), ← h2]

/-- One helper call using 3-adic rank descent: if `N = 9 * (3^a * w) - 1` with `w > 0`,
then `G P (2^a * w)` implies `P N → P (3 * N + 2)`. -/
theorem call_rank3_sound {N g a w : ℕ}
    (h8 : N % 9 = 8) (hg : g = (N + 1) / 9) (h3 : g = 3 ^ a * w) (hw : 0 < w)
    (hG : G P (2 ^ a * w)) : P N → P (3 * N + 2) := by
  have hgpos : 0 < g := by rw [h3]; exact Nat.mul_pos (pow_pos (by decide) a) hw
  have hGg : G P g := by rw [h3]; exact (link_pow_three inv a w hw).mpr hG
  have e1 : 9 * g - 1 = N := by omega
  have e2 : 27 * g - 1 = 3 * N + 2 := by omega
  have h := (G_iff inv g hgpos).mp hGg
  rwa [e1, e2] at h

end Invariant

/-! ## Unbounded-clock parametric crest and tower closures -/

/-- `FreeCrest x`: writing `x + 1 = 2^k * u` with `u` odd, `3^(k + 1) * u ≡ 1 (mod 4)`.
Covers exactly `1/2` of every odd-slope affine progression, with unbounded clock `k + 2`. -/
def FreeCrest (x : ℕ) : Prop :=
  ∃ k u : ℕ, u % 2 = 1 ∧ (3 ^ (k + 1) * u) % 4 = 1 ∧ x + 1 = 2 ^ k * u

/-- Unbounded-clock exact orbit merger on `FreeCrest`:
`shortcutStep^[k + 2] x = shortcutStep^[k + 2] (3 * x + 2)`. -/
theorem freeCrest_orbit {x k u : ℕ}
    (hu : u % 2 = 1) (h4 : (3 ^ (k + 1) * u) % 4 = 1) (hx : x + 1 = 2 ^ k * u) :
    shortcutStep^[k + 2] x = shortcutStep^[k + 2] (3 * x + 2) := by
  have hu_pos : 0 < u := by omega
  have hx_eq : x = 2 ^ k * u - 1 := by omega
  have h3x_eq : 3 * x + 2 = 2 ^ k * (3 * u) - 1 := by
    have hmul : 3 * (2 ^ k * u) = 2 ^ k * (3 * u) := by ring
    omega
  have h1 : shortcutStep^[k] x = 3 ^ k * u - 1 := by
    rw [hx_eq]; exact ForwardFreeHalving.iterate_pow_two k u hu_pos
  have h2 : shortcutStep^[k] (3 * x + 2) = 3 ^ (k + 1) * u - 1 := by
    rw [h3x_eq, ForwardFreeHalving.iterate_pow_two k (3 * u) (by omega)]
    have hmul : 3 ^ k * (3 * u) = 3 ^ (k + 1) * u := by ring
    rw [hmul]
  set q := 3 ^ k * u
  have h3q : 3 ^ (k + 1) * u = 3 * q := by dsimp [q]; ring
  rw [h3q] at h4 h2
  have hq4 : q % 4 = 3 := by omega
  have ha1 : shortcutStep (q - 1) = (q - 1) / 2 := step_even (by omega)
  have ha2 : shortcutStep ((q - 1) / 2) = (3 * q - 1) / 4 := by
    rw [step_odd (by omega)]; omega
  have hb1 : shortcutStep (3 * q - 1) = (3 * q - 1) / 2 := step_even (by omega)
  have hb2 : shortcutStep ((3 * q - 1) / 2) = (3 * q - 1) / 4 := by
    rw [step_even (by omega)]; omega
  rw [show k + 2 = 2 + k by omega, Function.iterate_add_apply, Function.iterate_add_apply,
    h1, h2]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [ha1, ha2, hb1, hb2]

/-- Two-sided label equivalence `P x ↔ P (3 * x + 2)` for every `x ∈ FreeCrest`. -/
theorem freeCrest_merge {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x : ℕ} (hx : FreeCrest x) : P x ↔ P (3 * x + 2) := by
  obtain ⟨k, u, hu, h4, hku⟩ := hx
  have hm := freeCrest_orbit hu h4 hku
  exact (iter_iff inv (k + 2) x).trans
    ((by rw [hm] : P (shortcutStep^[k + 2] x) ↔ P (shortcutStep^[k + 2] (3 * x + 2))).trans
      (iter_iff inv (k + 2) (3 * x + 2)).symm)

/-- Extended unbounded-clock closure for the directed step `P x → P (3 * x + 2)` under strong
induction below `v`: covers `FreeCrest x` plus all `k ≥ 2` (`x ≡ 3 mod 4`) with `x + 1 < 4*v`,
`k = 1` with `3 ∣ x + 1` and `x + 1 < 6*v`, and `k = 0` with `9 ∣ x + 1` and `x + 1 < 9*v`. -/
def TowerCovered (v x : ℕ) : Prop :=
  FreeCrest x ∨
  (x % 4 = 3 ∧ x + 1 < 4 * v) ∨
  (x % 4 = 1 ∧ 3 ∣ (x + 1) ∧ x + 1 < 6 * v) ∨
  (9 ∣ (x + 1) ∧ x + 1 < 9 * v)

/-- Unbounded-clock strong-induction closure: `TowerCovered v x` gives `P x → P (3 * x + 2)`. -/
theorem towerG_of_covered {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {v x : ℕ} (ih : ∀ w < v, 0 < w → G P w) (hx : TowerCovered v x) :
    P x → P (3 * x + 2) := by
  rcases hx with hfc | ⟨h4, hlt4⟩ | ⟨h4, h3, hlt6⟩ | ⟨h9, hlt9⟩
  · exact (freeCrest_merge inv hfc).mp
  · obtain ⟨k, u, hu_odd, hku⟩ := Nat.exists_eq_two_pow_mul_odd (show x + 1 ≠ 0 by omega)
    have hu : u % 2 = 1 := Nat.odd_iff.mp hu_odd
    have hu_pos : 0 < u := by omega
    have hk2 : 2 ≤ k := by
      cases k with
      | zero => simp at hku; omega
      | succ k' =>
        cases k' with
        | zero => simp at hku; omega
        | succ _ => omega
    have hx_eq : x = 2 ^ k * u - 1 := by omega
    have h3x_eq : 3 * x + 2 = 2 ^ k * (3 * u) - 1 := by
      have hmul : 3 * (2 ^ k * u) = 2 ^ k * (3 * u) := by ring
      omega
    have hk_sub : k = (k - 2) + 2 := by omega
    have h2pow : 2 ^ k * u = 4 * (2 ^ (k - 2) * u) := by
      calc 2 ^ k * u = 2 ^ ((k - 2) + 2) * u := by rw [← hk_sub]
        _ = 4 * (2 ^ (k - 2) * u) := by rw [pow_add]; ring
    have h3pow1 : 3 ^ k * u = 9 * (3 ^ (k - 2) * u) := by
      calc 3 ^ k * u = 3 ^ ((k - 2) + 2) * u := by rw [← hk_sub]
        _ = 9 * (3 ^ (k - 2) * u) := by rw [pow_add]; ring
    have h3pow2 : 3 ^ k * (3 * u) = 27 * (3 ^ (k - 2) * u) := by
      calc 3 ^ k * (3 * u) = 3 ^ ((k - 2) + 2) * (3 * u) := by rw [← hk_sub]
        _ = 27 * (3 ^ (k - 2) * u) := by rw [pow_add]; ring
    have ht1 : shortcutStep^[k] x = 9 * (3 ^ (k - 2) * u) - 1 := by
      rw [hx_eq, ForwardFreeHalving.iterate_pow_two k u hu_pos, h3pow1]
    have ht2 : shortcutStep^[k] (3 * x + 2) = 27 * (3 ^ (k - 2) * u) - 1 := by
      rw [h3x_eq, ForwardFreeHalving.iterate_pow_two k (3 * u) (by omega), h3pow2]
    have hw_pos : 0 < 2 ^ (k - 2) * u := Nat.mul_pos (pow_pos (by decide) _) hu_pos
    have hw_lt : 2 ^ (k - 2) * u < v := by omega
    have hGw : G P (2 ^ (k - 2) * u) := ih _ hw_lt hw_pos
    have hGg : G P (3 ^ (k - 2) * u) := (link_pow_three inv (k - 2) u hu_pos).mpr hGw
    have hg_pos : 0 < 3 ^ (k - 2) * u := Nat.mul_pos (pow_pos (by decide) _) hu_pos
    have hstep := (G_iff inv _ hg_pos).mp hGg
    intro hPx
    have h1 := (iter_iff inv k x).mp hPx
    rw [ht1] at h1
    have h2 := hstep h1
    rw [← ht2] at h2
    exact (iter_iff inv k (3 * x + 2)).mpr h2
  · obtain ⟨r, hr⟩ := h3
    have hq_eq : 6 * ((x + 1) / 6) = x + 1 := by omega
    set q := (x + 1) / 6
    have hq_pos : 0 < q := by omega
    have hq_lt : q < v := by omega
    have ht1 : shortcutStep x = 9 * q - 1 := by rw [step_odd (by omega)]; omega
    have ht2 : shortcutStep (3 * x + 2) = 27 * q - 1 := by rw [step_odd (by omega)]; omega
    have hstep := (G_iff inv q hq_pos).mp (ih q hq_lt hq_pos)
    intro hPx
    have h1 := (inv x).mp hPx
    rw [ht1] at h1
    have h2 := hstep h1
    rw [← ht2] at h2
    exact (inv (3 * x + 2)).mpr h2
  · obtain ⟨q, hq⟩ := h9
    have hq_pos : 0 < q := by omega
    have hq_lt : q < v := by omega
    have e1 : x = 9 * q - 1 := by omega
    have e2 : 3 * x + 2 = 27 * q - 1 := by omega
    have hstep := (G_iff inv q hq_pos).mp (ih q hq_lt hq_pos)
    rw [e2, e1]
    exact hstep

/-! ## Computable enlarged-move affine evaluator and certificate checker -/

abbrev Aff := ℕ × ℕ

def ev (x : Aff) (t : ℕ) : ℕ := x.1 * t + x.2

/-- Reversible orbit moves on affine forms: forward shortcut steps and backward odd steps. -/
inductive Op
  | fwd (s : ℕ)
  | backOdd (m : ℕ)
deriving Repr, DecidableEq

def stepA (x : Aff) : Option Aff :=
  if x.1 % 2 = 0 then
    if x.2 % 2 = 0 then some (x.1 / 2, x.2 / 2)
    else some (3 * (x.1 / 2), (3 * x.2 + 1) / 2)
  else none

def iterA : ℕ → Aff → Option Aff
  | 0, x => some x
  | s + 1, x => match stepA x with
    | some y => iterA s y
    | none => none

def backOddA (m : ℕ) (x : Aff) : Option Aff :=
  let A1 := 2 ^ m * x.1
  let B1 := 2 ^ m * x.2
  if A1 % 3 = 0 ∧ B1 % 3 = 2 then
    some (2 * (A1 / 3), (2 * B1 - 1) / 3)
  else none

def evalOp (op : Op) (x : Aff) : Option Aff :=
  match op with
  | .fwd s => iterA s x
  | .backOdd m => backOddA m x

def evalOps : List Op → Aff → Option Aff
  | [], x => some x
  | op :: ops, x => match evalOp op x with
    | some y => evalOps ops y
    | none => none

theorem stepA_sound {x y : Aff} (h : stepA x = some y) (t : ℕ) :
    shortcutStep (ev x t) = ev y t := by
  obtain ⟨A, B⟩ := x
  unfold stepA at h
  by_cases hA : A % 2 = 0
  · rw [ite_eq_left hA] at h
    have hA2 : 2 * (A / 2) = A := by omega
    have hAt : 2 * (A / 2 * t) = A * t := by
      calc 2 * (A / 2 * t) = 2 * (A / 2) * t := by ring
        _ = A * t := by rw [hA2]
    by_cases hB : B % 2 = 0
    · rw [ite_eq_left hB] at h
      cases h
      have hB2 : 2 * (B / 2) = B := by omega
      have h2 : A * t + B = 2 * (A / 2 * t + B / 2) := by
        calc A * t + B = 2 * (A / 2 * t) + 2 * (B / 2) := by rw [hAt, hB2]
          _ = 2 * (A / 2 * t + B / 2) := by ring
      dsimp only [ev]
      rw [h2, step_even (by omega)]
      omega
    · rw [ite_eq_right hB] at h
      cases h
      have hB2 : 2 * (B / 2) + 1 = B := by omega
      have h2 : A * t + B = 2 * (A / 2 * t + B / 2) + 1 := by
        calc A * t + B = 2 * (A / 2 * t) + (2 * (B / 2) + 1) := by rw [hAt, hB2]
          _ = 2 * (A / 2 * t + B / 2) + 1 := by ring
      have hB3 : 3 * (B / 2) + 2 = (3 * B + 1) / 2 := by omega
      dsimp only [ev]
      rw [h2, step_odd (by omega)]
      have hdiv : (3 * (2 * (A / 2 * t + B / 2) + 1) + 1) / 2 =
          3 * (A / 2 * t) + (3 * (B / 2) + 2) := by omega
      rw [hdiv, hB3]
      ring
  · rw [ite_eq_right hA] at h
    cases h

theorem iterA_sound : ∀ (s : ℕ) {x y : Aff}, iterA s x = some y →
    ∀ t, shortcutStep^[s] (ev x t) = ev y t
  | 0, x, y, h, t => by
    simp only [iterA, Option.some.injEq] at h
    subst h; rfl
  | s + 1, x, y, h, t => by
    simp only [iterA] at h
    cases hx : stepA x with
    | none => simp [hx] at h
    | some z =>
      simp only [hx] at h
      rw [Function.iterate_succ_apply, stepA_sound hx t]
      exact iterA_sound s h t

theorem backOddA_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {m : ℕ} {x y : Aff} (h : backOddA m x = some y) (t : ℕ) :
    P (ev x t) ↔ P (ev y t) := by
  obtain ⟨A, B⟩ := x
  unfold backOddA at h
  by_cases hc : (2 ^ m * A) % 3 = 0 ∧ (2 ^ m * B) % 3 = 2
  · rw [ite_eq_left hc] at h
    cases h
    set A1 := 2 ^ m * A
    set B1 := 2 ^ m * B
    have hA1 : 3 * (A1 / 3) = A1 := by have := hc.1; omega
    have hB1 : 3 * (B1 / 3) + 2 = B1 := by have := hc.2; omega
    have hB1' : (2 * B1 - 1) / 3 = 2 * (B1 / 3) + 1 := by have := hc.2; omega
    have hev_y : ev (2 * (A1 / 3), (2 * B1 - 1) / 3) t =
        2 * (A1 / 3 * t + B1 / 3) + 1 := by
      dsimp only [ev]
      rw [hB1']
      ring
    have hstep_y : shortcutStep (ev (2 * (A1 / 3), (2 * B1 - 1) / 3) t) = 2 ^ m * ev (A, B) t := by
      rw [hev_y, step_odd (by omega)]
      have hdiv : (3 * (2 * (A1 / 3 * t + B1 / 3) + 1) + 1) / 2 =
          3 * (A1 / 3 * t) + (3 * (B1 / 3) + 2) := by omega
      rw [hdiv, ← mul_assoc 3, hA1, hB1]
      dsimp only [ev, A1, B1]
      ring
    exact (double_iff inv m (ev (A, B) t)).trans (by rw [← hstep_y]; exact (inv _).symm)
  · rw [ite_eq_right hc] at h
    cases h

theorem evalOps_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ (ops : List Op) {x y : Aff}, evalOps ops x = some y → ∀ t, P (ev x t) ↔ P (ev y t)
  | [], x, y, h, t => by
    simp only [evalOps, Option.some.injEq] at h
    subst h; exact Iff.rfl
  | op :: ops, x, y, h, t => by
    simp only [evalOps] at h
    cases h1 : evalOp op x with
    | none => simp [h1] at h
    | some z =>
      simp only [h1] at h
      have hop : P (ev x t) ↔ P (ev z t) := by
        cases op with
        | fwd s =>
          dsimp only [evalOp] at h1
          rw [← iterA_sound s h1 t]
          exact iter_iff inv s (ev x t)
        | backOdd m =>
          dsimp only [evalOp] at h1
          exact backOddA_sound inv h1 t
      exact hop.trans (evalOps_sound inv ops h t)

/-- Terminal closure kind of a `ParamCert`. -/
inductive EndKind
  | exact
  | xIs3y2
  | yIs3x2
deriving Repr, DecidableEq

/-- Computable certificate for an enlarged-move helper transfer with optional unbounded-clock
parametric crest/tower closure. -/
structure ParamCert where
  p : ℕ
  v0 : ℕ
  loOps : List Op
  m : ℕ
  a3 : ℕ
  postOps : List Op
  hiOps : List Op
  kind : EndKind
deriving Repr, DecidableEq

def ParamCert.loEndAff (c : ParamCert) : Option Aff :=
  evalOps c.loOps (9 * 2 ^ c.p, 9 * c.v0 - 1)

def ParamCert.postEndAff (c : ParamCert) : Option Aff :=
  match c.loEndAff with
  | none => none
  | some lo =>
    let NA := 2 ^ c.m * lo.1
    let NB := 2 ^ c.m * lo.2
    evalOps c.postOps (3 * NA, 3 * NB + 2)

def ParamCert.hiEndAff (c : ParamCert) : Option Aff :=
  evalOps c.hiOps (27 * 2 ^ c.p, 27 * c.v0 - 1)

/-- Decidable certificate validator. -/
def ParamCert.check (c : ParamCert) : Bool :=
  decide (0 < c.v0) &&
  match c.loEndAff, c.postEndAff, c.hiEndAff with
  | some lo, some postEnd, some hiEnd =>
    let vA := 2 ^ c.p
    let vB := c.v0
    let NA := 2 ^ c.m * lo.1
    let NB := 2 ^ c.m * lo.2
    let p3 := 3 ^ c.a3
    let p2 := 2 ^ c.a3
    let gA := NA / 9
    let gB := (NB + 1) / 9
    let rA := p2 * (gA / p3)
    let rB := p2 * (gB / p3)
    decide (NA % 9 = 0 ∧ NB % 9 = 8) &&
    decide (gA % p3 = 0 ∧ gB % p3 = 0) &&
    decide (0 < rA + rB ∧ rA ≤ vA ∧ rA + rB < vA + vB) &&
    match c.kind with
    | .exact => decide (postEnd = hiEnd)
    | .xIs3y2 => decide (postEnd.1 = 3 * hiEnd.1 ∧ postEnd.2 = 3 * hiEnd.2 + 2)
    | .yIs3x2 => decide (hiEnd.1 = 3 * postEnd.1 ∧ hiEnd.2 = 3 * postEnd.2 + 2)
  | _, _, _ => false

/-- The set of inputs `v` covered by certificate `c`. -/
def ParamCert.Covers (c : ParamCert) (v : ℕ) : Prop :=
  ∃ t ≥ 1, v = 2 ^ c.p * t + c.v0 ∧
    match c.kind with
    | .exact => True
    | .xIs3y2 => ∃ yAff, c.hiEndAff = some yAff ∧ FreeCrest (ev yAff t)
    | .yIs3x2 => ∃ xAff, c.postEndAff = some xAff ∧ TowerCovered v (ev xAff t)

/-- **Soundness of `ParamCert`**: if `c.check = true` and `c.Covers v`, then strong induction
below `v` yields `G P v`. -/
theorem ParamCert.sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {c : ParamCert} (hc : c.check = true) {v : ℕ} (hcov : c.Covers v)
    (ih : ∀ w < v, 0 < w → G P w) : G P v := by
  obtain ⟨t, ht1, hv_eq, hcond⟩ := hcov
  unfold ParamCert.check at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨hv0_pos, hmatch⟩
  cases hlo : c.loEndAff with
  | none => simp [hlo] at hmatch
  | some lo =>
    cases hpost : c.postEndAff with
    | none => simp [hlo, hpost] at hmatch
    | some postEnd =>
      cases hhi : c.hiEndAff with
      | none => simp [hlo, hpost, hhi] at hmatch
      | some hiEnd =>
        simp only [hlo, hpost, hhi, Bool.and_eq_true, decide_eq_true_eq] at hmatch
        rcases hmatch with ⟨⟨⟨⟨hNA9, hNB9⟩, ⟨hgA3, hgB3⟩⟩, ⟨hr_pos, hrA_le, hr_lt⟩⟩, hkind⟩
        have hv_pos : 0 < v := by omega
        have h9v : 9 * v - 1 = ev (9 * 2 ^ c.p, 9 * c.v0 - 1) t := by
          dsimp only [ev]; rw [hv_eq]
          have h1 : 1 ≤ 9 * c.v0 := by omega
          calc 9 * (2 ^ c.p * t + c.v0) - 1
              = (9 * c.v0 + 9 * 2 ^ c.p * t) - 1 := by ring_nf
            _ = (9 * c.v0 - 1) + 9 * 2 ^ c.p * t := Nat.sub_add_comm h1
            _ = 9 * 2 ^ c.p * t + (9 * c.v0 - 1) := by ring
        have h27v : 27 * v - 1 = ev (27 * 2 ^ c.p, 27 * c.v0 - 1) t := by
          dsimp only [ev]; rw [hv_eq]
          have h1 : 1 ≤ 27 * c.v0 := by omega
          calc 27 * (2 ^ c.p * t + c.v0) - 1
              = (27 * c.v0 + 27 * 2 ^ c.p * t) - 1 := by ring_nf
            _ = (27 * c.v0 - 1) + 27 * 2 ^ c.p * t := Nat.sub_add_comm h1
            _ = 27 * 2 ^ c.p * t + (27 * c.v0 - 1) := by ring
        have hlo_iff : P (9 * v - 1) ↔ P (ev lo t) := by
          rw [h9v]; exact evalOps_sound inv c.loOps hlo t
        have hhi_iff : P (27 * v - 1) ↔ P (ev hiEnd t) := by
          rw [h27v]; exact evalOps_sound inv c.hiOps hhi t
        have hpost_ops : evalOps c.postOps (3 * (2 ^ c.m * lo.1), 3 * (2 ^ c.m * lo.2) + 2) =
            some postEnd := by
          unfold ParamCert.postEndAff at hpost
          simpa [hlo] using hpost
        set NA := 2 ^ c.m * lo.1
        set NB := 2 ^ c.m * lo.2
        set N := NA * t + NB
        have hN_eq : N = 2 ^ c.m * ev lo t := by dsimp only [N, NA, NB, ev]; ring
        have hN_mod9 : N % 9 = 8 := by
          have h1 : 9 * (NA / 9) = NA := by omega
          dsimp only [N]
          rw [← h1, mul_assoc, Nat.mul_add_mod]
          exact hNB9
        set gA := NA / 9
        set gB := (NB + 1) / 9
        set g := gA * t + gB
        have hg_eq : g = (N + 1) / 9 := by
          have h1 : 9 * gA = NA := by omega
          have h2 : 9 * gB = NB + 1 := by omega
          have h3 : N + 1 = 9 * g := by
            calc N + 1 = NA * t + (NB + 1) := by dsimp only [N]; omega
              _ = (9 * gA) * t + 9 * gB := by rw [h1, h2]
              _ = 9 * g := by dsimp only [g]; ring
          rw [h3, Nat.mul_div_right _ (by decide)]
        set p3 := 3 ^ c.a3
        set p2 := 2 ^ c.a3
        set w := (gA / p3) * t + (gB / p3)
        have hg3 : g = 3 ^ c.a3 * w := by
          have h1 : p3 * (gA / p3) = gA := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hgA3)
          have h2 : p3 * (gB / p3) = gB := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hgB3)
          calc g = (p3 * (gA / p3)) * t + p3 * (gB / p3) := by dsimp only [g]; rw [h1, h2]
            _ = 3 ^ c.a3 * w := by dsimp only [p3, w]; ring
        have hr_eq : 2 ^ c.a3 * w = (p2 * (gA / p3)) * t + (p2 * (gB / p3)) := by
          dsimp only [p2, w]; ring
        have hr_lt_v : 2 ^ c.a3 * w < v := by
          rw [hr_eq, hv_eq]
          have hmul : p2 * (gA / p3) * (t - 1) ≤ 2 ^ c.p * (t - 1) :=
            Nat.mul_le_mul_right (t - 1) hrA_le
          have ht_eq : t = (t - 1) + 1 := by omega
          have hL : p2 * (gA / p3) * t + p2 * (gB / p3) =
              p2 * (gA / p3) * (t - 1) + (p2 * (gA / p3) + p2 * (gB / p3)) := by
            calc p2 * (gA / p3) * t + p2 * (gB / p3)
                = p2 * (gA / p3) * ((t - 1) + 1) + p2 * (gB / p3) := by rw [← ht_eq]
              _ = p2 * (gA / p3) * (t - 1) + (p2 * (gA / p3) + p2 * (gB / p3)) := by ring
          have hR : 2 ^ c.p * t + c.v0 = 2 ^ c.p * (t - 1) + (2 ^ c.p + c.v0) := by
            calc 2 ^ c.p * t + c.v0
                = 2 ^ c.p * ((t - 1) + 1) + c.v0 := by rw [← ht_eq]
              _ = 2 ^ c.p * (t - 1) + (2 ^ c.p + c.v0) := by ring
          rw [hL, hR]; omega
        have hr_pos' : 0 < 2 ^ c.a3 * w := by
          rw [hr_eq]
          have h1 : p2 * (gA / p3) ≤ p2 * (gA / p3) * t := Nat.le_mul_of_pos_right _ (by omega)
          omega
        have hw_pos : 0 < w := Nat.pos_of_mul_pos_left hr_pos'
        have hcall : P N → P (3 * N + 2) :=
          call_rank3_sound inv hN_mod9 hg_eq hg3 hw_pos (ih _ hr_lt_v hr_pos')
        have h3N_eq : 3 * N + 2 = ev (3 * NA, 3 * NB + 2) t := by
          dsimp only [N, ev]; ring
        have hpost_iff : P (3 * N + 2) ↔ P (ev postEnd t) := by
          rw [h3N_eq]; exact evalOps_sound inv c.postOps hpost_ops t
        -- Assemble G P v
        rw [G_iff inv v hv_pos]
        intro hP9v
        have hPlo : P (ev lo t) := hlo_iff.mp hP9v
        have hPN : P N := by rw [hN_eq]; exact (double_iff inv c.m (ev lo t)).mp hPlo
        have hPpost : P (ev postEnd t) := hpost_iff.mp (hcall hPN)
        have hPhi : P (ev hiEnd t) := by
          cases hck : c.kind with
          | exact =>
            rw [hck] at hkind
            simp only [decide_eq_true_eq] at hkind
            rw [← hkind]
            exact hPpost
          | xIs3y2 =>
            rw [hck] at hkind hcond
            simp only [decide_eq_true_eq] at hkind
            obtain ⟨yAff, hyAff, hfc⟩ := hcond
            rw [hhi] at hyAff
            cases hyAff
            have heq : ev postEnd t = 3 * ev hiEnd t + 2 := by
              dsimp only [ev]; rw [hkind.1, hkind.2]; ring
            rw [heq] at hPpost
            exact (freeCrest_merge inv hfc).mpr hPpost
          | yIs3x2 =>
            rw [hck] at hkind hcond
            simp only [decide_eq_true_eq] at hkind
            obtain ⟨xAff, hxAff, htc⟩ := hcond
            rw [hpost] at hxAff
            cases hxAff
            have heq : ev hiEnd t = 3 * ev postEnd t + 2 := by
              dsimp only [ev]; rw [hkind.1, hkind.2]; ring
            rw [heq]
            exact towerG_of_covered inv ih htc hPpost
        exact hhi_iff.mpr hPhi

/-! ## Strong induction on `EG` removing certified classes -/

/-- The shrunken residual source set: `EG` minus all members covered by `L`. -/
def EG_off (L : List ParamCert) (w : ℕ) : Prop :=
  EG w ∧ ∀ c ∈ L, ¬ c.Covers w

/-- All links follow from `EG_off L` when every certificate in `L` validates. -/
theorem links_of_EG_off {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (L : List ParamCert) (hL : ∀ c ∈ L, c.check = true)
    (rule : ∀ w, EG_off L w → G P w) : ∀ v, 0 < v → G P v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro hv
    by_cases hcov : ∃ c ∈ L, c.Covers v
    · obtain ⟨c, hcL, hcv⟩ := hcov
      exact ParamCert.sound inv (hL c hcL) hcv ih
    · push Not at hcov
      by_cases h3 : 3 ∣ v
      · obtain ⟨q, rfl⟩ := h3
        have hq : 0 < q := by omega
        exact (ForwardLinkOnEG.link_two_three inv q hq).mpr (ih (2 * q) (by omega) (by omega))
      · obtain ⟨a, m, hmo, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show v ≠ 0 by omega)
        have hm : m % 2 = 1 := Nat.odd_iff.mp hmo
        have hodd : (3 ^ a * m) % 2 = 1 :=
          Nat.odd_iff.mp (Odd.mul (Odd.pow (by decide)) hmo)
        by_cases h4 : (3 ^ a * m) % 4 = 3
        · exact (ForwardLinkOnEG.link_free inv hm h4).mp
        · have h1 : (3 ^ a * m) % 4 = 1 := by omega
          by_cases hmt : ∃ t, shortcutStep^[t] (4 * (2 ^ a * m) - 1) =
              shortcutStep^[t + 1] (8 * (2 ^ a * m) - 1)
          · obtain ⟨t, ht⟩ := hmt
            exact (ForwardLinkOnEG.meet_iff inv _ t ht).mp
          · push Not at hmt
            exact rule _ ⟨⟨hv, h3, ⟨a, m, hm, h1, rfl⟩, hmt⟩, hcov⟩

/-- **Collatz ⇔ the one-step link rule for `ReachesOne` on `EG_off L`.** -/
theorem collatz_iff_link_on_EG_off (L : List ParamCert) (hL : ∀ c ∈ L, c.check = true) :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG_off L w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) := by
  constructor
  · intro all w hw _
    exact all _ (by have := hw.1.1; omega)
  · intro rule
    refine DirectedFourForwardCover.collatz_iff_forward.mpr (fun u hu => ?_)
    have hG := links_of_EG_off OneFamilyChainEndToEnd.reachesOne_shortcut_invariant L hL rule
    exact ForwardLinkOnEG.forward_of_links u
      (hG u hu) (hG _ (by omega)) (hG _ (by omega)) (hG _ (by omega))

/-! ## Prefix disjointness and certified 2-adic measure -/

def prefixDisjointPair (c1 c2 : ParamCert) : Bool :=
  let m := 2 ^ (min c1.p c2.p)
  decide (c1.v0 % m ≠ c2.v0 % m)

def prefixDisjoint : List ParamCert → Bool
  | [] => true
  | c :: cs => cs.all (prefixDisjointPair c) && prefixDisjoint cs

theorem prefixDisjointPair_sound {c1 c2 : ParamCert}
    (hd : prefixDisjointPair c1 c2 = true) {v : ℕ}
    (h1 : c1.Covers v) (h2 : c2.Covers v) : False := by
  simp only [prefixDisjointPair, decide_eq_true_eq] at hd
  obtain ⟨t1, _, hv1, _⟩ := h1
  obtain ⟨t2, _, hv2, _⟩ := h2
  set m := 2 ^ (min c1.p c2.p)
  have hd1 : m ∣ 2 ^ c1.p := Nat.pow_dvd_pow 2 (Nat.min_le_left _ _)
  have hd2 : m ∣ 2 ^ c2.p := Nat.pow_dvd_pow 2 (Nat.min_le_right _ _)
  obtain ⟨q1, hq1⟩ := hd1
  obtain ⟨q2, hq2⟩ := hd2
  have hm1 : v % m = c1.v0 % m := by
    rw [hv1, hq1, mul_assoc, Nat.mul_add_mod]
  have hm2 : v % m = c2.v0 % m := by
    rw [hv2, hq2, mul_assoc, Nat.mul_add_mod]
  exact hd (hm1.symm.trans hm2)

/-- Exact certified numerator over `2^17 = 131072` for a depth `≤ 14` certificate:
checks odd slope for fractional parametric certificates so the density fraction (`4/8`, `5/8`,
`6/8`, or `8/8`) is exact. -/
def ParamCert.weight17 (c : ParamCert) : ℕ :=
  if c.p ≤ 14 then
    let scale := 2 ^ (14 - c.p)
    let vA := 2 ^ c.p
    let vB := c.v0
    match c.kind with
    | .exact => 8 * scale
    | .xIs3y2 =>
      match c.hiEndAff with
      | some (xA, _) => if xA % 2 = 1 then 4 * scale else 0
      | none => 0
    | .yIs3x2 =>
      match c.postEndAff with
      | some (xA, xB) =>
        let small4 := decide (xA ≤ 4 * vA ∧ xA + xB + 1 < 4 * (vA + vB))
        let small6 := decide (xA ≤ 6 * vA ∧ xA + xB + 1 < 6 * (vA + vB))
        let small9 := decide (xA ≤ 9 * vA ∧ xA + xB + 1 < 9 * (vA + vB))
        let div9 := decide (xA % 9 = 0 ∧ (xB + 1) % 9 = 0)
        let div3 := decide (xA % 3 = 0 ∧ (xB + 1) % 3 = 0)
        if div9 && small9 then 8 * scale
        else if xA % 2 = 1 then
          let num := 3 + (if div3 && small6 then 1 else 0) + (if small4 then 2 else 1)
          num * scale
        else 0
      | none => 0
  else 0

/-! ## The 381 depth-`≤ 14` certificates (measure `5480 / 131072 = 685 / 16384 ≈ 4.181%`) -/

def certs381 : List ParamCert := [
  ⟨7, 1, [.fwd 4], 2, 0, [.fwd 5], [.fwd 7], .xIs3y2⟩,
  ⟨8, 133, [.fwd 6], 2, 2, [.fwd 4], [.fwd 8], .xIs3y2⟩,
  ⟨9, 342, [.fwd 7], 2, 0, [.fwd 4], [.fwd 9], .xIs3y2⟩,
  ⟨9, 193, [.fwd 4], 2, 0, [.fwd 7], [.fwd 9], .xIs3y2⟩,
  ⟨9, 209, [.fwd 7], 2, 1, [.fwd 4], [.fwd 9], .xIs3y2⟩,
  ⟨10, 822, [.fwd 8], 2, 1, [.fwd 4], [.fwd 10], .xIs3y2⟩,
  ⟨10, 609, [.fwd 4], 2, 0, [.fwd 8], [.fwd 10], .xIs3y2⟩,
  ⟨10, 841, [.fwd 10, .backOdd 0], 5, 0, [.fwd 6], [.fwd 10], .yIs3x2⟩,
  ⟨10, 1001, [.fwd 8, .backOdd 0, .backOdd 1], 2, 0, [.fwd 7], [.fwd 10], .yIs3x2⟩,
  ⟨10, 293, [.fwd 3], 0, 0, [.fwd 7], [.fwd 10], .xIs3y2⟩,
  ⟨10, 949, [.fwd 3], 0, 0, [.fwd 7], [.fwd 10], .xIs3y2⟩,
  ⟨10, 957, [.fwd 5], 2, 1, [.fwd 7], [.fwd 10], .xIs3y2⟩,
  ⟨11, 1926, [.fwd 11, .backOdd 0], 5, 0, [.fwd 6], [.fwd 11], .yIs3x2⟩,
  ⟨11, 1350, [.fwd 9, .backOdd 0, .backOdd 1], 2, 0, [.fwd 7], [.fwd 11], .yIs3x2⟩,
  ⟨11, 294, [.fwd 7, .backOdd 0], 4, 0, [.fwd 9], [.fwd 11], .yIs3x2⟩,
  ⟨11, 1998, [.fwd 4], 0, 0, [.fwd 7], [.fwd 11], .xIs3y2⟩,
  ⟨11, 878, [.fwd 4], 0, 0, [.fwd 7], [.fwd 11], .xIs3y2⟩,
  ⟨11, 321, [.fwd 6], 2, 0, [.fwd 7], [.fwd 11], .xIs3y2⟩,
  ⟨11, 1985, [.fwd 4], 2, 0, [.fwd 9], [.fwd 11], .xIs3y2⟩,
  ⟨11, 1825, [.fwd 4], 2, 0, [.fwd 9], [.fwd 11], .xIs3y2⟩,
  ⟨11, 1041, [.fwd 5], 0, 0, [.fwd 6], [.fwd 11], .xIs3y2⟩,
  ⟨11, 1969, [.fwd 4], 2, 0, [.fwd 9], [.fwd 11], .yIs3x2⟩,
  ⟨11, 89, [.fwd 11, .backOdd 0], 5, 0, [.fwd 6], [.fwd 11], .yIs3x2⟩,
  ⟨11, 729, [.fwd 11, .backOdd 0], 3, 0, [.fwd 4], [.fwd 11], .yIs3x2⟩,
  ⟨11, 1497, [.fwd 6], 2, 0, [.fwd 7], [.fwd 11], .xIs3y2⟩,
  ⟨11, 5, [.fwd 11, .backOdd 0], 3, 0, [.fwd 4], [.fwd 11], .yIs3x2⟩,
  ⟨11, 773, [.fwd 6], 2, 2, [.fwd 7], [.fwd 11], .xIs3y2⟩,
  ⟨11, 1189, [.fwd 9], 2, 1, [.fwd 4], [.fwd 11], .xIs3y2⟩,
  ⟨11, 485, [.fwd 3], 0, 0, [.fwd 8], [.fwd 11], .xIs3y2⟩,
  ⟨11, 725, [.fwd 3], 0, 0, [.fwd 8], [.fwd 11], .xIs3y2⟩,
  ⟨11, 1653, [.fwd 7], 2, 3, [.fwd 6], [.fwd 11], .xIs3y2⟩,
  ⟨11, 333, [.fwd 11, .backOdd 0], 5, 0, [], [.fwd 7, .backOdd 0, .backOdd 1, .fwd 1], .exact⟩,
  ⟨11, 29, [.fwd 7], 2, 0, [.fwd 6], [.fwd 11], .xIs3y2⟩,
  ⟨11, 1053, [.fwd 11, .backOdd 0], 2, 0, [.fwd 3], [.fwd 11], .yIs3x2⟩,
  ⟨11, 381, [.fwd 6], 0, 0, [.fwd 5], [.fwd 11], .xIs3y2⟩,
  ⟨11, 253, [.fwd 5], 2, 1, [.fwd 8], [.fwd 11], .xIs3y2⟩,
  ⟨12, 900, [.fwd 10, .backOdd 0, .backOdd 1], 2, 0, [.fwd 7], [.fwd 12], .yIs3x2⟩,
  ⟨12, 196, [.fwd 8, .backOdd 0], 4, 0, [.fwd 9], [.fwd 12], .yIs3x2⟩,
  ⟨12, 2276, [.fwd 10], 2, 0, [.fwd 4], [.fwd 12], .xIs3y2⟩,
  ⟨12, 1332, [.fwd 5], 0, 0, [.fwd 7], [.fwd 12], .xIs3y2⟩,
  ⟨12, 3316, [.fwd 5], 0, 0, [.fwd 7], [.fwd 12], .xIs3y2⟩,
  ⟨12, 1286, [.fwd 8, .backOdd 0, .backOdd 1], 3, 0, [.fwd 10], [.fwd 12], .yIs3x2⟩,
  ⟨12, 2790, [.fwd 12, .backOdd 0], 5, 0, [.fwd 6], [.fwd 12], .yIs3x2⟩,
  ⟨12, 486, [.fwd 12, .backOdd 0], 3, 0, [.fwd 4], [.fwd 12], .yIs3x2⟩,
  ⟨12, 998, [.fwd 7], 2, 0, [.fwd 7], [.fwd 12], .xIs3y2⟩,
  ⟨12, 2134, [.fwd 12, .backOdd 0], 3, 2, [.fwd 4], [.fwd 12], .yIs3x2⟩,
  ⟨12, 3670, [.fwd 7], 2, 0, [.fwd 7], [.fwd 12], .xIs3y2⟩,
  ⟨12, 214, [.fwd 7], 2, 0, [.fwd 7], [.fwd 12], .xIs3y2⟩,
  ⟨12, 694, [.fwd 6], 0, 0, [.fwd 6], [.fwd 12], .xIs3y2⟩,
  ⟨12, 3214, [.fwd 4], 0, 0, [.fwd 8], [.fwd 12], .xIs3y2⟩,
  ⟨12, 2734, [.fwd 12, .backOdd 0], 3, 0, [.fwd 4], [.fwd 12], .yIs3x2⟩,
  ⟨12, 2158, [.fwd 10], 2, 1, [.fwd 4], [.fwd 12], .xIs3y2⟩,
  ⟨12, 3054, [.fwd 4], 0, 0, [.fwd 8], [.fwd 12], .xIs3y2⟩,
  ⟨12, 702, [.fwd 12, .backOdd 0], 2, 0, [.fwd 3], [.fwd 12], .yIs3x2⟩,
  ⟨12, 254, [.fwd 7], 0, 0, [.fwd 5], [.fwd 12], .xIs3y2⟩,
  ⟨12, 961, [.fwd 6], 2, 0, [.fwd 8], [.fwd 12], .xIs3y2⟩,
  ⟨12, 3745, [.fwd 4], 2, 0, [.fwd 10], [.fwd 12], .xIs3y2⟩,
  ⟨12, 1121, [.fwd 12, .backOdd 0], 5, 0, [], [.fwd 6], .exact⟩,
  ⟨12, 2833, [.fwd 10], 2, 1, [.fwd 4], [.fwd 12], .xIs3y2⟩,
  ⟨12, 1425, [.fwd 5], 0, 0, [.fwd 7], [.fwd 12], .xIs3y2⟩,
  ⟨12, 465, [.fwd 12, .backOdd 0], 3, 0, [.fwd 4], [.fwd 12], .yIs3x2⟩,
  ⟨12, 2001, [.fwd 7], 2, 1, [.fwd 7], [.fwd 12], .xIs3y2⟩,
  ⟨12, 1713, [.fwd 12], 0, 0, [], [.fwd 12], .exact⟩,
  ⟨12, 1097, [.fwd 7], 2, 1, [.fwd 7], [.fwd 12], .xIs3y2⟩,
  ⟨12, 153, [.fwd 6], 2, 0, [.fwd 8], [.fwd 12], .xIs3y2⟩,
  ⟨12, 409, [.fwd 9, .backOdd 0], 5, 1, [.fwd 9], [.fwd 12], .yIs3x2⟩,
  ⟨12, 601, [.fwd 6], 2, 0, [.fwd 8], [.fwd 12], .xIs3y2⟩,
  ⟨12, 953, [.fwd 11, .backOdd 0], 5, 0, [.fwd 7], [.fwd 12], .yIs3x2⟩,
  ⟨12, 1829, [.fwd 3], 0, 0, [.fwd 9], [.fwd 12], .xIs3y2⟩,
  ⟨12, 357, [.fwd 3], 0, 0, [.fwd 9], [.fwd 12], .xIs3y2⟩,
  ⟨12, 2613, [.fwd 10], 2, 1, [.fwd 4], [.fwd 12], .xIs3y2⟩,
  ⟨12, 3509, [.fwd 3], 0, 0, [.fwd 9], [.fwd 12], .xIs3y2⟩,
  ⟨12, 3189, [.fwd 12, .backOdd 0], 3, 0, [.fwd 4], [.fwd 12], .yIs3x2⟩,
  ⟨12, 2125, [.fwd 3], 0, 0, [.fwd 9], [.fwd 12], .xIs3y2⟩,
  ⟨12, 2637, [.fwd 8], 2, 1, [.fwd 6], [.fwd 12], .xIs3y2⟩,
  ⟨12, 845, [.fwd 12, .backOdd 0, .backOdd 1], 4, 0, [], [.fwd 7, .backOdd 0, .backOdd 1, .fwd 1], .exact⟩,
  ⟨12, 2093, [.fwd 10, .backOdd 0], 5, 0, [.fwd 8], [.fwd 12], .yIs3x2⟩,
  ⟨12, 1565, [.fwd 5], 2, 1, [.fwd 9], [.fwd 12], .xIs3y2⟩,
  ⟨12, 829, [.fwd 5], 2, 1, [.fwd 9], [.fwd 12], .xIs3y2⟩,
  ⟨12, 1789, [.fwd 8], 2, 1, [.fwd 6], [.fwd 12], .xIs3y2⟩,
  ⟨13, 600, [.fwd 11, .backOdd 0, .backOdd 1], 2, 0, [.fwd 7], [.fwd 13], .yIs3x2⟩,
  ⟨13, 5592, [.fwd 9, .backOdd 0], 4, 0, [.fwd 9], [.fwd 13], .yIs3x2⟩,
  ⟨13, 3588, [.fwd 9, .backOdd 0, .backOdd 1], 3, 0, [.fwd 10], [.fwd 13], .yIs3x2⟩,
  ⟨13, 324, [.fwd 13, .backOdd 0], 3, 0, [.fwd 4], [.fwd 13], .yIs3x2⟩,
  ⟨13, 3396, [.fwd 8], 2, 0, [.fwd 7], [.fwd 13], .xIs3y2⟩,
  ⟨13, 1860, [.fwd 13, .backOdd 0], 5, 0, [.fwd 6], [.fwd 13], .yIs3x2⟩,
  ⟨13, 5924, [.fwd 7], 0, 0, [.fwd 6], [.fwd 13], .xIs3y2⟩,
  ⟨13, 6884, [.fwd 13, .backOdd 0], 3, 2, [.fwd 4], [.fwd 13], .yIs3x2⟩,
  ⟨13, 2900, [.fwd 8], 0, 0, [.fwd 5], [.fwd 13], .xIs3y2⟩,
  ⟨13, 468, [.fwd 13, .backOdd 0], 2, 0, [.fwd 3], [.fwd 13], .yIs3x2⟩,
  ⟨13, 7604, [.fwd 5], 0, 0, [.fwd 8], [.fwd 13], .xIs3y2⟩,
  ⟨13, 7284, [.fwd 13, .backOdd 0], 3, 0, [.fwd 4], [.fwd 13], .yIs3x2⟩,
  ⟨13, 6900, [.fwd 11], 2, 1, [.fwd 4], [.fwd 13], .xIs3y2⟩,
  ⟨13, 2036, [.fwd 5], 0, 0, [.fwd 8], [.fwd 13], .xIs3y2⟩,
  ⟨13, 3462, [.fwd 8], 2, 1, [.fwd 7], [.fwd 13], .xIs3y2⟩,
  ⟨13, 3366, [.fwd 12, .backOdd 0], 5, 0, [.fwd 7], [.fwd 13], .yIs3x2⟩,
  ⟨13, 102, [.fwd 7], 2, 0, [.fwd 8], [.fwd 13], .xIs3y2⟩,
  ⟨13, 5734, [.fwd 10, .backOdd 0], 5, 1, [.fwd 9], [.fwd 13], .yIs3x2⟩,
  ⟨13, 5862, [.fwd 7], 2, 0, [.fwd 8], [.fwd 13], .xIs3y2⟩,
  ⟨13, 3478, [.fwd 13, .backOdd 0], 5, 0, [], [.fwd 7], .exact⟩,
  ⟨13, 4694, [.fwd 11, .backOdd 0], 2, 1, [.fwd 3], [.fwd 13, .backOdd 0, .backOdd 1, .fwd 1], .yIs3x2⟩,
  ⟨13, 3542, [.fwd 8], 0, 0, [.fwd 5], [.fwd 13], .xIs3y2⟩,
  ⟨13, 6102, [.fwd 7], 2, 0, [.fwd 8], [.fwd 13], .xIs3y2⟩,
  ⟨13, 310, [.fwd 13, .backOdd 0], 3, 0, [.fwd 4], [.fwd 13], .yIs3x2⟩,
  ⟨13, 1334, [.fwd 8], 2, 1, [.fwd 7], [.fwd 13], .xIs3y2⟩,
  ⟨13, 7350, [.fwd 11], 2, 1, [.fwd 4], [.fwd 13], .xIs3y2⟩,
  ⟨13, 950, [.fwd 6], 0, 0, [.fwd 7], [.fwd 13], .xIs3y2⟩,
  ⟨13, 1142, [.fwd 13], 0, 0, [], [.fwd 13], .exact⟩,
  ⟨13, 2126, [.fwd 13, .backOdd 0], 3, 0, [.fwd 4], [.fwd 13], .yIs3x2⟩,
  ⟨13, 1742, [.fwd 11], 2, 1, [.fwd 4], [.fwd 13], .xIs3y2⟩,
  ⟨13, 5070, [.fwd 4], 0, 0, [.fwd 9], [.fwd 13], .xIs3y2⟩,
  ⟨13, 3950, [.fwd 4], 0, 0, [.fwd 9], [.fwd 13], .xIs3y2⟩,
  ⟨13, 238, [.fwd 4], 0, 0, [.fwd 9], [.fwd 13], .xIs3y2⟩,
  ⟨13, 4126, [.fwd 11, .backOdd 0], 5, 0, [.fwd 8], [.fwd 13], .yIs3x2⟩,
  ⟨13, 6878, [.fwd 4], 0, 0, [.fwd 9], [.fwd 13], .xIs3y2⟩,
  ⟨13, 1758, [.fwd 9], 2, 1, [.fwd 6], [.fwd 13], .xIs3y2⟩,
  ⟨13, 2686, [.fwd 7], 0, 0, [.fwd 6], [.fwd 13], .xIs3y2⟩,
  ⟨13, 6209, [.fwd 6], 2, 0, [.fwd 9], [.fwd 13], .xIs3y2⟩,
  ⟨13, 545, [.fwd 11, .backOdd 0], 5, 2, [.fwd 8], [.fwd 13], .yIs3x2⟩,
  ⟨13, 3617, [.fwd 4], 2, 0, [.fwd 11], [.fwd 13], .xIs3y2⟩,
  ⟨13, 2849, [.fwd 13, .backOdd 0], 5, 0, [], [.fwd 9, .backOdd 0, .backOdd 1, .fwd 1], .exact⟩,
  ⟨13, 6241, [.fwd 13, .backOdd 0, .backOdd 1], 4, 0, [], [.fwd 6], .exact⟩,
  ⟨13, 6497, [.fwd 4], 2, 0, [.fwd 11], [.fwd 13], .xIs3y2⟩,
  ⟨13, 3041, [.fwd 7], 0, 0, [.fwd 6], [.fwd 13], .xIs3y2⟩,
  ⟨13, 4065, [.fwd 10, .backOdd 0, .backOdd 1], 2, 1, [.fwd 8], [.fwd 13], .yIs3x2⟩,
  ⟨13, 17, [.fwd 5], 0, 0, [.fwd 8], [.fwd 13], .xIs3y2⟩,
  ⟨13, 6161, [.fwd 4], 2, 0, [.fwd 11], [.fwd 13], .yIs3x2⟩,
  ⟨13, 785, [.fwd 4], 2, 0, [.fwd 11], [.fwd 13], .yIs3x2⟩,
  ⟨13, 5265, [.fwd 5], 0, 0, [.fwd 8], [.fwd 13], .xIs3y2⟩,
  ⟨13, 8145, [.fwd 4], 2, 0, [.fwd 11], [.fwd 13], .yIs3x2⟩,
  ⟨13, 5041, [.fwd 4], 2, 0, [.fwd 11], [.fwd 13], .yIs3x2⟩,
  ⟨13, 3569, [.fwd 13], 0, 0, [], [.fwd 13], .exact⟩,
  ⟨13, 1929, [.fwd 5], 0, 0, [.fwd 8], [.fwd 13], .xIs3y2⟩,
  ⟨13, 4681, [.fwd 11, .backOdd 0, .backOdd 1], 4, 0, [.fwd 9], [.fwd 13], .yIs3x2⟩,
  ⟨13, 2633, [.fwd 8], 0, 0, [.fwd 5], [.fwd 13], .xIs3y2⟩,
  ⟨13, 1353, [.fwd 13, .backOdd 0], 5, 0, [.fwd 6], [.fwd 13], .xIs3y2⟩,
  ⟨13, 1961, [.fwd 13, .backOdd 0], 5, 0, [], [.fwd 9, .backOdd 0, .backOdd 1, .fwd 1], .exact⟩,
  ⟨13, 7017, [.fwd 13, .backOdd 0], 5, 0, [.fwd 6], [.fwd 13], .xIs3y2⟩,
  ⟨13, 7913, [.fwd 8, .backOdd 0, .backOdd 1], 2, 0, [.fwd 10], [.fwd 13], .yIs3x2⟩,
  ⟨13, 6633, [.fwd 8, .backOdd 0, .backOdd 1], 2, 0, [.fwd 10], [.fwd 13], .yIs3x2⟩,
  ⟨13, 3609, [.fwd 10, .backOdd 0, .backOdd 1], 4, 1, [.fwd 10], [.fwd 13], .yIs3x2⟩,
  ⟨13, 5273, [.fwd 9], 2, 1, [.fwd 6], [.fwd 13], .xIs3y2⟩,
  ⟨13, 665, [.fwd 12, .backOdd 0], 5, 0, [.fwd 7], [.fwd 13], .xIs3y2⟩,
  ⟨13, 6745, [.fwd 8], 2, 0, [.fwd 7], [.fwd 13], .xIs3y2⟩,
  ⟨13, 3929, [.fwd 6], 2, 0, [.fwd 9], [.fwd 13], .xIs3y2⟩,
  ⟨13, 7897, [.fwd 11], 2, 1, [.fwd 4], [.fwd 13], .xIs3y2⟩,
  ⟨13, 4569, [.fwd 6], 2, 0, [.fwd 9], [.fwd 13], .xIs3y2⟩,
  ⟨13, 5817, [.fwd 13, .backOdd 0], 5, 0, [.fwd 1], [.fwd 11, .backOdd 0, .backOdd 1], .exact⟩,
  ⟨13, 6585, [.fwd 8], 2, 1, [.fwd 7], [.fwd 13], .xIs3y2⟩,
  ⟨13, 5125, [.fwd 11], 2, 1, [.fwd 4], [.fwd 13], .xIs3y2⟩,
  ⟨13, 3845, [.fwd 6], 2, 2, [.fwd 9], [.fwd 13], .xIs3y2⟩,
  ⟨13, 3909, [.fwd 6], 2, 2, [.fwd 9], [.fwd 13], .yIs3x2⟩,
  ⟨13, 7109, [.fwd 13], 0, 0, [], [.fwd 13], .exact⟩,
  ⟨13, 7205, [.fwd 3], 0, 0, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨13, 5029, [.fwd 7], 0, 0, [.fwd 6], [.fwd 13], .xIs3y2⟩,
  ⟨13, 4325, [.fwd 3], 0, 0, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨13, 1253, [.fwd 13, .backOdd 0], 5, 0, [], [.fwd 7], .exact⟩,
  ⟨13, 3557, [.fwd 3], 0, 0, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨13, 4069, [.fwd 8], 2, 0, [.fwd 7], [.fwd 13], .xIs3y2⟩,
  ⟨13, 3861, [.fwd 8], 2, 4, [.fwd 7], [.fwd 13], .xIs3y2⟩,
  ⟨13, 7829, [.fwd 3], 0, 0, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨13, 4789, [.fwd 3], 0, 0, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨13, 7029, [.fwd 7], 2, 3, [.fwd 8], [.fwd 13], .xIs3y2⟩,
  ⟨13, 8053, [.fwd 13, .backOdd 0], 2, 0, [.fwd 3], [.fwd 13], .yIs3x2⟩,
  ⟨13, 3061, [.fwd 7], 2, 3, [.fwd 8], [.fwd 13], .xIs3y2⟩,
  ⟨13, 8181, [.fwd 8], 0, 0, [.fwd 5], [.fwd 13], .xIs3y2⟩,
  ⟨13, 1805, [.fwd 9, .backOdd 0, .backOdd 1], 4, 1, [.fwd 11], [.fwd 13], .yIs3x2⟩,
  ⟨13, 3789, [.fwd 8, .backOdd 0], 5, 1, [.fwd 11], [.fwd 13], .yIs3x2⟩,
  ⟨13, 461, [.fwd 3], 0, 0, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨13, 2509, [.fwd 8, .backOdd 0], 5, 1, [.fwd 11], [.fwd 13], .yIs3x2⟩,
  ⟨13, 7725, [.fwd 13, .backOdd 0], 5, 0, [.fwd 6], [.fwd 13], .xIs3y2⟩,
  ⟨13, 5917, [.fwd 5], 2, 1, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨13, 8157, [.fwd 5], 2, 1, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨13, 7357, [.fwd 5], 2, 1, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨13, 1469, [.fwd 5], 2, 1, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨13, 3709, [.fwd 11], 2, 1, [.fwd 4], [.fwd 13], .xIs3y2⟩,
  ⟨13, 5501, [.fwd 6], 0, 0, [.fwd 7], [.fwd 13], .xIs3y2⟩,
  ⟨13, 4861, [.fwd 13, .backOdd 0], 3, 0, [.fwd 4], [.fwd 13], .yIs3x2⟩,
  ⟨13, 7677, [.fwd 5], 2, 1, [.fwd 10], [.fwd 13], .xIs3y2⟩,
  ⟨14, 3728, [.fwd 10, .backOdd 0], 4, 0, [.fwd 9], [.fwd 14], .yIs3x2⟩,
  ⟨14, 400, [.fwd 12, .backOdd 0, .backOdd 1], 2, 0, [.fwd 7], [.fwd 14], .yIs3x2⟩,
  ⟨14, 14872, [.fwd 8], 0, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 15512, [.fwd 14, .backOdd 0], 3, 2, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 2392, [.fwd 10, .backOdd 0, .backOdd 1], 3, 0, [.fwd 10], [.fwd 14], .yIs3x2⟩,
  ⟨14, 216, [.fwd 14, .backOdd 0], 3, 0, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 2264, [.fwd 9], 2, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 1240, [.fwd 14, .backOdd 0], 5, 0, [.fwd 6], [.fwd 14], .yIs3x2⟩,
  ⟨14, 312, [.fwd 14, .backOdd 0], 2, 0, [.fwd 3], [.fwd 14], .yIs3x2⟩,
  ⟨14, 4856, [.fwd 14, .backOdd 0], 3, 0, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 2308, [.fwd 9], 2, 1, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 68, [.fwd 8], 2, 0, [.fwd 8], [.fwd 14], .xIs3y2⟩,
  ⟨14, 9284, [.fwd 11, .backOdd 0], 5, 1, [.fwd 9], [.fwd 14], .yIs3x2⟩,
  ⟨14, 3908, [.fwd 8], 2, 0, [.fwd 8], [.fwd 14], .xIs3y2⟩,
  ⟨14, 2244, [.fwd 13, .backOdd 0], 5, 0, [.fwd 7], [.fwd 14], .yIs3x2⟩,
  ⟨14, 5668, [.fwd 14, .backOdd 0], 3, 0, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 11556, [.fwd 7], 0, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 4900, [.fwd 12], 2, 1, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 11684, [.fwd 14], 0, 0, [], [.fwd 14], .exact⟩,
  ⟨14, 7780, [.fwd 14, .backOdd 0], 5, 0, [], [.fwd 8], .exact⟩,
  ⟨14, 14052, [.fwd 12, .backOdd 0], 2, 1, [.fwd 3], [.fwd 14, .backOdd 0, .backOdd 1, .fwd 1], .yIs3x2⟩,
  ⟨14, 13284, [.fwd 9], 0, 0, [.fwd 5], [.fwd 14], .xIs3y2⟩,
  ⟨14, 1172, [.fwd 10], 2, 1, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 15508, [.fwd 5], 0, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 7252, [.fwd 8], 0, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 12340, [.fwd 14, .backOdd 0], 3, 0, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 3380, [.fwd 5], 0, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 13556, [.fwd 5], 0, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 5620, [.fwd 5], 0, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 9990, [.fwd 8, .backOdd 0, .backOdd 1], 3, 0, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 12038, [.fwd 8, .backOdd 0, .backOdd 1], 3, 0, [.fwd 10], [.fwd 14, .backOdd 0, .backOdd 0], .exact⟩,
  ⟨14, 8582, [.fwd 12, .backOdd 0, .backOdd 1], 4, 0, [.fwd 9], [.fwd 14], .yIs3x2⟩,
  ⟨14, 12678, [.fwd 9], 0, 0, [.fwd 5], [.fwd 14], .xIs3y2⟩,
  ⟨14, 902, [.fwd 14, .backOdd 0], 5, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 4678, [.fwd 14, .backOdd 0], 5, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 4422, [.fwd 9, .backOdd 0, .backOdd 1], 2, 0, [.fwd 10], [.fwd 14], .yIs3x2⟩,
  ⟨14, 16198, [.fwd 9, .backOdd 0, .backOdd 1], 2, 0, [.fwd 10], [.fwd 14], .yIs3x2⟩,
  ⟨14, 12230, [.fwd 14, .backOdd 0], 5, 0, [], [.fwd 10, .backOdd 0, .backOdd 1, .fwd 1], .exact⟩,
  ⟨14, 6694, [.fwd 7, .backOdd 0], 4, 0, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 14118, [.fwd 7, .backOdd 0], 4, 0, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 3878, [.fwd 14, .backOdd 0], 5, 0, [.fwd 1], [.fwd 12, .backOdd 0, .backOdd 1], .exact⟩,
  ⟨14, 14438, [.fwd 10], 2, 1, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 11366, [.fwd 13, .backOdd 0], 5, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 2406, [.fwd 11, .backOdd 0, .backOdd 1], 4, 1, [.fwd 10], [.fwd 14], .yIs3x2⟩,
  ⟨14, 13542, [.fwd 7], 2, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 9958, [.fwd 9], 2, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 10726, [.fwd 12], 2, 1, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 3046, [.fwd 7], 2, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 11286, [.fwd 12, .backOdd 0], 5, 2, [.fwd 8], [.fwd 14], .yIs3x2⟩,
  ⟨14, 12822, [.fwd 14, .backOdd 0], 5, 0, [], [.fwd 10, .backOdd 0, .backOdd 1, .fwd 1], .exact⟩,
  ⟨14, 12950, [.fwd 8], 0, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 2710, [.fwd 11, .backOdd 0, .backOdd 1], 2, 1, [.fwd 8], [.fwd 14], .yIs3x2⟩,
  ⟨14, 6550, [.fwd 10], 2, 1, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 9622, [.fwd 14, .backOdd 0, .backOdd 1], 4, 0, [], [.fwd 7], .exact⟩,
  ⟨14, 4182, [.fwd 12], 2, 1, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 10838, [.fwd 11, .backOdd 0], 2, 1, [.fwd 3], [.fwd 14, .backOdd 0, .backOdd 1], .yIs3x2⟩,
  ⟨14, 1622, [.fwd 7], 2, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 15062, [.fwd 7], 2, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 16342, [.fwd 10], 2, 1, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 10934, [.fwd 6], 0, 0, [.fwd 8], [.fwd 14], .xIs3y2⟩,
  ⟨14, 3510, [.fwd 6], 0, 0, [.fwd 8], [.fwd 14], .xIs3y2⟩,
  ⟨14, 13302, [.fwd 14], 0, 0, [], [.fwd 14], .exact⟩,
  ⟨14, 16142, [.fwd 4], 0, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 1102, [.fwd 12], 2, 0, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 10830, [.fwd 14, .backOdd 0], 2, 0, [.fwd 3], [.fwd 14], .yIs3x2⟩,
  ⟨14, 8654, [.fwd 4], 0, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 15662, [.fwd 14], 0, 0, [], [.fwd 14], .exact⟩,
  ⟨14, 8878, [.fwd 12], 2, 1, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 9646, [.fwd 14, .backOdd 0], 3, 1, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 8814, [.fwd 8], 0, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 15726, [.fwd 4], 0, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 13806, [.fwd 4], 0, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 11758, [.fwd 14, .backOdd 0], 5, 0, [], [.fwd 8], .exact⟩,
  ⟨14, 13294, [.fwd 4], 0, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 8174, [.fwd 9], 2, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 5150, [.fwd 14, .backOdd 0], 5, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 12126, [.fwd 10, .backOdd 0, .backOdd 1], 4, 1, [.fwd 11], [.fwd 14], .yIs3x2⟩,
  ⟨14, 12510, [.fwd 4], 0, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 2526, [.fwd 9, .backOdd 0], 5, 1, [.fwd 11], [.fwd 14], .yIs3x2⟩,
  ⟨14, 11230, [.fwd 4], 0, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 7134, [.fwd 9, .backOdd 0], 5, 1, [.fwd 11], [.fwd 14], .yIs3x2⟩,
  ⟨14, 15038, [.fwd 12], 2, 0, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 14590, [.fwd 7], 0, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 7934, [.fwd 12], 2, 1, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 8702, [.fwd 14, .backOdd 0], 3, 0, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 15681, [.fwd 6], 2, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 11073, [.fwd 6], 2, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 5953, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .xIs3y2⟩,
  ⟨14, 1473, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .xIs3y2⟩,
  ⟨14, 11713, [.fwd 6], 2, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 6177, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .xIs3y2⟩,
  ⟨14, 3361, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .xIs3y2⟩,
  ⟨14, 13089, [.fwd 14, .backOdd 0, .backOdd 1], 4, 0, [], [.fwd 9, .backOdd 0, .backOdd 1, .fwd 1], .exact⟩,
  ⟨14, 1697, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .xIs3y2⟩,
  ⟨14, 11361, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .xIs3y2⟩,
  ⟨14, 3937, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .xIs3y2⟩,
  ⟨14, 9441, [.fwd 7], 0, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 481, [.fwd 10], 2, 2, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 14817, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 13793, [.fwd 13, .backOdd 0], 5, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 10769, [.fwd 5], 0, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 9745, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 6417, [.fwd 8], 0, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 1297, [.fwd 10, .backOdd 0], 5, 2, [.fwd 8], [.fwd 14, .backOdd 0, .backOdd 1, .fwd 1], .yIs3x2⟩,
  ⟨14, 3345, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 15633, [.fwd 10, .backOdd 0], 5, 2, [.fwd 10], [.fwd 14], .yIs3x2⟩,
  ⟨14, 4497, [.fwd 9], 2, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 3473, [.fwd 5], 0, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 15761, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 5009, [.fwd 5], 0, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 2961, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 15249, [.fwd 14, .backOdd 0], 5, 0, [], [.fwd 8], .exact⟩,
  ⟨14, 4177, [.fwd 7], 2, 1, [.fwd 9], [.fwd 14], .yIs3x2⟩,
  ⟨14, 10577, [.fwd 14], 0, 0, [], [.fwd 14], .exact⟩,
  ⟨14, 6609, [.fwd 12], 2, 1, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 4049, [.fwd 7], 2, 1, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 6577, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 4209, [.fwd 4], 2, 0, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 15729, [.fwd 14], 0, 0, [], [.fwd 14], .exact⟩,
  ⟨14, 8457, [.fwd 7, .backOdd 0], 3, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 14089, [.fwd 7, .backOdd 0], 3, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 8777, [.fwd 7], 2, 1, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 6857, [.fwd 7], 2, 1, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 10185, [.fwd 13, .backOdd 0, .backOdd 1], 4, 0, [.fwd 8], [.fwd 14], .xIs3y2⟩,
  ⟨14, 1577, [.fwd 12, .backOdd 0], 5, 0, [.fwd 8], [.fwd 14], .yIs3x2⟩,
  ⟨14, 10409, [.fwd 14, .backOdd 0], 5, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 13225, [.fwd 5], 0, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 16297, [.fwd 14, .backOdd 0, .backOdd 1], 4, 0, [], [.fwd 9, .backOdd 0, .backOdd 1, .fwd 1], .exact⟩,
  ⟨14, 15721, [.fwd 14, .backOdd 0, .backOdd 1], 2, 0, [.fwd 5], [.fwd 14], .yIs3x2⟩,
  ⟨14, 3305, [.fwd 8, .backOdd 0, .backOdd 1], 2, 0, [.fwd 11], [.fwd 14], .yIs3x2⟩,
  ⟨14, 281, [.fwd 14, .backOdd 0], 5, 0, [], [.fwd 8], .exact⟩,
  ⟨14, 5913, [.fwd 6], 2, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 7321, [.fwd 14, .backOdd 0], 3, 0, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 7833, [.fwd 6], 2, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 10649, [.fwd 12, .backOdd 0], 5, 1, [.fwd 8], [.fwd 14], .yIs3x2⟩,
  ⟨14, 6553, [.fwd 9, .backOdd 0], 5, 1, [.fwd 11], [.fwd 14], .yIs3x2⟩,
  ⟨14, 5017, [.fwd 9, .backOdd 0], 5, 1, [.fwd 9], [.fwd 14, .backOdd 0, .backOdd 1, .fwd 1], .yIs3x2⟩,
  ⟨14, 3161, [.fwd 6], 2, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 15449, [.fwd 14, .backOdd 0], 5, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 1625, [.fwd 9], 0, 0, [.fwd 5], [.fwd 14], .xIs3y2⟩,
  ⟨14, 5721, [.fwd 12, .backOdd 0, .backOdd 1], 4, 0, [.fwd 9], [.fwd 14], .yIs3x2⟩,
  ⟨14, 4057, [.fwd 6], 2, 0, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 11961, [.fwd 14, .backOdd 0, .backOdd 1], 4, 0, [.fwd 1], [.fwd 11, .backOdd 0, .backOdd 1], .exact⟩,
  ⟨14, 11705, [.fwd 12, .backOdd 0, .backOdd 1], 4, 0, [.fwd 9], [.fwd 14], .yIs3x2⟩,
  ⟨14, 15621, [.fwd 6], 2, 2, [.fwd 10], [.fwd 14], .xIs3y2⟩,
  ⟨14, 11077, [.fwd 14], 0, 0, [], [.fwd 14], .exact⟩,
  ⟨14, 6181, [.fwd 7], 0, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 12837, [.fwd 3], 0, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 3877, [.fwd 3], 0, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 4261, [.fwd 14, .backOdd 0], 3, 0, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 6309, [.fwd 9], 2, 1, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 5541, [.fwd 7], 0, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 1957, [.fwd 12], 2, 1, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 10597, [.fwd 14, .backOdd 0], 5, 0, [], [.fwd 10, .backOdd 0, .backOdd 1, .fwd 1], .exact⟩,
  ⟨14, 7397, [.fwd 14, .backOdd 0, .backOdd 1], 4, 0, [], [.fwd 7], .exact⟩,
  ⟨14, 15077, [.fwd 3], 0, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 15845, [.fwd 8], 2, 0, [.fwd 8], [.fwd 14], .xIs3y2⟩,
  ⟨14, 9189, [.fwd 12, .backOdd 0, .backOdd 1], 4, 0, [.fwd 9], [.fwd 14], .yIs3x2⟩,
  ⟨14, 6293, [.fwd 3], 0, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 15509, [.fwd 9], 0, 0, [.fwd 5], [.fwd 14], .xIs3y2⟩,
  ⟨14, 2453, [.fwd 10], 2, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 10645, [.fwd 14, .backOdd 0], 2, 0, [.fwd 3], [.fwd 14], .yIs3x2⟩,
  ⟨14, 2133, [.fwd 10], 2, 6, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 5717, [.fwd 3], 0, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 14037, [.fwd 3], 0, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 7893, [.fwd 14, .backOdd 0], 3, 0, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 11733, [.fwd 14, .backOdd 0], 3, 0, [], [.fwd 10], .exact⟩,
  ⟨14, 5173, [.fwd 8], 0, 0, [.fwd 6], [.fwd 14], .xIs3y2⟩,
  ⟨14, 2357, [.fwd 3], 0, 0, [.fwd 11], [.fwd 14], .yIs3x2⟩,
  ⟨14, 2229, [.fwd 3], 0, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 4533, [.fwd 9], 2, 0, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 9653, [.fwd 3], 0, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 5237, [.fwd 12], 2, 1, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 4725, [.fwd 7], 2, 3, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 4469, [.fwd 7], 2, 3, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 6005, [.fwd 14, .backOdd 0], 3, 1, [.fwd 4], [.fwd 14], .yIs3x2⟩,
  ⟨14, 15605, [.fwd 7], 2, 3, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 12789, [.fwd 7], 2, 3, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 12813, [.fwd 10], 0, 0, [.fwd 4], [.fwd 14], .xIs3y2⟩,
  ⟨14, 12365, [.fwd 3], 0, 0, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 7373, [.fwd 8, .backOdd 0], 5, 1, [.fwd 12], [.fwd 14], .yIs3x2⟩,
  ⟨14, 6605, [.fwd 14, .backOdd 0], 2, 0, [.fwd 3], [.fwd 14], .yIs3x2⟩,
  ⟨14, 4909, [.fwd 11, .backOdd 0, .backOdd 1], 4, 0, [.fwd 10], [.fwd 14], .yIs3x2⟩,
  ⟨14, 10781, [.fwd 7], 2, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 15901, [.fwd 5], 2, 1, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 8477, [.fwd 5], 2, 1, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 11421, [.fwd 14, .backOdd 0], 5, 0, [.fwd 6], [.fwd 14], .yIs3x2⟩,
  ⟨14, 15261, [.fwd 7], 2, 0, [.fwd 9], [.fwd 14], .xIs3y2⟩,
  ⟨14, 3997, [.fwd 5], 2, 1, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 8669, [.fwd 13, .backOdd 0, .backOdd 1], 4, 1, [.fwd 8], [.fwd 14], .yIs3x2⟩,
  ⟨14, 10717, [.fwd 5], 2, 1, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 14397, [.fwd 9], 2, 2, [.fwd 7], [.fwd 14], .xIs3y2⟩,
  ⟨14, 9533, [.fwd 14, .backOdd 0], 5, 0, [], [.fwd 8], .exact⟩,
  ⟨14, 11069, [.fwd 5], 2, 1, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 5949, [.fwd 6], 0, 0, [.fwd 8], [.fwd 14], .xIs3y2⟩,
  ⟨14, 5821, [.fwd 5], 2, 1, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 7805, [.fwd 5], 2, 1, [.fwd 11], [.fwd 14], .yIs3x2⟩,
  ⟨14, 16253, [.fwd 6], 0, 0, [.fwd 8], [.fwd 14], .xIs3y2⟩,
  ⟨14, 13565, [.fwd 5], 2, 1, [.fwd 11], [.fwd 14], .xIs3y2⟩,
  ⟨14, 12797, [.fwd 8], 2, 1, [.fwd 8], [.fwd 14], .xIs3y2⟩,
  ⟨14, 6653, [.fwd 9], 0, 0, [.fwd 5], [.fwd 14], .xIs3y2⟩,
  ⟨14, 13309, [.fwd 5], 2, 1, [.fwd 11], [.fwd 14], .xIs3y2⟩
]

theorem certs381_length : certs381.length = 381 := by decide +kernel

set_option maxRecDepth 200000 in
theorem certs381_all_valid : certs381.all ParamCert.check = true := by decide +kernel

theorem certs381_valid : ∀ c ∈ certs381, c.check = true :=
  List.all_eq_true.mp certs381_all_valid

set_option maxRecDepth 200000 in
theorem certs381_disjoint : prefixDisjoint certs381 = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem certs381_measure_num : (certs381.map ParamCert.weight17).sum = 5480 := by decide +kernel

/-- The certified 2-adic measure `5480 / 131072 = 685 / 16384` strictly exceeds `4 / 100`. -/
theorem certs381_measure_gt_four_percent :
    4 * 131072 < 100 * (certs381.map ParamCert.weight17).sum := by
  rw [certs381_measure_num]; decide

/-- **Collatz ⇔ the one-step link rule for `ReachesOne` on `EG_off certs381`.** -/
theorem collatz_iff_link_on_EG_off_381 :
    (∀ n, 0 < n → ReachesOne n) ↔
      ∀ w, EG_off certs381 w → ReachesOne (4 * w - 1) → ReachesOne (8 * w - 1) :=
  collatz_iff_link_on_EG_off certs381 certs381_valid

/-! ## Strictness witnesses in `EG \ EG_off certs381` across all three new mechanisms -/

private def Tfast (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private theorem shortcutStep_eq_Tfast (n : ℕ) : shortcutStep n = Tfast n := by
  unfold Tfast
  by_cases h : n % 2 = 0
  · rw [ite_eq_left h, step_even h]
  · rw [ite_eq_right h, step_odd (by omega)]

private theorem iterate_shortcutStep_eq_Tfast (k n : ℕ) :
    shortcutStep^[k] n = Tfast^[k] n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, shortcutStep_eq_Tfast, ih]

private theorem iterate_one_mod2 : ∀ k, Tfast^[k] 1 = if k % 2 = 0 then 1 else 2
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_one_mod2 k]
    by_cases h : k % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (by omega)]; rfl
    · rw [ite_eq_right h, ite_eq_left (by omega)]; rfl

private theorem no_offset1_of_same_parity_stop {v s1 s2 : ℕ}
    (h1 : Tfast^[s1] (4 * v - 1) = 1) (h2 : Tfast^[s2] (8 * v - 1) = 1)
    (hpar : s1 % 2 = s2 % 2)
    (hfin : (List.range (max s1 s2 + 1)).all
      (fun t => decide (Tfast^[t] (4 * v - 1) ≠ Tfast^[t + 1] (8 * v - 1))) = true) :
    ∀ t, shortcutStep^[t] (4 * v - 1) ≠ shortcutStep^[t + 1] (8 * v - 1) := by
  intro t
  rw [iterate_shortcutStep_eq_Tfast, iterate_shortcutStep_eq_Tfast]
  by_cases hlt : t < max s1 s2 + 1
  · have hm := List.all_eq_true.mp hfin t (List.mem_range.mpr hlt)
    exact of_decide_eq_true hm
  · have hge1 : s1 ≤ t := by omega
    have hge2 : s2 ≤ t + 1 := by omega
    have e1 : Tfast^[t] (4 * v - 1) = Tfast^[t - s1] 1 := by
      calc Tfast^[t] (4 * v - 1)
          = Tfast^[(t - s1) + s1] (4 * v - 1) := by rw [Nat.sub_add_cancel hge1]
        _ = Tfast^[t - s1] (Tfast^[s1] (4 * v - 1)) := Function.iterate_add_apply _ _ _ _
        _ = Tfast^[t - s1] 1 := by rw [h1]
    have e2 : Tfast^[t + 1] (8 * v - 1) = Tfast^[t + 1 - s2] 1 := by
      calc Tfast^[t + 1] (8 * v - 1)
          = Tfast^[(t + 1 - s2) + s2] (8 * v - 1) := by rw [Nat.sub_add_cancel hge2]
        _ = Tfast^[t + 1 - s2] (Tfast^[s2] (8 * v - 1)) := Function.iterate_add_apply _ _ _ _
        _ = Tfast^[t + 1 - s2] 1 := by rw [h2]
    rw [e1, e2, iterate_one_mod2, iterate_one_mod2]
    have hdiff : (t - s1) % 2 ≠ (t + 1 - s2) % 2 := by omega
    by_cases hp : (t - s1) % 2 = 0
    · rw [ite_eq_left hp, ite_eq_right (by omega)]; decide
    · rw [ite_eq_right hp, ite_eq_left (by omega)]; decide

private def witnessCert0 : ParamCert := ⟨7, 1, [.fwd 4], 2, 0, [.fwd 5], [.fwd 7], .xIs3y2⟩
private def witnessCert1 : ParamCert := ⟨8, 133, [.fwd 6], 2, 2, [.fwd 4], [.fwd 8], .xIs3y2⟩
private def witnessCert7 : ParamCert := ⟨10, 841, [.fwd 10, .backOdd 0], 5, 0, [.fwd 6], [.fwd 10], .yIs3x2⟩

set_option maxRecDepth 200000 in
private theorem witnessCert0_mem : witnessCert0 ∈ certs381 := by decide +kernel
set_option maxRecDepth 200000 in
private theorem witnessCert1_mem : witnessCert1 ∈ certs381 := by decide +kernel
set_option maxRecDepth 200000 in
private theorem witnessCert7_mem : witnessCert7 ∈ certs381 := by decide +kernel

/-- Witness 1: `v = 1025` (`128*8 + 1`, `FreeCrest` `k = 0`) lies in `EG \ EG_off certs381`. -/
theorem witness_1025 : EG 1025 ∧ ¬ EG_off certs381 1025 := by
  have hEG : EG 1025 :=
    ⟨by decide, by decide, ⟨0, 1025, by decide, by decide, by decide⟩,
     no_offset1_of_same_parity_stop (s1 := 101) (s2 := 75)
       (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  have hcov : witnessCert0.Covers 1025 := by
    refine ⟨8, by decide, by decide, ⟨(243, 2), by decide +kernel, ⟨0, 1947, by decide, by decide, by decide⟩⟩⟩
  exact ⟨hEG, fun h => h.2 witnessCert0 witnessCert0_mem hcov⟩

/-- Witness 2: `v = 641` (`128*5 + 1`, `FreeCrest` `k = 1`) lies in `EG \ EG_off certs381`. -/
theorem witness_641 : EG 641 ∧ ¬ EG_off certs381 641 := by
  have hEG : EG 641 :=
    ⟨by decide, by decide, ⟨0, 641, by decide, by decide, by decide⟩,
     no_offset1_of_same_parity_stop (s1 := 37) (s2 := 95)
       (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  have hcov : witnessCert0.Covers 641 := by
    refine ⟨5, by decide, by decide, ⟨(243, 2), by decide +kernel, ⟨1, 609, by decide, by decide, by decide⟩⟩⟩
  exact ⟨hEG, fun h => h.2 witnessCert0 witnessCert0_mem hcov⟩

/-- Witness 3: `v = 385` (`128*3 + 1`, `FreeCrest` `k = 2`) lies in `EG \ EG_off certs381`. -/
theorem witness_385 : EG 385 ∧ ¬ EG_off certs381 385 := by
  have hEG : EG 385 :=
    ⟨by decide, by decide, ⟨0, 385, by decide, by decide, by decide⟩,
     no_offset1_of_same_parity_stop (s1 := 25) (s2 := 99)
       (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  have hcov : witnessCert0.Covers 385 := by
    refine ⟨3, by decide, by decide, ⟨(243, 2), by decide +kernel, ⟨2, 183, by decide, by decide, by decide⟩⟩⟩
  exact ⟨hEG, fun h => h.2 witnessCert0 witnessCert0_mem hcov⟩

/-- Witness 4: `v = 901` (`256*3 + 133`, 3-adic rank descent `a3 = 2` + `FreeCrest`)
lies in `EG \ EG_off certs381`. -/
theorem witness_901 : EG 901 ∧ ¬ EG_off certs381 901 := by
  have hEG : EG 901 :=
    ⟨by decide, by decide, ⟨0, 901, by decide, by decide, by decide⟩,
     no_offset1_of_same_parity_stop (s1 := 104) (s2 := 48)
       (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  have hcov : witnessCert1.Covers 901 := by
    refine ⟨3, by decide, by decide, ⟨(729, 379), by decide +kernel, ⟨0, 2567, by decide, by decide, by decide⟩⟩⟩
  exact ⟨hEG, fun h => h.2 witnessCert1 witnessCert1_mem hcov⟩

/-- Witness 5: `v = 1865` (`1024*1 + 841`, backward odd step + `TowerCovered` at `k = 4`,
strictly outside `FreeCrest`) lies in `EG \ EG_off certs381`. -/
theorem witness_1865 : EG 1865 ∧ ¬ EG_off certs381 1865 := by
  have hEG : EG 1865 :=
    ⟨by decide, by decide, ⟨0, 1865, by decide, by decide, by decide⟩,
     no_offset1_of_same_parity_stop (s1 := 48) (s2 := 76)
       (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)⟩
  have hcov : witnessCert7.Covers 1865 := by
    refine ⟨1, by decide, by decide, ⟨(2187, 1796), by decide +kernel, Or.inr (Or.inl ⟨by decide, by decide⟩)⟩⟩
  exact ⟨hEG, fun h => h.2 witnessCert7 witnessCert7_mem hcov⟩

#print axioms collatz_iff_link_on_EG_off_381
#print axioms certs381_valid
#print axioms certs381_disjoint
#print axioms certs381_measure_num
#print axioms witness_1025
#print axioms witness_901
#print axioms witness_1865

end CollatzConjecture.LinkParametricCrest
