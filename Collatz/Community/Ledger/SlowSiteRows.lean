import Collatz.Community.Ledger.UniformPassagePower

/-!
# Rows still running are few when slow sites are few

Part m-b92e1918948c, brief n-a9bd8a5d1a section 4. Uses
`UniformPassagePower.first_entrance_power` and `UniformPassagePower.simultaneous_restart`
(fabianfranz) in the pattern of `UniformPassagePower.restart_rows`.

`T` is the shortcut map. A row is the `B` arm `3n+2` of an original `n` in `[2^k, 2^(k+1))`.
`AliveRow U M x`: after the first value `v` of the orbit of `x` below `2^U`, no value through
date `M` is below `16`. `Unstopped k U M x`: the row of the brief with restart at or below
`k^100` whose restarted clock has no value below `16` through date `M`.

A slow site at height `h` for the clock `c` is a `y` in `[2^(h-1), 2^h)` whose orbit stays at
or above `16` for `c` steps.

* `alive_rows`: for all `h ≤ U ≤ k` and `150 U ≤ M/4`: if a set `Y` contains every slow site
  at height `h` for the clock `M/4` and `Y` has at most `2^(h - 14 (h/350))` elements, then the
  number of original `n` with an alive row is at most `B 2^k / 2^(5 (h/350))`.
* `unstopped_rows`: the same for the rows of the brief, anchored at any `V` with
  `k^100 < 2^V`, `h ≤ V ≤ U`, `V ≤ k`, `150 V ≤ M/4`.
* `slow_rows`, `late_stop_rows`: at the brief's scale `h = 700 (log2 k / 7)` the bound is
  `B 2^k / (k 2^(3 (log2 k / 7)))`, of order `2^k / k^(10/7)`; first for the clock `M/4` with
  `k < (M+1)^3` (the count `Z_k`), then for the clock `150 (h + 700)` (rows not stopped
  `600 (h + 700)` steps after their restart).

The constant `B` is absolute. There is no candidate model, no multiplicity estimate and no
landing law in these statements: each original `n` is charged once through its `B` arm.
The hypothesis on `Y` is a count of ordinary integers in one half-octave. It is not proved
here. The theorems used price a marked set, they do not produce one: applied at a height
`h' ≤ h` to the starts below `2^h` they bound a count by `B 2^(h - 5 (h'/350))`. The saving
in the exponent is at most `5 (h/350)`, while `Y` needs `14 (h/350)`.

No assertion about either open Collatz step.
-/

namespace CollatzConjecture.Ceiling.SlowSiteRows
open Finset Filter Topology InvariantDensity TaoDensity FourthLevelFlux IntegerEntryTrace PassageCount ComponentContrast HighComponentPower UniformPassagePower
open scoped Classical

/-- After the first value `v` below `2^U` on the orbit of `x`, no value through date `M` is
below `16`. -/
def AliveRow (U M x : ℕ) :=
  ∃ t v, DropsBelow (2^U) t x v ∧ ∀ i, i ≤ M → 16 ≤ T^[i] v

/-- A row of the brief whose restarted clock has not stopped by date `M`: after the first value
`v` below `2^U` the orbit stays above `k^100` before date `τ`, is at or below `k^100` at date
`τ`, and from there has no value below `16` through date `M`. -/
def Unstopped (k U M x : ℕ) :=
  ∃ t v τ, DropsBelow (2^U) t x v ∧ (∀ i, i < τ → k^100 < T^[i] v) ∧ T^[τ] v ≤ k^100 ∧
    ∀ i, i ≤ M → 16 ≤ T^[i] (T^[τ] v)

/-- The stopped rows of the brief, with the clock counted from the first value below `2^U`. -/
lemma alive_of_restart {k U M x t v τ : ℕ} (hk : 2 ≤ k) (d : DropsBelow (2^U) t x v)
    (above : ∀ i, i < τ → k^100 < T^[i] v)
    (run : ∀ i, i ≤ M - τ → 16 ≤ T^[i] (T^[τ] v)) : AliveRow U M x := by
  refine ⟨t, v, d, fun i hi => ?_⟩
  rcases Nat.lt_or_ge i τ with c | c
  · have a := above i c
    have b : (2:ℕ)^100 ≤ k^100 := Nat.pow_le_pow_left hk 100
    have e : (16:ℕ) ≤ 2^100 := by norm_num
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + τ := ⟨i - τ, by omega⟩
    rw [Function.iterate_add_apply]
    exact run j (by omega)

/-- An unstopped row is alive from its first value below `2^V`, for every `V ≤ U` with
`k^100 < 2^V`. -/
lemma alive_lower {k U V M x t v τ : ℕ} (hk : 2 ≤ k) (hVU : V ≤ U) (hR : k^100 < 2^V)
    (hx : 2^V ≤ x) (d : DropsBelow (2^U) t x v)
    (above : ∀ i, i < τ → k^100 < T^[i] v) (back : T^[τ] v ≤ k^100)
    (run : ∀ i, i ≤ M → 16 ≤ T^[i] (T^[τ] v)) : AliveRow V M x := by
  have e0 : T^[τ+t] x = T^[τ] v := by rw [Function.iterate_add_apply, d.1]
  have w : ∃ s ≤ τ+t, T^[s] x < 2^V :=
    ⟨τ+t, le_rfl, by rw [e0]; exact lt_of_le_of_lt back hR⟩
  obtain ⟨t', ht', y, dy, -⟩ := drops_first hx w
  have hpow : 2^V ≤ 2^U := Nat.pow_le_pow_right (by decide) hVU
  have tt : t ≤ t' := by
    by_contra c
    have z := d.2.2 t' (lt_of_not_ge c)
    rw [dy.1] at z
    exact absurd (lt_of_lt_of_le dy.2.1 hpow) (not_lt.mpr z)
  obtain ⟨s, hs⟩ : ∃ s, t' = s+t := ⟨t'-t, by omega⟩
  have ey : T^[s] v = y := by
    rw [← d.1, ← Function.iterate_add_apply, ← hs]
    exact dy.1
  have b : (2:ℕ)^100 ≤ k^100 := Nat.pow_le_pow_left hk 100
  have e16 : (16:ℕ) ≤ 2^100 := by norm_num
  refine ⟨t', y, dy, fun i hi => ?_⟩
  rw [← ey, ← Function.iterate_add_apply]
  rcases Nat.lt_or_ge (i+s) τ with c | c
  · have a := above (i+s) c
    omega
  · obtain ⟨j, hj⟩ : ∃ j, i+s = j+τ := ⟨i+s-τ, by omega⟩
    rw [hj, Function.iterate_add_apply]
    exact run j (by omega)

lemma late_quarter {k U M : ℕ} (l : 600^12 ≤ k) (p : U^4 ≤ k) (q : k < (M+1)^3) :
    150*U ≤ M/4 := by
  have v : (600*U)^12 < (M+1)^12 := by
    calc
      _ = 600^12 * (U^4)^3 := by rw [mul_pow,← pow_mul]
      _ ≤ k * k^3 := Nat.mul_le_mul l (Nat.pow_le_pow_left p _)
      _ = k^4 := (pow_succ' k 3).symm
      _ < ((M+1)^3)^4 := Nat.pow_lt_pow_left q (by decide)
      _ = _ := by rw [← pow_mul]
  have z : 600*U < M+1 := lt_of_not_ge (fun e => v.not_ge (Nat.pow_le_pow_left e _))
  omega

/-- `k^100` is below `2^(h + 700)` at the brief's height `h = 700 (log2 k / 7)`. -/
lemma scale_top (k : ℕ) : k^100 < 2^(700*(Nat.log 2 k/7)+700) := by
  have a : k < 2^(7*(Nat.log 2 k/7)+7) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k)
      (Nat.pow_le_pow_right (by decide) (by omega))
  have e : (7*(Nat.log 2 k/7)+7)*100 = 700*(Nat.log 2 k/7)+700 := by ring
  calc k^100 < (2^(7*(Nat.log 2 k/7)+7))^100 := Nat.pow_lt_pow_left a (by decide)
    _ = 2^(700*(Nat.log 2 k/7)+700) := by rw [← pow_mul, e]

/-- An alive row is a slow restart at height `h`, or its first value below `2^h` is a slow
site. -/
lemma alive_split {k U M n h : ℕ} {Y : Finset ℕ} (qM : 150*U ≤ M/4)
    (hU : h ≤ U) (hUk : U ≤ k) (b1 : 2^k ≤ n) (b2 : n < 2^k*2)
    (marks : ∀ y, y < 2^h → 2^h ≤ 2*y → (∀ i, i ≤ M/4 → 16 ≤ T^[i] y) → y ∈ Y)
    (d : AliveRow U M (3*n+2)) :
    3*n+2 ∈ population (SlowRestart h) (6*2^k) ∪
      population (HalfAbove (2^h) (SelectedBy h (k+3) Y)) (6*2^k) := by
  have hpow : 2^h ≤ 2^U := Nat.pow_le_pow_right (by decide) hU
  have hpow2 : 2^U ≤ 2^k := Nat.pow_le_pow_right (by decide) hUk
  have inI : 3*n+2 ∈ Icc 1 (6*2^k) := mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨t, w, dr, alive⟩ := d
  by_cases late : LateThrough h U w
  · exact mem_union_left _ (mem_filter.mpr ⟨inI, U, t, w, dr, late⟩)
  · have big : 2^h ≤ 3*n+2 := by omega
    refine mem_union_right _ (mem_filter.mpr ⟨inI, by omega, ?_⟩)
    intro t' _ y dy
    have nl : ∃ j, j ≤ 150*U ∧ T^[j] w < 2^h := by
      by_contra c
      exact late fun j hj => not_lt.mp fun e => c ⟨j, hj, e⟩
    obtain ⟨j, hj, hlt⟩ := nl
    have tt : t ≤ t' := by
      by_contra c
      have z := dr.2.2 t' (lt_of_not_ge c)
      rw [dy.1] at z
      exact absurd (lt_of_lt_of_le dy.2.1 hpow) (not_lt.mpr z)
    have e1 : T^[j+t] (3*n+2) = T^[j] w := by
      rw [Function.iterate_add_apply, dr.1]
    have t2 : t' ≤ j+t := by
      by_contra c
      have z := dy.2.2 (j+t) (lt_of_not_ge c)
      rw [e1] at z
      exact absurd hlt (not_lt.mpr z)
    obtain ⟨s, hs⟩ : ∃ s, t' = s+t := ⟨t'-t, by omega⟩
    have ey : T^[s] w = y := by
      rw [← dr.1, ← Function.iterate_add_apply, ← hs]
      exact dy.1
    refine marks y dy.2.1 (dy.half big) fun i hi => ?_
    rw [← ey, ← Function.iterate_add_apply]
    exact alive (i+s) (by omega)

/-- **Few slow sites give few alive rows**, at any height `h ≤ U`. -/
theorem alive_rows :
    ∃ B : ℝ, 0 < B ∧ ∀ k U M h : ℕ, 150*U ≤ M/4 → h ≤ U → U ≤ k →
      ∀ Y : Finset ℕ, (Y.card:ℝ)*2^(14*(h/350)) ≤ 2^h →
      (∀ y, y < 2^h → 2^h ≤ 2*y → (∀ i, i ≤ M/4 → 16 ≤ T^[i] y) → y ∈ Y) →
      ∀ S : Finset ℕ, S ⊆ Ico (2^k) (2^(k+1)) →
      (∀ n ∈ S, AliveRow U M (3*n+2)) →
      (S.card:ℝ)*2^(5*(h/350)) ≤ B*2^k := by
  obtain ⟨A, a0, g⟩ := simultaneous_restart
  obtain ⟨C, c0, f⟩ := first_entrance_power
  refine ⟨6*(A+C), by positivity, fun k U M h qM hU hUk Y few marks S u d => ?_⟩
  have key : ∀ n, n ∈ S → 3*n+2 ∈
      population (SlowRestart h) (6*2^k) ∪
      population (HalfAbove (2^h) (SelectedBy h (k+3) Y)) (6*2^k) := by
    intro n r
    have b := mem_Ico.mp (u r)
    have b2 := b.2
    rw [pow_succ] at b2
    exact alive_split qM hU hUk b.1 b2 marks (d n r)
  have v : S.card ≤ (population (SlowRestart h) (6*2^k) ∪
      population (HalfAbove (2^h) (SelectedBy h (k+3) Y)) (6*2^k)).card := by
    refine card_le_card_of_injOn (fun n => 3*n+2) (fun n r => key n r) ?_
    intro x _ y _ e
    dsimp at e
    omega
  have hlt6 : 6*2^k < 2^(k+3) := by
    have e : (2:ℕ)^(k+3) = 8*2^k := by ring
    have pk : 0 < 2^k := by positivity
    omega
  have a1 := g h (6*2^k)
  have a2 := f h (k+3) (6*2^k) hlt6 Y few
  have v' : (S.card:ℝ) ≤
      ((population (SlowRestart h) (6*2^k)).card:ℝ) +
      ((population (HalfAbove (2^h) (SelectedBy h (k+3) Y)) (6*2^k)).card:ℝ) := by
    exact_mod_cast v.trans (card_union_le _ _)
  push_cast at a1 a2
  have w := mul_le_mul_of_nonneg_right v' (show (0:ℝ) ≤ 2^(5*(h/350)) by positivity)
  rw [add_mul] at w
  linarith only [w, a1, a2]

/-- **Few slow sites give few unstopped rows of the brief**, anchored at `2^V`. -/
theorem unstopped_rows :
    ∃ B : ℝ, 0 < B ∧ ∀ k U V M h : ℕ, 2 ≤ k → 150*V ≤ M/4 → h ≤ V → V ≤ U → V ≤ k →
      k^100 < 2^V →
      ∀ Y : Finset ℕ, (Y.card:ℝ)*2^(14*(h/350)) ≤ 2^h →
      (∀ y, y < 2^h → 2^h ≤ 2*y → (∀ i, i ≤ M/4 → 16 ≤ T^[i] y) → y ∈ Y) →
      ∀ S : Finset ℕ, S ⊆ Ico (2^k) (2^(k+1)) →
      (∀ n ∈ S, Unstopped k U M (3*n+2)) →
      (S.card:ℝ)*2^(5*(h/350)) ≤ B*2^k := by
  obtain ⟨B, b0, g⟩ := alive_rows
  refine ⟨B, b0, fun k U V M h hk qM hV hVU hVk hR Y few marks S u d =>
    g k V M h qM hV hVk Y few marks S u fun n r => ?_⟩
  obtain ⟨t, v, τ, dr, above, back, run⟩ := d n r
  have b := (mem_Ico.mp (u r)).1
  have hp : 2^V ≤ 2^k := Nat.pow_le_pow_right (by decide) hVk
  exact alive_lower hk hVU hR (by omega) dr above back run

/-- **The count `Z_k` of the brief.** Clock `M/4` with `k < (M+1)^3`, height
`h = 700 (log2 k / 7)`. -/
theorem slow_rows :
    ∃ B : ℝ, 0 < B ∧ ∀ k U M : ℕ, 600^12 ≤ k → U^4 ≤ k → k < (M+1)^3 →
      700*(Nat.log 2 k/7) ≤ U →
      ∀ Y : Finset ℕ,
      (Y.card:ℝ)*2^(14*((700*(Nat.log 2 k/7))/350)) ≤ 2^(700*(Nat.log 2 k/7)) →
      (∀ y, y < 2^(700*(Nat.log 2 k/7)) → 2^(700*(Nat.log 2 k/7)) ≤ 2*y →
        (∀ i, i ≤ M/4 → 16 ≤ T^[i] y) → y ∈ Y) →
      ∀ S : Finset ℕ, S ⊆ Ico (2^k) (2^(k+1)) →
      (∀ n ∈ S, AliveRow U M (3*n+2)) →
      (S.card:ℝ)*k*2^(3*(Nat.log 2 k/7)) ≤ B*2^k := by
  obtain ⟨B, b0, g⟩ := alive_rows
  refine ⟨128*B, by positivity, fun k U M l p q hU Y few marks S u d => ?_⟩
  have qM : 150*U ≤ M/4 := late_quarter l p q
  have hUk : U ≤ k := by
    rcases Nat.eq_zero_or_pos U with h0 | h0
    · omega
    · calc U = U^1 := (pow_one U).symm
        _ ≤ U^4 := Nat.pow_le_pow_right h0 (by decide)
        _ ≤ k := p
  have a := g k U M (700*(Nat.log 2 k/7)) qM hU hUk Y few marks S u d
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (scale_gap k) (Nat.cast_nonneg (α:=ℝ) S.card)).trans ?_
  linarith only [a]

/-- **Rows not stopped `600 (h + 700)` steps after their restart**, `h = 700 (log2 k / 7)`:
few when the slow sites at height `h` for the clock `150 (h + 700)` are few. -/
theorem late_stop_rows :
    ∃ B : ℝ, 0 < B ∧ ∀ k U : ℕ, 2 ≤ k → 700*(Nat.log 2 k/7)+700 ≤ U →
      700*(Nat.log 2 k/7)+700 ≤ k →
      ∀ Y : Finset ℕ,
      (Y.card:ℝ)*2^(14*((700*(Nat.log 2 k/7))/350)) ≤ 2^(700*(Nat.log 2 k/7)) →
      (∀ y, y < 2^(700*(Nat.log 2 k/7)) → 2^(700*(Nat.log 2 k/7)) ≤ 2*y →
        (∀ i, i ≤ 150*(700*(Nat.log 2 k/7)+700) → 16 ≤ T^[i] y) → y ∈ Y) →
      ∀ S : Finset ℕ, S ⊆ Ico (2^k) (2^(k+1)) →
      (∀ n ∈ S, Unstopped k U (600*(700*(Nat.log 2 k/7)+700)) (3*n+2)) →
      (S.card:ℝ)*k*2^(3*(Nat.log 2 k/7)) ≤ B*2^k := by
  obtain ⟨B, b0, g⟩ := unstopped_rows
  refine ⟨128*B, by positivity, fun k U hk hVU hVk Y few marks S u d => ?_⟩
  have a := g k U (700*(Nat.log 2 k/7)+700) (600*(700*(Nat.log 2 k/7)+700))
    (700*(Nat.log 2 k/7)) hk (by omega) (by omega) hVU hVk (scale_top k) Y few
    (fun y y1 y2 c => marks y y1 y2 fun i hi => c i (by omega)) S u d
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (scale_gap k) (Nat.cast_nonneg (α:=ℝ) S.card)).trans ?_
  linarith only [a]

end CollatzConjecture.Ceiling.SlowSiteRows
