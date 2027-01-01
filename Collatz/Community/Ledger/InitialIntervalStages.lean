import Collatz.Community.Ledger.IntervalCollisionBound

/-!
# Near-fairness stages on initial intervals `[0, 2^m)` (init-W Theorems D and T)

For `T(x) = x/2` (`x` even), `(3x+1)/2` (`x` odd) (`= Td 1`), `oc m x` the number of odd steps
among the first `m`, `epar L x = e_L(x)` the number of even steps among the first `L`:

* `landing`: `x ∈ [0, 2^m) ⇒ T^m x ∈ [0, 3^{oc m x})`; `landing_d`: the same for `Td d`,
  `-1 ≤ d ≤ 1` (in particular the sign-flipped map `x/2, (3x−1)/2`), via `window_d`.
* `class_sq_le`: on `[0, 2^m)`, for any `S`:
  `3^j·#{x ∈ class j : T^m x ∈ S}² ≤ 3·4^m·#(S ∩ [0, 3^j))` (Hart's constant-3 bound + landing).
* Generic stage scheme (`ok m j`: class `j` passes the test at scale `m`; `nx j`: next scale):
  `good n m y` (passes `n` successive tests), `beta n m = #{y ∈ [0,2^m) : ¬ good n m y}`,
  `beta_succ_le` (one step: `β_{n+1}(m) ≤ fail(m) + Σ_{j ok} √(3·4^m β_n(nx j)/3^j)`),
  `beta_le` (Lemma 1: `β_{n+1}(m) ≤ 30(m+1)²·2^{(1−η(r/2)^n)m}`).
* Pointwise chain (`sT`, `mEnd`): `epar_sT_ge`, `landing_sT`, `sT_ge`, `sT_le`, `mEnd_le`,
  `chain` (`e_L(x) ≥ a·s + δ(L−s) − B(m_D+1)` under `P(δ,B)`), `count_le_beta`.
* Concrete instance (`okE ε`, `nxC = ⌈log₂ 3^j⌉ = Nat.clog 2 (3^j)`): `fail_le_chernoff`,
  `thmT` (init-W Theorem T, symbolic, with explicit `(*)`).
-/

namespace CollatzConjecture.Ledger.InitialIntervalStages

open Finset
open CollatzConjecture.Ledger.OffCoherentDecay (Td pw pw_length iterate_identity)
open CollatzConjecture.Ledger.FewEvenBlockRecursion (epar epar_add window count_true_pw_le
  count_false_pw pw_add)
open CollatzConjecture.Ledger.IntervalCollisionBound (cls Mj interval_collision_bound
  pw_injOn_Ico)

/-! ## Part 1. Landing -/

/-- Number of odd steps among the first `m`. -/
def oc (m : ℕ) (x : ℤ) : ℕ := (pw 1 x m).count true

lemma oc_le (m : ℕ) (x : ℤ) : oc m x ≤ m := count_true_pw_le x m

/-- **Landing lemma.** `x ∈ [0, 2^m) ⇒ T^m x ∈ [0, 3^j)`, `j = oc m x`. -/
theorem landing {m : ℕ} {x : ℤ} (h0 : 0 ≤ x) (h1 : x < 2 ^ m) :
    0 ≤ (Td 1)^[m] x ∧ (Td 1)^[m] x < 3 ^ oc m x := by
  have := window m x 0 1 (by simpa using h0) (by simpa using h1)
  simpa [oc] using this

/-- The window for `Td d`, `-1 ≤ d ≤ 1`: `x ∈ [b·2^K, c·2^K) ⇒ T_d^K x ∈ [3^J b, 3^J c)`. -/
theorem window_d {d : ℤ} (hd1 : -1 ≤ d) (hd2 : d ≤ 1) (K : ℕ) :
    ∀ x b c : ℤ, b * 2 ^ K ≤ x → x < c * 2 ^ K →
      3 ^ (pw d x K).count true * b ≤ (Td d)^[K] x ∧
        (Td d)^[K] x < 3 ^ (pw d x K).count true * c := by
  induction K with
  | zero => intro x b c h1 h2; simp [pw] at h1 h2 ⊢; exact ⟨h1, h2⟩
  | succ K ih =>
    intro x b c h1 h2
    have hP : (2 : ℤ) ^ (K + 1) = 2 * 2 ^ K := by ring
    rw [hP] at h1 h2
    have e1 : b * (2 * 2 ^ K) = 2 * (b * 2 ^ K) := by ring
    have e2 : c * (2 * 2 ^ K) = 2 * (c * 2 ^ K) := by ring
    rw [e1] at h1; rw [e2] at h2
    simp only [pw, Function.iterate_succ_apply, List.count_cons]
    unfold Td at *
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · have := ih (x / 2) b c (by omega) (by omega)
      simpa [hx] using this
    · have := ih ((3 * x + d) / 2) (3 * b) (3 * c)
        (by rw [show 3 * b * 2 ^ K = 3 * (b * 2 ^ K) by ring]; omega)
        (by rw [show 3 * c * 2 ^ K = 3 * (c * 2 ^ K) by ring]; omega)
      simp only [hx, one_ne_zero, ↓reduceIte, decide_true, beq_self_eq_true]
      rw [pow_succ]
      constructor
      · linarith [this.1]
      · linarith [this.2]

/-- **Landing lemma for `Td d`, `-1 ≤ d ≤ 1`** (`d = -1`: the sign-flipped map). -/
theorem landing_d {d : ℤ} (hd1 : -1 ≤ d) (hd2 : d ≤ 1) {m : ℕ} {x : ℤ} (h0 : 0 ≤ x)
    (h1 : x < 2 ^ m) : 0 ≤ (Td d)^[m] x ∧ (Td d)^[m] x < 3 ^ (pw d x m).count true := by
  have := window_d hd1 hd2 m x 0 1 (by simpa using h0) (by simpa using h1)
  simpa using this

/-- Positive integers stay positive (`-1 ≤ d`). -/
lemma iterate_pos {d : ℤ} (hd1 : -1 ≤ d) (n : ℕ) : ∀ x : ℤ, 1 ≤ x → 1 ≤ (Td d)^[n] x := by
  induction n with
  | zero => intro x h; simpa using h
  | succ n ih =>
    intro x h
    rw [Function.iterate_succ_apply]
    apply ih
    unfold Td
    split_ifs <;> omega

/-! ## Part 2. The class inequality on `[0, 2^m)` -/

/-- **Class inequality.** For any `S`:
`3^j·#{x ∈ [0,2^m) of class j : T^m x ∈ S}² ≤ 3·4^m·#(S ∩ [0, 3^j))`. -/
theorem class_sq_le (m j : ℕ) (S : Finset ℤ) :
    3 ^ j * ((cls 0 m j).filter (fun x => (Td 1)^[m] x ∈ S)).card ^ 2 ≤
      3 * 4 ^ m * (S.filter (fun y => 0 ≤ y ∧ y < 3 ^ j)).card := by
  classical
  set A := (cls 0 m j).filter (fun x => (Td 1)^[m] x ∈ S) with hA
  set Y := A.image ((Td 1)^[m]) with hY
  have hsub : ∀ x ∈ A, x ∈ cls 0 m j := fun x hx => (mem_filter.mp hx).1
  have hcard : A.card ≤ ∑ y ∈ Y, Mj 0 m j y := by
    rw [card_eq_sum_card_fiberwise (fun x hx => mem_image_of_mem ((Td 1)^[m]) hx)]
    refine sum_le_sum (fun y _ => card_le_card ?_)
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨hsub x hx.1, hx.2⟩
  have hYsub : Y ⊆ (cls 0 m j).image ((Td 1)^[m]) := image_subset_image (fun x hx => hsub x hx)
  have hsq : ∑ y ∈ Y, Mj 0 m j y ^ 2 ≤ ∑ y ∈ (cls 0 m j).image ((Td 1)^[m]), Mj 0 m j y ^ 2 :=
    sum_le_sum_of_subset hYsub
  have hCS := sq_sum_le_card_mul_sum_sq (s := Y) (f := fun y => Mj 0 m j y)
  have hYc : Y ⊆ S.filter (fun y => 0 ≤ y ∧ y < 3 ^ j) := by
    intro y hy
    rw [hY, mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [hA, mem_filter, cls, mem_filter, mem_Ico] at hx
    obtain ⟨⟨⟨h0, h1⟩, hj⟩, hS⟩ := hx
    have hl := landing h0 (by simpa using h1)
    rw [oc, hj] at hl
    rw [mem_filter]
    exact ⟨hS, hl⟩
  have hI := interval_collision_bound 0 m j
  calc 3 ^ j * A.card ^ 2 ≤ 3 ^ j * (∑ y ∈ Y, Mj 0 m j y) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcard 2)
    _ ≤ 3 ^ j * (Y.card * ∑ y ∈ Y, Mj 0 m j y ^ 2) := Nat.mul_le_mul_left _ hCS
    _ = Y.card * (3 ^ j * ∑ y ∈ Y, Mj 0 m j y ^ 2) := by ring
    _ ≤ Y.card * (3 * 4 ^ m) := Nat.mul_le_mul_left _ (le_trans (Nat.mul_le_mul_left _ hsq) hI)
    _ ≤ (S.filter (fun y => 0 ≤ y ∧ y < 3 ^ j)).card * (3 * 4 ^ m) :=
        Nat.mul_le_mul_right _ (card_le_card hYc)
    _ = _ := by ring

/-- Real form: `#{x of class j : T^m x ∈ S} ≤ √(3·4^m·#S/3^j)`. -/
theorem class_le_sqrt (m j : ℕ) (S : Finset ℤ) :
    (((cls 0 m j).filter (fun x => (Td 1)^[m] x ∈ S)).card : ℝ) ≤
      Real.sqrt (3 * 4 ^ m * S.card / 3 ^ j) := by
  classical
  have h := class_sq_le m j S
  have hS : (S.filter (fun y => 0 ≤ y ∧ y < 3 ^ j)).card ≤ S.card := card_filter_le _ _
  have h' : (3 : ℝ) ^ j * (((cls 0 m j).filter (fun x => (Td 1)^[m] x ∈ S)).card : ℝ) ^ 2 ≤
      3 * 4 ^ m * (S.card : ℝ) := by
    have h2 : (3 : ℝ) ^ j * (((cls 0 m j).filter (fun x => (Td 1)^[m] x ∈ S)).card : ℝ) ^ 2 ≤
        3 * 4 ^ m * ((S.filter (fun y => 0 ≤ y ∧ y < 3 ^ j)).card : ℝ) := by exact_mod_cast h
    have h3 : ((S.filter (fun y => 0 ≤ y ∧ y < 3 ^ j)).card : ℝ) ≤ S.card := by exact_mod_cast hS
    nlinarith [show (0 : ℝ) ≤ 3 * 4 ^ m by positivity]
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ## Part 3. The stage scheme and Lemma 1 -/

section Stages

variable (ok : ℕ → ℕ → Prop) [DecidableRel ok] (nx : ℕ → ℕ)

/-- `good n m y`: starting at scale `m` with `y`, the next `n` tests pass. Test `i` looks at the
class `j = oc m y` (must satisfy `ok m j`), then moves to scale `nx j` and point `T^m y`. -/
def good : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => true
  | n + 1, m, y => decide (ok m (oc m y)) && good n (nx (oc m y)) ((Td 1)^[m] y)

/-- The points of `[0, 2^m)` failing one of the next `n` tests. -/
def bad (n m : ℕ) : Finset ℤ := (Ico (0 : ℤ) (2 ^ m)).filter (fun y => good ok nx n m y = false)

/-- `β_n(m) = #bad`. -/
def beta (n m : ℕ) : ℕ := (bad ok nx n m).card

/-- The points of `[0, 2^m)` failing the first test. -/
def fail (m : ℕ) : ℕ := ((Ico (0 : ℤ) (2 ^ m)).filter (fun y => ¬ ok m (oc m y))).card

lemma beta_one (m : ℕ) : beta ok nx 1 m = fail ok m := by
  unfold beta bad fail
  congr 1
  refine filter_congr (fun y _ => ?_)
  simp [good]

/-- **One step of the recursion.** `β_{n+1}(m) ≤ fail(m) + Σ_{j ≤ m, ok m j} √(3·4^m·β_n(nx j)/3^j)`,
provided `3^j ≤ 2^{nx j}` for the passing classes. -/
theorem beta_succ_le (hnx : ∀ m j, j ≤ m → ok m j → 3 ^ j ≤ 2 ^ nx j) (n m : ℕ) :
    (beta ok nx (n + 1) m : ℝ) ≤ fail ok m +
      ∑ j ∈ (range (m + 1)).filter (ok m),
        Real.sqrt (3 * 4 ^ m * beta ok nx n (nx j) / 3 ^ j) := by
  classical
  set F := (Ico (0 : ℤ) (2 ^ m)).filter (fun y => ¬ ok m (oc m y)) with hF
  set G := ((range (m + 1)).filter (ok m)).biUnion
    (fun j => (cls 0 m j).filter (fun x => (Td 1)^[m] x ∈ bad ok nx n (nx j))) with hG
  have hsub : bad ok nx (n + 1) m ⊆ F ∪ G := by
    intro y hy
    rw [bad, mem_filter] at hy
    obtain ⟨hy1, hy2⟩ := hy
    by_cases hok : ok m (oc m y)
    · apply mem_union_right
      rw [hG, mem_biUnion]
      refine ⟨oc m y, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (oc_le m y)), hok⟩, ?_⟩
      rw [mem_filter, cls, mem_filter]
      refine ⟨⟨by simpa using hy1, rfl⟩, ?_⟩
      rw [mem_Ico] at hy1
      have hl := landing hy1.1 hy1.2
      have h3 := hnx m (oc m y) (oc_le m y) hok
      rw [bad, mem_filter, mem_Ico]
      refine ⟨⟨hl.1, lt_of_lt_of_le hl.2 (by exact_mod_cast h3)⟩, ?_⟩
      simpa [good, hok] using hy2
    · exact mem_union_left _ (mem_filter.mpr ⟨hy1, hok⟩)
  have h1 : beta ok nx (n + 1) m ≤ F.card + ∑ j ∈ (range (m + 1)).filter (ok m),
      ((cls 0 m j).filter (fun x => (Td 1)^[m] x ∈ bad ok nx n (nx j))).card :=
    (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have h1' : (beta ok nx (n + 1) m : ℝ) ≤ F.card + ∑ j ∈ (range (m + 1)).filter (ok m),
      (((cls 0 m j).filter (fun x => (Td 1)^[m] x ∈ bad ok nx n (nx j))).card : ℝ) := by
    exact_mod_cast h1
  refine h1'.trans (add_le_add (le_of_eq rfl) (sum_le_sum (fun j _ => ?_)))
  exact class_le_sqrt m j (bad ok nx n (nx j))

/-- `2^{(1−ρ)k} = 2^k·2^{−ρk}`. -/
lemma rpow_split (ρ : ℝ) (k : ℕ) :
    (2 : ℝ) ^ ((1 - ρ) * k) = 2 ^ k * (2 : ℝ) ^ (-ρ * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
  ring_nf

/-- `(2^{(1−ρr/2)m})² = 4^m·2^{−ρrm}`. -/
lemma rpow_sq (ρ r : ℝ) (m : ℕ) :
    ((2 : ℝ) ^ ((1 - ρ * (r / 2)) * m)) ^ 2 = 4 ^ m * (2 : ℝ) ^ (-ρ * r * m) := by
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (((2 * m : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast, pow_mul]; norm_num
  rw [h4, ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

/-- **Lemma 1 of init-W (symbolic).** Assume the first test fails on at most `2·2^{(1−η)m}`
points of `[0, 2^m)`, and every passing class `j ≤ m` has `3^j ≤ 2^{nx j} ≤ 2·3^j`,
`r·m ≤ nx j ≤ 2m + 1`, with `0 ≤ r ≤ 2`, `η ≥ 0`. Then for all `n, m`:
`β_{n+1}(m) ≤ 30·(m+1)²·2^{(1 − η(r/2)^n)·m}`. -/
theorem beta_le {r η : ℝ} (hr0 : 0 ≤ r) (hr2 : r ≤ 2) (hη : 0 ≤ η)
    (hfail : ∀ m, (fail ok m : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 - η) * m))
    (hnx : ∀ m j, j ≤ m → ok m j → 3 ^ j ≤ 2 ^ nx j ∧ 2 ^ nx j ≤ 2 * 3 ^ j ∧
      r * m ≤ nx j ∧ nx j ≤ 2 * m + 1) :
    ∀ n m, (beta ok nx (n + 1) m : ℝ) ≤ 30 * (m + 1) ^ 2 * (2 : ℝ) ^ ((1 - η * (r / 2) ^ n) * m) := by
  intro n
  induction n with
  | zero =>
    intro m
    rw [beta_one, pow_zero, mul_one]
    have h1 : (1 : ℝ) ≤ (m + 1) ^ 2 := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 - η) * m) := by positivity
    nlinarith [hfail m]
  | succ n ih =>
    intro m
    set ρ := η * (r / 2) ^ n with hρ
    have hρ0 : 0 ≤ ρ := by positivity
    have hρ' : η * (r / 2) ^ (n + 1) = ρ * (r / 2) := by rw [hρ, pow_succ]; ring
    rw [hρ']
    set X := (2 : ℝ) ^ ((1 - ρ * (r / 2)) * m) with hX
    have hX0 : 0 ≤ X := by positivity
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    -- each passing class contributes ≤ 27(m+1)X
    have hterm : ∀ j ∈ (range (m + 1)).filter (ok m),
        Real.sqrt (3 * 4 ^ m * beta ok nx (n + 1) (nx j) / 3 ^ j) ≤ 27 * (m + 1) * X := by
      intro j hj
      rw [mem_filter, mem_range] at hj
      obtain ⟨h3, h2, hr, hn⟩ := hnx m j (Nat.lt_succ_iff.mp hj.1) hj.2
      have ihj := ih (nx j)
      rw [Real.sqrt_le_left (by positivity)]
      have hp3 : (0 : ℝ) < 3 ^ j := by positivity
      have hnxr : ((nx j : ℕ) : ℝ) + 1 ≤ 2 * (m + 1) := by
        have : ((nx j : ℕ) : ℝ) ≤ 2 * m + 1 := by exact_mod_cast hn
        linarith
      have hsq : (((nx j : ℕ) : ℝ) + 1) ^ 2 ≤ 4 * (m + 1) ^ 2 := by
        have h0 : (0 : ℝ) ≤ ((nx j : ℕ) : ℝ) + 1 := by positivity
        nlinarith
      have hpow : (2 : ℝ) ^ ((1 - ρ) * (nx j : ℕ)) ≤ 2 * 3 ^ j * (2 : ℝ) ^ (-ρ * r * m) := by
        rw [rpow_split]
        have e1 : (2 : ℝ) ^ (nx j) ≤ 2 * 3 ^ j := by exact_mod_cast h2
        have e2 : (2 : ℝ) ^ (-ρ * (nx j : ℕ)) ≤ (2 : ℝ) ^ (-ρ * r * m) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have : ρ * (r * m) ≤ ρ * (nx j : ℕ) := mul_le_mul_of_nonneg_left hr hρ0
          linarith
        exact mul_le_mul e1 e2 (by positivity) (by positivity)
      have hB : (beta ok nx (n + 1) (nx j) : ℝ) ≤
          30 * (4 * (m + 1) ^ 2) * (2 * 3 ^ j * (2 : ℝ) ^ (-ρ * r * m)) := by
        refine ihj.trans ?_
        exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hpow (by positivity)
          (by positivity)
      rw [mul_pow, mul_pow, hX, rpow_sq, div_le_iff₀ hp3]
      have hE : (0 : ℝ) ≤ (2 : ℝ) ^ (-ρ * r * m) := by positivity
      have h4 : (0 : ℝ) ≤ 4 ^ m := by positivity
      calc 3 * 4 ^ m * (beta ok nx (n + 1) (nx j) : ℝ)
          ≤ 3 * 4 ^ m * (30 * (4 * (m + 1) ^ 2) * (2 * 3 ^ j * (2 : ℝ) ^ (-ρ * r * m))) :=
            mul_le_mul_of_nonneg_left hB (by positivity)
        _ = 720 * (m + 1) ^ 2 * (4 ^ m * (2 : ℝ) ^ (-ρ * r * m)) * 3 ^ j := by ring
        _ ≤ 27 ^ 2 * (m + 1) ^ 2 * (4 ^ m * (2 : ℝ) ^ (-ρ * r * m)) * 3 ^ j := by
            gcongr; norm_num
        _ = _ := by ring
    have hsum : ∑ j ∈ (range (m + 1)).filter (ok m),
        Real.sqrt (3 * 4 ^ m * beta ok nx (n + 1) (nx j) / 3 ^ j) ≤ (m + 1) * (27 * (m + 1) * X) := by
      refine (sum_le_sum hterm).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hc : (((range (m + 1)).filter (ok m)).card : ℝ) ≤ m + 1 := by
        have := card_filter_le (range (m + 1)) (ok m)
        rw [card_range] at this
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    have hfX : (fail ok m : ℝ) ≤ 2 * (m + 1) ^ 2 * X := by
      refine (hfail m).trans ?_
      have hle : ρ * (r / 2) ≤ η := by
        have hq : (r / 2) ^ (n + 1) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
        rw [← hρ']
        nlinarith
      have e1 : (2 : ℝ) ^ ((1 - η) * m) ≤ X := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        nlinarith
      have h1 : (1 : ℝ) ≤ (m + 1) ^ 2 := by nlinarith
      nlinarith
    have hstep := beta_succ_le ok nx (fun m j hj hok => (hnx m j hj hok).1) (n + 1) m
    have h1 : (1 : ℝ) ≤ (m + 1) ^ 2 := by nlinarith
    nlinarith

end Stages

/-! ## Part 4. The pointwise chain (Theorem D) and the conditional count (Theorem T) -/

section Chain

variable (ok : ℕ → ℕ → Prop) [DecidableRel ok] (nx : ℕ → ℕ)

/-- Total time `s = m_0 + … + m_{n−1}` of `n` stages started at scale `m` from `y`. -/
def sT : ℕ → ℕ → ℤ → ℕ
  | 0, _, _ => 0
  | n + 1, m, y => m + sT n (nx (oc m y)) ((Td 1)^[m] y)

/-- Final scale `m_n` after `n` stages. -/
def mEnd : ℕ → ℕ → ℤ → ℕ
  | 0, m, _ => m
  | n + 1, m, y => mEnd n (nx (oc m y)) ((Td 1)^[m] y)

lemma iterate_sT_succ (n m : ℕ) (y : ℤ) :
    (Td 1)^[sT nx (n + 1) m y] y = (Td 1)^[sT nx n (nx (oc m y)) ((Td 1)^[m] y)] ((Td 1)^[m] y) := by
  rw [sT, add_comm, Function.iterate_add_apply]

/-- `e_{K+L}(x) = e_K(x) + e_L(T^K x)`. -/
lemma epar_add' (x : ℤ) (K L : ℕ) : epar (K + L) x = epar K x + epar L ((Td 1)^[K] x) := by
  unfold epar
  rw [pw_add, List.count_append]

/-- Along passing stages, `e_s(y) ≥ a·s` whenever every passing class has `a·m ≤ m − j`. -/
theorem epar_sT_ge {a : ℝ} (hok : ∀ m j, j ≤ m → ok m j → a * m ≤ ((m - j : ℕ) : ℝ)) :
    ∀ n m (y : ℤ), good ok nx n m y = true → a * sT nx n m y ≤ epar (sT nx n m y) y := by
  intro n
  induction n with
  | zero => intro m y _; simp [sT]
  | succ n ih =>
    intro m y hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    have h1 := hok m (oc m y) (oc_le m y) hg.1
    have h2 := ih _ _ hg.2
    rw [sT, epar_add', epar, count_false_pw]
    push_cast
    rw [mul_add]
    exact add_le_add h1 h2

/-- **Landing after all stages.** `y ∈ [0, 2^m)` passing `n` stages has
`T^s y ∈ [0, 2^{m_n})`. -/
theorem landing_sT (hnx : ∀ m j, j ≤ m → ok m j → 3 ^ j ≤ 2 ^ nx j) :
    ∀ n m (y : ℤ), 0 ≤ y → y < 2 ^ m → good ok nx n m y = true →
      0 ≤ (Td 1)^[sT nx n m y] y ∧ (Td 1)^[sT nx n m y] y < 2 ^ mEnd nx n m y := by
  intro n
  induction n with
  | zero => intro m y h0 h1 _; simp [sT, mEnd]; exact ⟨h0, h1⟩
  | succ n ih =>
    intro m y h0 h1 hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hl := landing h0 h1
    have h3 : (3 : ℤ) ^ oc m y ≤ 2 ^ nx (oc m y) := by
      exact_mod_cast hnx m (oc m y) (oc_le m y) hg.1
    rw [iterate_sT_succ, mEnd]
    exact ih _ _ hl.1 (lt_of_lt_of_le hl.2 h3) hg.2

/-- Lower bound on the total time: `s ≥ m·Σ_{i<n} r^i`. -/
theorem sT_ge {r : ℝ} (hr0 : 0 ≤ r) (hr : ∀ m j, j ≤ m → ok m j → r * m ≤ nx j) :
    ∀ n m (y : ℤ), good ok nx n m y = true → m * ∑ i ∈ range n, r ^ i ≤ sT nx n m y := by
  intro n
  induction n with
  | zero => intro m y _; simp [sT]
  | succ n ih =>
    intro m y hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    have h1 := hr m (oc m y) (oc_le m y) hg.1
    have h2 := ih _ _ hg.2
    have hsum : ∑ k ∈ range n, r ^ (k + 1) = r * ∑ k ∈ range n, r ^ k := by
      rw [mul_sum]; exact sum_congr rfl (fun k _ => by ring)
    rw [sT, sum_range_succ', hsum, pow_zero]
    push_cast
    have hS : 0 ≤ ∑ i ∈ range n, r ^ i := sum_nonneg (fun i _ => pow_nonneg hr0 i)
    nlinarith [mul_le_mul_of_nonneg_right h1 hS]

/-- Upper bound on the total time: `(1 − R)·s ≤ m + n`. -/
theorem sT_le {R : ℝ} (hR : ∀ m j, j ≤ m → ok m j → (nx j : ℝ) ≤ R * m + 1) :
    ∀ n m (y : ℤ), good ok nx n m y = true → (1 - R) * sT nx n m y ≤ m + n := by
  intro n
  induction n with
  | zero => intro m y _; simp [sT]
  | succ n ih =>
    intro m y hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    have h1 := hR m (oc m y) (oc_le m y) hg.1
    have h2 := ih _ _ hg.2
    rw [sT]
    push_cast
    nlinarith

/-- Final scale: `m_n ≤ R^n·m + Σ_{i<n} R^i`. -/
theorem mEnd_le {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ m j, j ≤ m → ok m j → (nx j : ℝ) ≤ R * m + 1) :
    ∀ n m (y : ℤ), good ok nx n m y = true →
      (mEnd nx n m y : ℝ) ≤ R ^ n * m + ∑ i ∈ range n, R ^ i := by
  intro n
  induction n with
  | zero => intro m y _; simp [mEnd]
  | succ n ih =>
    intro m y hg
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at hg
    have h1 := hR m (oc m y) (oc_le m y) hg.1
    have h2 := ih _ _ hg.2
    rw [mEnd, sum_range_succ, pow_succ]
    have hRn : 0 ≤ R ^ n := pow_nonneg hR0 n
    nlinarith [mul_le_mul_of_nonneg_left h1 hRn]

/-- **P(δ, B)**: `e_s(z) ≥ δ·s − B·log₂(2z)` for all integers `z ≥ 1` and all `s`. -/
def Pcond (δ B : ℝ) : Prop :=
  ∀ z : ℤ, 1 ≤ z → ∀ s : ℕ, δ * s - B * Real.logb 2 (2 * z) ≤ epar s z

/-- The ratio form (critic-368 (1)): `e_s(z) ≥ δs` whenever `s ≥ A·log₂(2z)` gives `P(δ, δA)`
(`δ, A ≥ 0`). -/
theorem Pcond_of_ratio {δ A : ℝ} (hδ : 0 ≤ δ) (hA : 0 ≤ A)
    (h : ∀ z : ℤ, 1 ≤ z → ∀ s : ℕ, A * Real.logb 2 (2 * z) ≤ s → δ * s ≤ epar s z) :
    Pcond δ (δ * A) := by
  intro z hz s
  by_cases hs : A * Real.logb 2 (2 * z) ≤ s
  · have hl : 0 ≤ Real.logb 2 (2 * (z : ℝ)) := by
      apply Real.logb_nonneg (by norm_num)
      have : (1 : ℝ) ≤ z := by exact_mod_cast hz
      linarith
    have h1 := h z hz s hs
    have h2 : 0 ≤ δ * A * Real.logb 2 (2 * z) := by positivity
    linarith
  · push Not at hs
    have : δ * s ≤ δ * (A * Real.logb 2 (2 * z)) := mul_le_mul_of_nonneg_left hs.le hδ
    have h0 : (0 : ℝ) ≤ epar s z := Nat.cast_nonneg _
    linarith

/-- `log₂(2z) ≤ k + 1` for `1 ≤ z < 2^k`. -/
lemma logb_two_mul_le {z : ℤ} {k : ℕ} (hz : 1 ≤ z) (hk : z < 2 ^ k) :
    Real.logb 2 (2 * z) ≤ k + 1 := by
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hk' : (z : ℝ) ≤ 2 ^ k := by exact_mod_cast hk.le
  have e : Real.logb 2 ((2 : ℝ) ^ (k + 1)) = k + 1 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
  rw [← e]
  apply Real.logb_le_logb_of_le (by norm_num) (by linarith)
  rw [pow_succ]; linarith

/-- **The pointwise chain (init-W Theorems D/T, critic-368 (1)).** If `x ∈ [1, 2^K)` passes all
`D` tests, `s = sT D K x ≤ L`, every passing class has `a·m ≤ m − j`, and `P(δ, B)` holds
with `B ≥ 0`, then `e_L(x) ≥ a·s + δ(L − s) − B(m_D + 1)`. -/
theorem chain {a δ B : ℝ} (hB : 0 ≤ B) (hok : ∀ m j, j ≤ m → ok m j → a * m ≤ ((m - j : ℕ) : ℝ))
    (hnx : ∀ m j, j ≤ m → ok m j → 3 ^ j ≤ 2 ^ nx j) (hP : Pcond δ B)
    {D K L : ℕ} {x : ℤ} (hx1 : 1 ≤ x) (hx2 : x < 2 ^ K) (hg : good ok nx D K x = true)
    (hL : sT nx D K x ≤ L) :
    a * sT nx D K x + δ * ((L : ℝ) - sT nx D K x) - B * (mEnd nx D K x + 1) ≤ epar L x := by
  set s := sT nx D K x with hs
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [epar_add']
  have h1 := epar_sT_ge ok nx hok D K x hg
  have hland := landing_sT ok nx hnx D K x (by omega) hx2 hg
  have hy1 : 1 ≤ (Td 1)^[s] x := iterate_pos (by norm_num) s x hx1
  have hlog := logb_two_mul_le hy1 hland.2
  have h2 := hP _ hy1 d
  push_cast
  have : B * Real.logb 2 (2 * ((Td 1)^[s] x : ℤ)) ≤ B * (mEnd nx D K x + 1) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hlog) hB
  nlinarith

/-- **Theorem T (init-W §2), generic bookkeeping.** Under `P(δ, B)`, `δ ≤ a`, `B ≥ 0`, the stage
hypotheses (`r·m ≤ nx j ≤ R·m + 1`, `3^j ≤ 2^{nx j}`, `a·m ≤ m − j` on passing classes),
`0 ≤ r`, `0 ≤ R < 1`, `L ≥ (K + D)/(1 − R)` and
`(*)  c·L < δL + (a − δ)·K·Σ_{i<D} r^i − B·(R^D·K + Σ_{i<D} R^i + 1)`,
every `x ∈ [1, 2^K)` with `e_L(x) ≤ c·L` fails one of the `D` tests:
`#{x ∈ [1, 2^K) : e_L(x) ≤ cL} ≤ β_D(K)`. -/
theorem count_le_beta {a δ B c r R : ℝ} (hδa : δ ≤ a) (hB : 0 ≤ B) (hr0 : 0 ≤ r) (hR0 : 0 ≤ R)
    (hR1 : R < 1) (hok : ∀ m j, j ≤ m → ok m j → a * m ≤ ((m - j : ℕ) : ℝ))
    (hnx : ∀ m j, j ≤ m → ok m j → 3 ^ j ≤ 2 ^ nx j)
    (hr : ∀ m j, j ≤ m → ok m j → r * m ≤ nx j)
    (hR : ∀ m j, j ≤ m → ok m j → (nx j : ℝ) ≤ R * m + 1) (hP : Pcond δ B) {D K L : ℕ}
    (hL : ((K : ℝ) + D) / (1 - R) ≤ L)
    (hstar : c * L < δ * L + (a - δ) * (K * ∑ i ∈ range D, r ^ i) -
      B * (R ^ D * K + ∑ i ∈ range D, R ^ i + 1)) :
    ((Ico (1 : ℤ) (2 ^ K)).filter (fun x => (epar L x : ℝ) ≤ c * L)).card ≤ beta ok nx D K := by
  apply card_le_card
  intro x hx
  rw [mem_filter, mem_Ico] at hx
  obtain ⟨⟨hx1, hx2⟩, he⟩ := hx
  rw [bad, mem_filter, mem_Ico]
  refine ⟨⟨by omega, hx2⟩, ?_⟩
  by_contra hg
  have hg' : good ok nx D K x = true := by simpa using hg
  have hpos : 0 < 1 - R := by linarith
  have hs1 := sT_le ok nx hR D K x hg'
  have hsL : ((sT nx D K x : ℕ) : ℝ) ≤ L := by
    refine le_trans ?_ hL
    rw [le_div_iff₀ hpos]; linarith
  have hsL' : sT nx D K x ≤ L := by exact_mod_cast hsL
  have hc := chain ok nx hB hok hnx hP hx1 hx2 hg' hsL'
  have hs2 := sT_ge ok nx hr0 hr D K x hg'
  have hm := mEnd_le ok nx hR0 hR D K x hg'
  have e1 : (a - δ) * (K * ∑ i ∈ range D, r ^ i) ≤ (a - δ) * (sT nx D K x : ℝ) :=
    mul_le_mul_of_nonneg_left hs2 (by linarith)
  have e2 : B * ((mEnd nx D K x : ℝ) + 1) ≤ B * (R ^ D * K + ∑ i ∈ range D, R ^ i + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hB
  linarith

end Chain

/-! ## Part 5. The concrete near-fairness test -/

section Concrete

/-- The test of init-W: `|j − m/2| ≤ ε·m`. -/
def okE (ε : ℝ) (m j : ℕ) : Prop := (1 - 2 * ε) * m ≤ 2 * (j : ℝ) ∧ 2 * (j : ℝ) ≤ (1 + 2 * ε) * m

noncomputable instance (ε : ℝ) : DecidableRel (okE ε) := fun m j => by unfold okE; infer_instance

/-- The next scale `m_j = ⌈log₂ 3^j⌉`. -/
def nxC (j : ℕ) : ℕ := Nat.clog 2 (3 ^ j)

lemma three_pow_le_nxC (j : ℕ) : 3 ^ j ≤ 2 ^ nxC j := Nat.le_pow_clog (by norm_num) _

lemma nxC_pos {j : ℕ} (hj : 1 ≤ j) : 1 ≤ nxC j := by
  by_contra h
  have h0 : nxC j = 0 := by omega
  have := three_pow_le_nxC j
  rw [h0, pow_zero] at this
  have : 3 ≤ 3 ^ j := Nat.le_self_pow (by omega) 3
  omega

lemma two_pow_pred_nxC_lt {j : ℕ} (hj : 1 ≤ j) : 2 ^ (nxC j - 1) < 3 ^ j := by
  have h1 : 1 < 3 ^ j := Nat.one_lt_pow (by omega) (by norm_num)
  have := Nat.pow_pred_clog_lt_self 2 h1
  simpa [nxC, Nat.pred_eq_sub_one] using this

lemma two_pow_nxC_le (j : ℕ) : 2 ^ nxC j ≤ 2 * 3 ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [nxC]
  · have h1 := two_pow_pred_nxC_lt hj
    have h2 := nxC_pos hj
    have : 2 ^ nxC j = 2 * 2 ^ (nxC j - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

lemma nxC_le_two_mul (j : ℕ) : nxC j ≤ 2 * j := by
  apply Nat.clog_le_of_le_pow
  rw [pow_mul]
  exact Nat.pow_le_pow_left (by norm_num) j

/-- `θ = log₂ 3`. -/
lemma logb_two_three_pos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)

lemma logb_two_three_lt_two : Real.logb 2 3 < 2 := by
  have e : Real.logb 2 ((2 : ℝ) ^ 2) = 2 := by
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; norm_num
  calc Real.logb 2 3 < Real.logb 2 ((2 : ℝ) ^ 2) :=
        Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
    _ = 2 := e

lemma one_lt_logb_two_three : 1 < Real.logb 2 3 := by
  rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)

/-- `θ·j ≤ m_j`. -/
lemma logb_mul_le_nxC (j : ℕ) : Real.logb 2 3 * j ≤ nxC j := by
  have h := three_pow_le_nxC j
  have h' : ((3 ^ j : ℕ) : ℝ) ≤ ((2 ^ nxC j : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h'
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
  linarith

/-- `m_j ≤ θ·j + 1`. -/
lemma nxC_le_logb_mul (j : ℕ) : (nxC j : ℝ) ≤ Real.logb 2 3 * j + 1 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [nxC]
  · have h := two_pow_pred_nxC_lt hj
    have h2 := nxC_pos hj
    have h' : ((2 ^ (nxC j - 1) : ℕ) : ℝ) < ((3 ^ j : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    have := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) h'
    rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
    have e : ((nxC j - 1 : ℕ) : ℝ) = nxC j - 1 := by rw [Nat.cast_sub h2]; simp
    rw [e] at this
    linarith

/-- The concrete test satisfies all stage hypotheses, with `r = θ(½ − ε)`, `R = θ(½ + ε)`,
`a = ½ − ε`. -/
theorem okE_props {ε : ℝ} {m j : ℕ} (hjm : j ≤ m) (h : okE ε m j) :
    3 ^ j ≤ 2 ^ nxC j ∧ 2 ^ nxC j ≤ 2 * 3 ^ j ∧
      Real.logb 2 3 * (1 / 2 - ε) * m ≤ nxC j ∧ nxC j ≤ 2 * m + 1 ∧
      (nxC j : ℝ) ≤ Real.logb 2 3 * (1 / 2 + ε) * m + 1 ∧
      (1 / 2 - ε) * m ≤ ((m - j : ℕ) : ℝ) := by
  obtain ⟨h1, h2⟩ := h
  have hθ := logb_two_three_pos
  refine ⟨three_pow_le_nxC j, two_pow_nxC_le j, ?_, ?_, ?_, ?_⟩
  · have := logb_mul_le_nxC j
    have hj : (1 / 2 - ε) * m ≤ j := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hj hθ.le]
  · have := nxC_le_two_mul j; omega
  · have := nxC_le_logb_mul j
    have hj : (j : ℝ) ≤ (1 / 2 + ε) * m := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hj hθ.le]
  · rw [Nat.cast_sub hjm]; linarith

/-- `#(class j of [0, 2^m)) ≤ C(m, j)` (Terras injectivity). -/
lemma card_cls_le (m j : ℕ) : (cls 0 m j).card ≤ m.choose j := by
  rw [← CollatzConjecture.Ledger.FewEvenBlockRecursion.card_V]
  refine card_le_card_of_injOn (fun x => pw 1 x m) ?_ ?_
  · intro x hx
    rw [mem_coe, cls, mem_filter] at hx
    rw [mem_coe, CollatzConjecture.Ledger.CoalescenceRecursion.mem_V]
    exact ⟨pw_length _ _ _, hx.2⟩
  · intro x hx x' hx' h
    rw [mem_coe, cls, mem_filter] at hx hx'
    exact pw_injOn_Ico hx.1 hx'.1 h

/-- **Fairness test, Chernoff form.** For `0 < z ≤ 1`, `α = ½ − ε`:
`fail(m)·z^{αm} ≤ 2·(1+z)^m`. -/
theorem fail_le_chernoff (ε : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (m : ℕ) :
    (fail (okE ε) m : ℝ) * z ^ ((1 / 2 - ε) * m) ≤ 2 * (1 + z) ^ m := by
  classical
  have hmaps : ∀ x ∈ (Ico (0 : ℤ) (2 ^ m)).filter (fun y => ¬ okE ε m (oc m y)),
      oc m x ∈ (range (m + 1)).filter (fun j => ¬ okE ε m j) := by
    intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_range.mpr (Nat.lt_succ_of_le (oc_le m x)), hx.2⟩
  have hcard : fail (okE ε) m ≤ ∑ j ∈ (range (m + 1)).filter (fun j => ¬ okE ε m j), m.choose j := by
    unfold fail
    rw [card_eq_sum_card_fiberwise hmaps]
    refine sum_le_sum (fun j _ => le_trans (card_le_card ?_) (card_cls_le m j))
    intro x hx
    rw [mem_filter, mem_filter] at hx
    rw [cls, mem_filter]
    exact ⟨by simpa using hx.1.1, hx.2⟩
  have hcard' : (fail (okE ε) m : ℝ) ≤
      ∑ j ∈ (range (m + 1)).filter (fun j => ¬ okE ε m j), (m.choose j : ℝ) := by
    exact_mod_cast hcard
  have hzα : 0 ≤ z ^ ((1 / 2 - ε) * m) := by positivity
  have hterm : ∀ j ∈ (range (m + 1)).filter (fun j => ¬ okE ε m j),
      (m.choose j : ℝ) * z ^ ((1 / 2 - ε) * m) ≤ (m.choose j : ℝ) * (z ^ j + z ^ (m - j)) := by
    intro j hj
    rw [mem_filter, mem_range] at hj
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold okE at hj
    rw [not_and_or] at hj
    have hp1 : 0 ≤ z ^ j := by positivity
    have hp2 : 0 ≤ z ^ (m - j) := by positivity
    rcases hj.2 with h | h
    · push Not at h
      have : z ^ ((1 / 2 - ε) * m) ≤ z ^ j := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hz0 hz1 (by linarith)
      linarith
    · push Not at h
      have : z ^ ((1 / 2 - ε) * m) ≤ z ^ (m - j) := by
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_ge hz0 hz1
        rw [Nat.cast_sub (by omega)]; linarith
      linarith
  have hfull : ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (z ^ j + z ^ (m - j)) = 2 * (1 + z) ^ m := by
    have a1 := add_pow z 1 m
    have a2 := add_pow 1 z m
    simp only [one_pow, mul_one, one_mul] at a1 a2
    have b1 : ∑ x ∈ range (m + 1), (m.choose x : ℝ) * z ^ x = (1 + z) ^ m := by
      rw [show 1 + z = z + 1 by ring, a1]; exact sum_congr rfl (fun _ _ => by ring)
    have b2 : ∑ x ∈ range (m + 1), (m.choose x : ℝ) * z ^ (m - x) = (1 + z) ^ m := by
      rw [a2]; exact sum_congr rfl (fun _ _ => by ring)
    simp only [mul_add, sum_add_distrib]
    rw [b1, b2]; ring
  calc (fail (okE ε) m : ℝ) * z ^ ((1 / 2 - ε) * m)
      ≤ (∑ j ∈ (range (m + 1)).filter (fun j => ¬ okE ε m j), (m.choose j : ℝ)) *
          z ^ ((1 / 2 - ε) * m) := mul_le_mul_of_nonneg_right hcard' hzα
    _ = ∑ j ∈ (range (m + 1)).filter (fun j => ¬ okE ε m j),
          (m.choose j : ℝ) * z ^ ((1 / 2 - ε) * m) := by rw [sum_mul]
    _ ≤ ∑ j ∈ (range (m + 1)).filter (fun j => ¬ okE ε m j),
          (m.choose j : ℝ) * (z ^ j + z ^ (m - j)) := sum_le_sum hterm
    _ ≤ ∑ j ∈ range (m + 1), (m.choose j : ℝ) * (z ^ j + z ^ (m - j)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = 2 * (1 + z) ^ m := hfull

end Concrete

/-! ## Part 6. Theorem T, concrete -/

section TheoremT

/-- `η(z) = 1 − log₂((1+z)/z^{½−ε})`; at `z = α/(1−α)`, `α = ½ − ε`, this is `1 − H(α)`
(`etaZ_entropy`). -/
noncomputable def etaZ (ε z : ℝ) : ℝ := 1 - Real.logb 2 ((1 + z) / z ^ (1 / 2 - ε))

/-- `fail(m) ≤ 2·2^{(1−η(z))m}` for `0 < z ≤ 1`. -/
theorem fail_le_eta (ε : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (m : ℕ) :
    (fail (okE ε) m : ℝ) ≤ 2 * (2 : ℝ) ^ ((1 - etaZ ε z) * m) := by
  have hc := fail_le_chernoff ε hz0 hz1 m
  have hzα : 0 < z ^ (1 / 2 - ε) := Real.rpow_pos_of_pos hz0 _
  have hb : 0 < (1 + z) / z ^ (1 / 2 - ε) := div_pos (by linarith) hzα
  have e : (2 : ℝ) ^ ((1 - etaZ ε z) * m) = (1 + z) ^ m / z ^ ((1 / 2 - ε) * m) := by
    unfold etaZ
    rw [show (1 - (1 - Real.logb 2 ((1 + z) / z ^ (1 / 2 - ε)))) * (m : ℝ) =
      Real.logb 2 ((1 + z) / z ^ (1 / 2 - ε)) * m by ring]
    rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hb,
      Real.rpow_natCast, div_pow, Real.rpow_mul hz0.le, Real.rpow_natCast]
  rw [e, mul_div_assoc', le_div_iff₀ (Real.rpow_pos_of_pos hz0 _)]
  exact hc

/-- The entropy value: at `z = α/(1−α)`, `0 < α < 1`,
`log₂((1+z)/z^α) = −α log₂ α − (1−α) log₂(1−α) = H(α)`. -/
theorem etaZ_entropy {ε : ℝ} (h0 : 0 < 1 / 2 - ε) (h1 : 1 / 2 - ε < 1) :
    etaZ ε ((1 / 2 - ε) / (1 - (1 / 2 - ε))) =
      1 - (-(1 / 2 - ε) * Real.logb 2 (1 / 2 - ε) -
        (1 - (1 / 2 - ε)) * Real.logb 2 (1 - (1 / 2 - ε))) := by
  set α := 1 / 2 - ε with hα
  have hβ : 0 < 1 - α := by linarith
  unfold etaZ
  rw [← hα]
  congr 1
  have h1z : 1 + α / (1 - α) = (1 - α)⁻¹ := by field_simp; ring
  rw [h1z, Real.div_rpow h0.le hβ.le, Real.logb_div (inv_ne_zero hβ.ne') (by positivity),
    Real.logb_inv, Real.logb_div (Real.rpow_pos_of_pos h0 _).ne' (Real.rpow_pos_of_pos hβ _).ne',
    Real.logb_rpow_eq_mul_logb_of_pos h0, Real.logb_rpow_eq_mul_logb_of_pos hβ]
  ring

/-- **Theorem D of init-W (unconditional), formal.** With `θ = log₂ 3`, `ε ≥ 0`,
`r = θ(½−ε)`, `R = θ(½+ε)`: every `x ∈ [1, 2^K)` passing the `D` tests (all `x` outside a set of
size `β_D(K)`, bounded by `beta_le`) has, with `s = sT D K x`, `y = T^s x`, `m_D = mEnd D K x`:
`K·Σ_{i<D} r^i ≤ s`, `(1 − R)s ≤ K + D`, `e_s(x) ≥ (½ − ε)s`, `1 ≤ y < 2^{m_D}`,
`m_D ≤ R^D·K + Σ_{i<D} R^i`. -/
theorem thmD {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 1 / 2) {D K : ℕ} {x : ℤ} (hx1 : 1 ≤ x)
    (hx2 : x < 2 ^ K) (hg : good (okE ε) nxC D K x = true) :
    K * ∑ i ∈ range D, (Real.logb 2 3 * (1 / 2 - ε)) ^ i ≤ sT nxC D K x ∧
    (1 - Real.logb 2 3 * (1 / 2 + ε)) * sT nxC D K x ≤ K + D ∧
    (1 / 2 - ε) * sT nxC D K x ≤ epar (sT nxC D K x) x ∧
    1 ≤ (Td 1)^[sT nxC D K x] x ∧ (Td 1)^[sT nxC D K x] x < 2 ^ mEnd nxC D K x ∧
    (mEnd nxC D K x : ℝ) ≤ (Real.logb 2 3 * (1 / 2 + ε)) ^ D * K +
      ∑ i ∈ range D, (Real.logb 2 3 * (1 / 2 + ε)) ^ i := by
  have hθ := logb_two_three_pos
  have hr0 : 0 ≤ Real.logb 2 3 * (1 / 2 - ε) := mul_nonneg hθ.le (by linarith)
  have hR0 : 0 ≤ Real.logb 2 3 * (1 / 2 + ε) := mul_nonneg hθ.le (by linarith)
  have hl := landing_sT (okE ε) nxC (fun m j hj h => (okE_props hj h).1) D K x (by omega) hx2 hg
  exact ⟨sT_ge (okE ε) nxC hr0 (fun m j hj h => (okE_props hj h).2.2.1) D K x hg,
    sT_le (okE ε) nxC (fun m j hj h => (okE_props hj h).2.2.2.2.1) D K x hg,
    epar_sT_ge (okE ε) nxC (fun m j hj h => (okE_props hj h).2.2.2.2.2) D K x hg,
    iterate_pos (by norm_num) _ x hx1, hl.2,
    mEnd_le (okE ε) nxC hR0 (fun m j hj h => (okE_props hj h).2.2.2.2.1) D K x hg⟩

/-- **Theorem T of init-W, formal (symbolic constants).** Let `θ = log₂ 3`, `ε ≥ 0` with
`R = θ(½ + ε) < 1`, `r = θ(½ − ε)`, `0 < z ≤ 1` with `η = η(z) ≥ 0`, `D ≥ 1`, `B ≥ 0`,
`δ ≤ ½ − ε`, and assume `P(δ, B)`. If `L ≥ (K + D)/(1 − R)` and
`(*)  c·L < δL + (½ − ε − δ)·K·Σ_{i<D} r^i − B(R^D·K + Σ_{i<D} R^i + 1)`, then
`#{x ∈ [1, 2^K) : e_L(x) ≤ cL} ≤ 30(K+1)²·2^{(1 − η(r/2)^{D−1})K}`. -/
theorem thmT {ε δ B c z : ℝ} {D K L : ℕ} (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hR1 : Real.logb 2 3 * (1 / 2 + ε) < 1) (hz0 : 0 < z) (hz1 : z ≤ 1) (hη : 0 ≤ etaZ ε z)
    (hδ : δ ≤ 1 / 2 - ε) (hB : 0 ≤ B) (hP : Pcond δ B)
    (hL : ((K : ℝ) + D) / (1 - Real.logb 2 3 * (1 / 2 + ε)) ≤ L)
    (hstar : c * L < δ * L + (1 / 2 - ε - δ) *
        (K * ∑ i ∈ range D, (Real.logb 2 3 * (1 / 2 - ε)) ^ i) -
      B * ((Real.logb 2 3 * (1 / 2 + ε)) ^ D * K +
        ∑ i ∈ range D, (Real.logb 2 3 * (1 / 2 + ε)) ^ i + 1)) :
    (((Ico (1 : ℤ) (2 ^ K)).filter (fun x => (epar L x : ℝ) ≤ c * L)).card : ℝ) ≤
      30 * (K + 1) ^ 2 *
        (2 : ℝ) ^ ((1 - etaZ ε z * (Real.logb 2 3 * (1 / 2 - ε) / 2) ^ (D - 1)) * K) := by
  have hθ1 := one_lt_logb_two_three
  have hθ2 := logb_two_three_lt_two
  have hε2 : ε < 1 / 2 := by
    by_contra h; push Not at h
    nlinarith
  have hr0 : 0 ≤ Real.logb 2 3 * (1 / 2 - ε) := by
    apply mul_nonneg (by linarith) (by linarith)
  have hr2 : Real.logb 2 3 * (1 / 2 - ε) ≤ 2 := by nlinarith
  have hR0 : 0 ≤ Real.logb 2 3 * (1 / 2 + ε) := by
    apply mul_nonneg (by linarith) (by linarith)
  have hcnt := count_le_beta (okE ε) nxC (a := 1 / 2 - ε) (c := c) hδ hB hr0 hR0 hR1
    (fun m j hj h => (okE_props hj h).2.2.2.2.2)
    (fun m j hj h => (okE_props hj h).1)
    (fun m j hj h => (okE_props hj h).2.2.1)
    (fun m j hj h => (okE_props hj h).2.2.2.2.1) hP hL hstar
  have hbeta := beta_le (okE ε) nxC hr0 hr2 hη (fail_le_eta ε hz0 hz1)
    (fun m j hj h => ⟨(okE_props hj h).1, (okE_props hj h).2.1, (okE_props hj h).2.2.1,
      (okE_props hj h).2.2.2.1⟩) (D - 1) K
  rw [Nat.sub_add_cancel hD] at hbeta
  exact (Nat.cast_le.mpr hcnt).trans hbeta

end TheoremT

end CollatzConjecture.Ledger.InitialIntervalStages
