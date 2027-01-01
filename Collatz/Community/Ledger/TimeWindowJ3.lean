import Mathlib
import Collatz.Community.Ledger.TimeWindowCertificate

/-!
# Time-window certificate: the J = 1 and J = 3 classes (lean-40)

First concrete corollaries of `TimeWindowCertificate` (TW, lean-37) for the J ≤ 7 theorem
(n-700efe1666). Notation: `K = |w|`, `S = Σ w`, `D = 2^S − 3^K`, `N₀ = wordNumerator w`, prefix sums
`p_i = prefixSum w i`, `t_i = ctime S K i`, `d_i = height S K i`.

**Level functions.** A word has level function `h` (on residues `r < K`) if `p_i + a = t_i + h(d_i)`
for all `i < K` (some offset `a`). The *window form* fixes a base point `x0 < K` and levels on the
window `[x0, x0 + K)`: `b` everywhere except `b + 1` on `[x1, x2)` (`winLev`). Residue form:
`h r = winLev (r + K) + 1` for `r < x0` and `h r = winLev r` for `x0 ≤ r < K` (`hwin`).
* `x1 = x2`: one jump (label D at `x0`): the **J = 1 class**. `x0 = 0`, `b = 0` is the Christoffel
  word itself (`christoffel`).
* `x0 < x1 < x2 < x0 + K`: jumps D, U, D at `x0, x1, x2`: the **J = 3 class (DDU)**, base point
  = the second D of the DD adjacency, as in the note's Corollary.

**Results.**
* `mul_sum_level`, `two_pow_mul_wordNumerator`, `window_rel_of_dvd`: in `ZMod |D|`, with the root
  `ℓ` (`ℓ^K = 2`, `ℓ^S = 3`), `D ∣ N₀ ⇒ ℓ^{x0} − ℓ^{x1} + ℓ^{x2} = 0`, i.e. the defect polynomial
  is `G = 1 − X^{y1} + X^{y2}` (`y = x − x0`) up to a unit, `C = 3` (and `G = 1`, `C = 1`, for J1).
* **J1** (`abs_eq_one_of_J1`, `not_dvd_J1`, `not_cycle_J1`, `christoffel_not_cycle`): no size
  hypothesis needed at all: `D ∣ N₀ ⇒ |D| = 1`, and `|D| ≠ 1` for `K ≥ 3` (`abs_D_ne_one`).
  So for every coprime `(K, S)` with `K ≥ 3` no J1 word is a cycle (either sign of `D`).
* **J3** (`not_dvd_J3`, `not_cycle_J3`): coprime `(K, S)` and the size hypothesis
  `2·max(2^S, 3^K)·3·3^{K − ⌈K/3⌉} ≤ 3^K·|D|` give `D ∤ N₀`. The window comes from the
  pigeonhole on the three jump times (`core3`, generic for any 3-sparse `G`).
* **Finite range** (`j3size_range`, `decide +kernel`): the size hypothesis holds at every
  near-critical `(K, S)` (`2^{S−1} < 3^K < 2^{S+1}`) with `13 ≤ K ≤ 300`. It fails at exactly 9
  coprime near-critical shapes with `K ≥ 3`, all with `K ≤ 12` (`scripts/lean-40/j3shapes.py`).
* **Tail** `J3SizeTail K₀`: the size hypothesis for `K > K₀`, kept as an explicit hypothesis.
  `not_cycle_J3_nearCritical`: `J3SizeTail 300` ⇒ no J3 word is a cycle at any coprime
  near-critical shape with `K ≥ 13`. (Analytically, `two_sided_136` gives the tail for
  `K ≳ 680`; that bridge is not formalised here.)
-/

namespace CollatzConjecture.TimeWindowJ3

open Finset
open CollatzConjecture.TimeWindowCertificate

/-! ## Heights: base point and periodicity -/

theorem ctime_zero {S K : ℕ} (hK : 0 < K) : ctime S K 0 = 0 := by
  have h := (ctime_spec (S := S) hK 0).2
  rw [zero_mul, zero_add] at h
  have : ctime S K 0 < 1 := Nat.lt_of_mul_lt_mul_left (by rw [mul_one]; exact h)
  omega

theorem height_zero {S K : ℕ} (hK : 0 < K) : height S K 0 = 0 := by
  have h := height_add (S := S) hK 0
  rw [ctime_zero hK, zero_mul, mul_zero, add_zero] at h
  exact h

theorem ctime_add_K {S K : ℕ} (hK : 0 < K) (i : ℕ) : ctime S K (i + K) = ctime S K i + S := by
  have h1 := ctime_spec (S := S) hK i
  have h2 := ctime_spec (S := S) hK (i + K)
  have e1 : (i + K) * S = i * S + K * S := by ring
  have e2 : K * (ctime S K i + S) = K * ctime S K i + K * S := by ring
  have e3 : K * (ctime S K i + S + 1) = K * ctime S K i + K * S + K := by ring
  have e4 : K * (ctime S K (i + K) + 1) = K * ctime S K (i + K) + K := by ring
  have a : ctime S K (i + K) < ctime S K i + S + 1 :=
    Nat.lt_of_mul_lt_mul_left (a := K) (by omega)
  have b : ctime S K i + S < ctime S K (i + K) + 1 :=
    Nat.lt_of_mul_lt_mul_left (a := K) (by omega)
  omega

theorem height_add_K {S K : ℕ} (hK : 0 < K) (i : ℕ) : height S K (i + K) = height S K i := by
  have h1 := height_add (S := S) hK i
  have h2 := height_add (S := S) hK (i + K)
  rw [ctime_add_K hK] at h2
  have e1 : (i + K) * S = i * S + K * S := by ring
  have e2 : K * (ctime S K i + S) = K * ctime S K i + K * S := by ring
  omega

/-- Times with equal heights in `[0, 2K)` against `[0, K)`. -/
theorem time_eq {S K : ℕ} (hcop : Nat.Coprime S K) (hK : 0 < K) {i j : ℕ} (hi : i < 2 * K)
    (hj : j < K) (h : height S K i = height S K j) : i = j ∨ i = j + K := by
  have inj := height_injOn (S := S) (K := K) hcop 0
  rcases lt_or_ge i K with hiK | hiK
  · left
    exact inj (by simp; omega) (by simp; omega) h
  · right
    have e : height S K (i - K) = height S K j := by
      rw [← h, ← height_add_K hK (i - K), Nat.sub_add_cancel hiK]
    have := inj (by simp; omega) (by simp; omega) e
    omega

theorem exists_time {S K : ℕ} (hcop : Nat.Coprime S K) (hK : 0 < K) {y : ℕ} (hy : y < K) :
    ∃ τ < K, height S K τ = y := by
  have hy' : y ∈ (Finset.Ico 0 (0 + K)).image (height S K) := by
    rw [image_height hcop hK 0]; exact Finset.mem_range.2 hy
  obtain ⟨τ, hτ, e⟩ := Finset.mem_image.1 hy'
  exact ⟨τ, by simp at hτ; omega, e⟩

/-! ## Level functions and the defect relation -/

/-- Window levels: `b`, raised to `b + 1` on `[x1, x2)`. -/
def winLev (b x1 x2 r : ℕ) : ℕ := b + if x1 ≤ r ∧ r < x2 then 1 else 0

section Ring

variable {A : Type*} [CommRing A]

theorem mul_geom_Ico (l : A) {u v : ℕ} (huv : u ≤ v) :
    (l - 1) * ∑ r ∈ Ico u v, l ^ r = l ^ v - l ^ u := by
  rw [Finset.sum_Ico_eq_sum_range]
  have e : ∑ k ∈ range (v - u), l ^ (u + k) = l ^ u * ∑ k ∈ range (v - u), l ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => pow_add _ _ _
  rw [e]
  have g := geom_sum_mul l (v - u)
  have hv : l ^ v = l ^ u * l ^ (v - u) := by rw [← pow_add, Nat.add_sub_cancel' huv]
  rw [hv]
  linear_combination l ^ u * g

/-- **Defect of a window level function.** -/
theorem mul_sum_level (l : A) {K : ℕ} (hl2 : l ^ K = 2) (h : ℕ → ℕ) (b x0 x1 x2 : ℕ)
    (hx0 : x0 ≤ K) (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h2 : x2 ≤ x0 + K)
    (hwin : ∀ r < K, h r = if r < x0 then winLev b x1 x2 (r + K) + 1 else winLev b x1 x2 r) :
    (l - 1) * ∑ r ∈ range K, (2 : A) ^ h r * l ^ r = 2 ^ b * (l ^ x0 - l ^ x1 + l ^ x2) := by
  -- step 1: pass to the window `[x0, x0 + K)`
  have step1 : ∑ r ∈ range K, (2 : A) ^ h r * l ^ r =
      ∑ r ∈ Ico x0 (x0 + K), (2 : A) ^ winLev b x1 x2 r * l ^ r := by
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le x0) hx0,
      ← Finset.sum_Ico_consecutive _ hx0 (by omega : K ≤ x0 + K), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_Ico] at hr
      rw [hwin r hr.2, if_neg (by omega)]
    · have e := Finset.sum_Ico_add' (fun r => (2 : A) ^ winLev b x1 x2 r * l ^ r) 0 x0 K
      rw [zero_add] at e
      rw [← e]
      refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_Ico] at hr
      rw [hwin r (by omega), if_pos hr.2, pow_add, pow_succ, pow_add, hl2]
      ring
  -- step 2: split off the bump `[x1, x2)`
  have step2 : ∑ r ∈ Ico x0 (x0 + K), (2 : A) ^ winLev b x1 x2 r * l ^ r =
      2 ^ b * (∑ r ∈ Ico x0 (x0 + K), l ^ r + ∑ r ∈ Ico x1 x2, l ^ r) := by
    have hf : (Ico x0 (x0 + K)).filter (fun r => x1 ≤ r ∧ r < x2) = Ico x1 x2 := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have e : ∀ r, (2 : A) ^ winLev b x1 x2 r * l ^ r =
        2 ^ b * l ^ r + if x1 ≤ r ∧ r < x2 then 2 ^ b * l ^ r else 0 := by
      intro r
      unfold winLev
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_add_distrib, ← Finset.sum_filter, hf,
      ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
  rw [step1, step2, mul_left_comm, mul_add, mul_geom_Ico l (by omega : x0 ≤ x0 + K),
    mul_geom_Ico l h12, pow_add, hl2]
  ring

/-- `2^a N₀ = 3^{K−1} Σ_{r<K} 2^{h r} ℓ^r` for a word with level function `h`. -/
theorem two_pow_mul_wordNumerator (l : A) (w : List ℕ) (hK : 0 < w.length)
    (hcop : Nat.Coprime w.sum w.length) (hl2 : l ^ w.length = 2) (hl3 : l ^ w.sum = 3)
    (h : ℕ → ℕ) (a : ℕ)
    (hlev : ∀ i < w.length, prefixSum w i + a =
      ctime w.sum w.length i + h (height w.sum w.length i)) :
    (2 : A) ^ a * (wordNumerator w : A) =
      3 ^ (w.length - 1) * ∑ r ∈ range w.length, (2 : A) ^ h r * l ^ r := by
  have hN := congrArg (Int.cast : ℤ → A) (wordNumerator_eq_sum w)
  push_cast at hN
  rw [hN, sum_range_eq_sum_window hcop hK 0 (fun r => (2 : A) ^ h r * l ^ r), zero_add,
    ← Finset.range_eq_Ico, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have key := pow_height_mul l hl2 hl3 hK i
  have e3 : (3 : A) ^ (w.length - 1) = 3 ^ (w.length - 1 - i) * 3 ^ i := by
    rw [← pow_add]; congr 1; omega
  have e2 : (2 : A) ^ prefixSum w i * 2 ^ a =
      2 ^ ctime w.sum w.length i * 2 ^ h (height w.sum w.length i) := by
    rw [← pow_add, ← pow_add, hlev i hi']
  rw [e3]
  linear_combination (3 : A) ^ (w.length - 1 - i) * e2 -
    (3 : A) ^ (w.length - 1 - i) * 2 ^ h (height w.sum w.length i) * key

end Ring

/-- **Defect relation.** If a word with window level function (`hlev`, `hwin`) has `D ∣ N₀`, then
`ℓ^{x0} − ℓ^{x1} + ℓ^{x2} = 0` at the root `ℓ` of `ZMod |D|`. -/
theorem window_rel_of_dvd (w : List ℕ) (hK : 0 < w.length) (hS : 0 < w.sum)
    (hcop : Nat.Coprime w.sum w.length) (h : ℕ → ℕ) (a b x0 x1 x2 : ℕ)
    (hx0 : x0 ≤ w.length) (h01 : x0 ≤ x1) (h12 : x1 ≤ x2) (h2 : x2 ≤ x0 + w.length)
    (hlev : ∀ i < w.length, prefixSum w i + a =
      ctime w.sum w.length i + h (height w.sum w.length i))
    (hwin : ∀ r < w.length,
      h r = if r < x0 then winLev b x1 x2 (r + w.length) + 1 else winLev b x1 x2 r)
    (hdvd : cycleDenominator w ∣ (wordNumerator w : ℤ)) :
    ∃ l : ZMod ((2 : ℤ) ^ w.sum - 3 ^ w.length).natAbs,
      l ^ w.length = 2 ∧ l ^ w.sum = 3 ∧ l ^ x0 - l ^ x1 + l ^ x2 = 0 := by
  obtain ⟨l, hl2, hl3⟩ := exists_root hS hK hcop
  obtain ⟨u2, u3⟩ := units_D (S := w.sum) (K := w.length) hS hK
  refine ⟨l, hl2, hl3, ?_⟩
  have hD : cycleDenominator w = (2 : ℤ) ^ w.sum - 3 ^ w.length := rfl
  rw [hD, ← Int.natAbs_dvd] at hdvd
  have hN : (wordNumerator w : ZMod ((2 : ℤ) ^ w.sum - 3 ^ w.length).natAbs) = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
    exact_mod_cast this
  have hF := two_pow_mul_wordNumerator l w hK hcop hl2 hl3 h a hlev
  rw [hN, mul_zero] at hF
  have hF0 := ((u3.pow _).mul_right_eq_zero).1 hF.symm
  have hM := mul_sum_level l hl2 h b x0 x1 x2 hx0 h01 h12 h2 hwin
  rw [hF0, mul_zero] at hM
  exact ((u2.pow b).mul_right_eq_zero).1 hM.symm

/-! ## J = 1 -/

/-- `|2^S − 3^K| ≠ 1` for `K ≥ 3` (only `(1,1), (1,2), (2,3)` have `|D| = 1`). -/
theorem abs_D_ne_one {S K : ℕ} (hK : 3 ≤ K) : |(2 : ℤ) ^ S - 3 ^ K| ≠ 1 := by
  have h3 : ∀ K, 3 ^ K % 80 = 1 ∨ 3 ^ K % 80 = 3 ∨ 3 ^ K % 80 = 9 ∨ 3 ^ K % 80 = 27 := by
    intro K
    induction K with
    | zero => norm_num
    | succ k ih => rw [pow_succ, Nat.mul_mod]; omega
  have h2 : ∀ t, 2 ^ (t + 4) % 80 = 16 ∨ 2 ^ (t + 4) % 80 = 32 ∨ 2 ^ (t + 4) % 80 = 64 ∨
      2 ^ (t + 4) % 80 = 48 := by
    intro t
    induction t with
    | zero => norm_num
    | succ k ih => rw [show k + 1 + 4 = (k + 4) + 1 by omega, pow_succ, Nat.mul_mod]; omega
  have h27 : 27 ≤ 3 ^ K := by
    calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hK
  intro habs
  have hc : (2 : ℤ) ^ S = 3 ^ K + 1 ∨ (3 : ℤ) ^ K = 2 ^ S + 1 := by
    rcases abs_eq (zero_le_one' ℤ) |>.1 habs with h | h
    · left; linarith
    · right; linarith
  have hc' : 2 ^ S = 3 ^ K + 1 ∨ 3 ^ K = 2 ^ S + 1 := by
    rcases hc with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  rcases lt_or_ge S 4 with hS | hS
  · have : 2 ^ S ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · obtain ⟨t, rfl⟩ : ∃ t, S = t + 4 := ⟨S - 4, by omega⟩
    have a := h3 K
    have b := h2 t
    rcases hc' with h | h
    · rw [h] at b; omega
    · rw [h] at a; omega

/-- **J1, divisibility form.** A word whose level function has a single jump (window levels
constant `b` from base point `x0`) has `D ∣ N₀` only if `|D| = 1`. -/
theorem abs_eq_one_of_J1 (w : List ℕ) (hK : 0 < w.length) (hS : 0 < w.sum)
    (hcop : Nat.Coprime w.sum w.length) (h : ℕ → ℕ) (a b x0 : ℕ) (hx0 : x0 ≤ w.length)
    (hlev : ∀ i < w.length, prefixSum w i + a =
      ctime w.sum w.length i + h (height w.sum w.length i))
    (hwin : ∀ r < w.length, h r = b + if r < x0 then 1 else 0)
    (hdvd : cycleDenominator w ∣ (wordNumerator w : ℤ)) :
    |cycleDenominator w| = 1 := by
  have hwin' : ∀ r < w.length,
      h r = if r < x0 then winLev b x0 x0 (r + w.length) + 1 else winLev b x0 x0 r := by
    intro r hr
    unfold winLev
    rw [hwin r hr]
    split_ifs <;> omega
  obtain ⟨l, hl2, -, hz⟩ := window_rel_of_dvd w hK hS hcop h a b x0 x0 x0 hx0 le_rfl le_rfl
    (by omega) hlev hwin' hdvd
  rw [sub_self, zero_add] at hz
  have u2 := (units_D (S := w.sum) (K := w.length) hS hK).1
  have hl : IsUnit l := (isUnit_pow_iff hK.ne').1 (by rw [hl2]; exact u2)
  have h0 : IsUnit (0 : ZMod ((2 : ℤ) ^ w.sum - 3 ^ w.length).natAbs) := hz ▸ hl.pow x0
  have h01 := isUnit_zero_iff.1 h0
  have hn : ((2 : ℤ) ^ w.sum - 3 ^ w.length).natAbs = 1 := by
    by_contra hn
    have := ZMod.nontrivial_iff.2 hn
    exact zero_ne_one h01
  have hD : cycleDenominator w = (2 : ℤ) ^ w.sum - 3 ^ w.length := rfl
  rw [hD, Int.abs_eq_natAbs, hn]; rfl

theorem not_dvd_J1 (w : List ℕ) (hK : 3 ≤ w.length) (hS : 0 < w.sum)
    (hcop : Nat.Coprime w.sum w.length) (h : ℕ → ℕ) (a b x0 : ℕ) (hx0 : x0 ≤ w.length)
    (hlev : ∀ i < w.length, prefixSum w i + a =
      ctime w.sum w.length i + h (height w.sum w.length i))
    (hwin : ∀ r < w.length, h r = b + if r < x0 then 1 else 0) :
    ¬ cycleDenominator w ∣ (wordNumerator w : ℤ) := fun hdvd =>
  abs_D_ne_one hK (abs_eq_one_of_J1 w (by omega) hS hcop h a b x0 hx0 hlev hwin hdvd)

theorem not_cycle_of_not_dvd (w : List ℕ) (h : ¬ cycleDenominator w ∣ (wordNumerator w : ℤ))
    (x : ℕ) : ¬ AffineWord w x x := by
  intro hw
  apply h
  have hf : (2 : ℤ) ^ w.sum * x = 3 ^ w.length * x + wordNumerator w := by
    exact_mod_cast affineWord_formula hw
  exact ⟨x, by delta cycleDenominator; linarith⟩

/-- **J1**: for coprime `(K, S)` with `K ≥ 3`, no J1-class word is a cycle. -/
theorem not_cycle_J1 (w : List ℕ) (hK : 3 ≤ w.length) (hS : 0 < w.sum)
    (hcop : Nat.Coprime w.sum w.length) (h : ℕ → ℕ) (a b x0 : ℕ) (hx0 : x0 ≤ w.length)
    (hlev : ∀ i < w.length, prefixSum w i + a =
      ctime w.sum w.length i + h (height w.sum w.length i))
    (hwin : ∀ r < w.length, h r = b + if r < x0 then 1 else 0) (x : ℕ) :
    ¬ AffineWord w x x :=
  not_cycle_of_not_dvd w (not_dvd_J1 w hK hS hcop h a b x0 hx0 hlev hwin) x

/-- The Christoffel word `e_i = t_{i+1} − t_i`. -/
def christoffel (S K : ℕ) : List ℕ := (List.range K).map fun i => ctime S K (i + 1) - ctime S K i

theorem christoffel_length (S K : ℕ) : (christoffel S K).length = K := by
  unfold christoffel; rw [List.length_map, List.length_range]

theorem sum_map_range_christoffel {S K : ℕ} (hK : 0 < K) (m : ℕ) :
    ((List.range m).map fun i => ctime S K (i + 1) - ctime S K i).sum = ctime S K m := by
  induction m with
  | zero => rw [List.range_zero, List.map_nil, List.sum_nil, ctime_zero hK]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton]
    have := ctime_mono (S := S) (K := K) (Nat.le_add_right m 1)
    omega

theorem ctime_K {S K : ℕ} (hK : 0 < K) : ctime S K K = S := by
  have h := ctime_spec (S := S) hK K
  have h1 : K * S ≤ K * ctime S K K := h.1
  have a : S ≤ ctime S K K := Nat.le_of_mul_le_mul_left h1 hK
  have h2 : K * ctime S K K < K * (S + 1) := by rw [mul_add, mul_one]; exact h.2
  have b : ctime S K K < S + 1 := Nat.lt_of_mul_lt_mul_left h2
  omega

theorem christoffel_sum {S K : ℕ} (hK : 0 < K) : (christoffel S K).sum = S := by
  unfold christoffel; rw [sum_map_range_christoffel hK, ctime_K hK]

theorem prefixSum_christoffel {S K : ℕ} (hK : 0 < K) {i : ℕ} (hi : i ≤ K) :
    prefixSum (christoffel S K) i = ctime S K i := by
  show ((christoffel S K).take i).sum = _
  unfold christoffel
  rw [← List.map_take, List.take_range, Nat.min_eq_left hi, sum_map_range_christoffel hK]

/-- **The Christoffel word is not a cycle** for coprime `(K, S)`, `K ≥ 3` (any `S > 0`). -/
theorem christoffel_not_cycle {S K : ℕ} (hK : 3 ≤ K) (hS : 0 < S) (hcop : Nat.Coprime S K)
    (x : ℕ) : ¬ AffineWord (christoffel S K) x x := by
  have hK0 : 0 < K := by omega
  have hl := christoffel_length S K
  have hs := christoffel_sum (S := S) hK0
  apply not_cycle_J1 (christoffel S K) (by omega) (by omega) (by rw [hl, hs]; exact hcop)
    (fun _ => 0) 0 0 0 (Nat.zero_le _)
  · intro i hi
    rw [hl] at hi
    rw [hl, hs, prefixSum_christoffel hK0 hi.le]
  · intro r _
    simp

/-! ## The three-time window (pigeonhole) -/

/-- **TW for a 3-sparse defect.** If `Σ_{r<K} c'_r ℓ^r = 0` and `c' ∘ height` vanishes on
`[0, K)` off the times `0 < u < v`, with these three coefficients prime to 3, then
`2·max(2^S,3^K)·C·3^{K−⌈K/3⌉} ≤ 3^K|D|` (`C ≥ Σ|c'|`) is impossible. -/
theorem core3 {S K : ℕ} (hS : 0 < S) (hK : 0 < K) (hcop : Nat.Coprime S K) (c' : ℕ → ℤ) (C : ℤ)
    (l : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) (hl2 : l ^ K = 2) (hl3 : l ^ S = 3)
    (hsum : ∑ r ∈ range K, (c' r : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) * l ^ r = 0)
    (u v : ℕ) (h0u : 0 < u) (huv : u < v) (hvK : v < K)
    (hsupp : ∀ i < K, c' (height S K i) ≠ 0 → i = 0 ∨ i = u ∨ i = v)
    (h3 : ∀ i, (i = 0 ∨ i = u ∨ i = v) → ¬ (3 : ℤ) ∣ c' (height S K i))
    (hC : ∑ r ∈ range K, |c' r| ≤ C)
    (hbound : 2 * max (2 ^ S) (3 ^ K) * C * 3 ^ (K - (K + 2) / 3) ≤
      (3 : ℤ) ^ K * |(2 : ℤ) ^ S - 3 ^ K|) : False := by
  set c : ℕ → ℤ := fun i => c' (height S K i) with hc
  have u2 := (units_D (S := S) (K := K) hS hK).1
  -- support on `[0, 2K)`
  have hz : ∀ i, i < 2 * K → c i ≠ 0 →
      i = 0 ∨ i = u ∨ i = v ∨ i = K ∨ i = K + u ∨ i = K + v := by
    intro i hi hne
    rcases lt_or_ge i K with hiK | hiK
    · rcases hsupp i hiK hne with h | h | h <;> omega
    · have e : c i = c (i - K) := by
        simp only [hc]; rw [← height_add_K hK (i - K), Nat.sub_add_cancel hiK]
      rw [e] at hne
      rcases hsupp (i - K) (by omega) hne with h | h | h <;> omega
  -- the window, by pigeonhole on the three cyclic gaps
  obtain ⟨lo, s, hlo, hs, hsK, hgap, htop⟩ : ∃ lo s, lo < K ∧ s < K ∧ (K + 2) / 3 + s ≤ K ∧
      (∀ i, lo + s < i → i < lo + K → c i = 0) ∧
      (lo + s = v ∨ lo + s = K ∨ lo + s = K + u) := by
    have hcase : K ≤ 3 * (K - v) ∨ K ≤ 3 * u ∨ K ≤ 3 * (v - u) := by omega
    rcases hcase with hc1 | hc1 | hc1
    · refine ⟨0, v, by omega, hvK, by omega, fun i h1 h2 => ?_, Or.inl (by omega)⟩
      by_contra hne; have := hz i (by omega) hne; omega
    · refine ⟨u, K - u, by omega, by omega, by omega, fun i h1 h2 => ?_, Or.inr (Or.inl (by omega))⟩
      by_contra hne; have := hz i (by omega) hne; omega
    · refine ⟨v, K + u - v, by omega, by omega, by omega, fun i h1 h2 => ?_,
        Or.inr (Or.inr (by omega))⟩
      by_contra hne; have := hz i (by omega) hne; omega
  -- the top coefficient is prime to 3
  have htop3 : ¬ (3 : ℤ) ∣ c (lo + s) := by
    rcases htop with e | e | e <;> rw [e] <;> simp only [hc]
    · exact h3 v (by omega)
    · have e0 := height_add_K (S := S) hK 0
      rw [zero_add] at e0
      rw [e0]; exact h3 0 (by omega)
    · rw [add_comm K u, height_add_K hK]; exact h3 u (by omega)
  have hc0 : c (lo + s) ≠ 0 := fun h => htop3 (by rw [h]; exact dvd_zero 3)
  -- `D ∣ N_int`
  have hd : ((((2 : ℤ) ^ S - 3 ^ K).natAbs : ℕ) : ℤ) ∣ Nint c S K lo s := by
    apply dvd_Nint l hl2 hl3 hK u2
    rw [sum_range_eq_sum_window hcop hK lo] at hsum
    rw [← hsum]
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
      omega
    · intro i hi hni
      simp only [Finset.mem_Icc, Finset.mem_Ico, not_and, not_le] at hi hni
      have := hgap i (hni hi.1) hi.2
      rw [this]; simp
  have hne := Nint_ne_zero c S K lo s htop3
  have hlt := three_pow_mul_abs_Nint_lt (S := S) hK c lo s hs.le hc0
  -- `C` bound on the window
  have hCw : ∑ i ∈ Icc lo (lo + s), |c i| ≤ C := by
    calc ∑ i ∈ Icc lo (lo + s), |c i| ≤ ∑ i ∈ Ico lo (lo + K), |c i| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro i hi
            simp only [Finset.mem_Icc, Finset.mem_Ico] at hi ⊢
            omega
          · intro i _ _; exact abs_nonneg _
      _ = ∑ r ∈ range K, |c' r| := (sum_range_eq_sum_window hcop hK lo (fun r => |c' r|)).symm
      _ ≤ C := hC
  have h3s : (3 : ℤ) ^ s ≤ 3 ^ (K - (K + 2) / 3) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hle : |(2 : ℤ) ^ S - 3 ^ K| ≤ |Nint c S K lo s| := by
    rw [Int.abs_eq_natAbs ((2 : ℤ) ^ S - 3 ^ K)]
    exact Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hd)
  have hM : (0 : ℤ) < 2 * max (2 ^ S) (3 ^ K) := by positivity
  have hS0 : (0 : ℤ) ≤ ∑ i ∈ Icc lo (lo + s), |c i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3K : (0 : ℤ) < 3 ^ K := by positivity
  have k1 : 2 * max (2 ^ S) (3 ^ K) * (∑ i ∈ Icc lo (lo + s), |c i|) * 3 ^ s ≤
      2 * max (2 ^ S) (3 ^ K) * C * 3 ^ (K - (K + 2) / 3) := by
    have hC0 : 0 ≤ C := le_trans hS0 hCw
    have a1 := mul_le_mul_of_nonneg_left hCw hM.le
    exact mul_le_mul a1 h3s (by positivity) (by positivity)
  have k2 := mul_le_mul_of_nonneg_left hle h3K.le
  linarith

/-! ## J = 3 (DDU) -/

/-- The defect coefficients `1 − X^{y1} + X^{y2}` of the J3 class. -/
def cJ3 (y1 y2 r : ℕ) : ℤ :=
  (if r = 0 then 1 else 0) - (if r = y1 then 1 else 0) + (if r = y2 then 1 else 0)

/-- **J3, divisibility form (both signs of `D`).** -/
theorem not_dvd_J3 (w : List ℕ) (hK : 0 < w.length) (hS : 0 < w.sum)
    (hcop : Nat.Coprime w.sum w.length) (h : ℕ → ℕ) (a b x0 x1 x2 : ℕ)
    (hx0 : x0 < w.length) (h01 : x0 < x1) (h12 : x1 < x2) (h2 : x2 < x0 + w.length)
    (hlev : ∀ i < w.length, prefixSum w i + a =
      ctime w.sum w.length i + h (height w.sum w.length i))
    (hwin : ∀ r < w.length,
      h r = if r < x0 then winLev b x1 x2 (r + w.length) + 1 else winLev b x1 x2 r)
    (hbound : 2 * max (2 ^ w.sum) (3 ^ w.length) * 3 * 3 ^ (w.length - (w.length + 2) / 3) ≤
      (3 : ℤ) ^ w.length * |cycleDenominator w|) :
    ¬ cycleDenominator w ∣ (wordNumerator w : ℤ) := by
  intro hdvd
  set K := w.length with hKdef
  set S := w.sum with hSdef
  obtain ⟨l, hl2, hl3, hz⟩ := window_rel_of_dvd w hK hS hcop h a b x0 x1 x2 hx0.le h01.le
    h12.le h2.le hlev hwin hdvd
  have u2 := (units_D (S := S) (K := K) hS hK).1
  have hl : IsUnit l := (isUnit_pow_iff hK.ne').1 (by rw [hl2]; exact u2)
  set y1 := x1 - x0
  set y2 := x2 - x0
  have hz' : 1 - l ^ y1 + l ^ y2 = 0 := by
    have e : l ^ x0 * (1 - l ^ y1 + l ^ y2) = l ^ x0 - l ^ x1 + l ^ x2 := by
      rw [mul_add, mul_sub, mul_one, ← pow_add, ← pow_add, Nat.add_sub_cancel' h01.le,
        Nat.add_sub_cancel' (by omega : x0 ≤ x2)]
    rw [← e] at hz
    exact ((hl.pow x0).mul_right_eq_zero).1 hz
  have hsum : ∑ r ∈ range K, (cJ3 y1 y2 r : ZMod ((2 : ℤ) ^ S - 3 ^ K).natAbs) * l ^ r = 0 := by
    rw [← hz']
    unfold cJ3
    push_cast
    simp only [add_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_range, pow_zero]
    rw [if_pos hK, if_pos (by omega : y1 < K), if_pos (by omega : y2 < K)]
  obtain ⟨τ1, hτ1, e1⟩ := exists_time hcop hK (by omega : y1 < K)
  obtain ⟨τ2, hτ2, e2⟩ := exists_time hcop hK (by omega : y2 < K)
  have e0 := height_zero (S := S) hK
  have inj := height_injOn (S := S) (K := K) hcop 0
  have hy1 : y1 ≠ 0 := by omega
  have hy2 : y2 ≠ 0 := by omega
  have hy12 : y1 ≠ y2 := by omega
  have t1 : τ1 ≠ 0 := fun h => hy1 (by rw [← e1, h, e0])
  have t2 : τ2 ≠ 0 := fun h => hy2 (by rw [← e2, h, e0])
  have t12 : τ1 ≠ τ2 := fun h => hy12 (by rw [← e1, h, e2])
  have hsupp : ∀ i < K, cJ3 y1 y2 (height S K i) ≠ 0 → i = 0 ∨ i = τ1 ∨ i = τ2 := by
    intro i hi hne
    have mem : ∀ j < K, i ∈ (Finset.Ico 0 (0 + K) : Set ℕ) ∧ j ∈ (Finset.Ico 0 (0 + K) : Set ℕ) :=
      fun j hj => ⟨by simp; omega, by simp; omega⟩
    by_cases a0 : height S K i = 0
    · left; exact inj (mem 0 hK).1 (mem 0 hK).2 (by rw [a0, e0])
    by_cases a1 : height S K i = y1
    · right; left; exact inj (mem τ1 hτ1).1 (mem τ1 hτ1).2 (by rw [a1, e1])
    by_cases a2 : height S K i = y2
    · right; right; exact inj (mem τ2 hτ2).1 (mem τ2 hτ2).2 (by rw [a2, e2])
    exfalso; apply hne; unfold cJ3; rw [if_neg a0, if_neg a1, if_neg a2]; norm_num
  have h3 : ∀ i, (i = 0 ∨ i = τ1 ∨ i = τ2) → ¬ (3 : ℤ) ∣ cJ3 y1 y2 (height S K i) := by
    intro i hi
    unfold cJ3
    rcases hi with rfl | rfl | rfl
    · rw [e0, if_pos rfl, if_neg (Ne.symm hy1), if_neg (Ne.symm hy2)]; decide
    · rw [e1, if_neg hy1, if_pos rfl, if_neg hy12]; decide
    · rw [e2, if_neg hy2, if_neg (Ne.symm hy12), if_pos rfl]; decide
  have hC : ∑ r ∈ range K, |cJ3 y1 y2 r| ≤ 3 := by
    have hle : ∀ r, |cJ3 y1 y2 r| ≤
        (if r = 0 then 1 else 0) + (if r = y1 then 1 else 0) + (if r = y2 then 1 else 0) := by
      intro r
      unfold cJ3
      split_ifs <;> norm_num
    calc ∑ r ∈ range K, |cJ3 y1 y2 r|
        ≤ ∑ r ∈ range K, ((if r = 0 then (1 : ℤ) else 0) + (if r = y1 then 1 else 0) +
            (if r = y2 then 1 else 0)) := Finset.sum_le_sum fun r _ => hle r
      _ = 3 := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_range]
          rw [if_pos hK, if_pos (by omega : y1 < K), if_pos (by omega : y2 < K)]; norm_num
  have hD : cycleDenominator w = (2 : ℤ) ^ S - 3 ^ K := rfl
  rw [hD] at hbound
  rcases lt_or_gt_of_ne t12 with hlt | hlt
  · exact core3 hS hK hcop (cJ3 y1 y2) 3 l hl2 hl3 hsum τ1 τ2 (by omega) hlt hτ2
      hsupp h3 hC hbound
  · exact core3 hS hK hcop (cJ3 y1 y2) 3 l hl2 hl3 hsum τ2 τ1 (by omega) hlt hτ1
      (fun i hi hne => by rcases hsupp i hi hne with h | h | h <;> omega)
      (fun i hi => h3 i (by omega)) hC hbound

/-- **J3**: under the size hypothesis, no J3-class (DDU) word is a cycle. -/
theorem not_cycle_J3 (w : List ℕ) (hK : 0 < w.length) (hS : 0 < w.sum)
    (hcop : Nat.Coprime w.sum w.length) (h : ℕ → ℕ) (a b x0 x1 x2 : ℕ)
    (hx0 : x0 < w.length) (h01 : x0 < x1) (h12 : x1 < x2) (h2 : x2 < x0 + w.length)
    (hlev : ∀ i < w.length, prefixSum w i + a =
      ctime w.sum w.length i + h (height w.sum w.length i))
    (hwin : ∀ r < w.length,
      h r = if r < x0 then winLev b x1 x2 (r + w.length) + 1 else winLev b x1 x2 r)
    (hbound : 2 * max (2 ^ w.sum) (3 ^ w.length) * 3 * 3 ^ (w.length - (w.length + 2) / 3) ≤
      (3 : ℤ) ^ w.length * |cycleDenominator w|) (x : ℕ) :
    ¬ AffineWord w x x :=
  not_cycle_of_not_dvd w
    (not_dvd_J3 w hK hS hcop h a b x0 x1 x2 hx0 h01 h12 h2 hlev hwin hbound) x

/-! ## The size hypothesis: finite range and tail -/

/-- The J3 size hypothesis in `ℕ` (`|2^S − 3^K|` as a sum of truncated differences). -/
theorem j3size_int {K S : ℕ}
    (h : 2 * max (2 ^ S) (3 ^ K) * 3 * 3 ^ (K - (K + 2) / 3) ≤
      3 ^ K * ((2 ^ S - 3 ^ K) + (3 ^ K - 2 ^ S))) :
    2 * max (2 ^ S) (3 ^ K) * 3 * 3 ^ (K - (K + 2) / 3) ≤
      (3 : ℤ) ^ K * |(2 : ℤ) ^ S - 3 ^ K| := by
  have e : (((2 ^ S - 3 ^ K) + (3 ^ K - 2 ^ S) : ℕ) : ℤ) = |(2 : ℤ) ^ S - 3 ^ K| := by
    rcases le_total (2 ^ S) (3 ^ K) with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle, zero_add, Nat.cast_sub hle]
      have : ((2 ^ S : ℕ) : ℤ) ≤ ((3 ^ K : ℕ) : ℤ) := by exact_mod_cast hle
      push_cast at this ⊢
      rw [abs_of_nonpos (by linarith)]; ring
    · rw [Nat.sub_eq_zero_of_le hle, add_zero, Nat.cast_sub hle]
      have : ((3 ^ K : ℕ) : ℤ) ≤ ((2 ^ S : ℕ) : ℤ) := by exact_mod_cast hle
      push_cast at this ⊢
      rw [abs_of_nonneg (by linarith)]
  rw [← e]
  exact_mod_cast h

/-- **Finite range (exact).** The J3 size hypothesis holds at every near-critical `(K, S)`
(`2^{S−1} < 3^K < 2^{S+1}`) with `13 ≤ K ≤ 300`. -/
theorem j3size_range : ∀ K < 301, 13 ≤ K → ∀ S < 2 * K + 1, 2 ^ S < 2 * 3 ^ K →
    3 ^ K < 2 ^ (S + 1) →
    2 * max (2 ^ S) (3 ^ K) * 3 * 3 ^ (K - (K + 2) / 3) ≤
      3 ^ K * ((2 ^ S - 3 ^ K) + (3 ^ K - 2 ^ S)) := by
  decide +kernel

/-- **Analytic tail (open hypothesis).** The J3 size hypothesis for all coprime near-critical
shapes with `K > K₀`. -/
def J3SizeTail (K₀ : ℕ) : Prop :=
  ∀ K S, K₀ < K → Nat.Coprime S K → 2 ^ S < 2 * 3 ^ K → 3 ^ K < 2 ^ (S + 1) →
    2 * max (2 ^ S) (3 ^ K) * 3 * 3 ^ (K - (K + 2) / 3) ≤
      3 ^ K * ((2 ^ S - 3 ^ K) + (3 ^ K - 2 ^ S))

theorem S_lt_of_nearCritical {K S : ℕ} (h : 2 ^ S < 2 * 3 ^ K) : S < 2 * K + 1 := by
  have h1 : 3 ^ K ≤ 4 ^ K := Nat.pow_le_pow_left (by norm_num) K
  have h2 : 2 * 4 ^ K = 2 ^ (2 * K + 1) := by
    rw [pow_succ, pow_mul]; norm_num; ring
  have : 2 ^ S < 2 ^ (2 * K + 1) := by omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this

theorem j3size_of_tail (htail : J3SizeTail 300) {K S : ℕ} (h13 : 13 ≤ K)
    (hcop : Nat.Coprime S K) (hn1 : 2 ^ S < 2 * 3 ^ K) (hn2 : 3 ^ K < 2 ^ (S + 1)) :
    2 * max (2 ^ S) (3 ^ K) * 3 * 3 ^ (K - (K + 2) / 3) ≤
      (3 : ℤ) ^ K * |(2 : ℤ) ^ S - 3 ^ K| := by
  apply j3size_int
  rcases le_or_gt K 300 with hK | hK
  · exact j3size_range K (by omega) h13 S (S_lt_of_nearCritical hn1) hn1 hn2
  · exact htail K S hK hcop hn1 hn2

/-- **J3 at near-critical shapes.** Given the tail hypothesis `J3SizeTail 300`, no J3-class
word is a cycle at any coprime `(K, S)` with `2^{S−1} < 3^K < 2^{S+1}` and `K ≥ 13`. -/
theorem not_cycle_J3_nearCritical (htail : J3SizeTail 300) (w : List ℕ)
    (h13 : 13 ≤ w.length) (hcop : Nat.Coprime w.sum w.length)
    (hn1 : 2 ^ w.sum < 2 * 3 ^ w.length) (hn2 : 3 ^ w.length < 2 ^ (w.sum + 1))
    (h : ℕ → ℕ) (a b x0 x1 x2 : ℕ)
    (hx0 : x0 < w.length) (h01 : x0 < x1) (h12 : x1 < x2) (h2 : x2 < x0 + w.length)
    (hlev : ∀ i < w.length, prefixSum w i + a =
      ctime w.sum w.length i + h (height w.sum w.length i))
    (hwin : ∀ r < w.length,
      h r = if r < x0 then winLev b x1 x2 (r + w.length) + 1 else winLev b x1 x2 r) (x : ℕ) :
    ¬ AffineWord w x x := by
  have hS : 0 < w.sum := by
    rcases Nat.eq_zero_or_pos w.sum with h0 | h0
    · rw [h0] at hn2
      have : 3 ≤ 3 ^ w.length := Nat.le_self_pow (by omega) 3
      omega
    · exact h0
  exact not_cycle_J3 w (by omega) hS hcop h a b x0 x1 x2 hx0 h01 h12 h2 hlev hwin
    (j3size_of_tail htail h13 hcop hn1 hn2) x

end CollatzConjecture.TimeWindowJ3

#print axioms CollatzConjecture.TimeWindowJ3.window_rel_of_dvd
#print axioms CollatzConjecture.TimeWindowJ3.abs_D_ne_one
#print axioms CollatzConjecture.TimeWindowJ3.not_cycle_J1
#print axioms CollatzConjecture.TimeWindowJ3.christoffel_not_cycle
#print axioms CollatzConjecture.TimeWindowJ3.core3
#print axioms CollatzConjecture.TimeWindowJ3.not_dvd_J3
#print axioms CollatzConjecture.TimeWindowJ3.not_cycle_J3
#print axioms CollatzConjecture.TimeWindowJ3.j3size_range
#print axioms CollatzConjecture.TimeWindowJ3.not_cycle_J3_nearCritical
