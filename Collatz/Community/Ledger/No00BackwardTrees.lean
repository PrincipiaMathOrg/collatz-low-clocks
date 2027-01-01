import Mathlib

/-!
# Exact no-`00` backward trees and the caterpillar map

Pure `ℕ`/`ℚ`/`ℝ` facts about backward trees of the shortcut Collatz map `T` in which no two
consecutive parity bits are even ("no-`00`"):

* `no00_reaches_one`, `no00_reaches_two`, `no00_reaches_four`: the no-`00` trees of `1`, `2`, `4`
  are `{1,2}`, `{1,2,4}`, `{4,8,5,10,3,6}` (level sets `S4`), reciprocal mass `47/40`.
* `mem_Tr_iff`, `no00_caterpillar`: the tree of `y₀` is the root, the leaf `2y₀`, and a shifted
  copy of the tree of `g(y₀)`, where `g(y) = (4y-1)/3` (`y ≡ 1`) or `(2y-1)/3` (`y ≡ 2 mod 3`).
  Hence size `= 2(K+1)` and depth `= K + 1 + #{j < K : gʲ y₀ ≡ 1}`, `K` the first hit of `0 mod 3`.
* `count_lift`, `no00_g_two_to_one`, `count_K`, `count_surv`, `size_average`: `g` is exactly
  two-to-one from residues mod `3^(m+1)` to residues mod `3^m`; `#{K = k} = 2^k 3^(r-1-k)`,
  `2^r` survivors, average size `6`.
* `haar_size_mean`, `haar_size_second_moment`: under 3-adic Haar measure `E[size] = 6`,
  `E[size²] = 60` (variance `24`).
* `no00_chain_3pow_plus_1`, `no00_depth_unbounded`: `f₁₀ᵏ(3ᵏ+1) = 4ᵏ+1`, so depths are unbounded.
* `fw_affine`, `fw_fixed_point`, `gZ_fixed_points`: every composite of the branches is
  `y ↦ (M y - C)/3ⁿ` with `M = 2^(a+2b)`, `C > 0`; its fixed point is `C/(M - 3ⁿ)`;
  `g(1) = 1`, `g(-1) = -1`, `g(-5) = -7`, `g(-7) = -5`.
* `no0Z_super_atom`: a no-`0^(Z+1)` super-atom `{y, …, 2^Z y}` has `0`, `⌊(Z+1)/2⌋`, `⌈(Z+1)/2⌉`
  odd children for `y ≡ 0, 1, 2 (mod 3)`.

Connection to Collatz: these are the exact combinatorics of Collatz predecessor trees under the
"no two consecutive halvings" restriction — every `N ≥ 3` reaching `1` must pass through
`0 (mod 4)`, and the no-`00` tree of any root is a finite caterpillar driven by the 3-adic map `g`
whose size is governed by an exact two-to-one law modulo `3^r`.
-/

namespace CollatzConjecture.No00BackwardTrees

open Finset

/-- The shortcut Collatz map `T(2x) = x`, `T(2x+1) = (3(2x+1)+1)/2`. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem T_spec (n : ℕ) : (n % 2 = 0 ∧ 2 * T n = n) ∨ (n % 2 = 1 ∧ 2 * T n = 3 * n + 1) := by
  unfold T; split_ifs <;> omega

/-- `No00 n y`: among the first `n` parity bits of the orbit of `y` there are no two consecutive
even steps (the bit after position `n - 1` is a sentinel `1`). -/
def No00 (n y : ℕ) : Prop := ∀ i, i + 1 < n → T^[i] y % 2 = 1 ∨ T^[i + 1] y % 2 = 1

theorem No00.tail {n y : ℕ} (h : No00 (n + 1) y) : No00 n (T y) := by
  intro i hi
  have := h (i + 1) (by omega)
  simpa only [Function.iterate_succ_apply] using this

theorem No00.head {n y : ℕ} (h : No00 (n + 2) y) : y % 2 = 1 ∨ T y % 2 = 1 := by
  simpa using h 0 (by omega)

theorem No00.cons {n y : ℕ} (h : No00 n (T y)) (h0 : 1 ≤ n → y % 2 = 1 ∨ T y % 2 = 1) :
    No00 (n + 1) y := by
  intro i hi
  rcases i with _ | i
  · simpa using h0 (by omega)
  · have := h i (by omega)
    simpa only [Function.iterate_succ_apply] using this

/-- **No-`00` paths into `1`**: the only `y` with `T^n(y) = 1` and no two consecutive even
steps are `1` and `2`. So every `N ≥ 3` reaching `1` passes through `0 (mod 4)`. -/
theorem no00_reaches_one (n y : ℕ) (h : T^[n] y = 1) (hn : No00 n y) : y = 1 ∨ y = 2 := by
  induction n generalizing y with
  | zero => left; simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have hT := T_spec y
    rcases n with _ | n
    · simp at h; omega
    · have h0 := hn.head
      rcases ih (T y) h hn.tail with h1 | h1 <;> rw [h1] at h0 <;> omega

theorem no00_reaches_one_iff (y : ℕ) : (∃ n, T^[n] y = 1 ∧ No00 n y) ↔ y = 1 ∨ y = 2 := by
  constructor
  · rintro ⟨n, h, hn⟩; exact no00_reaches_one n y h hn
  · rintro (rfl | rfl)
    · exact ⟨0, rfl, fun i hi => by omega⟩
    · exact ⟨1, by decide, fun i hi => by omega⟩

/-- **No-`00` paths into `2`**: exactly `{1, 2, 4}`. -/
theorem no00_reaches_two (n y : ℕ) (h : T^[n] y = 2) (hn : No00 n y) :
    y = 1 ∨ y = 2 ∨ y = 4 := by
  induction n generalizing y with
  | zero => right; left; simpa using h
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    have hT := T_spec y
    rcases n with _ | n
    · simp at h; omega
    · have h0 := hn.head
      rcases ih (T y) h hn.tail with h1 | h1 | h1 <;> rw [h1] at h0 <;> omega

theorem no00_reaches_two_iff (y : ℕ) :
    (∃ n, T^[n] y = 2 ∧ No00 n y) ↔ y = 1 ∨ y = 2 ∨ y = 4 := by
  constructor
  · rintro ⟨n, h, hn⟩; exact no00_reaches_two n y h hn
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, by decide, fun i hi => by omega⟩
    · exact ⟨0, rfl, fun i hi => by omega⟩
    · exact ⟨1, by decide, fun i hi => by omega⟩

/-- Level sets of the no-`00` tree of `4`: `S₀ = {4}`, `S₁ = {8}`, `S₂ = {5}`, `S₃ = {3, 10}`,
`S₄ = {6}`, and `Sₙ = ∅` for `n ≥ 5`. -/
def S4 : ℕ → Finset ℕ
  | 0 => {4}
  | 1 => {8}
  | 2 => {5}
  | 3 => {3, 10}
  | 4 => {6}
  | _ => ∅

theorem no00_reaches_four_level (n y : ℕ) : (T^[n] y = 4 ∧ No00 n y) ↔ y ∈ S4 n := by
  induction n generalizing y with
  | zero => simp [S4, No00]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hT := T_spec y
    constructor
    · rintro ⟨h, hn⟩
      have h1 := (ih (T y)).mp ⟨h, hn.tail⟩
      rcases n with _ | _ | _ | _ | _ | n
      · simp [S4] at h1 ⊢; omega
      · have h0 := hn.head; simp [S4] at h1 ⊢; rw [h1] at h0; omega
      · have h0 := hn.head; simp [S4] at h1 ⊢; rw [h1] at h0; omega
      · have h0 := hn.head; simp [S4] at h1 ⊢; rcases h1 with h1 | h1 <;> rw [h1] at h0 <;> omega
      · have h0 := hn.head; simp [S4] at h1 ⊢; rw [h1] at h0; omega
      · simp [S4] at h1
    · intro hy
      have key : ∀ m, T^[n] (T m) = 4 ∧ No00 n (T m) → (1 ≤ n → m % 2 = 1 ∨ T m % 2 = 1) →
          T^[n] (T m) = 4 ∧ No00 (n + 1) m := fun m h h0 => ⟨h.1, No00.cons h.2 h0⟩
      rcases n with _ | _ | _ | _ | n
      · simp [S4] at hy; subst hy
        exact key 8 ((ih _).mpr (by decide)) (fun h => absurd h (by omega))
      · simp [S4] at hy; subst hy
        exact key 5 ((ih _).mpr (by decide)) (fun _ => by decide)
      · simp [S4] at hy
        rcases hy with rfl | rfl
        · exact key 3 ((ih _).mpr (by decide)) (fun _ => by decide)
        · exact key 10 ((ih _).mpr (by decide)) (fun _ => by decide)
      · simp [S4] at hy; subst hy
        exact key 6 ((ih _).mpr (by decide)) (fun _ => by decide)
      · simp [S4] at hy

/-- **The finite no-`00` tree of `4`** is exactly `{4, 8, 5, 10, 3, 6}`. -/
theorem no00_reaches_four (y : ℕ) :
    (∃ n, T^[n] y = 4 ∧ No00 n y) ↔ y ∈ ({4, 8, 5, 10, 3, 6} : Finset ℕ) := by
  constructor
  · rintro ⟨n, h⟩
    have := (no00_reaches_four_level n y).mp h
    rcases n with _ | _ | _ | _ | _ | n <;> simp [S4] at this ⊢ <;> omega
  · intro hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, (no00_reaches_four_level 0 4).mpr (by simp [S4])⟩
    · exact ⟨1, (no00_reaches_four_level 1 8).mpr (by simp [S4])⟩
    · exact ⟨2, (no00_reaches_four_level 2 5).mpr (by simp [S4])⟩
    · exact ⟨3, (no00_reaches_four_level 3 10).mpr (by simp [S4])⟩
    · exact ⟨3, (no00_reaches_four_level 3 3).mpr (by simp [S4])⟩
    · exact ⟨4, (no00_reaches_four_level 4 6).mpr (by simp [S4])⟩

/-- Its total reciprocal mass is `47/40`. -/
theorem no00_four_mass : ∑ y ∈ ({4, 8, 5, 10, 3, 6} : Finset ℕ), (1 / (y : ℚ)) = 47 / 40 := by
  decide +kernel


/-! ## The caterpillar map `g` and the shape of no-`00` trees -/

/-- The caterpillar map: `g(y) = (4y-1)/3` (`f₁₀`) if `y ≡ 1 (mod 3)` and `(2y-1)/3` (`f₁`)
if `y ≡ 2 (mod 3)`. -/
def g (y : ℕ) : ℕ := if y % 3 = 1 then (4 * y - 1) / 3 else (2 * y - 1) / 3

theorem g_one_mod {y : ℕ} (h : y % 3 = 1) : 3 * g y + 1 = 4 * y := by
  unfold g; rw [ite_eq_left h]; omega

theorem g_two_mod {y : ℕ} (h : y % 3 = 2) : 3 * g y + 1 = 2 * y := by
  unfold g; split_ifs <;> omega

theorem T_double (y : ℕ) : T (2 * y) = y := by unfold T; split_ifs <;> omega

theorem T_odd {x : ℕ} (h : x % 2 = 1) : 2 * T x = 3 * x + 1 := by
  unfold T; rw [ite_eq_right (by omega)]; omega

/-- The no-`00` backward tree of `y₀`, as the set of pairs `(depth, node)`. -/
def Tr (y₀ : ℕ) : Set (ℕ × ℕ) := {p | T^[p.1] p.2 = y₀ ∧ No00 p.1 p.2}

theorem No00.mono {n m y : ℕ} (h : No00 n y) (hm : m ≤ n) : No00 m y :=
  fun i hi => h i (by omega)

theorem No00.ext2 {m y : ℕ} (h : No00 m y) (hodd : T^[m] y % 2 = 1) : No00 (m + 2) y := by
  intro i hi
  by_cases h1 : i + 1 < m
  · exact h i h1
  · by_cases h2 : i + 1 = m
    · right; rw [h2]; exact hodd
    · have : i = m := by omega
      left; rw [this]; exact hodd

theorem mem_Tr_zero {y₀ y : ℕ} : (0, y) ∈ Tr y₀ ↔ y = y₀ := by
  constructor
  · rintro ⟨h, -⟩; simpa using h
  · rintro rfl; exact ⟨rfl, fun i hi => by omega⟩

/-- **One-step structure of the no-`00` tree**: the root `y₀`, the even child `2y₀`, and a
shifted copy of the tree of `g(y₀)` (two levels down if `y₀ ≡ 1`, one level if `y₀ ≡ 2`). -/
theorem mem_Tr_iff (y₀ n y : ℕ) :
    (n, y) ∈ Tr y₀ ↔ (n = 0 ∧ y = y₀) ∨ (n = 1 ∧ y = 2 * y₀) ∨
      (y₀ % 3 = 1 ∧ ∃ m, n = m + 2 ∧ (m, y) ∈ Tr (g y₀)) ∨
      (y₀ % 3 = 2 ∧ ∃ m, n = m + 1 ∧ (m, y) ∈ Tr (g y₀)) := by
  constructor
  · rintro ⟨h, hn⟩
    simp only at h hn
    rcases n with _ | m
    · left; exact ⟨rfl, by simpa using h⟩
    · rw [Function.iterate_succ_apply'] at h
      rcases T_spec (T^[m] y) with ⟨hev, h2⟩ | ⟨hod, h2⟩
      · rw [h] at h2
        rcases m with _ | m'
        · right; left; refine ⟨rfl, ?_⟩; simp at h2; omega
        · have hc := hn m' (by omega)
          simp only [Function.iterate_succ_apply'] at h2 hc hev
          rcases T_spec (T^[m'] y) with ⟨hev', h3⟩ | ⟨hod', h3⟩
          · exfalso; omega
          · have hy1 : y₀ % 3 = 1 := by omega
            have := g_one_mod hy1
            right; right; left
            exact ⟨hy1, m', rfl, by show T^[m'] y = g y₀; omega, hn.mono (by omega)⟩
      · rw [h] at h2
        have hy2 : y₀ % 3 = 2 := by omega
        have := g_two_mod hy2
        right; right; right
        exact ⟨hy2, m, rfl, by show T^[m] y = g y₀; omega, hn.mono (by omega)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hy, m, rfl, h, hn⟩ | ⟨hy, m, rfl, h, hn⟩)
    · exact ⟨rfl, fun i hi => by omega⟩
    · exact ⟨T_double y₀, fun i hi => by omega⟩
    · have h1 := g_one_mod hy
      have hodd : T^[m] y % 2 = 1 := by simp only at h; rw [h]; omega
      refine ⟨?_, hn.ext2 hodd⟩
      show T^[m + 2] y = y₀
      simp only at h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h]
      have h2 := T_odd (x := g y₀) (by omega)
      have : T (g y₀) = 2 * y₀ := by omega
      rw [this, T_double]
    · have h1 := g_two_mod hy
      have hodd : T^[m] y % 2 = 1 := by simp only at h; rw [h]; omega
      refine ⟨?_, (hn.ext2 hodd).mono (by omega)⟩
      show T^[m + 1] y = y₀
      simp only at h
      rw [Function.iterate_succ_apply', h]
      have h2 := T_odd (x := g y₀) (by omega)
      omega

/-- Number of `j < K` with `gʲ(y) ≡ 1 (mod 3)`. -/
def ones (y K : ℕ) : ℕ := ((range K).filter (fun j => g^[j] y % 3 = 1)).card

theorem ones_succ (y K : ℕ) : ones y (K + 1) = (if y % 3 = 1 then 1 else 0) + ones (g y) K := by
  unfold ones
  rw [card_filter, card_filter, sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  exact add_comm _ _

/-- **`no00_caterpillar`.** If `K` is the first time the `g`-orbit of `y₀` hits `0 (mod 3)`,
then the no-`00` backward tree of `y₀` is finite, with exactly `2(K+1)` nodes, and its depth is
`K + 1 + #{j < K : gʲ(y₀) ≡ 1 (mod 3)}`. -/
theorem no00_caterpillar (K : ℕ) : ∀ y₀ : ℕ, (∀ j < K, g^[j] y₀ % 3 ≠ 0) → g^[K] y₀ % 3 = 0 →
    ∃ s : Finset (ℕ × ℕ), (∀ p, p ∈ s ↔ p ∈ Tr y₀) ∧ s.card = 2 * (K + 1) ∧
      (∀ p ∈ s, p.1 ≤ K + 1 + ones y₀ K) ∧ ∃ p ∈ s, p.1 = K + 1 + ones y₀ K := by
  induction K with
  | zero =>
    intro y₀ _ h0
    simp only [Function.iterate_zero_apply] at h0
    refine ⟨{(0, y₀), (1, 2 * y₀)}, ?_, ?_, ?_, ?_⟩
    · rintro ⟨n, y⟩
      rw [mem_Tr_iff]
      simp only [mem_insert, mem_singleton, Prod.mk.injEq, h0]
      simp
    · rw [card_pair (by simp)]
    · intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [ones]
    · exact ⟨(1, 2 * y₀), by simp, by simp [ones]⟩
  | succ K ih =>
    intro y₀ hK h0
    have hy : y₀ % 3 ≠ 0 := by simpa using hK 0 (by omega)
    obtain ⟨s, hs, hcard, hle, hex⟩ := ih (g y₀)
      (fun j hj => by have := hK (j + 1) (by omega); rwa [Function.iterate_succ_apply] at this)
      (by rwa [Function.iterate_succ_apply] at h0)
    have ho := ones_succ y₀ K
    rcases (by omega : y₀ % 3 = 1 ∨ y₀ % 3 = 2) with h1 | h2
    · rw [ite_eq_left h1] at ho
      have inj : Function.Injective (fun q : ℕ × ℕ => (q.1 + 2, q.2)) := fun a b hab =>
        Prod.ext (by have := congrArg Prod.fst hab; simp only at this; omega)
          (by have := congrArg Prod.snd hab; simpa using this)
      refine ⟨{(0, y₀), (1, 2 * y₀)} ∪ s.image (fun q => (q.1 + 2, q.2)), ?_, ?_, ?_, ?_⟩
      · rintro ⟨n, y⟩
        rw [mem_Tr_iff, mem_union, mem_image]
        simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ((h | h) | ⟨⟨a1, a2⟩, ha, h1', h2'⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · subst h1' h2'
            exact Or.inr (Or.inr (Or.inl ⟨h1, a1, rfl, (hs _).mp ha⟩))
        · rintro (h | h | ⟨-, m, hm, hmem⟩ | ⟨h2', -⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨(m, y), (hs _).mpr hmem, by simp [hm]⟩
          · omega
      · rw [card_union_of_disjoint, card_pair (by simp), card_image_of_injective _ inj, hcard]
        · ring
        · rw [disjoint_left]
          rintro ⟨n, y⟩ hp hp'
          simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hp
          rw [mem_image] at hp'
          obtain ⟨⟨a1, a2⟩, -, he⟩ := hp'
          simp only [Prod.mk.injEq] at he
          omega
      · rintro ⟨n, y⟩ hp
        rw [mem_union, mem_image] at hp
        simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hp
        rcases hp with (h | h) | ⟨⟨a1, a2⟩, ha, h1', h2'⟩
        · simp only; omega
        · simp only; omega
        · have := hle _ ha
          simp only at this ⊢; omega
      · obtain ⟨p, hp, hpe⟩ := hex
        exact ⟨(p.1 + 2, p.2), mem_union_right _ (mem_image_of_mem _ hp), by simp only; omega⟩
    · rw [ite_eq_right (by omega)] at ho
      have hg := g_two_mod h2
      have inj : Function.Injective (fun q : ℕ × ℕ => (q.1 + 1, q.2)) := fun a b hab =>
        Prod.ext (by have := congrArg Prod.fst hab; simp only at this; omega)
          (by have := congrArg Prod.snd hab; simpa using this)
      refine ⟨{(0, y₀), (1, 2 * y₀)} ∪ s.image (fun q => (q.1 + 1, q.2)), ?_, ?_, ?_, ?_⟩
      · rintro ⟨n, y⟩
        rw [mem_Tr_iff, mem_union, mem_image]
        simp only [mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ((h | h) | ⟨⟨a1, a2⟩, ha, h1', h2'⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · subst h1' h2'
            exact Or.inr (Or.inr (Or.inr ⟨h2, a1, rfl, (hs _).mp ha⟩))
        · rintro (h | h | ⟨h1', -⟩ | ⟨-, m, hm, hmem⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · omega
          · exact Or.inr ⟨(m, y), (hs _).mpr hmem, by simp [hm]⟩
      · rw [card_union_of_disjoint, card_pair (by simp), card_image_of_injective _ inj, hcard]
        · ring
        · rw [disjoint_left]
          rintro ⟨n, y⟩ hp hp'
          simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hp
          rw [mem_image] at hp'
          obtain ⟨⟨a1, a2⟩, ha, he⟩ := hp'
          simp only [Prod.mk.injEq] at he
          rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · have ha0 : a1 = 0 := by omega
            subst ha0
            have := mem_Tr_zero.mp ((hs _).mp ha)
            omega
      · rintro ⟨n, y⟩ hp
        rw [mem_union, mem_image] at hp
        simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hp
        rcases hp with (h | h) | ⟨⟨a1, a2⟩, ha, h1', h2'⟩
        · simp only; omega
        · simp only; omega
        · have := hle _ ha
          simp only at this ⊢; omega
      · obtain ⟨p, hp, hpe⟩ := hex
        exact ⟨(p.1 + 1, p.2), mem_union_right _ (mem_image_of_mem _ hp), by simp only; omega⟩


/-! ## Exact two-to-one lifting of `g` modulo `3^r` -/

/-- `Kc k y`: the `g`-orbit of `y` first reaches `0 (mod 3)` at step `k`. -/
def Kc (k y : ℕ) : Prop := (∀ j < k, g^[j] y % 3 ≠ 0) ∧ g^[k] y % 3 = 0

/-- `Surv k y`: the `g`-orbit of `y` avoids `0 (mod 3)` for the first `k` steps. -/
def Surv (k y : ℕ) : Prop := ∀ j < k, g^[j] y % 3 ≠ 0

instance (k : ℕ) : DecidablePred (Kc k) := fun _ => by unfold Kc; infer_instance
instance (k : ℕ) : DecidablePred (Surv k) := fun _ => by unfold Surv; infer_instance

theorem Kc_succ (k y : ℕ) : Kc (k + 1) y ↔ y % 3 ≠ 0 ∧ Kc k (g y) := by
  unfold Kc
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by simpa using h1 0 (by omega), fun j hj => ?_, ?_⟩
    · have := h1 (j + 1) (by omega); rwa [Function.iterate_succ_apply] at this
    · rwa [Function.iterate_succ_apply] at h2
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun j hj => ?_, by rwa [Function.iterate_succ_apply]⟩
    rcases j with _ | j
    · simpa using h0
    · rw [Function.iterate_succ_apply]; exact h1 j (by omega)

theorem Surv_succ (k y : ℕ) : Surv (k + 1) y ↔ y % 3 ≠ 0 ∧ Surv k (g y) := by
  unfold Surv
  constructor
  · intro h1
    refine ⟨by simpa using h1 0 (by omega), fun j hj => ?_⟩
    have := h1 (j + 1) (by omega); rwa [Function.iterate_succ_apply] at this
  · rintro ⟨h0, h1⟩ j hj
    rcases j with _ | j
    · simpa using h0
    · rw [Function.iterate_succ_apply]; exact h1 j (by omega)

theorem g_three_mul_add_one (t : ℕ) : g (3 * t + 1) = 4 * t + 1 := by
  unfold g; split_ifs <;> omega

theorem g_three_mul_add_two (t : ℕ) : g (3 * t + 2) = 2 * t + 1 := by
  unfold g; split_ifs <;> omega

/-- `g` descends from residues mod `3^(m+1)` to residues mod `3^m`. -/
theorem g_modEq {m y y' : ℕ} (hy : y % 3 ≠ 0) (h : y ≡ y' [MOD 3 ^ (m + 1)]) :
    g y ≡ g y' [MOD 3 ^ m] := by
  have h3 : y % 3 = y' % 3 := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h
  rw [Nat.modEq_iff_dvd] at h ⊢
  have e : ((g y' : ℤ) - g y) * 3 = (if y % 3 = 1 then 4 else 2) * ((y' : ℤ) - y) := by
    rcases (by omega : y % 3 = 1 ∨ y % 3 = 2) with h1 | h2
    · have a := g_one_mod h1; have b := g_one_mod (y := y') (by omega)
      rw [ite_eq_left h1]; omega
    · have a := g_two_mod h2; have b := g_two_mod (y := y') (by omega)
      rw [ite_eq_right (by omega)]; omega
  have key : ((3 : ℤ) ^ m * 3) ∣ ((g y' : ℤ) - g y) * 3 := by
    rw [e, ← pow_succ]; push_cast at h; exact Dvd.dvd.mul_left h _
  have := (mul_dvd_mul_iff_right (by norm_num : (3 : ℤ) ≠ 0)).mp key
  exact_mod_cast this

theorem Kc_modEq (k : ℕ) : ∀ {y y' : ℕ}, y ≡ y' [MOD 3 ^ (k + 1)] → (Kc k y ↔ Kc k y') := by
  induction k with
  | zero =>
    intro y y' h
    have h3 : y % 3 = y' % 3 := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h
    simp [Kc, h3]
  | succ k ih =>
    intro y y' h
    have h3 : y % 3 = y' % 3 := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h
    rw [Kc_succ, Kc_succ]
    constructor
    · rintro ⟨hy, hk⟩; exact ⟨by omega, (ih (g_modEq hy h)).mp hk⟩
    · rintro ⟨hy, hk⟩; exact ⟨by omega, (ih (g_modEq (by omega) h)).mpr hk⟩

theorem Surv_modEq (k : ℕ) : ∀ {y y' : ℕ}, y ≡ y' [MOD 3 ^ k] → (Surv k y ↔ Surv k y') := by
  induction k with
  | zero => intro y y' _; simp [Surv]
  | succ k ih =>
    intro y y' h
    have h3 : y % 3 = y' % 3 := Nat.ModEq.of_dvd (dvd_pow_self 3 (by omega)) h
    rw [Surv_succ, Surv_succ]
    constructor
    · rintro ⟨hy, hk⟩; exact ⟨by omega, (ih (g_modEq hy h)).mp hk⟩
    · rintro ⟨hy, hk⟩; exact ⟨by omega, (ih (g_modEq (by omega) h)).mpr hk⟩

theorem card_filter_range_three_mul (N : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range (3 * N)).filter P).card = ((range N).filter (fun t => P (3 * t))).card +
      ((range N).filter (fun t => P (3 * t + 1))).card +
      ((range N).filter (fun t => P (3 * t + 2))).card := by
  simp only [card_filter]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 3 * (N + 1) = 3 * N + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, ih, sum_range_succ, sum_range_succ, sum_range_succ]
    rw [show 3 * N + 1 + 1 = 3 * N + 2 from rfl]
    ring

/-- An affine map `t ↦ a t + b` with `a` a unit mod `N` permutes residues mod `N`. -/
theorem card_filter_affine (N a b : ℕ) (ha : Nat.gcd N a = 1) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ {y y'}, y ≡ y' [MOD N] → (P y ↔ P y')) :
    ((range N).filter (fun t => P (a * t + b))).card = ((range N).filter P).card := by
  set φ : ℕ → ℕ := fun t => (a * t + b) % N
  have inj : Set.InjOn φ (range N) := by
    intro t ht t' ht' he
    have h1 : a * t ≡ a * t' [MOD N] := Nat.ModEq.add_right_cancel' b he
    have h2 := Nat.ModEq.cancel_left_of_coprime ha h1
    have ht1 := mem_range.mp (Finset.mem_coe.mp ht)
    have ht2 := mem_range.mp (Finset.mem_coe.mp ht')
    unfold Nat.ModEq at h2
    rwa [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at h2
  have himg : (range N).image φ = range N := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨t, -, rfl⟩ := mem_image.mp hz
      exact mem_range.mpr (Nat.mod_lt _ (by
        rcases Nat.eq_zero_or_pos N with h | h
        · subst h; simp at hz
        · exact h))
    · rw [card_image_of_injOn inj]
  have e : ((range N).filter P) = ((range N).filter (fun t => P (a * t + b))).image φ := by
    ext z
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hz, hp⟩
      rw [← himg] at hz
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
      exact ⟨t, ⟨ht, (hP (Nat.mod_modEq _ _)).mp hp⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hp⟩, rfl⟩
      refine ⟨?_, (hP (Nat.mod_modEq _ _)).mpr hp⟩
      rw [← himg]; exact mem_image_of_mem _ ht
  rw [e, card_image_of_injOn (inj.mono (fun x hx => by
    exact (mem_filter.mp hx).1))]

theorem gcd_three_pow_four (m : ℕ) : Nat.gcd (3 ^ m) 4 = 1 :=
  Nat.Coprime.pow_left m (by norm_num)

theorem gcd_three_pow_two (m : ℕ) : Nat.gcd (3 ^ m) 2 = 1 :=
  Nat.Coprime.pow_left m (by norm_num)

/-- **Two-to-one lifting**: for any property `P` of residues mod `3^m`, exactly twice as many
residues `y mod 3^(m+1)` with `y ≢ 0 (mod 3)` have `P (g y)`. -/
theorem count_lift (m : ℕ) (P : ℕ → Prop) [DecidablePred P]
    (hP : ∀ {y y'}, y ≡ y' [MOD 3 ^ m] → (P y ↔ P y')) :
    ((range (3 ^ (m + 1))).filter (fun y => y % 3 ≠ 0 ∧ P (g y))).card =
      2 * ((range (3 ^ m)).filter P).card := by
  rw [pow_succ, mul_comm, card_filter_range_three_mul]
  have e0 : ((range (3 ^ m)).filter (fun t => 3 * t % 3 ≠ 0 ∧ P (g (3 * t)))) = ∅ := by
    apply filter_false_of_mem; intro t _; omega
  have e1 : ((range (3 ^ m)).filter (fun t => (3 * t + 1) % 3 ≠ 0 ∧ P (g (3 * t + 1)))) =
      ((range (3 ^ m)).filter (fun t => P (4 * t + 1))) := by
    apply filter_congr; intro t _; rw [g_three_mul_add_one]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  have e2 : ((range (3 ^ m)).filter (fun t => (3 * t + 2) % 3 ≠ 0 ∧ P (g (3 * t + 2)))) =
      ((range (3 ^ m)).filter (fun t => P (2 * t + 1))) := by
    apply filter_congr; intro t _; rw [g_three_mul_add_two]
    exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  rw [e0, e1, e2, card_empty, card_filter_affine _ 4 1 (gcd_three_pow_four m) P hP,
    card_filter_affine _ 2 1 (gcd_three_pow_two m) P hP]
  ring

/-- **`no00_g_two_to_one`**: every residue `z mod 3^m` has exactly two `g`-preimages
`y mod 3^(m+1)` (with `y ≢ 0 mod 3`). -/
theorem no00_g_two_to_one (m z : ℕ) (hz : z < 3 ^ m) :
    ((range (3 ^ (m + 1))).filter (fun y => y % 3 ≠ 0 ∧ g y ≡ z [MOD 3 ^ m])).card = 2 := by
  rw [count_lift m (fun y => y ≡ z [MOD 3 ^ m]) (fun h => ⟨h.symm.trans, h.trans⟩)]
  suffices ((range (3 ^ m)).filter (fun y => y ≡ z [MOD 3 ^ m])) = {z} by rw [this]; rfl
  ext y
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hy, h⟩
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hz] at h
  · rintro rfl; exact ⟨hz, rfl⟩

/-- **Exact level counts**: `#{y mod 3^r : K(y) = k} = 2^k · 3^(r-1-k)` for `k < r`. -/
theorem count_K (k : ℕ) : ∀ r, k < r → ((range (3 ^ r)).filter (Kc k)).card = 2 ^ k * 3 ^ (r - 1 - k) := by
  induction k with
  | zero =>
    intro r hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have e : ((range (3 ^ (r' + 1))).filter (Kc 0)) = (range (3 ^ (r' + 1))).filter
        (fun y => y % 3 = 0) := by
      apply filter_congr; intro y _; simp [Kc]
    rw [e, pow_succ, mul_comm, card_filter_range_three_mul]
    have a0 : (range (3 ^ r')).filter (fun t => 3 * t % 3 = 0) =
        range (3 ^ r') := filter_true_of_mem (fun t _ => by omega)
    have a1 : (range (3 ^ r')).filter (fun t => (3 * t + 1) % 3 = 0) = ∅ := filter_false_of_mem (fun t _ => by omega)
    have a2 : (range (3 ^ r')).filter (fun t => (3 * t + 2) % 3 = 0) = ∅ := filter_false_of_mem (fun t _ => by omega)
    rw [a0, a1, a2]
    simp
  | succ k ih =>
    intro r hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have e : ((range (3 ^ (r' + 1))).filter (Kc (k + 1))) =
        (range (3 ^ (r' + 1))).filter (fun y => y % 3 ≠ 0 ∧ Kc k (g y)) := by
      apply filter_congr; intro y _; exact Kc_succ k y
    rw [e, count_lift r' (Kc k) (fun h => Kc_modEq k
      (Nat.ModEq.of_dvd (pow_dvd_pow 3 (by omega)) h)), ih r' (by omega),
      show r' + 1 - 1 - (k + 1) = r' - 1 - k by omega]
    ring

/-- **Survivors**: exactly `2^r` residues mod `3^r` avoid `0 (mod 3)` for `r` steps of `g`. -/
theorem count_surv (r : ℕ) : ((range (3 ^ r)).filter (Surv r)).card = 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    have e : ((range (3 ^ (r + 1))).filter (Surv (r + 1))) =
        (range (3 ^ (r + 1))).filter (fun y => y % 3 ≠ 0 ∧ Surv r (g y)) := by
      apply filter_congr; intro y _; exact Surv_succ r y
    rw [e, count_lift r (Surv r) (fun h => Surv_modEq r h), ih]
    ring

/-- The level counts and survivors exhaust all `3^r` residues; with sizes `2(k+1)` and
conditional survivor size `2r+6`, the average size mod `3^r` is exactly `6`. -/
theorem size_average (r : ℕ) :
    ∑ k ∈ range r, 2 * (k + 1) * (2 ^ k * 3 ^ (r - 1 - k)) + 2 ^ r * (2 * r + 6) = 6 * 3 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : ∑ k ∈ range r, 2 * (k + 1) * (2 ^ k * 3 ^ (r + 1 - 1 - k)) =
        3 * ∑ k ∈ range r, 2 * (k + 1) * (2 ^ k * 3 ^ (r - 1 - k)) := by
      rw [mul_sum]; apply sum_congr rfl; intro k hk
      have := mem_range.mp hk
      rw [show r + 1 - 1 - k = (r - 1 - k) + 1 by omega, pow_succ]; ring
    rw [sum_range_succ, hs, show r + 1 - 1 - r = 0 by omega, pow_zero, pow_succ, pow_succ]
    nlinarith [ih]

theorem level_counts_total (r : ℕ) :
    ∑ k ∈ range r, 2 ^ k * 3 ^ (r - 1 - k) + 2 ^ r = 3 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : ∑ k ∈ range r, 2 ^ k * 3 ^ (r + 1 - 1 - k) =
        3 * ∑ k ∈ range r, 2 ^ k * 3 ^ (r - 1 - k) := by
      rw [mul_sum]; apply sum_congr rfl; intro k hk
      have := mem_range.mp hk
      rw [show r + 1 - 1 - k = (r - 1 - k) + 1 by omega, pow_succ]; ring
    rw [sum_range_succ, hs, show r + 1 - 1 - r = 0 by omega, pow_zero, pow_succ, pow_succ]
    nlinarith [ih]

/-! ## 3-adic Haar moments of the tree size (`K ~ Geom(1/3)`, size `= 2(K+1)`) -/

theorem haar_size_mean :
    HasSum (fun k : ℕ => (1 / 3 : ℝ) * (2 / 3) ^ k * (2 * (k + 1))) 6 := by
  have h := hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1
    (r := 2 / 3) (by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num)
  have h2 := h.mul_left (2 / 3)
  convert h2 using 1
  · funext k; simp [Nat.choose_one_right]; ring
  · norm_num

theorem haar_size_second_moment :
    HasSum (fun k : ℕ => (1 / 3 : ℝ) * (2 / 3) ^ k * (2 * (k + 1)) ^ 2) 60 := by
  have hr : ‖(2 / 3 : ℝ)‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos (by norm_num)]; norm_num
  have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 1 hr).mul_left (-4 / 3)
  have h2 := (hasSum_choose_mul_geometric_of_norm_lt_one (𝕜 := ℝ) 2 hr).mul_left (8 / 3)
  convert h2.add h1 using 1
  · funext k
    simp only [Nat.choose_one_right, Nat.cast_choose_two]
    push_cast; ring
  · norm_num

/-- `Var(size) = 60 - 6² = 24`. -/
theorem haar_size_variance : (60 : ℝ) - 6 ^ 2 = 24 := by norm_num

/-! ## Unbounded depth: the chain `3^k + 1 ↦ 4^k + 1` -/

theorem g_chain (k : ℕ) : ∀ j ≤ k, g^[j] (3 ^ k + 1) = 4 ^ j * 3 ^ (k - j) + 1 := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    set A := 4 ^ j * 3 ^ (k - (j + 1)) with hA
    have e1 : 4 ^ j * 3 ^ (k - j) = 3 * A := by
      rw [hA, show k - j = (k - (j + 1)) + 1 by omega, pow_succ]; ring
    have e2 : 4 ^ (j + 1) * 3 ^ (k - (j + 1)) = 4 * A := by rw [hA, pow_succ]; ring
    rw [e1, e2]; unfold g; split_ifs <;> omega

/-- **`no00_chain_3pow_plus_1`**: `f₁₀ᵏ(3ᵏ+1) = 4ᵏ+1`, all intermediate states `≡ 1 (mod 3)`,
endpoint `≡ 2 (mod 3)`. -/
theorem no00_chain_3pow_plus_1 (k : ℕ) :
    g^[k] (3 ^ k + 1) = 4 ^ k + 1 ∧ (∀ j < k, g^[j] (3 ^ k + 1) % 3 = 1) ∧
      (4 ^ k + 1) % 3 = 2 := by
  have h4 : 4 ^ k % 3 = 1 := by rw [Nat.pow_mod]; simp
  refine ⟨by simpa using g_chain k k le_rfl, fun j hj => ?_, by omega⟩
  rw [g_chain k j hj.le, show k - j = (k - j - 1) + 1 by omega, pow_succ]
  have : 4 ^ j * (3 ^ (k - j - 1) * 3) = 3 * (4 ^ j * 3 ^ (k - j - 1)) := by ring
  rw [this]; omega

/-- Consequently the no-`00` tree of `3^k + 1` (if finite) has depth `≥ 2k + 2`. -/
theorem no00_depth_unbounded (k K : ℕ) (hK : Kc K (3 ^ k + 1)) :
    k < K ∧ 2 * k + 2 ≤ K + 1 + ones (3 ^ k + 1) K := by
  obtain ⟨h1, h2, h3⟩ := no00_chain_3pow_plus_1 k
  obtain ⟨hK1, hK2⟩ := hK
  have hkK : k < K := by
    by_contra hc
    rcases (by omega : K < k ∨ K = k) with h | rfl
    · have := h2 K h; omega
    · rw [h1] at hK2; omega
  refine ⟨hkK, ?_⟩
  have : k ≤ ones (3 ^ k + 1) K := by
    unfold ones
    calc k = (range k).card := (card_range k).symm
      _ ≤ _ := card_le_card (fun j hj => by
          have := mem_range.mp hj
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), h2 j this⟩)
  omega

/-! ## Fixed points of affine composites of `f₁` and `f₁₀` -/

/-- The integer version of `g` (for negative cycles). -/
def gZ (y : ℤ) : ℤ := if y % 3 = 1 then (4 * y - 1) / 3 else (2 * y - 1) / 3

theorem gZ_fixed_points : gZ 1 = 1 ∧ gZ (-1) = -1 ∧ gZ (-5) = -7 ∧ gZ (-7) = -5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The composite of the branches along a word (`true = f₁₀`, `false = f₁`; the head is
applied last). -/
def fw : List Bool → ℚ → ℚ
  | [], y => y
  | b :: w, y => ((if b then 4 else 2) * fw w y - 1) / 3

/-- The multiplier `∏ mⱼ` of a word. -/
def Mw (w : List Bool) : ℕ := (w.map (fun b => if b then 4 else 2)).prod

theorem Mw_cons (b : Bool) (w : List Bool) : Mw (b :: w) = (if b then 4 else 2) * Mw w := by
  simp [Mw]

theorem Mw_eq (w : List Bool) : Mw w = 2 ^ (w.count false + 2 * w.count true) := by
  induction w with
  | nil => simp [Mw]
  | cons b w ih => rw [Mw_cons, ih]; cases b <;> simp <;> ring

/-- Every composite is `y ↦ (M y - C) / 3ⁿ` with `M = 2^(a+2b)` and `C > 0`. -/
theorem fw_affine (w : List Bool) : ∃ C : ℕ, (w ≠ [] → 0 < C) ∧
    ∀ y, fw w y = ((Mw w : ℚ) * y - C) / 3 ^ w.length := by
  induction w with
  | nil => exact ⟨0, fun h => absurd rfl h, fun y => by simp [fw, Mw]⟩
  | cons b w ih =>
    obtain ⟨C, -, hC⟩ := ih
    refine ⟨(if b then 4 else 2) * C + 3 ^ w.length, fun _ => by positivity, fun y => ?_⟩
    simp only [fw, hC, Mw_cons, List.length_cons]
    push_cast
    split_ifs <;> field_simp <;> ring

/-- **Fixed point of an affine composite**: the unique fixed point is `C / (M - 3ⁿ)`
(note the sign), so it is positive iff `M = 2^(a+2b) > 3ⁿ`. -/
theorem fw_fixed_point (w : List Bool) (hw : w ≠ []) : ∃ C : ℕ, 0 < C ∧
    (Mw w : ℚ) ≠ 3 ^ w.length ∧
    (∀ y, fw w y = y ↔ y = C / ((Mw w : ℚ) - 3 ^ w.length)) ∧
    (0 < (C : ℚ) / ((Mw w : ℚ) - 3 ^ w.length) ↔ 3 ^ w.length < Mw w) := by
  obtain ⟨C, hCpos, hC⟩ := fw_affine w
  have hC0 := hCpos hw
  have hne : (Mw w : ℚ) ≠ 3 ^ w.length := by
    intro h
    have h' : Mw w = 3 ^ w.length := by exact_mod_cast h
    obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hw
    have hev : 2 ∣ Mw (b :: w') := by
      rw [Mw_cons]; exact Dvd.dvd.mul_right (by split_ifs <;> norm_num) _
    have hodd : (3 ^ (b :: w').length) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    omega
  refine ⟨C, hC0, hne, fun y => ?_, ?_⟩
  · rw [hC y, div_eq_iff (by positivity), eq_div_iff (sub_ne_zero.mpr hne)]
    constructor <;> intro h <;> linarith
  · rw [div_pos_iff_of_pos_left (by exact_mod_cast hC0), sub_pos]
    exact_mod_cast Iff.rfl

theorem fw_examples : fw [true] 1 = 1 ∧ fw [false] (-1) = -1 ∧ fw [false, true] (-5) = -5 ∧
    fw [true, false] (-7) = -7 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [fw]

/-! ## Super-atoms of the no-`0^(Z+1)` tree -/

theorem two_pow_mod_three (i : ℕ) : 2 ^ i % 3 = if i % 2 = 0 then 1 else 2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    by_cases h : i % 2 = 0
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]

/-- An odd predecessor exists exactly at nodes `m ≡ 2 (mod 3)`: `x = (2m-1)/3` is odd and
`T x = m`. -/
theorem odd_pred {m : ℕ} (h : m % 3 = 2) : (2 * m - 1) / 3 % 2 = 1 ∧ T ((2 * m - 1) / 3) = m := by
  unfold T; split_ifs <;> omega

/-- **`no0Z_super_atom`**: the super-atom `{y, 2y, …, 2^Z y}` has `0`, `⌊(Z+1)/2⌋`,
`⌈(Z+1)/2⌉` nodes `≡ 2 (mod 3)` (i.e. odd children) for `y ≡ 0, 1, 2 (mod 3)`. -/
theorem no0Z_super_atom (Z y : ℕ) :
    ((range (Z + 1)).filter (fun i => 2 ^ i * y % 3 = 2)).card =
      if y % 3 = 0 then 0 else if y % 3 = 1 then (Z + 1) / 2 else (Z + 2) / 2 := by
  induction Z with
  | zero =>
    simp only [zero_add, range_one, filter_singleton, pow_zero, one_mul]
    split_ifs <;> (simp_all; try omega)
  | succ Z ih =>
    rw [range_add_one, filter_insert, apply_ite card, card_insert_of_notMem (by simp), ih]
    have hm := Nat.mul_mod (2 ^ (Z + 1)) y 3
    rw [two_pow_mod_three] at hm
    by_cases hp : (Z + 1) % 2 = 0
    · rw [ite_eq_left hp] at hm
      split_ifs <;> omega
    · rw [ite_eq_right hp] at hm
      split_ifs <;> omega

/-- Averaged over the three residues the super-atom has `Z + 1` odd children in total, i.e.
mean offspring `(Z+1)/3`. -/
theorem no0Z_super_atom_total (Z : ℕ) : 0 + (Z + 1) / 2 + (Z + 2) / 2 = Z + 1 := by omega

end CollatzConjecture.No00BackwardTrees
