import Mathlib
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.MonksProgressions
import Collatz.Community.Ledger.SampledDyadicClassCriterion
import Collatz.Ledger.MixedResiduesMore

/-! # Lower density in every arithmetic progression

`SampledClassCriterion` and `SampledDyadicClassCriterion` transfer positive lower density of a
step-invariant predicate into every unit class modulo `3^j` and into every class modulo `2^k`.
This file removes the restriction on the modulus: the transfer holds for every residue class
`A (mod B)`, `B ≥ 1` (`invariant_progression_lower_density`). Hence one start that does not
reach `1` forces positive lower density of such starts in every arithmetic progression
(`bad_progression_lower_density`), cofinal density-one convergence on any single arithmetic
progression is equivalent to the official statement (`progression_class_iff_collatz`), and the
basin of `1` has positive lower density in every arithmetic progression
(`basin_progression_lower_density`). The transfer only uses closure under shortcut preimages,
so it also applies to predecessor sets: for every positive target `a` prime to `3`, the starts
whose orbit meets `a` have positive lower density in every arithmetic progression
(`predecessor_progression_lower_density`). No density estimate on any class is proved here
beyond what the ledger's Mazur predecessor bound gives.

Method. Write `Dom Q R` when the number of positive `n ≤ N` with `Q n` is at most
`K` times the number of positive `n ≤ C N` with `R n`, for constants `K`, `C`. Positive lower
density passes from `Q` to `R` (`posLower_of_dom`), and an injection `f` with `f n ≤ C n` that
maps `Q` into `R` gives `Dom Q R`. For `P` closed under shortcut preimages and a target `R`, the classes
`c (mod 3^M d)` whose `P`-members are dominated by `R` form a transported family in the sense
of `MonksProgressions.Transport` (`domClass_transport`), through `n ↦ 2^e n` and
`z ↦ (2 z - 1) / 3`. The transport theorem `MonksProgressions.transport_level` then puts every
class prime to `3` in the family; finitely many of them cover the class of `1` modulo a power
of `3`, where the ledger has the lower bound.
-/

namespace CollatzConjecture.ProgressionDensity

open CollatzConjecture Finset
open scoped Nat

attribute [local instance] Classical.propDecidable

/-! ## Counting and domination -/

/-- The number of positive `n ≤ N` with `Q n`. -/
noncomputable def cnt (Q : ℕ → Prop) (N : ℕ) : ℕ := ((Icc 1 N).filter Q).card

theorem cnt_mono (Q : ℕ → Prop) : Monotone (cnt Q) := by
  intro N N' h
  unfold cnt
  apply Finset.card_le_card
  intro n hn
  rw [mem_filter, mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans h⟩, hn.2⟩

theorem cnt_le_of_imp {Q Q' : ℕ → Prop} (h : ∀ n, Q n → Q' n) (N : ℕ) :
    cnt Q N ≤ cnt Q' N := by
  unfold cnt
  apply Finset.card_le_card
  intro n hn
  rw [mem_filter] at hn ⊢
  exact ⟨hn.1, h n hn.2⟩

theorem cnt_eq_zero_of_forall_not {Q : ℕ → Prop} (h : ∀ n, ¬ Q n) (N : ℕ) : cnt Q N = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero]
  by_contra hne
  obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  rw [mem_filter] at hn
  exact h n hn.2

theorem cnt_zero (Q : ℕ → Prop) : cnt Q 0 = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero]
  by_contra hne
  obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  rw [mem_filter, mem_Icc] at hn
  have h1 := hn.1.1
  have h2 := hn.1.2
  omega

theorem cnt_or_le (Q Q' : ℕ → Prop) (N : ℕ) :
    cnt (fun n => Q n ∨ Q' n) N ≤ cnt Q N + cnt Q' N := by
  unfold cnt
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro n hn
  have hn : n ∈ Icc 1 N ∧ (Q n ∨ Q' n) :=
    (@Finset.mem_filter ℕ (fun n => Q n ∨ Q' n) (fun _ => Classical.propDecidable _)
      (Icc 1 N) n).1 hn
  rw [mem_union, mem_filter, mem_filter]
  rcases hn.2 with h | h
  · exact Or.inl ⟨hn.1, h⟩
  · exact Or.inr ⟨hn.1, h⟩

/-- An injection of the positive members of `Q` into those of `R` that grows at most by the
factor `C` bounds the counts. -/
theorem cnt_le_of_map {Q R : ℕ → Prop} (f : ℕ → ℕ) (C : ℕ)
    (hf : ∀ n, 0 < n → Q n → 0 < f n ∧ f n ≤ C * n ∧ R (f n))
    (hinj : ∀ a b, 0 < a → 0 < b → Q a → Q b → f a = f b → a = b) (N : ℕ) :
    cnt Q N ≤ cnt R (C * N) := by
  unfold cnt
  apply Finset.card_le_card_of_injOn f
  · intro n hn
    simp only [Finset.mem_coe, mem_filter, mem_Icc] at hn ⊢
    obtain ⟨h0, hC, hR⟩ := hf n hn.1.1 hn.2
    exact ⟨⟨h0, le_trans hC (Nat.mul_le_mul_left C hn.1.2)⟩, hR⟩
  · intro a ha b hb hab
    simp only [Finset.mem_coe, mem_filter, mem_Icc] at ha hb
    exact hinj a b ha.1.1 hb.1.1 ha.2 hb.2 hab

/-- `Q` is dominated by `R`: up to a constant factor and a constant dilation of the range, `Q`
has at most as many positive members as `R`. -/
def Dom (Q R : ℕ → Prop) : Prop := ∃ K C : ℕ, ∀ N, cnt Q N ≤ K * cnt R (C * N)

theorem dom_trans {Q R U : ℕ → Prop} (h1 : Dom Q R) (h2 : Dom R U) : Dom Q U := by
  obtain ⟨K1, C1, h1⟩ := h1
  obtain ⟨K2, C2, h2⟩ := h2
  refine ⟨K1 * K2, C2 * C1, fun N => ?_⟩
  calc cnt Q N ≤ K1 * cnt R (C1 * N) := h1 N
    _ ≤ K1 * (K2 * cnt U (C2 * (C1 * N))) := Nat.mul_le_mul_left K1 (h2 (C1 * N))
    _ = K1 * K2 * cnt U (C2 * C1 * N) := by
        first
          | rw [mul_assoc, mul_assoc]
          | (rw [mul_assoc C2 C1 N]; ring)

theorem dom_refl (R : ℕ → Prop) : Dom R R :=
  ⟨1, 1, fun N => le_of_eq (by rw [Nat.one_mul, Nat.one_mul])⟩

theorem dom_of_imp {Q Q' R : ℕ → Prop} (h : ∀ n, Q n → Q' n) (hd : Dom Q' R) : Dom Q R := by
  obtain ⟨K, C, hd⟩ := hd
  exact ⟨K, C, fun N => le_trans (cnt_le_of_imp h N) (hd N)⟩

theorem dom_of_forall_not {Q R : ℕ → Prop} (h : ∀ n, ¬ Q n) : Dom Q R := by
  refine ⟨0, 0, fun N => ?_⟩
  rw [cnt_eq_zero_of_forall_not h N]
  exact Nat.zero_le _

theorem dom_of_map {Q R : ℕ → Prop} (f : ℕ → ℕ) (C : ℕ)
    (hf : ∀ n, 0 < n → Q n → 0 < f n ∧ f n ≤ C * n ∧ R (f n))
    (hinj : ∀ a b, 0 < a → 0 < b → Q a → Q b → f a = f b → a = b) : Dom Q R := by
  refine ⟨1, C, fun N => ?_⟩
  rw [Nat.one_mul]
  exact cnt_le_of_map f C hf hinj N

theorem dom_or {Q Q' R : ℕ → Prop} (h1 : Dom Q R) (h2 : Dom Q' R) :
    Dom (fun n => Q n ∨ Q' n) R := by
  obtain ⟨K1, C1, h1⟩ := h1
  obtain ⟨K2, C2, h2⟩ := h2
  refine ⟨K1 + K2, C1 + C2, fun N => ?_⟩
  have m1 : cnt R (C1 * N) ≤ cnt R ((C1 + C2) * N) :=
    cnt_mono R (Nat.mul_le_mul_right N (Nat.le_add_right C1 C2))
  have m2 : cnt R (C2 * N) ≤ cnt R ((C1 + C2) * N) :=
    cnt_mono R (Nat.mul_le_mul_right N (Nat.le_add_left C2 C1))
  calc cnt (fun n => Q n ∨ Q' n) N ≤ cnt Q N + cnt Q' N := cnt_or_le Q Q' N
    _ ≤ K1 * cnt R (C1 * N) + K2 * cnt R (C2 * N) := Nat.add_le_add (h1 N) (h2 N)
    _ ≤ K1 * cnt R ((C1 + C2) * N) + K2 * cnt R ((C1 + C2) * N) :=
        Nat.add_le_add (Nat.mul_le_mul_left K1 m1) (Nat.mul_le_mul_left K2 m2)
    _ = (K1 + K2) * cnt R ((C1 + C2) * N) := by ring

/-- A finite union of dominated predicates is dominated. -/
theorem dom_exists_lt {Q : ℕ → ℕ → Prop} {R : ℕ → Prop} (K : ℕ)
    (h : ∀ i, i < K → Dom (Q i) R) : Dom (fun n => ∃ i, i < K ∧ Q i n) R := by
  induction K with
  | zero =>
    refine dom_of_forall_not ?_
    rintro n ⟨i, hi, -⟩
    exact Nat.not_lt_zero i hi
  | succ K ih =>
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h K (Nat.lt_succ_self K)
    refine dom_of_imp ?_ (dom_or h1 h2)
    rintro n ⟨i, hi, hq⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | h'
    · exact Or.inl ⟨i, h', hq⟩
    · rw [h'] at hq
      exact Or.inr hq

/-- A predicate that splits, along a key with finitely many values, into dominated pieces is
dominated. -/
theorem dom_of_cover {Q R : ℕ → Prop} (key : ℕ → ℕ) (K : ℕ) (hkey : ∀ n, Q n → key n < K)
    (h : ∀ n0, Q n0 → Dom (fun n => Q n ∧ key n = key n0) R) : Dom Q R := by
  have hi : ∀ i, i < K → Dom (fun n => Q n ∧ key n = i) R := by
    intro i _
    by_cases hex : ∃ n0, Q n0 ∧ key n0 = i
    · obtain ⟨n0, hq, hk⟩ := hex
      rw [← hk]
      exact h n0 hq
    · exact dom_of_forall_not (fun n hn => hex ⟨n, hn⟩)
  refine dom_of_imp ?_ (dom_exists_lt (Q := fun i n => Q n ∧ key n = i) K hi)
  intro n hn
  exact ⟨key n, hkey n hn, hn, rfl⟩

/-! ## Positive lower density -/

/-- `Q` has positive lower density among the positive integers. -/
def PosLower (Q : ℕ → Prop) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁, η * N ≤ (cnt Q N : ℝ)

/-- Positive lower density passes to a dominating predicate. -/
theorem posLower_of_dom {Q R : ℕ → Prop} (hQ : PosLower Q) (hd : Dom Q R) : PosLower R := by
  obtain ⟨η, hη, N1, hQ⟩ := hQ
  obtain ⟨K, C, hd⟩ := hd
  have hpos : 0 < cnt Q (N1 + 1) := by
    have h1 := hQ (N1 + 1) (Nat.le_succ N1)
    have h2 : (0 : ℝ) < η * ((N1 + 1 : ℕ) : ℝ) := mul_pos hη (by positivity)
    have h3 : (0 : ℝ) < (cnt Q (N1 + 1) : ℝ) := lt_of_lt_of_le h2 h1
    exact_mod_cast h3
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · have h1 := hd (N1 + 1)
      rw [h0, Nat.zero_mul] at h1
      omega
    · exact h0
  have hC : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h0 | h0
    · have h1 := hd (N1 + 1)
      rw [h0, Nat.zero_mul, cnt_zero, Nat.mul_zero] at h1
      omega
    · exact h0
  have hCr : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC
  have hKr : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hden : (0 : ℝ) < 2 * (C : ℝ) * (K : ℝ) := mul_pos (mul_pos two_pos hCr) hKr
  refine ⟨η / (2 * (C : ℝ) * (K : ℝ)), div_pos hη hden, C * (N1 + 1), fun N hN => ?_⟩
  have hq : N1 + 1 ≤ N / C := by
    first
      | exact (Nat.le_div_iff_mul_le hC).2 (by rw [Nat.mul_comm]; exact hN)
      | (have h9 := Nat.div_le_div_right (c := C) hN
         rw [Nat.mul_div_cancel_left _ hC] at h9
         exact h9)
  have hqpos : 0 < N / C := lt_of_lt_of_le (Nat.succ_pos N1) hq
  have h1 := hQ (N / C) (le_trans (Nat.le_succ N1) hq)
  have h2 := hd (N / C)
  have h3 : cnt R (C * (N / C)) ≤ cnt R N := cnt_mono R (Nat.mul_div_le N C)
  have h4 : N ≤ 2 * (C * (N / C)) := by
    have e1 := Nat.div_add_mod N C
    have e2 := Nat.mod_lt N hC
    have e3 : C ≤ C * (N / C) := by
      first
        | exact Nat.le_mul_of_pos_right C hqpos
        | nlinarith [Nat.zero_le C, hqpos]
    omega
  have a2 : (cnt Q (N / C) : ℝ) ≤ (K : ℝ) * (cnt R N : ℝ) := by
    have h5 : cnt Q (N / C) ≤ K * cnt R N := le_trans h2 (Nat.mul_le_mul_left K h3)
    exact_mod_cast h5
  have a4 : (N : ℝ) ≤ 2 * ((C : ℝ) * ((N / C : ℕ) : ℝ)) := by exact_mod_cast h4
  have b : η * ((N / C : ℕ) : ℝ) ≤ (K : ℝ) * (cnt R N : ℝ) := le_trans h1 a2
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  calc η * (N : ℝ) ≤ η * (2 * ((C : ℝ) * ((N / C : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left a4 hη.le
    _ = 2 * (C : ℝ) * (η * ((N / C : ℕ) : ℝ)) := by ring
    _ ≤ 2 * (C : ℝ) * ((K : ℝ) * (cnt R N : ℝ)) :=
        mul_le_mul_of_nonneg_left b (by positivity)
    _ = (cnt R N : ℝ) * (2 * (C : ℝ) * (K : ℝ)) := by ring

/-! ## Residue classes -/

/-- Membership in the class of `b` modulo `m` together with `P`. -/
abbrev Cls (P : ℕ → Prop) (m b : ℕ) (n : ℕ) : Prop := n % m = b % m ∧ P n

theorem classCount_eq_cnt (P : ℕ → Prop) (m b N : ℕ) :
    SampledClass.classCount P m b N = cnt (Cls P m b) N := by
  unfold SampledClass.classCount cnt
  refine congrArg Finset.card ?_
  ext n
  simp only [mem_filter, Cls]

theorem posLower_cls_iff (P : ℕ → Prop) (m b : ℕ) :
    PosLower (Cls P m b) ↔ ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (SampledClass.classCount P m b N : ℝ) := by
  unfold PosLower
  simp only [classCount_eq_cnt]

variable {P : ℕ → Prop}

/-! ## Predicates closed under shortcut preimages -/

theorem backward_iterate (hP : ∀ n, P (shortcutStep n) → P n) (k : ℕ) :
    ∀ n, P (shortcutStep^[k] n) → P n := by
  induction k with
  | zero =>
    intro n h
    exact h
  | succ k ih =>
    intro n h
    rw [Function.iterate_succ_apply] at h
    exact hP n (ih _ h)

theorem backward_two_pow_mul (hP : ∀ n, P (shortcutStep n) → P n) (e n : ℕ) (h : P n) :
    P (2 ^ e * n) := by
  apply backward_iterate hP e
  rw [shortcutIterate_two_pow_mul]
  exact h

theorem backward_of_two_mul_eq (hP : ∀ n, P (shortcutStep n) → P n) {a b : ℕ}
    (h : 2 * b = 3 * a + 1) (hb : P b) : P a := by
  have hs : shortcutStep a = b := shortcutStep_eq_iff.mpr (Or.inr ⟨by omega, by omega⟩)
  apply hP a
  rw [hs]
  exact hb

/-- For `P` closed under shortcut preimages and any target `R`, the classes modulo `3^M d`
whose `P`-members are dominated by `R` form a transported family. -/
theorem domClass_transport (hP : ∀ n, P (shortcutStep n) → P n) (R : ℕ → Prop) (d : ℕ) :
    MonksProgressions.Transport d (fun M c => Dom (Cls P (3 ^ M * d) c) R) := by
  refine ⟨fun M c e c' h hc => ?_, fun M c c1 h hc => ?_⟩
  · have h' : Dom (Cls P (3 ^ M * d) c) R := h
    show Dom (Cls P (3 ^ M * d) c') R
    refine dom_trans (dom_of_map (fun n => 2 ^ e * n) (2 ^ e) ?_ ?_) h'
    · intro n hn hq
      have hq1 : n ≡ c' [MOD 3 ^ M * d] := hq.1
      have h1 : 2 ^ e * n ≡ c [MOD 3 ^ M * d] := (hq1.mul_left (2 ^ e)).trans hc
      exact ⟨Nat.mul_pos (by positivity) hn, le_refl _,
        And.intro h1 (backward_two_pow_mul hP e n hq.2)⟩
    · intro x y _ _ _ _ hxy
      exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ e by positivity) hxy
  · have h' : Dom (Cls P (3 ^ M * d) c) R := h
    show Dom (Cls P (3 ^ (M + 1) * d) c1) R
    refine dom_trans (dom_of_map (fun z => (2 * z - 1) / 3) 1 ?_ ?_) h'
    · intro z hz hq
      have hq1 : z ≡ c1 [MOD 3 ^ (M + 1) * d] := hq.1
      obtain ⟨hy, hyc⟩ := MonksProgressions.odd_pred_modEq hc hq1
      have h0 : 0 < (2 * z - 1) / 3 := by omega
      have h1 : (2 * z - 1) / 3 ≤ 1 * z := by omega
      exact ⟨h0, h1, And.intro hyc (backward_of_two_mul_eq hP hy hq.2)⟩
    · intro x y _ _ hqx hqy hxy
      have hx1 : x ≡ c1 [MOD 3 ^ (M + 1) * d] := hqx.1
      have hy1 : y ≡ c1 [MOD 3 ^ (M + 1) * d] := hqy.1
      have hx := (MonksProgressions.odd_pred_modEq hc hx1).1
      have hy := (MonksProgressions.odd_pred_modEq hc hy1).1
      have hxy' : (2 * x - 1) / 3 = (2 * y - 1) / 3 := hxy
      omega

/-- If one class modulo `3^M d`, `d` prime to `6`, is dominated by `R`, the class of `1` modulo
some power of `3` is. -/
theorem dom_unit_class (hP : ∀ n, P (shortcutStep n) → P n) {d : ℕ} (hd2 : d % 2 = 1)
    (hd3 : d % 3 ≠ 0) {R : ℕ → Prop} {M0 c0 : ℕ} (h0 : Dom (Cls P (3 ^ M0 * d) c0) R) :
    ∃ g, Dom (Cls P (3 ^ (g + 1)) 1) R := by
  obtain ⟨g, hg⟩ := MonksProgressions.transport_level (domClass_transport hP R d) hd2 hd3
    (M0 := M0) (c0 := c0) h0
  refine ⟨g, ?_⟩
  have hdpos : 0 < d := by omega
  have h3d : Nat.Coprime 3 d := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  have stage1 : ∀ v, v % 3 ≠ 0 → Dom (fun n => n ≡ v [MOD 3 ^ (g + 1) * d] ∧ P n) R := by
    intro v hv
    obtain ⟨M, hM⟩ := hg v hv
    refine dom_of_cover (fun n => n % (3 ^ M * d)) (3 ^ M * d) ?_ ?_
    · intro n _
      exact Nat.mod_lt _ (Nat.mul_pos (by positivity) hdpos)
    · intro n0 hn0
      have hS : Dom (Cls P (3 ^ M * d) n0) R := hM n0 hn0.1
      refine dom_of_imp ?_ hS
      intro n hn
      exact And.intro hn.2 hn.1.2
  refine dom_of_cover (fun n => n % d) d (fun n _ => Nat.mod_lt _ hdpos) ?_
  intro n0 hn0
  have h1 : n0 ≡ 1 [MOD 3 ^ (g + 1)] := hn0.1
  have h2 : n0 ≡ 1 [MOD 3] := h1.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero g))
  have h2' : n0 % 3 = 1 % 3 := h2
  have h3 : n0 % 3 ≠ 0 := by omega
  refine dom_of_imp ?_ (stage1 n0 h3)
  intro n hn
  have ha1 : n ≡ 1 [MOD 3 ^ (g + 1)] := hn.1.1
  have ha : n ≡ n0 [MOD 3 ^ (g + 1)] := ha1.trans h1.symm
  have hb : n ≡ n0 [MOD d] := hn.2
  exact And.intro
    ((Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.pow_left (g + 1) h3d)).1 ⟨ha, hb⟩) hn.1.2

/-- The members of a class modulo `D` are dominated by those of the progression `A + 2^a u ℕ`
when `a` shortcut steps carry `A + 2^a u m` to `c0 + D m`. -/
theorem dom_progression_aux (hP : ∀ n, P (shortcutStep n) → P n) (A a u c0 D e : ℕ)
    (hu : 0 < u) (hDpos : 0 < D)
    (hstep : ∀ m, shortcutStep^[a] (A + 2 ^ a * u * m) = c0 + D * m)
    (he1 : 2 ^ e ≡ 1 [MOD D]) (he2 : c0 < 2 ^ e) :
    Dom (Cls P D c0) (Cls P (2 ^ a * u) A) := by
  have hkey : ∀ z, 0 < z → z ≡ c0 [MOD D] →
      2 ^ e * z = c0 + D * ((2 ^ e * z - c0) / D) := by
    intro z hz hzc
    have hmod : c0 ≡ 2 ^ e * z [MOD D] := by
      have h1 := he1.mul_right z
      rw [one_mul] at h1
      exact (h1.trans hzc).symm
    have hle : c0 ≤ 2 ^ e * z := by
      have h1 := Nat.mul_le_mul_left (2 ^ e) (show 1 ≤ z from hz)
      rw [Nat.mul_one] at h1
      exact le_trans (le_of_lt he2) h1
    have hdvd := (Nat.modEq_iff_dvd' hle).1 hmod
    have h2 := Nat.mul_div_cancel' hdvd
    omega
  refine dom_of_map (fun z => A + 2 ^ a * u * ((2 ^ e * z - c0) / D))
    (A + 2 ^ a * u * 2 ^ e) ?_ ?_
  · intro z hz hq
    have hk := hkey z hz hq.1
    show 0 < A + 2 ^ a * u * ((2 ^ e * z - c0) / D) ∧
      A + 2 ^ a * u * ((2 ^ e * z - c0) / D) ≤ (A + 2 ^ a * u * 2 ^ e) * z ∧
      Cls P (2 ^ a * u) A (A + 2 ^ a * u * ((2 ^ e * z - c0) / D))
    generalize (2 ^ e * z - c0) / D = m at hk ⊢
    have hy := hstep m
    rw [← hk] at hy
    have hPz : P (A + 2 ^ a * u * m) := by
      apply backward_iterate hP a
      rw [hy]
      exact backward_two_pow_mul hP e z hq.2
    have hm : m ≤ 2 ^ e * z := by
      have h1 : m ≤ D * m := by
        first
          | exact Nat.le_mul_of_pos_left m hDpos
          | nlinarith [Nat.zero_le m, hDpos]
      omega
    have hpos : 0 < A + 2 ^ a * u * m := by
      by_contra h0
      have h00 : A + 2 ^ a * u * m = 0 := by omega
      rw [h00, shortcutIterate_zero] at hy
      have h01 : 0 < 2 ^ e * z := Nat.mul_pos (by positivity) hz
      omega
    refine ⟨hpos, ?_, And.intro (Nat.add_mul_mod_self_left A (2 ^ a * u) m) hPz⟩
    have hA : A ≤ A * z := by
      first
        | exact Nat.le_mul_of_pos_right A hz
        | nlinarith [Nat.zero_le A, hz]
    calc A + 2 ^ a * u * m ≤ A * z + 2 ^ a * u * (2 ^ e * z) :=
          Nat.add_le_add hA (Nat.mul_le_mul_left (2 ^ a * u) hm)
      _ = (A + 2 ^ a * u * 2 ^ e) * z := by ring
  · intro x y hx hy hqx hqy hxy
    have hkx := hkey x hx hqx.1
    have hky := hkey y hy hqy.1
    have h1 : 2 ^ a * u * ((2 ^ e * x - c0) / D) = 2 ^ a * u * ((2 ^ e * y - c0) / D) :=
      Nat.add_left_cancel hxy
    have h2 : (2 ^ e * x - c0) / D = (2 ^ e * y - c0) / D :=
      Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hu) h1
    rw [h2] at hkx
    exact Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ e by positivity) (hkx.trans hky.symm)

/-! ## Every arithmetic progression -/

/-- **Lower density in every progression.** A predicate closed under shortcut preimages with
positive lower density in the class of `1` modulo every power of `3` has positive lower density
in every residue class `A (mod B)`, `B ≥ 1`. -/
theorem posLower_progression (hP : ∀ n, P (shortcutStep n) → P n)
    (hunit : ∀ j, 1 ≤ j → PosLower (Cls P (3 ^ j) 1)) (A B : ℕ) (hB : 0 < B) :
    PosLower (Cls P B A) := by
  obtain ⟨a, B1, hB1, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB.ne' 2 (by norm_num)
  have hB1' : B1 ≠ 0 := by
    rintro rfl
    exact hB1 (dvd_zero 2)
  obtain ⟨b, d, hd, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB1' 3 (by norm_num)
  have hd2 : d % 2 = 1 := by
    by_contra hne
    exact hB1 (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _)
  have hd3 : d % 3 ≠ 0 := fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
  have hDpos := MonksProgressions.modulus_pos hd2 (shortcutOddCount a A + b)
  obtain ⟨e, he1, he2⟩ := MonksProgressions.exists_two_pow_modEq_one_gt
    (MonksProgressions.coprime_two hd2 (shortcutOddCount a A + b)) hDpos (shortcutStep^[a] A)
  have h0 : Dom (Cls P (3 ^ (shortcutOddCount a A + b) * d) (shortcutStep^[a] A))
      (Cls P (2 ^ a * (3 ^ b * d)) A) := by
    refine dom_progression_aux hP A a (3 ^ b * d) _ _ e
      (Nat.mul_pos (by positivity) (by omega)) hDpos ?_ he1 he2
    intro m
    rw [show A + 2 ^ a * (3 ^ b * d) * m = A + 2 ^ a * (3 ^ b * d * m) by ring,
      shortcutIterate_add_two_pow_mul]
    ring
  obtain ⟨g, hg⟩ := dom_unit_class hP hd2 hd3 h0
  exact posLower_of_dom (hunit (g + 1) (Nat.succ_le_succ (Nat.zero_le g))) hg

/-- **General class transfer.** Positive lower density of a step-invariant predicate holds
inside every residue class `A (mod B)`, `B ≥ 1`. This extends `SampledClass.class_lower_density`
(unit classes modulo `3^j`) and `SampledClass.dyadic_class_lower_density` (classes modulo `2^k`)
to all moduli and all classes. -/
theorem invariant_progression_lower_density {P : ℕ → Prop}
    (hstep : ∀ x, P (collatzStep x) ↔ P x) {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ}
    (h : ∀ N ≥ N₀, δ ≤ positiveStartsFraction P N) (B A : ℕ) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁, η * N ≤ (SampledClass.classCount P B A N : ℝ) := by
  have hP : ∀ n, P (shortcutStep n) → P n := by
    intro n
    have h1 := SampledClass.invariant_shortcutIterate hstep 1 n
    rw [Function.iterate_one] at h1
    exact h1.1
  refine (posLower_cls_iff P B A).1 (posLower_progression hP ?_ A B hB)
  intro j hj
  obtain ⟨η, hη, N₁, h1⟩ := SampledClass.class_lower_density
    (SampledClass.double_iff_of_step hstep)
    (fun u _ hu _ hPu => SampledClass.lift_of_step hstep u hu hPu) hδ h j hj
  exact (posLower_cls_iff P (3 ^ j) 1).2 ⟨η, hη, N₁, h1 1 (by norm_num)⟩

/-- One start that does not reach `1` forces positive lower density of such starts in every
residue class `A (mod B)`, `B ≥ 1`. -/
theorem bad_progression_lower_density {n₀ : ℕ} (hn₀ : 0 < n₀) (hbad : ¬ReachesOne n₀)
    (B A : ℕ) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (SampledClass.classCount (fun n => ¬ReachesOne n) B A N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ :=
    badStartFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn₀ hbad
  exact invariant_progression_lower_density (P := fun n => ¬ReachesOne n)
    (fun x => not_congr (reachesOne_iff_iterate 1 x)) hδ h B A hB

/-- The basin of `1` has positive lower density in every residue class `A (mod B)`, `B ≥ 1`. -/
theorem basin_progression_lower_density (B A : ℕ) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (SampledClass.classCount ReachesOne B A N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := BasinOneMass.basinOne_lower_density
  exact invariant_progression_lower_density (fun x => reachesOne_iff_iterate 1 x) hδ h B A hB

/-! ## Predecessor sets -/

/-- The predecessor set of a target is closed under shortcut preimages. -/
theorem reachesTarget_backward (a : ℕ) :
    ∀ n, reachesTarget a (shortcutStep n) → reachesTarget a n := by
  intro n h
  obtain ⟨j, hj⟩ := h
  obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate 1 n
  rw [Function.iterate_one] at hi
  show ∃ i, collatzStep^[i] n = a
  refine ⟨j + i, ?_⟩
  rw [Function.iterate_add_apply, hi]
  exact hj

/-- For an odd target `m`, doubling does not change membership in the predecessor set. -/
theorem reachesTarget_double_iff {m : ℕ} (hm : m % 2 = 1) (n : ℕ) :
    reachesTarget m (2 * n) ↔ reachesTarget m n := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h
    cases i with
    | zero =>
      have h0 : 2 * n = m := hi
      omega
    | succ i =>
      rw [Function.iterate_succ_apply, OddUnitBridge.ordinary_double] at hi
      show ∃ i, collatzStep^[i] n = m
      exact ⟨i, hi⟩
  · intro h
    obtain ⟨i, hi⟩ := h
    show ∃ i, collatzStep^[i] (2 * n) = m
    refine ⟨i + 1, ?_⟩
    rw [Function.iterate_succ_apply, OddUnitBridge.ordinary_double]
    exact hi

/-- For a target `m` prime to `3`, an odd multiple `u` of `3` in the predecessor set has
`4 u + 1` in it. -/
theorem reachesTarget_lift {m : ℕ} (hm : m % 3 ≠ 0) (u : ℕ) (hu : Odd u) (h3 : 3 ∣ u)
    (h : reachesTarget m u) : reachesTarget m (4 * u + 1) := by
  have hne : ¬Even u := Nat.not_even_iff_odd.mpr hu
  obtain ⟨i, hi⟩ := h
  cases i with
  | zero =>
    have h0 : u = m := hi
    omega
  | succ i =>
    rw [Function.iterate_succ_apply] at hi
    show ∃ i, collatzStep^[i] (4 * u + 1) = m
    refine ⟨i + 3, ?_⟩
    rw [Function.iterate_add_apply, OddUnitBridge.ordinary_three_four_mul_add_one u hne]
    exact hi

/-- **Predecessors in every progression.** For every positive target `a` prime to `3`, the
starts whose orbit meets `a` have positive lower density in every residue class `A (mod B)`,
`B ≥ 1`. The ledger's predecessor bound is the case `B = 1`. -/
theorem predecessor_progression_lower_density (a : ℕ) (ha : 0 < a) (h3 : ¬3 ∣ a)
    (B A : ℕ) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (SampledClass.classCount (reachesTarget a) B A N : ℝ) := by
  -- an odd start `m = 1 + 6 v`, prime to `3`, whose orbit meets `a`
  obtain ⟨v, i, hvi⟩ := MonksProgressions.exists_iterate_eq_in_progression (x := a)
    (by omega) 1 6 (by norm_num)
  obtain ⟨k, hk⟩ := exists_collatzIterate_eq_shortcutIterate i (1 + 6 * v)
  have hma : collatzStep^[k] (1 + 6 * v) = a := hk.trans hvi
  have hsub : ∀ n, reachesTarget (1 + 6 * v) n → reachesTarget a n := by
    intro n hn
    obtain ⟨j, hj⟩ := hn
    show ∃ i, collatzStep^[i] n = a
    refine ⟨k + j, ?_⟩
    rw [Function.iterate_add_apply, hj]
    exact hma
  obtain ⟨δ, hδ, N₀, h⟩ :=
    positiveUnitPredecessorMass_fromMazur (1 + 6 * v) (by omega) (by omega)
  have hunit : ∀ j, 1 ≤ j → PosLower (Cls (reachesTarget (1 + 6 * v)) (3 ^ j) 1) := by
    intro j hj
    obtain ⟨η, hη, N₁, h1⟩ := SampledClass.class_lower_density
      (P := reachesTarget (1 + 6 * v))
      (reachesTarget_double_iff (m := 1 + 6 * v) (by omega))
      (fun u _ hu h3u hPu => reachesTarget_lift (m := 1 + 6 * v) (by omega) u hu h3u hPu) hδ
      (fun N hN => (h N hN : δ ≤ positiveStartsFraction (reachesTarget (1 + 6 * v)) N)) j hj
    exact (posLower_cls_iff _ (3 ^ j) 1).2 ⟨η, hη, N₁, h1 1 (by norm_num)⟩
  have hlow : PosLower (Cls (reachesTarget (1 + 6 * v)) B A) :=
    posLower_progression (reachesTarget_backward (1 + 6 * v)) hunit A B hB
  have hdom : Dom (Cls (reachesTarget (1 + 6 * v)) B A) (Cls (reachesTarget a) B A) :=
    dom_of_imp (fun n hn => And.intro hn.1 (hsub n hn.2)) (dom_refl _)
  exact (posLower_cls_iff _ B A).1 (posLower_of_dom hlow hdom)

/-- **Sampled-progression criterion.** Cofinal density-one convergence on one residue class
`A (mod B)`, for any modulus `B ≥ 1`, is equivalent to the official statement. -/
theorem progression_class_iff_collatz (B A : ℕ) (hB : 0 < B) :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (SampledClass.classCount (fun n => ¬ReachesOne n) B A N : ℝ) < ε * N) ↔
    ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 := by
  constructor
  · intro hsmall n hn
    by_contra hbad
    obtain ⟨η, hη, N₁, h⟩ := bad_progression_lower_density hn hbad B A hB
    obtain ⟨N, hN, hlt⟩ := hsmall η hη N₁
    exact absurd (h N hN) (not_le.mpr hlt)
  · intro hall ε hε N₀
    refine ⟨N₀ + 1, by omega, ?_⟩
    have h0 : SampledClass.classCount (fun n => ¬ReachesOne n) B A (N₀ + 1) = 0 :=
      SampledClass.classCount_eq_zero_of_forall_not (P := fun n => ¬ReachesOne n)
        (fun n hn hP => hP (hall n hn))
    rw [h0]
    have hpos : (0 : ℝ) < ε * ((N₀ + 1 : ℕ) : ℝ) := by positivity
    simpa using hpos

end CollatzConjecture.ProgressionDensity
