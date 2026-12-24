import Collatz.Community.Ledger.MergingTheorem

/-!
# The merging theorem for `3x - 1`

`minusStep` is the shortcut map of `3x - 1`: `x / 2` for even `x`, `(3x - 1) / 2` for odd `x`.
If `a + b = 2 ^ k * n`, the first `k` steps of `3x - 1` from `a` and of `3x + 1` from `b` have equal
parities, and the two endpoints add up to `3 ^ odds k b * n` (`reflect`). So a residue class on which
`x` and `x + u` merge under `3x + 1` reflects to one on which they merge under `3x - 1`.

* `minus_merging_theorem`: for every gap `u`, the `3x - 1` orbits of `x` and `x + u` coincide from
  some common time on, for all `x` outside a set of natural density zero.
* `minus_label_agree`: a set invariant under `3x - 1` almost never separates `x` from `x + u`.
* `merging_is_not_enough`: nevertheless the set of starts reaching `1` is invariant under `3x - 1`,
  contains `1` and misses `5`. So merging of neighbours for almost all starts does not by itself
  leave a single class.
-/

namespace MinusMergingTheorem

open CollatzConjecture AdjacentMergeFraction MergingTheorem NeighbourSlopeWalk

/-- Shortcut step of `3x - 1`. -/
def minusStep (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x - 1) / 2

/-- The `3x - 1` orbits of `x` and `x + d` coincide at some common time. -/
def MinusMerges (d x : ℕ) : Prop := ∃ k, minusStep^[k] x = minusStep^[k] (x + d)

/-- **Reflection.** -/
theorem reflect (k : ℕ) : ∀ a b n, a + b = 2 ^ k * n →
    minusStep^[k] a + shortcutStep^[k] b = 3 ^ odds k b * n := by
  induction k with
  | zero => intro a b n h; simpa [odds] using h
  | succ k ih =>
    intro a b n h
    have h' : a + b = 2 * (2 ^ k * n) := by rw [h]; ring
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, odds_succ']
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · have ha : a % 2 = 0 := by omega
      have e1 : minusStep a = a / 2 := by simp [minusStep, ha]
      have e2 : shortcutStep b = b / 2 := by unfold shortcutStep; split_ifs with c <;> first | rfl | (exfalso; revert c; simp only [Nat.even_iff, Nat.odd_iff]; omega)
      rw [ih (minusStep a) (shortcutStep b) n (by rw [e1, e2]; omega), hb, zero_add]
    · have ha : a % 2 = 1 := by omega
      have e1 : minusStep a = (3 * a - 1) / 2 := by simp [minusStep, ha]
      have e2 : shortcutStep b = (3 * b + 1) / 2 := by unfold shortcutStep; split_ifs with c <;> first | rfl | (exfalso; revert c; simp only [Nat.even_iff, Nat.odd_iff]; omega)
      have h3 : 2 ^ k * (3 * n) = 3 * (2 ^ k * n) := by ring
      rw [ih (minusStep a) (shortcutStep b) (3 * n) (by rw [e1, e2, h3]; omega), hb, pow_add]
      ring

theorem state_zero_key {u k r : ℕ} (h : state u k r = (0, 0)) :
    odds k r = odds k (r + u) ∧ shortcutStep^[k] r = shortcutStep^[k] (r + u) := by
  unfold state stt nrm at h
  split_ifs at h with h1 h2 h2
  · have e : odds k r = odds k (r + u) := by omega
    refine ⟨e, ?_⟩
    have := (Prod.mk.inj h).2
    rw [h2, pow_zero, one_mul, abs_eq_zero] at this
    omega
  · exact absurd (Prod.mk.inj h).1 h2
  · omega
  · exact absurd (Prod.mk.inj h).1 h2

/-- The reflected class of `r`. -/
def refl (u k r : ℕ) : ℕ := (2 ^ k - 1) * (r + u) % 2 ^ k

theorem refl_dvd (u k r : ℕ) : 2 ^ k ∣ refl u k r + (r + u) := by
  have e : (2 ^ k - 1) * (r + u) + (r + u) = 2 ^ k * (r + u) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le this
    rw [hm]; simp; ring
  apply Nat.dvd_of_mod_eq_zero
  rw [refl, Nat.mod_add_mod, e, Nat.mul_mod_right]

theorem refl_injOn (u k : ℕ) : Set.InjOn (refl u k) (Set.Iio (2 ^ k)) := by
  intro r hr s hs h
  have h1 := refl_dvd u k r
  have h2 := refl_dvd u k s
  rw [h] at h1
  have e : r ≡ s [MOD 2 ^ k] := by
    have : refl u k s + (r + u) ≡ refl u k s + (s + u) [MOD 2 ^ k] :=
      ((Nat.modEq_zero_iff_dvd).2 h1).trans ((Nat.modEq_zero_iff_dvd).2 h2).symm
    exact Nat.ModEq.add_right_cancel' u (Nat.ModEq.add_left_cancel' _ this)
  exact Nat.ModEq.eq_of_lt_of_lt e hr hs

/-- A class that merges for `3x + 1` reflects to a class that merges for `3x - 1`. -/
theorem refl_merges {u k r : ℕ} (h : state u k r = (0, 0)) (n : ℕ) :
    MinusMerges u (2 ^ k * n + refl u k r) := by
  obtain ⟨q, hq⟩ := refl_dvd u k r
  obtain ⟨h1, h2⟩ := state_zero_key h
  refine ⟨k, ?_⟩
  have e1 := reflect k (2 ^ k * n + refl u k r) (r + u) (n + q) (by rw [mul_add, ← hq]; ring)
  have e2 := reflect k (2 ^ k * n + refl u k r + u) r (n + q) (by rw [mul_add, ← hq]; ring)
  rw [← h1, ← h2] at e1
  omega

open Classical in
/-- **Merging theorem for `3x - 1`.** -/
theorem minus_merging_theorem (u : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N, N0 ≤ N →
    (((Finset.range N).filter fun x => ¬ MinusMerges u x).card : ℝ) ≤ ε * N := by
  obtain ⟨k, hk⟩ : ∃ k, pr k (0, (u : ℤ)) < ε / 2 := by
    have := lim_tendsto (0, (u : ℤ))
    rw [lim_eq_zero] at this
    exact (this.eventually (gt_mem_nhds (half_pos hε))).exists
  set R := (Finset.range (2 ^ k)).filter fun r => state u k r = (0, 0)
  have hR : (1 - ε / 2) * 2 ^ k ≤ (R.card : ℝ) := by
    have h1 := sum_state u k 0
    rw [zero_add] at h1
    have h2 : ∑ r ∈ Finset.range (2 ^ k), pr 0 (state u k r) =
        (((Finset.range (2 ^ k)).filter fun r => ¬ state u k r = (0, 0)).card : ℝ) := by
      rw [Finset.card_filter]; push_cast
      exact Finset.sum_congr rfl fun r _ => by unfold pr; split_ifs <;> simp_all
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ k))
      fun r => state u k r = (0, 0)
    rw [Finset.card_range] at h3
    have h4 : (R.card : ℝ) +
        ((Finset.range (2 ^ k)).filter fun r => ¬ state u k r = (0, 0)).card = 2 ^ k := by
      exact_mod_cast h3
    have p : (0 : ℝ) < 2 ^ k := by positivity
    rw [h2] at h1
    nlinarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * 2 ^ k / ε)
  refine ⟨N0, fun N hN => ?_⟩
  have c := card_ge (MinusMerges u) (2 ^ k) (R.image (refl u k))
    (fun s hs => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hs
      exact Nat.mod_lt _ (by positivity))
    (fun s hs n => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hs
      exact refl_merges (Finset.mem_filter.mp hr).2 n) N
  rw [Finset.card_image_of_injOn ((refl_injOn u k).mono fun r hr =>
    Finset.mem_range.mp (Finset.mem_filter.mp hr).1)] at c
  have s := Finset.card_filter_add_card_filter_not (s := Finset.range N) (MinusMerges u)
  rw [Finset.card_range] at s
  have d : N < 2 ^ k * (N / 2 ^ k + 1) := Nat.lt_mul_div_succ N (by positivity)
  have c' : (R.card : ℝ) * (N / 2 ^ k : ℕ) ≤ ((Finset.range N).filter (MinusMerges u)).card := by
    exact_mod_cast c
  have s' : (((Finset.range N).filter (MinusMerges u)).card : ℝ) +
      ((Finset.range N).filter fun x => ¬ MinusMerges u x).card = N := by exact_mod_cast s
  have d' : (N : ℝ) < 2 ^ k * ((N / 2 ^ k : ℕ) + 1) := by exact_mod_cast d
  have q : (2 : ℝ) ^ k * (N / 2 ^ k : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N (2 ^ k)
  have e : 2 * 2 ^ k < ε * N := by
    have : (N0 : ℝ) ≤ N := by exact_mod_cast hN
    have := hN0.trans_le this
    rwa [div_lt_iff₀ hε, mul_comm (N : ℝ)] at this
  have m := mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg (α := ℝ) (N / 2 ^ k))
  have m2 := mul_le_mul_of_nonneg_left q (half_pos hε).le
  nlinarith

theorem MinusMerges.label {d x : ℕ} (h : MinusMerges d x) {P : ℕ → Prop}
    (hP : ∀ m, P m ↔ P (minusStep m)) : P x ↔ P (x + d) := by
  obtain ⟨k, hk⟩ := h
  have it : ∀ k m, P m ↔ P (minusStep^[k] m) := by
    intro k
    induction k with
    | zero => exact fun m => Iff.rfl
    | succ k ih => intro m; rw [Function.iterate_succ_apply]; exact (hP m).trans (ih _)
  rw [it k x, hk, ← it k (x + d)]

open Classical in
/-- A set invariant under `3x - 1` almost never separates `x` from `x + u`. -/
theorem minus_label_agree (P : ℕ → Prop) (hP : ∀ m, P m ↔ P (minusStep m)) (u : ℕ) (ε : ℝ)
    (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      (((Finset.range N).filter fun x => ¬ (P x ↔ P (x + u))).card : ℝ) ≤ ε * N := by
  obtain ⟨N0, h⟩ := minus_merging_theorem u ε hε
  refine ⟨N0, fun N hN => le_trans ?_ (h N hN)⟩
  exact_mod_cast Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, fun m => hx.2 (m.label hP)⟩

/-- `x` reaches `1` under `3x - 1`. -/
def MinusReachesOne (x : ℕ) : Prop := ∃ k, minusStep^[k] x = 1

theorem minusReachesOne_step (m : ℕ) : MinusReachesOne m ↔ MinusReachesOne (minusStep m) := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hk]
    decide
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩

theorem not_minusReachesOne_five : ¬ MinusReachesOne 5 := by
  rintro ⟨k, hk⟩
  have : ∀ k, minusStep^[k] 5 = 5 ∨ minusStep^[k] 5 = 7 ∨ minusStep^[k] 5 = 10 := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h] <;> decide
  have := this k
  omega

open Classical in
/-- For `3x - 1` neighbours almost always share their fate, yet there are at least two classes. -/
theorem merging_is_not_enough : ∃ P : ℕ → Prop,
    (∀ m, P m ↔ P (minusStep m)) ∧ P 1 ∧ ¬ P 5 ∧
    ∀ (u : ℕ) (ε : ℝ), 0 < ε → ∃ N0 : ℕ, ∀ N, N0 ≤ N →
      (((Finset.range N).filter fun x => ¬ (P x ↔ P (x + u))).card : ℝ) ≤ ε * N :=
  ⟨MinusReachesOne, minusReachesOne_step, ⟨0, rfl⟩, not_minusReachesOne_five,
    minus_label_agree _ minusReachesOne_step⟩

end MinusMergingTheorem

#print axioms MinusMergingTheorem.minus_merging_theorem
#print axioms MinusMergingTheorem.merging_is_not_enough
