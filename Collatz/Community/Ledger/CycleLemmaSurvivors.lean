import Mathlib

/-!
# Cycle lemma for surviving words: `C(t, o) ≤ t · W_{t,o}` when `3^o > 2^t`
(n-5af14a6dbc §1, n-d81ff1b6f2)

A binary word of length `t` with `o` ones is its set of one-positions `S ⊆ [0, t)`,
`|S| = o`. `pc R j` = number of ones among the first `j` letters. `R` survives if
`2^j < 3^(pc R j)` for every prefix `1 ≤ j ≤ t`. `W t o` = number of surviving words.

* `rot t S s`: the cyclic rotation `i ↦ (i + s) mod t`; `card_rot`, `rot_rot` (inverse).
* `exists_good_rot`: if `3^o > 2^t`, rotating to start after the *last* minimiser of the
  height `φ(n) = o_n log 3 - n log 2` over `[0, t)` gives a surviving word.
* `cycle_lemma`: `Nat.choose t o ≤ t * W t o`.
-/

namespace CollatzConjecture.CycleLemmaSurvivors

open Finset

/-- Periodic indicator of the one-positions. -/
def g (t : ℕ) (S : Finset ℕ) (i : ℕ) : ℕ := if i % t ∈ S then 1 else 0

/-- Periodic prefix count. -/
def O (t : ℕ) (S : Finset ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, g t S i

/-- Ones among the first `j` letters. -/
def pc (R : Finset ℕ) (j : ℕ) : ℕ := ∑ i ∈ range j, if i ∈ R then 1 else 0

/-- All prefix heights exceed one: `3^(o_j) > 2^j` for `1 ≤ j ≤ t`. -/
def Survive (t : ℕ) (R : Finset ℕ) : Prop := ∀ j ∈ Finset.Icc 1 t, 2 ^ j < 3 ^ pc R j

instance (t : ℕ) : DecidablePred (Survive t) := fun R => by unfold Survive; infer_instance

/-- Cyclic rotation by `s`. -/
def rot (t : ℕ) (S : Finset ℕ) (s : ℕ) : Finset ℕ := (range t).filter (fun i => (i + s) % t ∈ S)

def Wset (t o : ℕ) : Finset (Finset ℕ) := ((range t).powersetCard o).filter (Survive t)

/-- `W_{t,o}`: number of surviving words of length `t` with `o` ones. -/
def W (t o : ℕ) : ℕ := (Wset t o).card

/-- Height `φ(n) = o_n log 3 - n log 2` of the periodic word. -/
noncomputable def φ (t : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  (O t S n : ℝ) * Real.log 3 - (n : ℝ) * Real.log 2

theorem pc_t {t : ℕ} {R : Finset ℕ} (hR : R ⊆ range t) : pc R t = R.card := by
  unfold pc
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hR]

theorem O_t {t : ℕ} {S : Finset ℕ} (hS : S ⊆ range t) : O t S t = S.card := by
  rw [← pc_t hS]
  unfold O pc g
  exact Finset.sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]

theorem O_add (t : ℕ) (S : Finset ℕ) (a b : ℕ) :
    O t S (a + b) = O t S a + ∑ i ∈ range b, g t S (a + i) := by
  unfold O
  exact Finset.sum_range_add _ a b

theorem O_add_t (t : ℕ) (S : Finset ℕ) (n : ℕ) : O t S (t + n) = O t S t + O t S n := by
  rw [O_add]
  congr 1
  unfold O g
  exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_mod_left]

theorem pc_rot (t : ℕ) (S : Finset ℕ) (s j : ℕ) (hj : j ≤ t) :
    pc (rot t S s) j = O t S (s + j) - O t S s := by
  have h1 := O_add t S s j
  have h2 : pc (rot t S s) j = ∑ i ∈ range j, g t S (s + i) := by
    unfold pc rot g
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    simp only [Finset.mem_filter, Finset.mem_range]
    rw [add_comm s i]
    by_cases h : (i + s) % t ∈ S
    · simp [h, show i < t by omega]
    · simp [h]
  omega

theorem card_rot {t : ℕ} {S : Finset ℕ} {s : ℕ} (hS : S ⊆ range t) :
    (rot t S s).card = S.card := by
  rw [← pc_t (R := rot t S s) (Finset.filter_subset _ _), pc_rot t S s t le_rfl, add_comm s t,
    O_add_t, O_t hS]
  omega

theorem rot_rot {t : ℕ} {S : Finset ℕ} {s : ℕ} (hS : S ⊆ range t) (hs : s ≤ t) (ht : 0 < t) :
    rot t (rot t S s) (t - s) = S := by
  ext x
  simp only [rot, Finset.mem_filter, Finset.mem_range]
  rw [Nat.mod_add_mod, show x + (t - s) + s = x + t by omega, Nat.add_mod_right]
  constructor
  · rintro ⟨hx, -, h⟩
    rwa [Nat.mod_eq_of_lt hx] at h
  · intro hx
    have hxt := Finset.mem_range.mp (hS hx)
    refine ⟨hxt, Nat.mod_lt _ ht, ?_⟩
    rwa [Nat.mod_eq_of_lt hxt]

theorem pow_lt_iff (j k : ℕ) :
    2 ^ j < 3 ^ k ↔ (j : ℝ) * Real.log 2 < (k : ℝ) * Real.log 3 := by
  rw [← Real.log_pow, ← Real.log_pow, Real.log_lt_log_iff (by positivity) (by positivity)]
  constructor <;> intro h <;> exact_mod_cast h

theorem exists_good_rot {t o : ℕ} {S : Finset ℕ} (ht : 0 < t) (hS : S ⊆ range t)
    (hcard : S.card = o) (h : 2 ^ t < 3 ^ o) : ∃ s < t, Survive t (rot t S s) := by
  classical
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (range t) (φ t S)
    ⟨0, Finset.mem_range.mpr ht⟩
  have hAne : ((range t).filter (fun n => ∀ n' ∈ range t, φ t S n ≤ φ t S n')).Nonempty :=
    ⟨m, Finset.mem_filter.mpr ⟨hm, hmin⟩⟩
  obtain ⟨s, hsA, hsmax⟩ : ∃ s ∈ (range t).filter (fun n => ∀ n' ∈ range t, φ t S n ≤ φ t S n'),
      ∀ n ∈ (range t).filter (fun n => ∀ n' ∈ range t, φ t S n ≤ φ t S n'), n ≤ s :=
    ⟨_, Finset.max'_mem _ hAne, fun n hn => Finset.le_max' _ n hn⟩
  obtain ⟨hsr, hsmin⟩ := Finset.mem_filter.mp hsA
  have hst : s < t := Finset.mem_range.mp hsr
  have hstrict : ∀ n ∈ range t, s < n → φ t S s < φ t S n := by
    intro n hn hsn
    by_contra hc
    push_neg at hc
    have := hsmax n (Finset.mem_filter.mpr ⟨hn, fun n' hn' => le_trans hc (hsmin n' hn')⟩)
    omega
  have hOt : O t S t = o := by rw [O_t hS, hcard]
  have hφt : 0 < φ t S t := by
    have := (pow_lt_iff t o).mp h
    unfold φ
    rw [hOt]
    linarith
  have hφadd : ∀ r, φ t S (t + r) = φ t S t + φ t S r := by
    intro r
    unfold φ
    rw [O_add_t]
    push_cast
    ring
  refine ⟨s, hst, fun j hj => ?_⟩
  obtain ⟨hj1, hjt⟩ := Finset.mem_Icc.mp hj
  have hφ : φ t S s < φ t S (s + j) := by
    by_cases hc : s + j < t
    · exact hstrict _ (Finset.mem_range.mpr hc) (by omega)
    · have e : s + j = t + (s + j - t) := by omega
      rw [e, hφadd]
      have := hsmin (s + j - t) (Finset.mem_range.mpr (by omega))
      linarith
  have hle : O t S s ≤ O t S (s + j) := by
    rw [O_add]
    omega
  rw [pc_rot t S s j hjt, pow_lt_iff, Nat.cast_sub hle]
  unfold φ at hφ
  push_cast at hφ
  rw [sub_mul]
  linarith

theorem cycle_lemma (t o : ℕ) (h : 2 ^ t < 3 ^ o) : t.choose o ≤ t * W t o := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have ho : 0 < o := by
      rcases Nat.eq_zero_or_pos o with rfl | ho
      · simp at h
      · exact ho
    simp [Nat.choose_eq_zero_of_lt ho]
  rw [show t.choose o = ((range t).powersetCard o).card by
    rw [Finset.card_powersetCard, Finset.card_range]]
  have hsub : (range t).powersetCard o ⊆
      (range t).biUnion (fun s => (Wset t o).image (fun R => rot t R (t - s))) := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨s, hs, hsurv⟩ := exists_good_rot ht hS.1 hS.2 h
    rw [Finset.mem_biUnion]
    refine ⟨s, Finset.mem_range.mpr hs,
      Finset.mem_image.mpr ⟨rot t S s, ?_, rot_rot hS.1 hs.le ht⟩⟩
    unfold Wset
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨Finset.filter_subset _ _, by rw [card_rot hS.1, hS.2]⟩, hsurv⟩
  calc ((range t).powersetCard o).card
      ≤ ((range t).biUnion (fun s => (Wset t o).image (fun R => rot t R (t - s)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ s ∈ range t, ((Wset t o).image (fun R => rot t R (t - s))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ s ∈ range t, (Wset t o).card :=
        Finset.sum_le_sum fun s _ => Finset.card_image_le
    _ = t * W t o := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        rfl

end CollatzConjecture.CycleLemmaSurvivors
