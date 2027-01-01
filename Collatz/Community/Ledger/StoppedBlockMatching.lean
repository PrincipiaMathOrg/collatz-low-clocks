import Collatz.Community.Ledger.BlockDriftLower
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Matching occurrences of 64-step blocks

Fabian Franz with Astra (ChatGPT). For Principia brief n-a9bd8a5d1a, §3.
Uses the growth and block lemmas of BlockDriftLower (n-986bc5577b).
See also n-146601c1e0 on supporting lines at consecutive odd counts.
The main results are Stopped.bound80 and cost_iff_deficit. The open
input is a bound on the actual retained occurrences.

Use the original occurrence indices as the elements of `s`. For example, a pair
of a row and a block number distinguishes repeated visits to the same value.
The count `J i` records odd departures in occurrence `i`.
With `b = 39` the 25 tails start at 40 and a pair may have at most 79 odd
steps. With `b = 40` the 24 tails start at 41 and a pair may have at most 80.
In the second version, occurrences with exactly 40 odd steps remain unpaired.
-/

namespace CollatzConjecture.BlockMatching

open Finset

variable {ι : Type*}

/-- Largest positive excess among the nested tails. Natural subtraction
takes the positive part, so a surplus of partners costs nothing. -/
def deficit (b : ℕ) (s : Finset ι) (J : ι → ℕ) : ℕ :=
  (Finset.Icc (b + 1) 64).sup fun l =>
    (s.filter fun i => l ≤ J i).card - (s.filter fun i => J i ≤ (b + 40) - l).card

theorem deficit_le_iff (b : ℕ) (s : Finset ι) (J : ι → ℕ) (E : ℕ) :
    deficit b s J ≤ E ↔ ∀ l : ℕ, b + 1 ≤ l → l ≤ 64 →
      (s.filter fun i => l ≤ J i).card ≤ (s.filter fun i => J i ≤ (b + 40) - l).card + E := by
  simp only [deficit, Finset.sup_le_iff, Finset.mem_Icc, and_imp, Nat.sub_le_iff_le_add,
    Nat.add_comm E]

theorem deficit_le_card (b : ℕ) (s : Finset ι) (J : ι → ℕ) : deficit b s J ≤ s.card := by
  rw [deficit_le_iff]
  intro l _ _
  exact (card_filter_le _ _).trans (Nat.le_add_left _ _)

/-- Match every heavy occurrence to a distinct real partner or one of `E` distinct
exceptions. The pair bound forces every real partner to have at most 39 odd steps. -/
def HasMatching (b : ℕ) (s : Finset ι) (J : ι → ℕ) (E : ℕ) : Prop :=
  ∃ f : ↥(s.filter fun i => b + 1 ≤ J i) → ι ⊕ Fin E, Function.Injective f ∧
    ∀ i j, f i = Sum.inl j → j ∈ s ∧ J i + J j ≤ b + 40

/-- The deficit is the least possible budget of unmatched heavy occurrences.
For Hall's condition, use the minimum odd count in each nonempty test set. -/
theorem deficit_le_iff_matching [DecidableEq ι] (b : ℕ) (s : Finset ι) (J : ι → ℕ) (E : ℕ)
    (hJ : ∀ i ∈ s, J i ≤ 64) (hb : 39 ≤ b) :
    deficit b s J ≤ E ↔ HasMatching b s J E := by
  let heavy := s.filter fun i => b + 1 ≤ J i
  let slots := fun l : ℕ =>
    (s.filter fun j => J j ≤ (b + 40) - l).disjSum (univ : Finset (Fin E))
  have hslots (l : ℕ) : (slots l).card = (s.filter fun j => J j ≤ (b + 40) - l).card + E := by
    simp only [slots, card_disjSum, card_univ, Fintype.card_fin]
  rw [deficit_le_iff]
  constructor
  · intro h
    let choices := fun i : ↥heavy => slots (J i)
    have hall : ∀ a : Finset ↥heavy, a.card ≤ (a.biUnion choices).card := by
      intro a
      rcases a.eq_empty_or_nonempty with rfl | ha
      · simp
      obtain ⟨i, hi, hmin⟩ := a.exists_min_image (fun x => J x) ha
      obtain ⟨his, hlo⟩ := mem_filter.mp i.property
      calc
        a.card = (a.image Subtype.val).card := (card_image_of_injective a Subtype.coe_injective).symm
        _ ≤ (s.filter fun j => J i ≤ J j).card := by
          apply card_le_card
          intro j hj
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
          exact mem_filter.mpr ⟨(mem_filter.mp x.property).1, hmin x hx⟩
        _ ≤ (slots (J i)).card := by
          rw [hslots]
          exact h _ hlo (hJ i his)
        _ ≤ (a.biUnion choices).card := card_le_card (subset_biUnion_of_mem choices hi)
    obtain ⟨f, hf, hmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' choices).mp hall
    refine ⟨f, hf, ?_⟩
    intro i j hij
    have hm := hmem i
    rw [hij] at hm
    obtain ⟨hjs, hj⟩ := mem_filter.mp (inl_mem_disjSum.mp hm)
    have hi := hJ i (mem_filter.mp i.property).1
    exact ⟨hjs, by omega⟩
  · rintro ⟨f, hf, hmem⟩ l hlo _
    let tail := s.filter fun i => l ≤ J i
    let inc : ↥tail → ↥heavy := fun i =>
      ⟨i, mem_filter.mpr ⟨(mem_filter.mp i.property).1, hlo.trans (mem_filter.mp i.property).2⟩⟩
    have hin (i : ↥tail) : f (inc i) ∈ slots l := by
      cases heq : f (inc i) with
      | inr k => exact inr_mem_disjSum.mpr (mem_univ k)
      | inl j =>
        obtain ⟨hjs, hj⟩ := hmem _ _ heq
        change J i + J j ≤ b + 40 at hj
        have hi := (mem_filter.mp i.property).2
        exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨hjs, by omega⟩)
    rw [← hslots]
    let g : ↥tail → ↥(slots l) := fun i => ⟨f (inc i), hin i⟩
    apply card_le_card_of_injective (f := g)
    intro i j hij
    exact Subtype.ext (congrArg (fun x : ↥heavy => x.val) (hf (congrArg Subtype.val hij)))

end CollatzConjecture.BlockMatching

namespace CollatzConjecture.BlockMatching

open Finset
variable {ι : Type*}

/-- Moving from a pair budget of 79 to 80 can only decrease the deficit. -/
theorem deficit_mono (s : Finset ι) (J : ι → ℕ) : deficit 40 s J ≤ deficit 39 s J := by
  rw [deficit_le_iff]
  intro l hl hu
  have h := (deficit_le_iff 39 s J _).mp le_rfl l (by omega) hu
  refine h.trans (Nat.add_le_add_right (card_le_card ?_) _)
  intro i hi
  obtain ⟨hi, hj⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hi, by omega⟩

/-- Each heavy occurrence consumes at most the spare capacity of its partner.
An exception costs at most 49 units when the budget is 79, or 48 when it is 80.
No visit can pay twice, even if two visits have the same odd count. -/
theorem sum_le_of_matching {b E : ℕ} {s : Finset ι} {J : ι → ℕ}
    (hb : b ≤ 40) (hJ : ∀ i ∈ s, J i ≤ 64) (hm : HasMatching b s J E) :
    2 * ∑ i ∈ s, J i ≤ (b + 40) * s.card + (88 - b) * E := by
  classical
  obtain ⟨f, hf, hg⟩ := hm
  let H := s.filter fun i => b + 1 ≤ J i
  let need := fun i => 2 * J i - (b + 40)
  let spare := fun i => b + 40 - 2 * J i
  let pay : ι ⊕ Fin E → ℕ := Sum.elim spare (fun _ => 88 - b)
  have hin : H.attach.image f ⊆ s.disjSum (univ : Finset (Fin E)) := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := mem_image.mp hy
    cases he : f i with
    | inl j => exact inl_mem_disjSum.mpr (hg i j he).1
    | inr j => exact inr_mem_disjSum.mpr (mem_univ j)
  have hpay : (∑ i ∈ s, need i) ≤ (∑ i ∈ s, spare i) + (88 - b) * E := by
    calc
      _ = ∑ i ∈ H, need i := by
        symm
        refine sum_subset (filter_subset _ _) ?_
        intro i hi hi'
        have hn : ¬ b + 1 ≤ J i := fun t => hi' (mem_filter.mpr ⟨hi, t⟩)
        unfold need
        omega
      _ = ∑ i ∈ H.attach, need i.val := (sum_attach H need).symm
      _ ≤ ∑ i ∈ H.attach, pay (f i) := by
        apply sum_le_sum
        intro i _
        have hj := hJ i (mem_filter.mp i.property).1
        cases he : f i with
        | inl j =>
          have := (hg i j he).2
          change 2 * J i - (b + 40) ≤ b + 40 - 2 * J j
          omega
        | inr j =>
          change 2 * J i - (b + 40) ≤ 88 - b
          omega
      _ = ∑ y ∈ H.attach.image f, pay y := (sum_image hf.injOn).symm
      _ ≤ ∑ y ∈ s.disjSum (univ : Finset (Fin E)), pay y :=
        sum_le_sum_of_subset_of_nonneg hin (fun _ _ _ => Nat.zero_le _)
      _ = _ := by rw [sum_disjSum]; simp [pay, mul_comm]
  have heq : (∑ i ∈ s, (2 * J i + spare i)) = ∑ i ∈ s, (b + 40 + need i) :=
    sum_congr rfl fun i _ => by unfold spare need; omega
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id,
    mul_comm s.card] at heq
  omega

theorem sum_le_of_deficit (b : ℕ) (s : Finset ι) (J : ι → ℕ)
    (hb : 39 ≤ b) (hb' : b ≤ 40) (hJ : ∀ i ∈ s, J i ≤ 64) :
    2 * ∑ i ∈ s, J i ≤ (b + 40) * s.card + (88 - b) * deficit b s J := by
  classical
  exact sum_le_of_matching hb' hJ ((deficit_le_iff_matching b s J _ hJ hb).mp le_rfl)

end CollatzConjecture.BlockMatching


namespace CollatzConjecture.BlockMatching
open SignedPrefixGate Function

/-! ## Stronger drift for rows stopped at 15

At starts ≥ 160 the odd-step factor after clearing 2 is at most 481/160.
Every smaller start reaches a value below 16 after 72 steps. On such a
short suffix the terminal value is at least 8, enough to pay the entire
difference between the old and new factors. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 400000 in
private theorem small_after_72 : ∀ n : Fin 160, shortcutStep^[72] n.val < 16 := by
  decide +kernel

private theorem short_loss {J : ℕ} (hJ : J ≤ 72) : 490 ^ J ≤ 8 * 481 ^ J := by
  apply Nat.le_of_mul_le_mul_left (c := 481 ^ (72 - J)) _ (Nat.pow_pos (by decide))
  calc
    _ ≤ 490 ^ (72 - J) * 490 ^ J :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = 490 ^ 72 := Nat.pow_sub_mul_pow _ hJ
    _ ≤ 8 * 481 ^ 72 := by decide
    _ = _ := by rw [← Nat.pow_sub_mul_pow 481 hJ, mul_left_comm]

private theorem short_growth {L x : ℕ} (hL : L ≤ 72)
    (h16 : ∀ i < L, 16 ≤ shortcutStep^[i] x) (h8 : 8 ≤ shortcutStep^[L] x) :
    2 ^ L * 160 ^ oddCount L x ≤ 481 ^ oddCount L x * x := by
  set J := oddCount L x
  have hj : J ≤ 72 := (oddCount_le L x).trans hL
  apply Nat.le_of_mul_le_mul_left (c := 8) _ (by decide)
  calc
    8 * (2 ^ L * 160 ^ J) = 10 ^ J * (2 ^ L * 16 ^ J * 8) := by
      rw [show 160 = 10 * 16 by decide, mul_pow]; ring
    _ ≤ 10 ^ J * (49 ^ J * x) := Nat.mul_le_mul_left _ <|
      (Nat.mul_le_mul_left (2 ^ L * 16 ^ J) h8).trans (BlockDriftLower.growth L x h16)
    _ = 490 ^ J * x := by rw [← mul_assoc, ← mul_pow, show 10 * 49 = 490 by decide]
    _ ≤ (8 * 481 ^ J) * x := Nat.mul_le_mul_right _ (short_loss hj)
    _ = _ := mul_assoc _ _ _

/-- The high-start growth estimate extends to every stopped prefix. -/
theorem stopped_growth : ∀ (L x : ℕ), (∀ i < L, 16 ≤ shortcutStep^[i] x) →
    1 ≤ shortcutStep^[L] x → 2 ^ L * 160 ^ oddCount L x ≤ 481 ^ oddCount L x * x
  | 0, x, _, h1 => by simpa [oddCount] using h1
  | L + 1, x, h, h1 => by
    by_cases hlo : x < 160
    · have hL : L + 1 ≤ 72 := by
        by_contra! hlong
        exact (Nat.not_le.mpr (small_after_72 ⟨x, hlo⟩)) (h 72 hlong)
      apply short_growth hL h
      rw [iterate_succ_apply']
      have hlast := h L (by omega)
      generalize shortcutStep^[L] x = y at hlast ⊢
      unfold shortcutStep
      split_ifs <;> omega
    · rw [iterate_succ_apply] at h1
      have ih := stopped_growth L (shortcutStep x) (fun i hi => by
        have := h (i + 1) (by omega)
        rwa [iterate_succ_apply] at this) h1
      rw [BlockDriftLower.oc_succ]
      set J := oddCount L (shortcutStep x)
      rcases Nat.mod_two_eq_zero_or_one x with hx | hx
      · have ht : 2 * shortcutStep x = x := by rw [TenHalvingMerger.step_of_even hx]; omega
        rw [hx, add_zero, pow_succ]
        calc
          _ = 2 * (2 ^ L * 160 ^ J) := by ring
          _ ≤ 2 * (481 ^ J * shortcutStep x) := Nat.mul_le_mul_left 2 ih
          _ = 481 ^ J * x := by rw [mul_left_comm, ht]
      · have ht : 320 * shortcutStep x ≤ 481 * x := by
          rw [TenHalvingMerger.step_of_odd hx]; omega
        rw [hx, pow_succ, pow_succ, pow_succ]
        calc
          _ = 320 * (2 ^ L * 160 ^ J) := by ring
          _ ≤ 320 * (481 ^ J * shortcutStep x) := Nat.mul_le_mul_left _ ih
          _ = 481 ^ J * (320 * shortcutStep x) := mul_left_comm _ _ _
          _ ≤ 481 ^ J * (481 * x) := Nat.mul_le_mul_left _ ht
          _ = _ := (mul_assoc _ _ _).symm

/-- The strict inequality `27 * 40 < 17 * 64` lets a block with 40 odd
departures stand alone and permits a matched pair to have 80 in total. -/
theorem high_drift {L ρ x : ℕ} (hx : x ≤ 2 ^ ρ) (h16 : ∀ i < L, 16 ≤ shortcutStep^[i] x)
    (h1 : 1 ≤ shortcutStep^[L] x) : 17 * L ≤ 27 * oddCount L x + 17 * ρ := by
  set J := oddCount L x
  have h : 2 ^ L * 160 ^ J ≤ 481 ^ J * 2 ^ ρ :=
    (stopped_growth L x h16 h1).trans (Nat.mul_le_mul_left _ hx)
  apply (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp
  apply Nat.le_of_mul_le_mul_right (c := (160 ^ 17) ^ J) _ (Nat.pow_pos (Nat.pow_pos (by decide)))
  calc
    _ = (2 ^ L * 160 ^ J) ^ 17 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm L, mul_comm J]
    _ ≤ (481 ^ J * 2 ^ ρ) ^ 17 := Nat.pow_le_pow_left h _
    _ = (481 ^ 17) ^ J * 2 ^ (17 * ρ) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm J, mul_comm ρ]
    _ ≤ (2 ^ 27 * 160 ^ 17) ^ J * 2 ^ (17 * ρ) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [mul_pow, ← pow_mul, pow_add, mul_right_comm]

end CollatzConjecture.BlockMatching


namespace CollatzConjecture.BlockMatching
open SignedPrefixGate Function Finset BlockDriftLower

/-- The two consecutive integer counts 40 and 41 determine the supporting line. -/
theorem block_cost_lower {r m ρ : ℕ} (hr : r ≤ 2 ^ ρ)
    (h16 : ∀ i < 64 * m, 16 ≤ shortcutStep^[i] r) (h1 : 1 ≤ shortcutStep^[64 * m] r) :
    4000 * (m : ℤ) ≤ 27 * (∑ j ∈ range m, (blockW r j ^ 2 - 128)) + 1156 * (ρ : ℤ) := by
  have h := high_drift hr h16 h1
  rw [oddCount_blocks] at h
  have lin (z : ℤ) : 68 * z - 2592 ≤ (2 * z - 64)^2 - 128 := by
    by_cases hz : z ≤ 40
    · nlinarith [mul_nonneg (show 0 ≤ 40 - z by omega) (show 0 ≤ 41 - z by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ z - 40 by omega) (show 0 ≤ z - 41 by omega)]
  have lo : ∑ j ∈ range m, (68 * (oddCount 64 (shortcutStep^[64 * j] r) : ℤ) - 2592) ≤
      ∑ j ∈ range m, (blockW r j ^ 2 - 128) := sum_le_sum fun _ _ => lin _
  rw [sum_sub_distrib, ← mul_sum, ← Nat.cast_sum, sum_const, card_range,
    nsmul_eq_mul] at lo
  omega

end CollatzConjecture.BlockMatching

namespace CollatzConjecture.BlockMatching

open Finset SignedPrefixGate BlockDriftLower Function

/-! ## From rows to individual visits

Index rows by the original inputs. The function r gives the restart and m counts
complete blocks. The hypotheses use only the part before stopping. They allow both
landing orders, repeated restarts, empty rows and truncation at any block boundary.
-/

variable {ι : Type*}

/-- The row index stays attached to every block number. -/
def visits (G : Finset ι) (m : ι → ℕ) : Finset (Σ _ : ι, ℕ) :=
  G.sigma fun n => range (m n)

def odds (r : ι → ℕ) (p : Σ _ : ι, ℕ) : ℕ :=
  oddCount 64 (shortcutStep^[64 * p.2] (r p.1))

def exceptions (b : ℕ) (G : Finset ι) (r m : ι → ℕ) : ℕ :=
  deficit b (visits G m) (odds r)

/-- Signed cost, summed before taking any positive part. -/
def cost (G : Finset ι) (r m : ι → ℕ) : ℤ :=
  ∑ n ∈ G, ∑ j ∈ range (m n), (blockW (r n) j ^ 2 - 128)

theorem card_visits (G : Finset ι) (m : ι → ℕ) :
    (visits G m).card = ∑ n ∈ G, m n := by
  simp [visits, card_sigma]

theorem sum_odds (G : Finset ι) (r m : ι → ℕ) :
    ∑ p ∈ visits G m, odds r p = ∑ n ∈ G, oddCount (64 * m n) (r n) := by
  rw [visits, sum_sigma]
  exact sum_congr rfl fun n _ => (oddCount_blocks (r n) (m n)).symm

/-- These are local conditions on the completed blocks, with no distributional
assumption on the selected rows. -/
structure Stopped (G : Finset ι) (r m : ι → ℕ) (ρ : ℕ) : Prop where
  start : ∀ n ∈ G, 1 ≤ r n ∧ r n ≤ 2 ^ ρ
  before : ∀ n ∈ G, ∀ i < 64 * m n, 16 ≤ shortcutStep^[i] (r n)

variable {G : Finset ι} {r m : ι → ℕ} {ρ : ℕ}

theorem Stopped.last (h : Stopped G r m ρ) (n : ι) (hn : n ∈ G) :
    1 ≤ shortcutStep^[64 * m n] (r n) := by
  have pos (i : ℕ) : 1 ≤ shortcutStep^[i] (r n) := by
    induction i with
    | zero => exact (h.start n hn).1
    | succ i ih =>
      rw [iterate_succ_apply', shortcutStep]
      simp only [Nat.even_iff]
      split <;> omega
  exact pos _

theorem Stopped.total_drift (h : Stopped G r m ρ) :
    1088 * (visits G m).card ≤ 27 * ∑ p ∈ visits G m, odds r p + 17 * ρ * G.card := by
  have hh : (∑ n ∈ G, 1088 * m n) ≤
      ∑ n ∈ G, (27 * oddCount (64 * m n) (r n) + 17 * ρ) := by
    apply sum_le_sum
    intro n hn
    have ht := high_drift (h.start n hn).2 (h.before n hn) (h.last n hn)
    omega
  rw [card_visits, sum_odds]
  simpa only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id,
    mul_comm G.card, mul_assoc] using hh

/-- The 25-tail estimate with pair budget 79, using the sharper drift. -/
theorem Stopped.bound79 (h : Stopped G r m ρ) :
    43 * (visits G m).card ≤ 34 * ρ * G.card + 1323 * exceptions 39 G r m := by
  have hd := h.total_drift
  have hs := sum_le_of_deficit 39 (visits G m) (odds r) (by decide) (by decide)
    (fun _ _ => oddCount_le 64 _)
  unfold exceptions
  rw [mul_assoc 17] at hd
  rw [mul_assoc 34]
  omega

/-- The original bound with the original constants. -/
theorem Stopped.bound79_original (h : Stopped G r m ρ) :
    5 * (visits G m).card ≤ 26 * ρ * G.card + 1029 * exceptions 39 G r m := by
  have ht := h.bound79
  rw [mul_assoc 34] at ht
  rw [mul_assoc 26]
  omega

/-- It suffices to bound 24 tails. Blocks with 40 odd steps are neutral. -/
theorem Stopped.bound80 (h : Stopped G r m ρ) :
    8 * (visits G m).card ≤ 17 * ρ * G.card + 648 * exceptions 40 G r m := by
  have hd := h.total_drift
  have hs := sum_le_of_deficit 40 (visits G m) (odds r) (by decide) (by decide)
    (fun _ _ => oddCount_le 64 _)
  unfold exceptions
  omega

/-- Two-sided bounds on the actual signed sum over complete blocks. -/
theorem Stopped.cost_bounds (h : Stopped G r m ρ) :
    4000 * ((visits G m).card : ℤ) ≤ 27 * cost G r m + 1156 * (ρ : ℤ) * G.card ∧
    cost G r m ≤ 3968 * ((visits G m).card : ℤ) := by
  let f := fun n => ∑ j ∈ range (m n), (blockW (r n) j ^ 2 - 128)
  have lo : (∑ n ∈ G, 4000 * (m n : ℤ)) ≤ ∑ n ∈ G, (27 * f n + 1156 * (ρ : ℤ)) :=
    sum_le_sum fun n hn => block_cost_lower (h.start n hn).2 (h.before n hn) (h.last n hn)
  have hi : (∑ n ∈ G, f n) ≤ ∑ n ∈ G, 3968 * (m n : ℤ) :=
    sum_le_sum fun n hn => (block_bounds (h.start n hn).2 (h.before n hn) (h.last n hn)).2
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, nsmul_eq_mul,
    mul_comm (G.card : ℤ)] at lo
  rw [← mul_sum] at hi
  rw [card_visits, Nat.cast_sum]
  exact ⟨lo, hi⟩

/-- Finite comparison in both directions. The row term is separate.
For example, under a bound on ρ times the row count, any common scale bounding
the 24 deficits also bounds the signed sum from above, and conversely. -/
theorem Stopped.cost_vs_deficit (h : Stopped G r m ρ) :
    4000 * (exceptions 40 G r m : ℤ) ≤ 27 * cost G r m + 1156 * (↑(ρ * G.card) : ℤ) ∧
    cost G r m ≤ 8432 * (↑(ρ * G.card) : ℤ) + 321408 * (exceptions 40 G r m : ℤ) := by
  obtain ⟨lo, hi⟩ := h.cost_bounds
  rw [mul_assoc 1156, ← Nat.cast_mul] at lo
  have he : exceptions 40 G r m ≤ (visits G m).card := deficit_le_card _ _ _
  have hv := h.bound80
  rw [mul_assoc 17] at hv
  omega

/-- A uniform upper bound at a prescribed scale, e.g. the ceiling of Q log k.
Taking the positive part of the signed cost is done only after summation. -/
def AtScale (f B : ℕ → ℕ) : Prop :=
  ∃ C k₀ : ℕ, ∀ k ≥ k₀, f k ≤ C * B k

/-- For any sequence of samples with the stated row budget, the 24-tail
bound and the signed upper bound imply each other. An estimate on the
selected sample itself is still needed for either condition. -/
theorem cost_iff_deficit (G : ℕ → Finset ι) (r m : ℕ → ι → ℕ) (ρ B : ℕ → ℕ)
    (k₁ : ℕ) (hs : ∀ k ≥ k₁, Stopped (G k) (r k) (m k) (ρ k))
    (hr : AtScale (fun k => ρ k * (G k).card) B) :
    AtScale (fun k => (cost (G k) (r k) (m k)).toNat) B ↔
    AtScale (fun k => exceptions 40 (G k) (r k) (m k)) B := by
  obtain ⟨D, k₂, hd⟩ := hr
  constructor
  · rintro ⟨C, k₃, hc⟩
    refine ⟨27*C + 1156*D, max k₁ (max k₂ k₃), ?_⟩
    intro k hk
    have hl := (hs k (by omega)).cost_vs_deficit.1
    have hc' := hc k (by omega)
    have hd' := hd k (by omega)
    dsimp only at hc' hd' ⊢
    rw [add_mul, mul_assoc 27, mul_assoc 1156]
    omega
  · rintro ⟨C, k₃, hc⟩
    refine ⟨8432*D + 321408*C, max k₁ (max k₂ k₃), ?_⟩
    intro k hk
    have hu := (hs k (by omega)).cost_vs_deficit.2
    have hc' := hc k (by omega)
    have hd' := hd k (by omega)
    dsimp only at hc' hd' ⊢
    rw [add_mul, mul_assoc 8432, mul_assoc 321408]
    omega

end CollatzConjecture.BlockMatching
