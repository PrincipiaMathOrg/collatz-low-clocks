import Mathlib
import Collatz.Ledger.CycleFormula
import Collatz.Community.Ledger.ShortcutBasics
import Collatz.Community.Ledger.ThirteenValleyExclusion

/-!
# Descents of a shortcut cycle (`m`-cycles)

Along a shortcut orbit a *descent* is a time `i` at which `T^i x` is odd and `T^(i+1) x` is even:
a maximal run of odd points (an ascent `y ↦ (3y+1)/2`) ends there. `descents k x` counts the
descents among the first `k` steps (`descents_eq_card`). For a cycle of period `k` this is the
number of local maxima, equally of local minima, of the cycle; in the terminology of Steiner,
Simons and de Weger a cycle with `m` of them is an `m`-cycle.

The file links this count to the word language of the ledger:

* `exists_word`: an orbit segment from an odd `x` to an odd `T^k x` is described by a word `w` of
  positive exponents (`AffineWord w x (T^k x)`) with `w.sum = k`, and its descents are exactly
  the entries of `w` different from `1`;
* `valleyCount_le_countP`: the valley count of `ValleyBlocks` is at most the number of entries
  different from `1`, since every valley follows such an entry;
* `descents_ge_of_valleys`: so a lower bound for the valley count of every nontrivial integral
  cycle word is a lower bound for the number of descents of every nontrivial cycle;
* `fourteen_le_descents`: with `ThirteenValleyExclusion`, a shortcut cycle through an odd
  `x ≠ 1` has at least fourteen descents. There is no nontrivial `m`-cycle with `m ≤ 13`;
* `descents_ge_of_valleys_of_cycle`, `fourteen_le_descents_of_cycle`: the same for an arbitrary
  point `n` of a cycle that avoids `1`. A positive cycle has an odd point
  (`exists_odd_of_cycle`) and the count does not depend on the starting point
  (`descents_iterate`).
-/

namespace CollatzConjecture.CycleDescents

/-- The number of `i < k` with `T^i x` odd and `T^(i+1) x` even. -/
def descents : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 1 ∧ shortcutStep x % 2 = 0 then 1 else 0) + descents k (shortcutStep x)

theorem descents_eq_sum : ∀ k x : ℕ, descents k x =
    ∑ i ∈ Finset.range k,
      if shortcutStep^[i] x % 2 = 1 ∧ shortcutStep^[i + 1] x % 2 = 0 then 1 else 0 := by
  intro k
  induction k with
  | zero => intro x; simp [descents]
  | succ k ih =>
    intro x
    rw [Finset.sum_range_succ']
    show (if x % 2 = 1 ∧ shortcutStep x % 2 = 0 then 1 else 0) + descents k (shortcutStep x) = _
    rw [ih (shortcutStep x)]
    exact Nat.add_comm _ _

theorem descents_eq_card (k x : ℕ) : descents k x =
    ((Finset.range k).filter
      fun i => shortcutStep^[i] x % 2 = 1 ∧ shortcutStep^[i + 1] x % 2 = 0).card := by
  rw [descents_eq_sum, Finset.card_filter]

theorem descents_add (a m : ℕ) : ∀ x : ℕ,
    descents (a + m) x = descents a x + descents m (shortcutStep^[a] x) := by
  induction a with
  | zero =>
    intro x
    show descents (0 + m) x = 0 + descents m x
    rw [Nat.zero_add, Nat.zero_add]
  | succ a ih =>
    intro x
    rw [show a + 1 + m = (a + m) + 1 by omega]
    show (if x % 2 = 1 ∧ shortcutStep x % 2 = 0 then 1 else 0) + descents (a + m) (shortcutStep x) =
      (if x % 2 = 1 ∧ shortcutStep x % 2 = 0 then 1 else 0) + descents a (shortcutStep x) +
        descents m (shortcutStep^[a] (shortcutStep x))
    rw [ih (shortcutStep x), Nat.add_assoc]

/-- A shift along a cycle does not change the number of descents in a period. -/
theorem descents_shortcutStep {k n : ℕ} (hc : shortcutStep^[k] n = n) :
    descents k (shortcutStep n) = descents k n := by
  have h1 : descents (1 + k) n = descents 1 n + descents k (shortcutStep n) := descents_add 1 k n
  have h2 := descents_add k 1 n
  rw [hc] at h2
  rw [Nat.add_comm 1 k] at h1
  omega

theorem descents_even_run : ∀ b y : ℕ, (∀ i < b, shortcutStep^[i] y % 2 = 0) →
    descents b y = 0 := by
  intro b
  induction b with
  | zero => intro y _; rfl
  | succ b ih =>
    intro y h
    have h0 : y % 2 = 0 := h 0 (by omega)
    have ht : descents b (shortcutStep y) = 0 :=
      ih (shortcutStep y) (fun i hi => h (i + 1) (by omega))
    have hif : (if y % 2 = 1 ∧ shortcutStep y % 2 = 0 then 1 else 0) = 0 :=
      if_neg (fun hc => absurd hc.1 (by omega))
    show (if y % 2 = 1 ∧ shortcutStep y % 2 = 0 then 1 else 0) + descents b (shortcutStep y) = 0
    exact Nat.add_eq_zero_iff.mpr ⟨hif, ht⟩

/-- An odd step followed by `a - 1` even steps contains a descent exactly when `a ≠ 1`. -/
theorem descents_first_run {x a : ℕ} (hx : x % 2 = 1) (ha : 0 < a)
    (hev : ∀ i, 0 < i → i < a → shortcutStep^[i] x % 2 = 0)
    (hodd : shortcutStep^[a] x % 2 = 1) :
    descents a x = if a ≠ 1 then 1 else 0 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have ht : descents b (shortcutStep x) = 0 :=
    descents_even_run b (shortcutStep x) (fun i hi => hev (i + 1) (by omega) (by omega))
  show (if x % 2 = 1 ∧ shortcutStep x % 2 = 0 then 1 else 0) + descents b (shortcutStep x) = _
  rw [ht, Nat.add_zero]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have h1 : shortcutStep x % 2 = 1 := hodd
    have hn : ¬(x % 2 = 1 ∧ shortcutStep x % 2 = 0) := fun hc => by
      have h2 := hc.2
      omega
    rw [if_neg hn, if_neg (by omega)]
  · have h1 : shortcutStep x % 2 = 0 := hev 1 (by omega) (by omega)
    rw [if_pos (⟨hx, h1⟩ : x % 2 = 1 ∧ shortcutStep x % 2 = 0), if_pos (by omega)]

/-- An odd step followed by even steps up to the next odd point is one affine step. -/
theorem run {x : ℕ} (hx : x % 2 = 1) : ∀ a : ℕ, 0 < a →
    (∀ i, 0 < i → i < a → shortcutStep^[i] x % 2 = 0) →
    2 ^ a * shortcutStep^[a] x = 3 * x + 1 := by
  intro a
  induction a with
  | zero => intro h; omega
  | succ a ih =>
    intro _ hev
    rw [Function.iterate_succ_apply', pow_succ]
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · have h := two_mul_shortcutStep_of_mod_two_eq_one hx
      show 2 ^ 0 * 2 * shortcutStep x = 3 * x + 1
      rw [pow_zero, one_mul]
      exact h
    · have h := ih ha (fun i hi hia => hev i hi (by omega))
      have h2 := two_mul_shortcutStep_of_mod_two_eq_zero (hev a ha (by omega))
      rw [Nat.mul_assoc, h2]
      exact h

/-- The word of an orbit segment between odd points: its exponents sum to the number of
shortcut steps and its entries different from `1` are the descents. -/
theorem exists_word : ∀ k x : ℕ, x % 2 = 1 → shortcutStep^[k] x % 2 = 1 →
    ∃ w : List ℕ, AffineWord w x (shortcutStep^[k] x) ∧ (∀ a ∈ w, 0 < a) ∧ w.sum = k ∧
      w.countP (fun a => decide (a ≠ 1)) = descents k x := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro x hx hy
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨[], AffineWord.nil x, by simp, by simp, by simp [descents]⟩
    · have hex : ∃ a, 0 < a ∧ shortcutStep^[a] x % 2 = 1 := ⟨k, hk, hy⟩
      obtain ⟨a, ⟨ha0, haodd⟩, hmin⟩ : ∃ a, (0 < a ∧ shortcutStep^[a] x % 2 = 1) ∧
          ∀ i < a, ¬(0 < i ∧ shortcutStep^[i] x % 2 = 1) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
      have hak : a ≤ k := by
        by_contra hlt
        exact hmin k (by omega) ⟨hk, hy⟩
      have hev : ∀ i, 0 < i → i < a → shortcutStep^[i] x % 2 = 0 := by
        intro i hi hia
        have h := hmin i hia
        by_contra hne
        exact h ⟨hi, by omega⟩
      have hstep := run hx a ha0 hev
      have htail : shortcutStep^[k - a] (shortcutStep^[a] x) = shortcutStep^[k] x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hak]
      obtain ⟨w, hw, hpos, hsum, hcnt⟩ := ih (k - a) (by omega) (shortcutStep^[a] x) haodd
        (by rw [htail]; exact hy)
      rw [htail] at hw
      have e : descents k x = descents a x + descents (k - a) (shortcutStep^[a] x) := by
        have h := descents_add a (k - a) x
        rwa [Nat.add_sub_of_le hak] at h
      refine ⟨a :: w, AffineWord.cons hstep hw, ?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha0
        · exact hpos b hb
      · rw [List.sum_cons, hsum]
        omega
      · rw [List.countP_cons, hcnt, e, descents_first_run hx ha0 hev haodd, Nat.add_comm]
        simp only [decide_eq_true_eq]

theorem transitions_add_le (w : List ℕ) : ∀ p : ℕ,
    ValleyBlocks.transitions p w + (if w.getLastD p ≠ 1 then 1 else 0) ≤
      (if p ≠ 1 then 1 else 0) + w.countP (fun a => decide (a ≠ 1)) := by
  induction w with
  | nil => intro p; simp [ValleyBlocks.transitions]
  | cons a w ih =>
    intro p
    have h := ih a
    simp only [ValleyBlocks.transitions, List.getLastD_cons, List.countP_cons,
      decide_eq_true_eq]
    split_ifs at h ⊢ <;> omega

/-- Every valley follows an entry different from `1`. -/
theorem valleyCount_le_countP (w : List ℕ) :
    ValleyBlocks.valleyCount w ≤ w.countP (fun a => decide (a ≠ 1)) := by
  have h := transitions_add_le w (w.getLastD 0)
  have hl : w.getLastD (w.getLastD 0) = w.getLastD 0 := by
    cases w with
    | nil => rfl
    | cons a w => simp only [List.getLastD_cons]
  rw [hl] at h
  unfold ValleyBlocks.valleyCount
  split_ifs at h <;> omega

/-- A lower bound `N` for the valley count of every nontrivial positive integral cycle word is
a lower bound for the number of descents of every shortcut cycle through an odd `x ≠ 1`. -/
theorem descents_ge_of_valleys {x k N : ℕ} (hx : x % 2 = 1) (hx1 : x ≠ 1) (hk : 0 < k)
    (hc : shortcutStep^[k] x = x)
    (hval : ∀ w : List ℕ, (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w →
      (cycleRoot w).den = 1 → cycleRoot w ≠ 1 → N ≤ ValleyBlocks.valleyCount w) :
    N ≤ descents k x := by
  obtain ⟨w, hw, hpos, hsum, hcnt⟩ := exists_word k x hx (by rw [hc]; exact hx)
  rw [hc] at hw
  have hwne : w ≠ [] := by
    intro h
    rw [h, List.sum_nil] at hsum
    omega
  have hd := cycleDenominator_pos_of_affineWord hwne hw
  have hr := cycleRoot_of_affineWord hwne hw
  have hden : (cycleRoot w).den = 1 := by simp [hr]
  have hne : cycleRoot w ≠ 1 := by
    rw [hr]
    exact_mod_cast hx1
  have h := hval w hpos hd hden hne
  have h2 := valleyCount_le_countP w
  omega

/-- A shortcut cycle through an odd `x ≠ 1` has at least fourteen descents: there is no
nontrivial `m`-cycle with `m ≤ 13`. -/
theorem fourteen_le_descents {x k : ℕ} (hx : x % 2 = 1) (hx1 : x ≠ 1) (hk : 0 < k)
    (hc : shortcutStep^[k] x = x) : 14 ≤ descents k x :=
  descents_ge_of_valleys hx hx1 hk hc
    (fun w ha hd hi hne => ThirteenValleys.fourteen_le_valleys w ha hd hi hne)

/-- A run of even points: `2^k * T^k n = n`. -/
theorem even_run : ∀ k n : ℕ, (∀ i < k, shortcutStep^[i] n % 2 = 0) →
    2 ^ k * shortcutStep^[k] n = n := by
  intro k
  induction k with
  | zero => intro n _; simp
  | succ k ih =>
    intro n h
    have h1 := ih n (fun i hi => h i (by omega))
    have h2 := two_mul_shortcutStep_of_mod_two_eq_zero (h k (by omega))
    rw [Function.iterate_succ_apply', pow_succ, Nat.mul_assoc, h2]
    exact h1

/-- A cycle of positive numbers has an odd point. -/
theorem exists_odd_of_cycle {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hc : shortcutStep^[k] n = n) : ∃ i < k, shortcutStep^[i] n % 2 = 1 := by
  by_contra hno
  have hall : ∀ i < k, shortcutStep^[i] n % 2 = 0 := by
    intro i hi
    by_contra hne
    exact hno ⟨i, hi, by omega⟩
  have h := even_run k n hall
  rw [hc] at h
  have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  rw [pow_one] at h2
  have h3 := Nat.mul_le_mul_right n h2
  first | omega | nlinarith

theorem descents_iterate {k n : ℕ} (hc : shortcutStep^[k] n = n) (i : ℕ) :
    descents k (shortcutStep^[i] n) = descents k n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have hci : shortcutStep^[k] (shortcutStep^[i] n) = shortcutStep^[i] n := by
      rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hc]
    rw [Function.iterate_succ_apply', descents_shortcutStep hci, ih]

/-- `descents_ge_of_valleys` for an arbitrary point of a cycle that avoids `1`. -/
theorem descents_ge_of_valleys_of_cycle {n k N : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ i < k, shortcutStep^[i] n ≠ 1)
    (hval : ∀ w : List ℕ, (∀ a ∈ w, 0 < a) → 0 < cycleDenominator w →
      (cycleRoot w).den = 1 → cycleRoot w ≠ 1 → N ≤ ValleyBlocks.valleyCount w) :
    N ≤ descents k n := by
  obtain ⟨i, hi, hodd⟩ := exists_odd_of_cycle hn hk hc
  have hci : shortcutStep^[k] (shortcutStep^[i] n) = shortcutStep^[i] n := by
    rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hc]
  rw [← descents_iterate hc i]
  exact descents_ge_of_valleys hodd (h1 i hi) hk hci hval

/-- A shortcut cycle that avoids `1` has at least fourteen descents. -/
theorem fourteen_le_descents_of_cycle {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hc : shortcutStep^[k] n = n) (h1 : ∀ i < k, shortcutStep^[i] n ≠ 1) :
    14 ≤ descents k n :=
  descents_ge_of_valleys_of_cycle hn hk hc h1
    (fun w ha hd hi hne => ThirteenValleys.fourteen_le_valleys w ha hd hi hne)

end CollatzConjecture.CycleDescents
