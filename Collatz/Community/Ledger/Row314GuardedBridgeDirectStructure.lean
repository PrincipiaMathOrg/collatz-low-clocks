import Collatz.Ledger.MixedResiduesMore

/-!
# Direct V/W merger structure theorems

Formalizes Theorems 1-3 of findings note n-20c24d52ed, building on
Kelvin's notes n-c3ea27e827, n-8809a9e472, n-54c34d1268.
`V t = 566 + 3^22 * t`, `W t = 182 + 3^21 * t`, so `V t = 3 * W t + 20`.
A direct merger at clock `j` is equality of the shortcut iterates
together with the slope condition, equivalently the odd-step count of
the `W` arm exceeding that of the `V` arm by exactly one.
-/

namespace CollatzConjecture.GuardedBridgeDirectStructure

open Function

/-- The `V` progression. -/
def V (t : ℕ) : ℕ := 566 + 3 ^ 22 * t

/-- The `W` progression. -/
def W (t : ℕ) : ℕ := 182 + 3 ^ 21 * t

/-- Direct merger at clock `j`. -/
def Direct (j t : ℕ) : Prop :=
  shortcutStep^[j] (V t) = shortcutStep^[j] (W t) ∧
    shortcutSlope j (V t) * 3 ^ 22 = shortcutSlope j (W t) * 3 ^ 21

/-- Number of odd steps among the first `j` shortcut steps from `n`. -/
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, n => (if Even n then 0 else 1) + oddCount j (shortcutStep n)

/-- A split state: the two arms have opposite parity. -/
def Split (i t : ℕ) : Prop :=
  (Even (shortcutStep^[i] (V t)) ∧ ¬ Even (shortcutStep^[i] (W t))) ∨
    (¬ Even (shortcutStep^[i] (V t)) ∧ Even (shortcutStep^[i] (W t)))

instance (i t : ℕ) : Decidable (Split i t) := by
  unfold Split; infer_instance

/-- Number of split states strictly before clock `i`. -/
def splitCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | i + 1, t => splitCount i t + (if Split i t then 1 else 0)

theorem V_eq (t : ℕ) : V t = 3 * W t + 20 := by
  unfold V W; ring

theorem V_ne_W (t : ℕ) : V t ≠ W t := by
  rw [V_eq]; omega

theorem step_of_even {n : ℕ} (h : Even n) : shortcutStep n = n / 2 := by
  unfold shortcutStep; rw [if_pos h]

theorem step_of_odd {n : ℕ} (h : ¬ Even n) :
    shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep; rw [if_neg h]

theorem slope_eq_pow (j n : ℕ) :
    shortcutSlope j n = 3 ^ oddCount j n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [show shortcutSlope (j + 1) n =
        (if Even n then 1 else 3) * shortcutSlope j (shortcutStep n) from rfl,
      show oddCount (j + 1) n =
        (if Even n then 0 else 1) + oddCount j (shortcutStep n) from rfl]
    by_cases h : Even n
    · rw [if_pos h, if_pos h, ih]; simp
    · rw [if_neg h, if_neg h, ih, pow_add]; ring

theorem direct_iff (j t : ℕ) :
    Direct j t ↔ shortcutStep^[j] (V t) = shortcutStep^[j] (W t) ∧
      oddCount j (W t) = oddCount j (V t) + 1 := by
  unfold Direct
  rw [slope_eq_pow, slope_eq_pow, ← pow_add, ← pow_add]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : oddCount j (V t) + 22 = oddCount j (W t) + 21 :=
      Nat.pow_right_injective (by norm_num : 2 ≤ 3) h2
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    congr 1
    omega

/-- Odd count peeling off the last step. -/
theorem oddCount_succ_last (i n : ℕ) :
    oddCount (i + 1) n = oddCount i n +
      (if Even (shortcutStep^[i] n) then 0 else 1) := by
  induction i generalizing n with
  | zero => show (if Even n then 0 else 1) + 0 = 0 + (if Even n then 0 else 1); simp
  | succ i ih =>
    have h1 : oddCount (i + 2) n =
        (if Even n then 0 else 1) + oddCount (i + 1) (shortcutStep n) := rfl
    have h2 : oddCount (i + 1) n =
        (if Even n then 0 else 1) + oddCount i (shortcutStep n) := rfl
    rw [h1, ih (shortcutStep n), h2]
    have h3 : shortcutStep^[i] (shortcutStep n) =
        shortcutStep^[i + 1] n := by
      rw [iterate_succ_apply]
    rw [h3]; omega

theorem iterate_succ (i n : ℕ) :
    shortcutStep^[i + 1] n = shortcutStep (shortcutStep^[i] n) :=
  iterate_succ_apply' shortcutStep i n

/-- Theorem 1, forward direction: a prefix-minimal direct merger is
an EO or OE step from an exact `3x+1` relation, with odd-count
difference `0` resp. `2` before the merger step. -/
theorem merger_classification {j t : ℕ} (hj : 1 ≤ j)
    (hdir : Direct j t) (hmin : ∀ i, i < j → ¬ Direct i t) :
    (shortcutStep^[j - 1] (V t) = 3 * shortcutStep^[j - 1] (W t) + 1 ∧
      ¬ Even (shortcutStep^[j - 1] (W t)) ∧
      oddCount (j - 1) (W t) = oddCount (j - 1) (V t)) ∨
    (shortcutStep^[j - 1] (W t) = 3 * shortcutStep^[j - 1] (V t) + 1 ∧
      ¬ Even (shortcutStep^[j - 1] (V t)) ∧
      oddCount (j - 1) (W t) = oddCount (j - 1) (V t) + 2) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [direct_iff] at hdir
  obtain ⟨heq, hcount⟩ := hdir
  rw [iterate_succ, iterate_succ] at heq
  rw [oddCount_succ_last, oddCount_succ_last] at hcount
  set a := shortcutStep^[i] (V t) with ha
  set b := shortcutStep^[i] (W t) with hb
  by_cases hae : Even a <;> by_cases hbe : Even b
  · -- EE: previous state already direct, contradicting minimality
    exfalso
    rw [step_of_even hae, step_of_even hbe] at heq
    rw [if_pos hae, if_pos hbe] at hcount
    obtain ⟨r, hr⟩ := hae
    obtain ⟨s, hs⟩ := hbe
    have hab : a = b := by omega
    exact hmin i (by omega) ((direct_iff i t).mpr ⟨hab, by omega⟩)
  · -- EO
    left
    rw [step_of_even hae, step_of_odd hbe] at heq
    rw [if_pos hae, if_neg hbe] at hcount
    obtain ⟨r, hr⟩ := hae
    have hodd : b % 2 = 1 := by
      rw [Nat.even_iff] at hbe; omega
    exact ⟨by omega, hbe, by omega⟩
  · -- OE
    right
    rw [step_of_odd hae, step_of_even hbe] at heq
    rw [if_neg hae, if_pos hbe] at hcount
    obtain ⟨s, hs⟩ := hbe
    have hodd : a % 2 = 1 := by
      rw [Nat.even_iff] at hae; omega
    exact ⟨by omega, hae, by omega⟩
  · -- OO: previous state already direct
    exfalso
    rw [step_of_odd hae, step_of_odd hbe] at heq
    rw [if_neg hae, if_neg hbe] at hcount
    have haodd : a % 2 = 1 := by
      rw [Nat.even_iff] at hae; omega
    have hbodd : b % 2 = 1 := by
      rw [Nat.even_iff] at hbe; omega
    have hab : a = b := by omega
    exact hmin i (by omega) ((direct_iff i t).mpr ⟨hab, by omega⟩)

/-- Theorem 1, converse EO. -/
theorem direct_of_EO {i t : ℕ}
    (hrel : shortcutStep^[i] (V t) = 3 * shortcutStep^[i] (W t) + 1)
    (hbe : ¬ Even (shortcutStep^[i] (W t)))
    (hcount : oddCount i (W t) = oddCount i (V t)) :
    Direct (i + 1) t := by
  rw [direct_iff]
  have hae : Even (shortcutStep^[i] (V t)) := by
    rw [hrel]; exact ⟨(3 * shortcutStep^[i] (W t) + 2) / 2, by
      have : shortcutStep^[i] (W t) % 2 = 1 := by
        rw [Nat.even_iff] at hbe; omega
      omega⟩
  constructor
  · rw [iterate_succ, iterate_succ, step_of_even hae, step_of_odd hbe, hrel]
  · rw [oddCount_succ_last, oddCount_succ_last, if_pos hae, if_neg hbe]
    omega

/-- Theorem 1, converse OE. -/
theorem direct_of_OE {i t : ℕ}
    (hrel : shortcutStep^[i] (W t) = 3 * shortcutStep^[i] (V t) + 1)
    (hae : ¬ Even (shortcutStep^[i] (V t)))
    (hcount : oddCount i (W t) = oddCount i (V t) + 2) :
    Direct (i + 1) t := by
  rw [direct_iff]
  have hbe : Even (shortcutStep^[i] (W t)) := by
    rw [hrel]; exact ⟨(3 * shortcutStep^[i] (V t) + 2) / 2, by
      have : shortcutStep^[i] (V t) % 2 = 1 := by
        rw [Nat.even_iff] at hae; omega
      omega⟩
  constructor
  · rw [iterate_succ, iterate_succ, step_of_odd hae, step_of_even hbe, hrel]
  · rw [oddCount_succ_last, oddCount_succ_last, if_neg hae, if_pos hbe]
    omega

/-- The difference `d i t = a i - 3 * b i` as an integer. -/
def dval (i t : ℕ) : ℤ :=
  (shortcutStep^[i] (V t) : ℤ) - 3 * (shortcutStep^[i] (W t) : ℤ)

theorem dval_zero (t : ℕ) : dval 0 t = 20 := by
  unfold dval V W
  simp only [iterate_zero, id]
  norm_num
  ring

theorem not_split_iff {i t : ℕ} :
    ¬ Split i t ↔
      (Even (shortcutStep^[i] (V t)) ↔ Even (shortcutStep^[i] (W t))) := by
  unfold Split
  constructor
  · intro h
    by_cases ha : Even (shortcutStep^[i] (V t)) <;>
      by_cases hb : Even (shortcutStep^[i] (W t))
    · exact ⟨fun _ => hb, fun _ => ha⟩
    · exact absurd (Or.inl ⟨ha, hb⟩) h
    · exact absurd (Or.inr ⟨ha, hb⟩) h
    · exact ⟨fun hh => absurd hh ha, fun hh => absurd hh hb⟩
  · intro h hh
    rcases hh with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hb (h.mp ha)
    · exact ha (h.mpr hb)

/-- Transition of `d` at an equal-parity state. -/
theorem dval_succ_of_equal {i t : ℕ} (h : ¬ Split i t) :
    dval (i + 1) t ∈ ({20, 10, 14, 5, 7, 29} : Finset ℤ) ∨
      dval i t ∉ ({20, 10, 14} : Finset ℤ) := by
  rw [not_split_iff] at h
  by_cases ha : Even (shortcutStep^[i] (V t))
  · have hb : Even (shortcutStep^[i] (W t)) := h.mp ha
    by_cases hd : dval i t ∈ ({20, 10, 14} : Finset ℤ)
    · left
      obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hb
      unfold dval at hd ⊢
      rw [iterate_succ, iterate_succ, step_of_even ⟨r, hr⟩,
        step_of_even ⟨s, hs⟩]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      have h1 : (shortcutStep^[i] (V t) : ℤ) = 2 * r := by
        rw [hr]; push_cast; ring
      have h2 : (shortcutStep^[i] (W t) : ℤ) = 2 * s := by
        rw [hs]; push_cast; ring
      have h3 : ((r + r) / 2 : ℕ) = r := by omega
      have h4 : ((s + s) / 2 : ℕ) = s := by omega
      rw [hr, hs, h3, h4]
      push_cast
      rcases hd with hd | hd | hd <;> omega
    · right; exact hd
  · have hb : ¬ Even (shortcutStep^[i] (W t)) := fun hh => ha (h.mpr hh)
    by_cases hd : dval i t ∈ ({20, 10, 14} : Finset ℤ)
    · left
      unfold dval at hd ⊢
      rw [iterate_succ, iterate_succ, step_of_odd ha, step_of_odd hb]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd ⊢
      have haodd : shortcutStep^[i] (V t) % 2 = 1 := by
        rw [Nat.even_iff] at ha; omega
      have hbodd : shortcutStep^[i] (W t) % 2 = 1 := by
        rw [Nat.even_iff] at hb; omega
      rcases hd with hd | hd | hd <;>
        · have hcast : ((3 * shortcutStep^[i] (V t) + 1) / 2 : ℕ) =
              (3 * shortcutStep^[i] (V t) + 1 - 1) / 2 + 1 := by omega
          omega
    · right; exact hd

/-- Theorem 2, first part: at equal-parity states before any split,
`d ∈ {20, 10, 14}`. -/
theorem dval_mem_of_no_split {i t : ℕ}
    (h : ∀ m, m ≤ i → ¬ Split m t) :
    dval i t = 20 ∨ dval i t = 10 ∨ dval i t = 14 := by
  induction i with
  | zero => left; exact dval_zero t
  | succ i ih =>
    have hi := ih (fun m hm => h m (by omega))
    have htrans := dval_succ_of_equal (h i (by omega))
    have hdmem : dval i t ∈ ({20, 10, 14} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hi with h | h | h <;> rw [h] <;> simp
    rcases htrans with hnext | hnot
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hnext
      rcases hnext with h1 | h1 | h1 | h1 | h1 | h1
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
      · -- d = 5 is odd, so state i+1 is split, contradiction
        exfalso
        have hpar := (not_split_iff.mp (h (i + 1) le_rfl))
        unfold dval at h1
        by_cases ha : Even (shortcutStep^[i + 1] (V t)) <;>
          by_cases hb : Even (shortcutStep^[i + 1] (W t))
        · obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hb; omega
        · exact hb (hpar.mp ha)
        · exact ha (hpar.mpr hb)
        · have h1' : shortcutStep^[i + 1] (V t) % 2 = 1 := by
            rw [Nat.even_iff] at ha; omega
          have h2' : shortcutStep^[i + 1] (W t) % 2 = 1 := by
            rw [Nat.even_iff] at hb; omega
          omega
      · exfalso
        have hpar := (not_split_iff.mp (h (i + 1) le_rfl))
        unfold dval at h1
        by_cases ha : Even (shortcutStep^[i + 1] (V t)) <;>
          by_cases hb : Even (shortcutStep^[i + 1] (W t))
        · obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hb; omega
        · exact hb (hpar.mp ha)
        · exact ha (hpar.mpr hb)
        · have h1' : shortcutStep^[i + 1] (V t) % 2 = 1 := by
            rw [Nat.even_iff] at ha; omega
          have h2' : shortcutStep^[i + 1] (W t) % 2 = 1 := by
            rw [Nat.even_iff] at hb; omega
          omega
      · exfalso
        have hpar := (not_split_iff.mp (h (i + 1) le_rfl))
        unfold dval at h1
        by_cases ha : Even (shortcutStep^[i + 1] (V t)) <;>
          by_cases hb : Even (shortcutStep^[i + 1] (W t))
        · obtain ⟨r, hr⟩ := ha; obtain ⟨s, hs⟩ := hb; omega
        · exact hb (hpar.mp ha)
        · exact ha (hpar.mpr hb)
        · have h1' : shortcutStep^[i + 1] (V t) % 2 = 1 := by
            rw [Nat.even_iff] at ha; omega
          have h2' : shortcutStep^[i + 1] (W t) % 2 = 1 := by
            rw [Nat.even_iff] at hb; omega
          omega
    · exact absurd hdmem hnot

theorem dval_ne_one_of_no_split_before {i t : ℕ}
    (h : ∀ m, m < i → ¬ Split m t) : dval i t ≠ 1 := by
  cases i with
  | zero => rw [dval_zero]; norm_num
  | succ i =>
    have hd := dval_mem_of_no_split (i := i)
      (fun m hm => h m (by omega))
    have htrans := dval_succ_of_equal (h i (by omega))
    have hdmem : dval i t ∈ ({20, 10, 14} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hd with h1 | h1 | h1 <;> rw [h1] <;> simp
    rcases htrans with hnext | hnot
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hnext
      omega
    · exact absurd hdmem hnot

/-- Parity/abs bookkeeping for `k = oW - oV` against split count. -/
theorem count_bookkeeping (i t : ℕ) :
    Even ((oddCount i (W t) : ℤ) - oddCount i (V t) + splitCount i t) ∧
      |(oddCount i (W t) : ℤ) - oddCount i (V t)| ≤ splitCount i t := by
  induction i with
  | zero => simp [oddCount, splitCount]
  | succ i ih =>
    obtain ⟨hpar, habs⟩ := ih
    rw [oddCount_succ_last, oddCount_succ_last]
    have hsc : splitCount (i + 1) t =
        splitCount i t + (if Split i t then 1 else 0) := rfl
    rw [hsc]
    by_cases ha : Even (shortcutStep^[i] (V t)) <;>
      by_cases hb : Even (shortcutStep^[i] (W t))
    · have hns : ¬ Split i t := by
        rw [not_split_iff]; exact ⟨fun _ => hb, fun _ => ha⟩
      rw [if_pos ha, if_pos hb, if_neg hns]
      constructor
      · simpa using hpar
      · simpa using habs
    · have hs : Split i t := Or.inl ⟨ha, hb⟩
      rw [if_pos ha, if_neg hb, if_pos hs]
      obtain ⟨r, hr⟩ := hpar
      constructor
      · refine ⟨r + 1, ?_⟩; push_cast; omega
      · rw [abs_le] at habs ⊢
        push_cast at habs ⊢
        constructor <;> omega
    · have hs : Split i t := Or.inr ⟨ha, hb⟩
      rw [if_neg ha, if_pos hb, if_pos hs]
      obtain ⟨r, hr⟩ := hpar
      constructor
      · refine ⟨r, ?_⟩; push_cast; omega
      · rw [abs_le] at habs ⊢
        push_cast at habs ⊢
        constructor <;> omega
    · have hns : ¬ Split i t := by
        rw [not_split_iff]
        exact ⟨fun hh => absurd hh ha, fun hh => absurd hh hb⟩
      rw [if_neg ha, if_neg hb, if_neg hns]
      constructor
      · simpa using hpar
      · simpa using habs

/-- Theorem 2, corollary: a prefix-minimal direct merger has at
least two split steps strictly before the merger step. -/
theorem two_splits_before_minimal_merger {j t : ℕ} (hj : 1 ≤ j)
    (hdir : Direct j t) (hmin : ∀ i, i < j → ¬ Direct i t) :
    2 ≤ splitCount (j - 1) t := by
  rcases merger_classification hj hdir hmin with
    ⟨hrel, -, hcount⟩ | ⟨hrel, -, hcount⟩
  · -- EO: k = 0, split count even and nonzero
    obtain ⟨hpar, -⟩ := count_bookkeeping (j - 1) t
    rw [hcount] at hpar
    simp only [Nat.cast_sub (le_of_eq hcount.symm), sub_self,
      zero_add] at hpar
    by_contra hlt
    push_neg at hlt
    interval_cases hsc : splitCount (j - 1) t
    · -- no splits: d ∈ {20,10,14}, but EO gives d = 1
      have hnosplit : ∀ m, m < j - 1 → ¬ Split m t := by
        intro m hm hsplit
        have hmono : ∀ a b, a ≤ b → splitCount a t ≤ splitCount b t := by
          intro a b hab
          induction b with
          | zero =>
            have : a = 0 := by omega
            subst this; exact le_rfl
          | succ b ihb =>
            by_cases hcase : a ≤ b
            · exact le_trans (ihb hcase) (by
                have h1 : splitCount (b + 1) t =
                    splitCount b t + (if Split b t then 1 else 0) := rfl
                omega)
            · have : a = b + 1 := by omega
              subst this; exact le_rfl
        have hle := hmono (m + 1) (j - 1) hm
        have h1 : splitCount (m + 1) t = splitCount m t + 1 := by
          have h2 : splitCount (m + 1) t =
              splitCount m t + (if Split m t then 1 else 0) := rfl
          rw [if_pos hsplit] at h2; exact h2
        omega
      have hd := dval_ne_one_of_no_split_before hnosplit
      unfold dval at hd
      omega
    · obtain ⟨r, hr⟩ := hpar; omega
  · -- OE: k = 2, so split count ≥ 2
    obtain ⟨-, habs⟩ := count_bookkeeping (j - 1) t
    rw [hcount] at habs
    have h1 : ((oddCount (j - 1) (V t) + 2 : ℕ) : ℤ) -
        oddCount (j - 1) (V t) = 2 := by push_cast; ring
    rw [h1] at habs
    have h2 : (2 : ℤ) ≤ splitCount (j - 1) t := by
      rwa [abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)] at habs
    exact_mod_cast h2

/-- Affine formula with the offset bound `3c < 3^o * 2^j`. -/
theorem affine_formula (j x : ℕ) :
    ∃ c : ℕ, 2 ^ j * shortcutStep^[j] x =
        3 ^ oddCount j x * x + c ∧
      3 * c < 3 ^ oddCount j x * 2 ^ j := by
  induction j generalizing x with
  | zero => exact ⟨0, by simp [oddCount], by simp [oddCount]⟩
  | succ j ih =>
    obtain ⟨c, hc, hclt⟩ := ih (shortcutStep x)
    by_cases he : Even x
    · refine ⟨2 * c, ?_, ?_⟩
      · have h1 : oddCount (j + 1) x = oddCount j (shortcutStep x) := by
          rw [show oddCount (j + 1) x =
            (if Even x then 0 else 1) + oddCount j (shortcutStep x) from rfl,
            if_pos he]; simp
        rw [h1, pow_succ, Function.iterate_succ_apply]
        have h2 : 2 * (2 ^ j * shortcutStep^[j] (shortcutStep x)) =
            2 * (3 ^ oddCount j (shortcutStep x) * shortcutStep x + c) := by
          rw [hc]
        have h3 : shortcutStep x = x / 2 := step_of_even he
        obtain ⟨r, hr⟩ := he
        have h4 : 3 ^ oddCount j (shortcutStep x) * x =
            2 * (3 ^ oddCount j (shortcutStep x) * shortcutStep x) := by
          rw [h3, hr]
          have : (r + r) / 2 = r := by omega
          rw [this]; ring
        linear_combination h2 - h4
      · have h1 : oddCount (j + 1) x = oddCount j (shortcutStep x) := by
          rw [show oddCount (j + 1) x =
            (if Even x then 0 else 1) + oddCount j (shortcutStep x) from rfl,
            if_pos he]; simp
        rw [h1, pow_succ]
        have h5 : 3 ^ oddCount j (shortcutStep x) * (2 ^ j * 2) =
            2 * (3 ^ oddCount j (shortcutStep x) * 2 ^ j) := by ring
        omega
    · refine ⟨3 ^ oddCount j (shortcutStep x) + 2 * c, ?_, ?_⟩
      · have h1 : oddCount (j + 1) x =
            oddCount j (shortcutStep x) + 1 := by
          rw [show oddCount (j + 1) x =
            (if Even x then 0 else 1) + oddCount j (shortcutStep x) from rfl,
            if_neg he]; omega
        rw [h1, pow_succ, Function.iterate_succ_apply, pow_succ]
        have h3 : 2 * shortcutStep x = 3 * x + 1 := by
          rw [step_of_odd he]
          have : x % 2 = 1 := by rw [Nat.even_iff] at he; omega
          omega
        have h4 : 2 ^ j * (2 * shortcutStep^[j] (shortcutStep x)) =
            2 * (3 ^ oddCount j (shortcutStep x) * shortcutStep x + c) := by
          linear_combination 2 * hc
        have h5 : 3 ^ oddCount j (shortcutStep x) * (2 * shortcutStep x) =
            3 ^ oddCount j (shortcutStep x) * (3 * x + 1) := by rw [h3]
        nlinarith [hc, h5]
      · have h1 : oddCount (j + 1) x =
            oddCount j (shortcutStep x) + 1 := by
          rw [show oddCount (j + 1) x =
            (if Even x then 0 else 1) + oddCount j (shortcutStep x) from rfl,
            if_neg he]; omega
        rw [h1, pow_succ, pow_succ]
        have hpos : 0 < 3 ^ oddCount j (shortcutStep x) :=
          pow_pos (by norm_num) _
        have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
        nlinarith [hclt, hpos, h2j,
          mul_le_mul_of_nonneg_left h2j (Nat.zero_le
            (3 ^ oddCount j (shortcutStep x)))]

/-- Theorem 3: equality of iterates up to clock 35 implies Direct. -/
theorem direct_of_eq_le_35 {j t : ℕ} (hj : j ≤ 35)
    (heq : shortcutStep^[j] (V t) = shortcutStep^[j] (W t)) :
    Direct j t := by
  rw [direct_iff]
  refine ⟨heq, ?_⟩
  by_cases ht : t = 0
  · subst ht
    exfalso
    have hcheck : (List.range 36).all
        (fun j => shortcutStep^[j] 566 != shortcutStep^[j] 182) = true := by
      decide
    have hmem : j ∈ List.range 36 := List.mem_range.mpr (by omega)
    have := List.all_eq_true.mp hcheck j hmem
    simp only [bne_iff_ne, ne_eq] at this
    exact this (by simpa [V, W] using heq)
  · obtain ⟨cV, hcV, hcVlt⟩ := affine_formula j (V t)
    obtain ⟨cW, hcW, hcWlt⟩ := affine_formula j (W t)
    have hE : 3 ^ oddCount j (V t) * V t + cV =
        3 ^ oddCount j (W t) * W t + cW := by
      rw [← hcV, ← hcW, heq]
    by_contra hne
    -- cases on oddCount difference
    rcases lt_trichotomy (oddCount j (W t)) (oddCount j (V t) + 1) with
      hlt | heq2 | hgt
    · -- oW ≤ oV
      obtain ⟨d, hd⟩ : ∃ d, oddCount j (V t) = oddCount j (W t) + d :=
        ⟨oddCount j (V t) - oddCount j (W t), by omega⟩
      rw [hd, pow_add] at hE hcVlt
      have hP : 0 < 3 ^ oddCount j (W t) :=
        pow_pos (by norm_num) _
      have hQ : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
      have hVW : V t = 566 + 3 ^ 22 * t := rfl
      have hWW : W t = 182 + 3 ^ 21 * t := rfl
      have h2j : 2 ^ j ≤ 2 ^ 35 := Nat.pow_le_pow_right (by norm_num) hj
      have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
      nlinarith [hE, hcWlt, hP, hQ, h2j, ht1,
        Nat.mul_le_mul_left (3 ^ oddCount j (W t)) hQ]
    · exact hne heq2
    · -- oW ≥ oV + 2
      obtain ⟨d, hd⟩ : ∃ d, oddCount j (W t) = oddCount j (V t) + 2 + d :=
        ⟨oddCount j (W t) - (oddCount j (V t) + 2), by omega⟩
      rw [hd] at hE hcWlt
      have hP : 0 < 3 ^ oddCount j (V t) :=
        pow_pos (by norm_num) _
      have hQ : 1 ≤ 3 ^ d := Nat.one_le_pow d 3 (by norm_num)
      have h2j : 2 ^ j ≤ 2 ^ 35 := Nat.pow_le_pow_right (by norm_num) hj
      have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
      have hpow : 3 ^ (oddCount j (V t) + 2 + d) =
          3 ^ oddCount j (V t) * (9 * 3 ^ d) := by
        rw [pow_add, pow_add]; ring
      rw [hpow] at hE hcWlt
      have hVW : V t = 566 + 3 ^ 22 * t := rfl
      have hWW : W t = 182 + 3 ^ 21 * t := rfl
      nlinarith [hE, hVW, hWW, hcVlt, hP, hQ, h2j, ht1,
        Nat.mul_le_mul_left (3 ^ oddCount j (V t)) hQ,
        Nat.mul_le_mul_left (3 ^ oddCount j (V t) * 9) hQ,
        mul_le_mul_of_nonneg_left ht1 (Nat.zero_le (3 ^ 21)),
        mul_le_mul_of_nonneg_left ht1
          (Nat.zero_le (3 ^ oddCount j (V t) * (9 * 3 ^ d) * 3 ^ 21))]

end CollatzConjecture.GuardedBridgeDirectStructure
