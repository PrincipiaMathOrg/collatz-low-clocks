import Mathlib

/-! Edge-cell refutation for the `rho = 5`, `beta = 4` prefix-pair cells
(definitions from note n-ade61d8bbb): `A_t` is the set of surviving
residues mod `2^t` (parity word of length `t`, heights `3^(o_j) > 2^j` at
every prefix `j`), `W_{t,o}` counts survivors with odd count `o`, and
`cell_t(o,o')` counts survivors `a` with `o(a) = o` and
`(5a+4) mod 2^t` surviving with odd count `o'`.

Proved here: `W_{t,t} = 1` and `cell_t(t,t) = 1` (only `a = 2^t - 1`), so
the ratio `cell_t(t,t) * 2^t / (W_{t,t} * W_{t,t})` is exactly `2^t`;
`W_{t,o} <= C(t,o)`; and consequently no fixed `C, A` satisfy
`cell_t(o,o') * 2^t <= C * t^A * W_{t,o} * W_{t,o'}` for all `t,o,o'`.

Not proved here (named remainder): the entropy edge bound
`sum_{o > 0.7t} W_{t,o} <= t * 2^(0.88129t)`, which needs the binary
entropy estimate `C(t,o) <= 2^(t * H2(o/t))`; and the bulk bound `(*)`
for `o,o' <= 0.7t`. -/

namespace CollatzConjecture.EdgeCellRefutation

open Finset

/-- Number of odd bits among the first `t` bits (least significant bit
first) of `a`. -/
def oddCount (t a : ℕ) : ℕ :=
  ((Finset.range t).filter (fun j => (a / 2 ^ j) % 2 = 1)).card

/-- Survival: `2^j < 3^(oddCount j a)` at every prefix length
`1 <= j <= t`. -/
abbrev survives (t a : ℕ) : Prop :=
  ∀ j ∈ Finset.Icc 1 t, 2 ^ j < 3 ^ (oddCount j a)

/-- Surviving residues mod `2^t`. -/
def survSet (t : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ t)).filter (fun a => survives t a)

/-- `W_{t,o}`: survivors mod `2^t` with odd count `o`. -/
def wCount (t o : ℕ) : ℕ :=
  ((survSet t).filter (fun a => oddCount t a = o)).card

/-- `cell_t(o,o')` for `rho = 5`, `beta = 4`. -/
def cellCount (t o o' : ℕ) : ℕ :=
  ((survSet t).filter (fun a => oddCount t a = o ∧
    (5 * a + 4) % (2 ^ t) ∈ survSet t ∧
    oddCount t ((5 * a + 4) % (2 ^ t)) = o')).card

theorem oddCount_succ (t a : ℕ) :
    oddCount (t + 1) a = oddCount t a + (if (a / 2 ^ t) % 2 = 1 then 1 else 0) := by
  unfold oddCount
  have hrs : Finset.range (t + 1) = insert t (Finset.range t) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hrs, Finset.filter_insert]
  by_cases h : (a / 2 ^ t) % 2 = 1
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h, if_neg h]
    simp

theorem oddCount_le (t a : ℕ) : oddCount t a ≤ t := by
  unfold oddCount
  calc ((Finset.range t).filter (fun j => (a / 2 ^ j) % 2 = 1)).card
      ≤ (Finset.range t).card := Finset.card_filter_le _ _
    _ = t := Finset.card_range t

theorem oddCount_eq_t_iff {t a : ℕ} :
    oddCount t a = t ↔ ∀ j < t, (a / 2 ^ j) % 2 = 1 := by
  unfold oddCount
  constructor
  · intro h j hj
    have hsub : (Finset.range t).filter (fun j => (a / 2 ^ j) % 2 = 1) ⊆ Finset.range t :=
      Finset.filter_subset _ _
    have heq : (Finset.range t).filter (fun j => (a / 2 ^ j) % 2 = 1) = Finset.range t := by
      apply Finset.eq_of_subset_of_card_le hsub
      simp [Finset.card_range, h]
    have : j ∈ (Finset.range t).filter (fun j => (a / 2 ^ j) % 2 = 1) := by
      rw [heq]; exact Finset.mem_range.mpr hj
    exact (Finset.mem_filter.mp this).2
  · intro h
    have : (Finset.range t).filter (fun j => (a / 2 ^ j) % 2 = 1) = Finset.range t :=
      Finset.filter_true_of_mem (fun j hj => h j (Finset.mem_range.mp hj))
    rw [this, Finset.card_range]

theorem bit_two_pow_sub_one {t j : ℕ} (hj : j < t) : ((2 ^ t - 1) / 2 ^ j) % 2 = 1 := by
  have hjt : j ≤ t := le_of_lt hj
  have h1 : (2 : ℕ) ^ j * 2 ^ (t - j) = 2 ^ t := by
    rw [← pow_add]; congr 1; omega
  have hX : (0 : ℕ) < 2 ^ j := by positivity
  have hdecomp : 2 ^ t - 1 = (2 ^ j - 1) + 2 ^ j * (2 ^ (t - j) - 1) := by
    obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 ^ (t - j) ≠ 0 by positivity)
    rw [hy, Nat.mul_succ] at h1
    rw [hy, Nat.succ_sub_one]
    omega
  have hdiv : (2 ^ t - 1) / 2 ^ j = 2 ^ (t - j) - 1 := by
    rw [hdecomp, Nat.add_mul_div_left _ _ hX, Nat.div_eq_of_lt (by omega : 2 ^ j - 1 < 2 ^ j),
      Nat.zero_add]
  rw [hdiv]
  obtain ⟨s, hs, hs1⟩ : ∃ s, 2 ^ (t - j) = 2 * s ∧ 1 ≤ s := by
    refine ⟨2 ^ (t - j - 1), ?_, one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)⟩
    nth_rewrite 1 [show t - j = (t - j - 1) + 1 from by omega]
    rw [pow_succ, Nat.mul_comm]
  rw [hs]
  have he : 2 * s - 1 = 1 + (s - 1) * 2 := by omega
  rw [he, Nat.add_mul_mod_self_right]

theorem oddCount_two_pow_sub_one_le {t j : ℕ} (hj : j ≤ t) :
    oddCount j (2 ^ t - 1) = j := by
  unfold oddCount
  have : (Finset.range j).filter (fun i => ((2 ^ t - 1) / 2 ^ i) % 2 = 1) = Finset.range j :=
    Finset.filter_true_of_mem (fun i hi => bit_two_pow_sub_one (lt_of_lt_of_le (Finset.mem_range.mp hi) hj))
  rw [this, Finset.card_range]

theorem two_pow_lt_three_pow : ∀ {j : ℕ}, 1 ≤ j → 2 ^ j < 3 ^ j := by
  intro j
  induction j with
  | zero => intro h; omega
  | succ k ih =>
    intro _
    have hk : 1 ≤ k ∨ k = 0 := by omega
    rcases hk with hk | rfl
    · have h := ih hk
      rw [pow_succ, pow_succ]
      have hpos : (0 : ℕ) < 3 ^ k := by positivity
      nlinarith [h]
    · norm_num

theorem survives_two_pow_sub_one (t : ℕ) : survives t (2 ^ t - 1) := by
  intro j hj
  rw [Finset.mem_Icc] at hj
  rw [oddCount_two_pow_sub_one_le hj.2]
  exact two_pow_lt_three_pow hj.1

theorem two_pow_sub_one_mem_survSet (t : ℕ) : 2 ^ t - 1 ∈ survSet t := by
  unfold survSet
  rw [Finset.mem_filter]
  constructor
  · rw [Finset.mem_range]
    have : (0 : ℕ) < 2 ^ t := by positivity
    omega
  · exact survives_two_pow_sub_one t

theorem lt_two_pow_of_mem_survSet {t a : ℕ} (h : a ∈ survSet t) : a < 2 ^ t := by
  simp only [survSet, Finset.mem_filter, Finset.mem_range] at h
  exact h.1

theorem div_mod_two_pow {a t j : ℕ} (hj : j ≤ t) :
    (a % 2 ^ t) / 2 ^ j = (a / 2 ^ j) % 2 ^ (t - j) := by
  have hpow : (0 : ℕ) < 2 ^ j := by positivity
  have h2t : (2 : ℕ) ^ t = 2 ^ j * 2 ^ (t - j) := by
    rw [← pow_add]; congr 1; omega
  have ha : a = 2 ^ t * (a / 2 ^ t) + a % 2 ^ t := (Nat.div_add_mod a (2 ^ t)).symm
  have hlt : (a % 2 ^ t) / 2 ^ j < 2 ^ (t - j) := by
    apply Nat.div_lt_of_lt_mul
    rw [← h2t]
    exact Nat.mod_lt _ (by positivity)
  have hdiv : a / 2 ^ j = (a % 2 ^ t) / 2 ^ j + (a / 2 ^ t) * 2 ^ (t - j) := by
    calc a / 2 ^ j = (2 ^ t * (a / 2 ^ t) + a % 2 ^ t) / 2 ^ j := by conv_lhs => rw [ha]
      _ = (2 ^ j * ((a / 2 ^ t) * 2 ^ (t - j)) + a % 2 ^ t) / 2 ^ j := by
          congr 1
          congr 1
          nth_rewrite 1 [h2t]
          ring
      _ = (a % 2 ^ t) / 2 ^ j + (a / 2 ^ t) * 2 ^ (t - j) := by
          rw [add_comm (2 ^ j * ((a / 2 ^ t) * 2 ^ (t - j))) (a % 2 ^ t),
            Nat.add_mul_div_left _ _ hpow]
  rw [hdiv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

theorem bit_mod_two_pow {a t j : ℕ} (hj : j < t) :
    ((a % 2 ^ t) / 2 ^ j) % 2 = (a / 2 ^ j) % 2 := by
  have hdvd : (2 : ℕ) ∣ 2 ^ (t - j) := by
    obtain ⟨k, hk⟩ : ∃ k, t - j = k + 1 := ⟨t - j - 1, by omega⟩
    rw [hk, pow_succ]
    exact dvd_mul_left 2 _
  rw [div_mod_two_pow (le_of_lt hj), Nat.mod_mod_of_dvd _ hdvd]

theorem eq_two_pow_sub_one_of_oddCount_eq {t a : ℕ} (ha : a < 2 ^ t)
    (h : oddCount t a = t) : a = 2 ^ t - 1 := by
  induction t generalizing a with
  | zero =>
    have : a = 0 := by simp at ha; omega
    simp [this]
  | succ t ih =>
    have hbits : ∀ j < t + 1, (a / 2 ^ j) % 2 = 1 := oddCount_eq_t_iff.mp h
    have hb : a % 2 ^ t = 2 ^ t - 1 := by
      apply ih (Nat.mod_lt _ (by positivity : (0 : ℕ) < 2 ^ t))
      rw [oddCount_eq_t_iff]
      intro j hj
      rw [bit_mod_two_pow hj]
      exact hbits j (lt_trans hj (Nat.lt_succ_self t))
    have hbit_t : (a / 2 ^ t) % 2 = 1 := hbits t (Nat.lt_succ_self t)
    have hai : a / 2 ^ t = 1 := by
      have hlt : a / 2 ^ t < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity : (0 : ℕ) < 2 ^ t)]
        have h2 : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
        omega
      interval_cases h : a / 2 ^ t
      · exact absurd hbit_t (by decide)
      · rfl
    have hdecomp : a = a % 2 ^ t + 2 ^ t := by
      have hdm := Nat.div_add_mod a (2 ^ t)
      rw [hai] at hdm
      omega
    rw [hdecomp, hb]
    have h2 : (2 : ℕ) ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ]; ring
    have hpos : (0 : ℕ) < 2 ^ t := by positivity
    omega

theorem bit_add_two_pow_lt {b t j : ℕ} (hj : j < t) :
    ((b + 2 ^ t) / 2 ^ j) % 2 = (b / 2 ^ j) % 2 := by
  have hpow : (0 : ℕ) < 2 ^ j := by positivity
  have h2t : (2 : ℕ) ^ t = 2 ^ j * 2 ^ (t - j) := by
    rw [← pow_add]; congr 1; omega
  have hdiv : (b + 2 ^ t) / 2 ^ j = b / 2 ^ j + 2 ^ (t - j) := by
    rw [h2t, Nat.add_mul_div_left _ _ hpow]
  rw [hdiv]
  have hEven : (2 ^ (t - j)) % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, t - j = k + 1 := ⟨t - j - 1, by omega⟩
    rw [hk, pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_mod_right]
  calc (b / 2 ^ j + 2 ^ (t - j)) % 2 = ((b / 2 ^ j) % 2 + (2 ^ (t - j)) % 2) % 2 :=
        Nat.add_mod _ _ _
    _ = (b / 2 ^ j) % 2 := by rw [hEven, Nat.add_zero, Nat.mod_mod]

theorem oddCount_add_two_pow {b t : ℕ} (hb : b < 2 ^ t) :
    oddCount (t + 1) (b + 2 ^ t) = oddCount t b + 1 := by
  have hpow : (0 : ℕ) < 2 ^ t := by positivity
  have hbit_t : ((b + 2 ^ t) / 2 ^ t) % 2 = 1 := by
    have h1 : (b + 2 ^ t) / 2 ^ t = 1 := by
      have hrw : b + 2 ^ t = b + 2 ^ t * 1 := by rw [Nat.mul_one]
      rw [hrw, Nat.add_mul_div_left _ _ hpow, Nat.div_eq_of_lt hb]
    rw [h1]
  have hodd_t : oddCount t (b + 2 ^ t) = oddCount t b := by
    unfold oddCount
    congr 1
    apply Finset.filter_congr
    intro j hj
    rw [bit_add_two_pow_lt (Finset.mem_range.mp hj)]
  rw [oddCount_succ, hodd_t, if_pos hbit_t]

theorem oddCount_succ_of_lt {a t : ℕ} (ha : a < 2 ^ t) :
    oddCount (t + 1) a = oddCount t a := by
  have hb0 : ¬ ((a / 2 ^ t) % 2 = 1) := by
    rw [Nat.div_eq_of_lt ha]; decide
  rw [oddCount_succ, if_neg hb0, Nat.add_zero]

theorem card_oddCount_eq : ∀ t o : ℕ,
    ((Finset.range (2 ^ t)).filter (fun a => oddCount t a = o)).card = Nat.choose t o := by
  intro t
  induction t with
  | zero =>
    intro o
    cases o with
    | zero => simp [oddCount]
    | succ o => simp [oddCount]
  | succ t ih =>
    intro o
    have hpow : (0 : ℕ) < 2 ^ t := by positivity
    have h2 : (2 : ℕ) ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
    have hsplit : Finset.range (2 ^ (t + 1)) =
        Finset.range (2 ^ t) ∪ (Finset.range (2 ^ t)).image (· + 2 ^ t) := by
      ext a
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro h
        by_cases ha : a < 2 ^ t
        · exact Or.inl ha
        · exact Or.inr ⟨a - 2 ^ t, by omega, by omega⟩
      · rintro (h | ⟨b, hb, rfl⟩)
        · omega
        · omega
    have hdisj : Disjoint (Finset.range (2 ^ t) |>.filter (fun a => oddCount (t + 1) a = o))
        (((Finset.range (2 ^ t)).image (· + 2 ^ t)).filter (fun a => oddCount (t + 1) a = o)) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rw [Finset.mem_filter] at ha hb
      have ha1 : a < 2 ^ t := Finset.mem_range.mp ha.1
      obtain ⟨b, hb1, hba⟩ := Finset.mem_image.mp hb.1
      have hb2 : b < 2 ^ t := Finset.mem_range.mp hb1
      omega
    have h1 : ((Finset.range (2 ^ t)).filter (fun a => oddCount (t + 1) a = o)).card =
        Nat.choose t o := by
      have heq : (Finset.range (2 ^ t)).filter (fun a => oddCount (t + 1) a = o) =
          (Finset.range (2 ^ t)).filter (fun a => oddCount t a = o) := by
        apply Finset.filter_congr
        intro a ha
        rw [oddCount_succ_of_lt (Finset.mem_range.mp ha)]
      rw [heq]; exact ih o
    have h2c : (((Finset.range (2 ^ t)).image (· + 2 ^ t)).filter
        (fun a => oddCount (t + 1) a = o)).card =
        (if o = 0 then 0 else Nat.choose t (o - 1)) := by
      cases o with
      | zero =>
        rw [if_pos rfl, Finset.card_eq_zero, Finset.filter_false_of_mem]
        intro a ha
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
        rw [oddCount_add_two_pow (Finset.mem_range.mp hb)]
        exact Nat.succ_ne_zero _
      | succ o =>
        rw [if_neg (Nat.succ_ne_zero o)]
        have hbij : (((Finset.range (2 ^ t)).image (· + 2 ^ t)).filter
            (fun a => oddCount (t + 1) a = o + 1)).card =
            ((Finset.range (2 ^ t)).filter (fun b => oddCount t b = o)).card := by
          apply Finset.card_bij (fun a _ => a - 2 ^ t)
          · intro a ha
            obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
            obtain ⟨b, hb1, rfl⟩ := Finset.mem_image.mp ha1
            rw [oddCount_add_two_pow (Finset.mem_range.mp hb1)] at ha2
            show (b + 2 ^ t) - 2 ^ t ∈ (Finset.range (2 ^ t)).filter (fun b => oddCount t b = o)
            rw [Nat.add_sub_cancel]
            exact Finset.mem_filter.mpr ⟨hb1, by omega⟩
          · intro a₁ ha₁ a₂ ha₂ h
            obtain ⟨b₁, hb1, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha₁).1
            obtain ⟨b₂, hb2, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha₂).1
            simp only [Nat.add_sub_cancel] at h
            omega
          · intro b hb
            obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
            refine ⟨b + 2 ^ t, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨b, hb1, rfl⟩, ?_⟩, ?_⟩
            · show oddCount (t + 1) (b + 2 ^ t) = o + 1
              rw [oddCount_add_two_pow (Finset.mem_range.mp hb1), hb2]
            · show (b + 2 ^ t) - 2 ^ t = b
              exact Nat.add_sub_cancel _ _
        rw [hbij, ih o]
        simp
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, h1, h2c]
    cases o with
    | zero => simp
    | succ o =>
      rw [if_neg (Nat.succ_ne_zero o), Nat.choose_succ_succ, Nat.add_sub_cancel,
        Nat.add_comm]

theorem wCount_self (t : ℕ) : wCount t t = 1 := by
  unfold wCount
  have heq : (survSet t).filter (fun a => oddCount t a = t) = {2 ^ t - 1} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, ho⟩
      exact eq_two_pow_sub_one_of_oddCount_eq (lt_two_pow_of_mem_survSet ha) ho
    · intro rfl
      exact ⟨two_pow_sub_one_mem_survSet t, oddCount_two_pow_sub_one_le le_rfl⟩
  rw [heq, Finset.card_singleton]

theorem cellCount_self (t : ℕ) : cellCount t t t = 1 := by
  unfold cellCount
  have heq : (survSet t).filter (fun a => oddCount t a = t ∧
      (5 * a + 4) % (2 ^ t) ∈ survSet t ∧
      oddCount t ((5 * a + 4) % (2 ^ t)) = t) = {2 ^ t - 1} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, ho, -, -⟩
      exact eq_two_pow_sub_one_of_oddCount_eq (lt_two_pow_of_mem_survSet ha) ho
    · intro rfl
      have hX : (0 : ℕ) < 2 ^ t := by positivity
      have hmap : (5 * (2 ^ t - 1) + 4) % (2 ^ t) = 2 ^ t - 1 := by
        have heq5 : 5 * (2 ^ t - 1) + 4 = (2 ^ t - 1) + 4 * 2 ^ t := by omega
        rw [heq5, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega : 2 ^ t - 1 < 2 ^ t)]
      exact ⟨two_pow_sub_one_mem_survSet t, oddCount_two_pow_sub_one_le le_rfl,
        by rw [hmap]; exact two_pow_sub_one_mem_survSet t,
        by rw [hmap]; exact oddCount_two_pow_sub_one_le le_rfl⟩
  rw [heq, Finset.card_singleton]

theorem wCount_le_choose (t o : ℕ) : wCount t o ≤ Nat.choose t o := by
  unfold wCount
  rw [← card_oddCount_eq t o]
  apply Finset.card_le_card
  intro a ha
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨Finset.mem_range.mpr (lt_two_pow_of_mem_survSet ha.1), ha.2⟩

theorem factorial_mul_choose_eq_descFactorial : ∀ (k t : ℕ),
    k.factorial * Nat.choose t k = t.descFactorial k := by
  intro k
  induction k with
  | zero => intro t; simp
  | succ k ih =>
    intro t
    calc (k + 1).factorial * Nat.choose t (k + 1)
        = k.factorial * (Nat.choose t (k + 1) * (k + 1)) := by
          rw [Nat.factorial_succ]; ring
      _ = k.factorial * (Nat.choose t k * (t - k)) := by rw [Nat.choose_succ_right_eq]
      _ = (t - k) * (k.factorial * Nat.choose t k) := by ring
      _ = (t - k) * t.descFactorial k := by rw [ih t]
      _ = t.descFactorial (k + 1) := by rw [Nat.descFactorial_succ]

theorem pow_le_descFactorial : ∀ (A t : ℕ), A ≤ t →
    (t - A) ^ (A + 1) ≤ t.descFactorial (A + 1) := by
  intro A
  induction A with
  | zero =>
    intro t _
    show (t - 0) ^ (0 + 1) ≤ t.descFactorial (0 + 1)
    rw [Nat.descFactorial_succ]
    simp
  | succ A ih =>
    intro t ht
    have ih' := ih t (by omega)
    rw [Nat.descFactorial_succ, pow_succ']
    apply Nat.mul_le_mul le_rfl
    exact le_trans (Nat.pow_le_pow_left (by omega : t - (A + 1) ≤ t - A) (A + 1)) ih'

theorem exists_two_pow_gt (C A : ℕ) : ∃ t, C * t ^ A < 2 ^ t := by
  refine ⟨3 * A + C * (A + 1).factorial * 2 ^ A + 1, ?_⟩
  set t := 3 * A + C * (A + 1).factorial * 2 ^ A + 1 with ht
  have htA : A ≤ t := by omega
  have hsub_gt : C * (A + 1).factorial * 2 ^ A < t - A := by omega
  have hfact : (0 : ℕ) < (A + 1).factorial := Nat.factorial_pos _
  have hstep1 : t ^ A ≤ 2 ^ A * (t - A) ^ A := by
    have hle : t ≤ 2 * (t - A) := by omega
    calc t ^ A ≤ (2 * (t - A)) ^ A := Nat.pow_le_pow_left hle A
      _ = 2 ^ A * (t - A) ^ A := mul_pow 2 (t - A) A
  have hstep2 : (t - A) ^ (A + 1) ≤ (A + 1).factorial * Nat.choose t (A + 1) := by
    rw [factorial_mul_choose_eq_descFactorial]
    exact pow_le_descFactorial A t htA
  have hstep3 : Nat.choose t (A + 1) ≤ 2 ^ t := by
    have hsum : ∑ i ∈ Finset.range (t + 1), Nat.choose t i = 2 ^ t := Nat.sum_range_choose t
    rw [← hsum]
    apply Finset.single_le_sum (fun i _ => Nat.zero_le _)
    exact Finset.mem_range.mpr (by omega)
  have hcomb : C * t ^ A * (A + 1).factorial < (A + 1).factorial * 2 ^ t := by
    calc C * t ^ A * (A + 1).factorial
        ≤ (C * (2 ^ A * (t - A) ^ A)) * (A + 1).factorial :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl hstep1) le_rfl
      _ = (t - A) ^ A * (C * (A + 1).factorial * 2 ^ A) := by ring
      _ < (t - A) ^ A * (t - A) :=
          mul_lt_mul_of_pos_left hsub_gt (pow_pos (by omega : (0 : ℕ) < t - A) A)
      _ = (t - A) * (t - A) ^ A := Nat.mul_comm _ _
      _ = (t - A) ^ (A + 1) := (pow_succ' (t - A) A).symm
      _ ≤ (A + 1).factorial * Nat.choose t (A + 1) := hstep2
      _ ≤ (A + 1).factorial * 2 ^ t := Nat.mul_le_mul le_rfl hstep3
  have hlt : C * t ^ A * (A + 1).factorial < 2 ^ t * (A + 1).factorial := by
    rw [mul_comm (2 ^ t) ((A + 1).factorial)]
    exact hcomb
  exact lt_of_mul_lt_mul_right hlt (Nat.zero_le _)

/-- The all-`o` bound `cell_t(o,o') * 2^t <= C * t^A * W_{t,o} * W_{t,o'}`
cannot hold for any fixed `C, A`: at `o = o' = t` both counts are `1`,
forcing `2^t <= C * t^A` for all `t`, impossible. -/
theorem no_all_o_bound :
    ¬ ∃ C A : ℕ, ∀ t : ℕ,
      cellCount t t t * 2 ^ t ≤ C * t ^ A * wCount t t * wCount t t := by
  rintro ⟨C, A, h⟩
  obtain ⟨t, ht⟩ := exists_two_pow_gt C A
  have h2 := h t
  rw [cellCount_self, wCount_self] at h2
  simp only [Nat.mul_one, one_mul] at h2
  omega

end CollatzConjecture.EdgeCellRefutation
