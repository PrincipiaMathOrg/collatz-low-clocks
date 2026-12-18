import Mathlib

/-!
# Slack bound and deadline word identity (n-31b94de3f0, delegate lean-47388d8a0d1e)

`stepT (2m) = m`, `stepT (2m+1) = 3m+2`.  For a start `n`, `oddCount n j`
is the number of odd terms among the first `j` iterates and
`ratioR n j = 3 ^ oddCount n j / 2 ^ j` as a rational.

* `affine_formula`: `T^j n = R_j n + ∑_{odd i<j} R_j / (3 R_i)`
  (0-indexed form of the note's `∑_{odd i≤j} R_j / (3 R_{i-1})`).
* `slack_bound`: at a first coefficient failure (`R_i > 1` for `1 ≤ i < j`,
  `R_j < 1`; note `R_0 = 1`, so the range starts at `1` as in the note),
  `T^j n ≥ n` implies `n (1 - R_j) ≤ oddCount n j / 3`.
* `deadline_identity`: with `Wc L` the number of binary words of length `L`
  (one-positions `R ⊆ [0,L)`) whose every nonempty prefix satisfies
  `2^k < 3 ^ pc R k`, and `Nc L` the number of those with
  `3 ^ pc R L ≤ 2 ^ (L+1)`, we have `Wc (L+1) + Nc L = 2 * Wc L`, hence
  `Wc (L+1) = 2 * Wc L - Nc L` (`deadline_identity_sub`).

The Evertse input and all asymptotics of n-31b94de3f0 are NOT part of this
file and are not claimed.
-/

namespace CollatzConjecture.SlackDeadline

open Finset

/-- The shortcut Collatz map: `T(2m) = m`, `T(2m+1) = 3m+2`. -/
def stepT (n : ℕ) : ℕ := if Even n then n / 2 else (3 * n + 1) / 2

/-- Number of odd terms among `n, T n, …, T^(j-1) n`. -/
def oddCount (n j : ℕ) : ℕ :=
  ∑ i ∈ range j, if Odd (stepT^[i] n) then 1 else 0

/-- `R_j = 3 ^ o_j / 2 ^ j` as a rational. -/
def ratioR (n j : ℕ) : ℚ := 3 ^ oddCount n j / 2 ^ j

theorem ratioR_pos (n j : ℕ) : 0 < ratioR n j := by
  unfold ratioR; positivity

theorem ratioR_zero (n : ℕ) : ratioR n 0 = 1 := by
  simp [ratioR, oddCount]

theorem oddCount_succ (n j : ℕ) :
    oddCount n (j + 1) = oddCount n j + if Odd (stepT^[j] n) then 1 else 0 := by
  unfold oddCount; rw [Finset.sum_range_succ]

theorem ratioR_succ_of_odd {n j : ℕ} (h : Odd (stepT^[j] n)) :
    ratioR n (j + 1) = 3 / 2 * ratioR n j := by
  unfold ratioR
  rw [oddCount_succ, ite_eq_left h, pow_succ, pow_succ]
  field_simp

theorem ratioR_succ_of_not_odd {n j : ℕ} (h : ¬ Odd (stepT^[j] n)) :
    ratioR n (j + 1) = 1 / 2 * ratioR n j := by
  unfold ratioR
  rw [oddCount_succ, ite_eq_right h, Nat.add_zero, pow_succ]
  field_simp

theorem stepT_cast_of_odd {x : ℕ} (h : Odd x) :
    ((stepT x : ℕ) : ℚ) = 3 / 2 * x + 1 / 2 := by
  obtain ⟨m, rfl⟩ := h
  have hne : ¬ Even (2 * m + 1) := by
    rw [Nat.even_add_one]; simp
  unfold stepT
  rw [ite_eq_right hne]
  have : (3 * (2 * m + 1) + 1) / 2 = 3 * m + 2 := by omega
  rw [this]; push_cast; ring

theorem stepT_cast_of_not_odd {x : ℕ} (h : ¬ Odd x) :
    ((stepT x : ℕ) : ℚ) = 1 / 2 * x := by
  have he : Even x := Nat.not_odd_iff_even.mp h
  obtain ⟨m, rfl⟩ := he
  unfold stepT
  rw [ite_eq_left (by exact ⟨m, rfl⟩)]
  have : (m + m) / 2 = m := by omega
  rw [this]; push_cast; ring

/-- (a) Exact affine formula for the `j`-th iterate. -/
theorem affine_formula (n j : ℕ) :
    ((stepT^[j] n : ℕ) : ℚ)
      = ratioR n j * n
        + ∑ i ∈ range j, if Odd (stepT^[i] n) then ratioR n j / (3 * ratioR n i) else 0 := by
  induction j with
  | zero => simp [ratioR_zero]
  | succ j ih =>
    have hstep : stepT^[j + 1] n = stepT (stepT^[j] n) :=
      Function.iterate_succ_apply' stepT j n
    by_cases hodd : Odd (stepT^[j] n)
    · have hR : ratioR n (j + 1) = 3 / 2 * ratioR n j := ratioR_succ_of_odd hodd
      have hsum : (∑ i ∈ range j,
            if Odd (stepT^[i] n) then ratioR n (j + 1) / (3 * ratioR n i) else 0)
          = 3 / 2 * ∑ i ∈ range j,
            if Odd (stepT^[i] n) then ratioR n j / (3 * ratioR n i) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : Odd (stepT^[i] n) <;> simp [hi, hR]
        field_simp
      have hlast : (if Odd (stepT^[j] n)
            then ratioR n (j + 1) / (3 * ratioR n j) else 0) = 1 / 2 := by
        rw [ite_eq_left hodd, hR]
        have hne : ratioR n j ≠ 0 := ne_of_gt (ratioR_pos n j)
        field_simp
      rw [hstep, stepT_cast_of_odd hodd, ih, Finset.sum_range_succ, hsum, hlast, hR]
      ring
    · have hR : ratioR n (j + 1) = 1 / 2 * ratioR n j := ratioR_succ_of_not_odd hodd
      have hsum : (∑ i ∈ range j,
            if Odd (stepT^[i] n) then ratioR n (j + 1) / (3 * ratioR n i) else 0)
          = 1 / 2 * ∑ i ∈ range j,
            if Odd (stepT^[i] n) then ratioR n j / (3 * ratioR n i) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : Odd (stepT^[i] n) <;> simp [hi, hR]
        field_simp
      have hlast : (if Odd (stepT^[j] n)
            then ratioR n (j + 1) / (3 * ratioR n j) else 0) = 0 := ite_eq_right hodd
      rw [hstep, stepT_cast_of_not_odd hodd, ih, Finset.sum_range_succ, hsum, hlast, hR]
      ring

/-- (b) Slack bound at a first coefficient failure.  `R_0 = 1`, so the
first-failure hypothesis ranges over `1 ≤ i < j`, as in n-31b94de3f0 §1. -/
theorem slack_bound {n j : ℕ}
    (hfirst : ∀ i, 1 ≤ i → i < j → 1 < ratioR n i)
    (hfail : ratioR n j < 1)
    (hge : n ≤ stepT^[j] n) :
    (n : ℚ) * (1 - ratioR n j) ≤ oddCount n j / 3 := by
  have hterm : ∀ i ∈ range j,
      (if Odd (stepT^[i] n) then ratioR n j / (3 * ratioR n i) else 0)
        ≤ (if Odd (stepT^[i] n) then (1 : ℚ) / 3 else 0) := by
    intro i hi
    by_cases hodd : Odd (stepT^[i] n)
    · rw [ite_eq_left hodd, ite_eq_left hodd]
      have hRi : 0 < ratioR n i := ratioR_pos n i
      have hle : ratioR n j ≤ ratioR n i := by
        rcases Nat.eq_zero_or_pos i with rfl | hi1
        · rw [ratioR_zero]; exact le_of_lt hfail
        · exact le_of_lt (lt_trans hfail (hfirst i hi1 (Finset.mem_range.mp hi)))
      rw [div_le_iff₀ (by positivity : (0 : ℚ) < 3 * ratioR n i)]
      linarith
    · rw [ite_eq_right hodd, ite_eq_right hodd]
  have hsum_le : (∑ i ∈ range j,
        if Odd (stepT^[i] n) then ratioR n j / (3 * ratioR n i) else 0)
      ≤ oddCount n j / 3 := by
    have h1 := Finset.sum_le_sum hterm
    have h2 : (∑ i ∈ range j, if Odd (stepT^[i] n) then (1 : ℚ) / 3 else 0)
        = oddCount n j / 3 := by
      unfold oddCount
      rw [Nat.cast_sum]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hodd : Odd (stepT^[i] n) <;> simp [hodd]
    linarith
  have hcast : (n : ℚ) ≤ ((stepT^[j] n : ℕ) : ℚ) := by exact_mod_cast hge
  rw [affine_formula] at hcast
  linarith

/-- Ones among the first `k` letters of the word with one-positions `R`. -/
def pc (R : Finset ℕ) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, if i ∈ R then 1 else 0

/-- Surviving words of length `L`: every nonempty prefix has `2^k < 3 ^ o_k`. -/
def Wset (L : ℕ) : Finset (Finset ℕ) :=
  (range L).powerset.filter
    (fun R => ∀ k, 1 ≤ k → k ≤ L → 2 ^ k < 3 ^ pc R k)

/-- Deadline words: surviving, but one extra even step would fail. -/
def Nset (L : ℕ) : Finset (Finset ℕ) :=
  (Wset L).filter (fun R => 3 ^ pc R L ≤ 2 ^ (L + 1))

/-- `W_L` of n-31b94de3f0 §2. -/
def Wc (L : ℕ) : ℕ := (Wset L).card

/-- `N_L` of n-31b94de3f0 §2. -/
def Nc (L : ℕ) : ℕ := (Nset L).card

theorem mem_Wset {L : ℕ} {R : Finset ℕ} :
    R ∈ Wset L ↔ R ⊆ range L ∧ ∀ k, 1 ≤ k → k ≤ L → 2 ^ k < 3 ^ pc R k := by
  simp [Wset, Finset.mem_powerset]

theorem Nset_subset_Wset (L : ℕ) : Nset L ⊆ Wset L := Finset.filter_subset _ _

theorem pc_succ (R : Finset ℕ) (L : ℕ) :
    pc R (L + 1) = pc R L + if L ∈ R then 1 else 0 := by
  unfold pc; rw [Finset.sum_range_succ]

theorem pc_insert_le {R : Finset ℕ} {L k : ℕ} (hk : k ≤ L) :
    pc (insert L R) k = pc R k := by
  unfold pc
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiL : i ≠ L := by
    have := Finset.mem_range.mp hi; omega
  simp [Finset.mem_insert, hiL]

theorem pc_erase_le {R : Finset ℕ} {L k : ℕ} (hk : k ≤ L) :
    pc (R.erase L) k = pc R k := by
  unfold pc
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiL : i ≠ L := by
    have := Finset.mem_range.mp hi; omega
  simp [Finset.mem_erase, hiL]

/-- Odd extension of a surviving word always survives. -/
theorem card_branch_one (L : ℕ) :
    ((Wset (L + 1)).filter (fun R => L ∈ R)).card = Wc L := by
  unfold Wc
  refine Finset.card_bij' (fun R _ => R.erase L) (fun S _ => insert L S) ?_ ?_ ?_ ?_
  · intro R hR
    rw [Finset.mem_filter, mem_Wset] at hR
    obtain ⟨⟨hsub, hcond⟩, hL⟩ := hR
    rw [mem_Wset]
    refine ⟨?_, fun k hk1 hkL => ?_⟩
    · intro x hx
      rw [Finset.mem_erase] at hx
      have := Finset.mem_range.mp (hsub hx.2)
      exact Finset.mem_range.mpr (by omega)
    · rw [pc_erase_le hkL]
      exact hcond k hk1 (by omega)
  · intro S hS
    rw [mem_Wset] at hS
    obtain ⟨hsub, hcond⟩ := hS
    have hLnot : L ∉ S := fun h => by
      have := Finset.mem_range.mp (hsub h); omega
    rw [Finset.mem_filter, mem_Wset]
    refine ⟨⟨?_, fun k hk1 hkL => ?_⟩, Finset.mem_insert_self L S⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_range.mpr (by omega)
      · have := Finset.mem_range.mp (hsub hx)
        exact Finset.mem_range.mpr (by omega)
    · rcases Nat.lt_or_eq_of_le hkL with hk | rfl
      · have hkL' : k ≤ L := by omega
        rw [pc_insert_le hkL']
        exact hcond k hk1 hkL'
      · -- k = L + 1: pc (insert L S) (L+1) = pc S L + 1
        rw [pc_succ, ite_eq_left (Finset.mem_insert_self L S), pc_insert_le le_rfl]
        rcases Nat.eq_zero_or_pos L with rfl | hLpos
        · simp [pc]
        · have h := hcond L hLpos le_rfl
          have hpow : (3 : ℕ) ^ (pc S L + 1) = 3 * 3 ^ pc S L := by rw [pow_succ]; ring
          rw [hpow]
          have h2 : (2 : ℕ) ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
          omega
  · intro R hR
    rw [Finset.mem_filter] at hR
    exact Finset.insert_erase hR.2
  · intro S hS
    rw [mem_Wset] at hS
    have hLnot : L ∉ S := fun h => by
      have := Finset.mem_range.mp (hS.1 h); omega
    exact Finset.erase_insert hLnot

/-- Even extension survives iff the word is not a deadline word. -/
theorem card_branch_zero (L : ℕ) :
    ((Wset (L + 1)).filter (fun R => ¬ L ∈ R)).card = (Wset L \ Nset L).card := by
  refine Finset.card_bij' (fun R _ => R) (fun R _ => R) ?_ ?_ ?_ ?_
  · intro R hR
    rw [Finset.mem_filter, mem_Wset] at hR
    obtain ⟨⟨hsub, hcond⟩, hL⟩ := hR
    have hsubL : R ⊆ range L := by
      intro x hx
      have hxL : x ≠ L := fun e => hL (e ▸ hx)
      have := Finset.mem_range.mp (hsub hx)
      exact Finset.mem_range.mpr (by omega)
    rw [Finset.mem_sdiff]
    refine ⟨mem_Wset.mpr ⟨hsubL, fun k hk1 hkL => hcond k hk1 (by omega)⟩, ?_⟩
    intro hN
    rw [Nset, Finset.mem_filter] at hN
    have h := hcond (L + 1) (by omega) le_rfl
    simp only [pc_succ, ite_eq_right hL, add_zero] at h
    omega
  · intro R hR
    rw [Finset.mem_sdiff, mem_Wset] at hR
    obtain ⟨⟨hsub, hcond⟩, hN⟩ := hR
    have hLnot : L ∉ R := fun h => by
      have := Finset.mem_range.mp (hsub h); omega
    have hdead : ¬ 3 ^ pc R L ≤ 2 ^ (L + 1) := by
      intro hd
      exact hN (by rw [Nset, Finset.mem_filter]; exact ⟨mem_Wset.mpr ⟨hsub, hcond⟩, hd⟩)
    rw [Finset.mem_filter, mem_Wset]
    refine ⟨⟨fun x hx => Finset.mem_range.mpr (by
      have := Finset.mem_range.mp (hsub hx); omega), fun k hk1 hkL => ?_⟩, hLnot⟩
    rcases Nat.lt_or_eq_of_le hkL with hk | rfl
    · exact hcond k hk1 (by omega)
    · simp only [pc_succ, ite_eq_right hLnot, add_zero]
      omega
  · intro R _; rfl
  · intro R _; rfl

/-- (c) Deadline identity, additive form. -/
theorem deadline_identity (L : ℕ) : Wc (L + 1) + Nc L = 2 * Wc L := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Wset (L + 1)) (fun R => L ∈ R)
  have hsdiff : (Wset L \ Nset L).card = Wc L - Nc L := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Nset_subset_Wset L)]
    rfl
  rw [card_branch_one, card_branch_zero, hsdiff] at hpart
  have hle : Nc L ≤ Wc L :=
    Finset.card_le_card (Nset_subset_Wset L)
  unfold Wc Nc at *
  omega

/-- (c) Deadline identity as stated in n-31b94de3f0: `W_{L+1} = 2 W_L - N_L`. -/
theorem deadline_identity_sub (L : ℕ) : Wc (L + 1) = 2 * Wc L - Nc L := by
  have h := deadline_identity L
  omega

#print axioms affine_formula
#print axioms slack_bound
#print axioms deadline_identity_sub

end CollatzConjecture.SlackDeadline
