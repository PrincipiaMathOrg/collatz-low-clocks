import Mathlib

/-!
# Universal height–width bound for lag-`q` balanced cycle profiles

Let `K ≥ 1`, `0 < q < K` with `gcd(q, K) = 1`, and let `H : ℤ → ℤ` satisfy

* `H (t + K) = H t - 1` (one full period loses one unit of height), and
* the lag-`q` window condition `H (d + q) - H d ∈ {-1, 0}` for every `d`.

Write `L t := H t - H (t - 1)` and let `J` be the number of residues `t mod K` with `L t ≠ 0`.

The main results, valid for **every** `J` simultaneously:

* `width_le_count` (the sharp core statement): on any window `t₀, …, t₀ + K - 1` the heights
  differ by at most `#{0 ≤ i < K : i = 0 ∨ L (t₀ + i) ≠ 0} - 1`;
* `width_le_J`: every window has width `≤ J`;
* `width_le_J_sub_one`: a window starting at a jump (`L t₀ ≠ 0`) has width `≤ J - 1`;
* `width_closed_le_J`: the closed window `t₀, …, t₀ + K` starting at a jump has width `≤ J`;
* `defect_sum_le`: the normalized defect sum
  `C(t₀) = ∑_{i<K} |2^(H(t₀+i) - m) - 2^(H(t₀+i+1) - m)|` (with `m` the minimum height on the
  closed window) is at most `J * (2^J - 1)` whenever `L t₀ ≠ 0`;
* `exists_defect_sum_le` (`C_min ≤ J (2^J - 1)`): if `J ≥ 1` such a basepoint `t₀ ∈ [0, K)` exists.

The proof: along the single `K`-cycle `n ↦ n q mod K` the profile `H (t₀ + (n q mod K))` moves by at
most one per step, so by the discrete intermediate value theorem the set of heights on a window is
an integer interval; a window takes at most one new height per jump it contains.
-/

namespace UniversalJWidth

open Finset

/-- Discrete intermediate value theorem on `ℕ`, increasing version. -/
theorem ivt_up (G : ℕ → ℤ) (hG : ∀ n, |G (n + 1) - G n| ≤ 1) (a b : ℕ) (hab : a ≤ b) :
    ∀ y, G a ≤ y → y ≤ G b → ∃ n, G n = y := by
  induction b, hab using Nat.le_induction with
  | base => intro y h1 h2; exact ⟨a, le_antisymm h1 h2⟩
  | succ b hab ih =>
    intro y h1 h2
    by_cases hy : y ≤ G b
    · exact ih y h1 hy
    · have := hG b
      rw [abs_le] at this
      exact ⟨b + 1, by omega⟩

/-- Discrete intermediate value theorem on `ℕ`: a sequence with steps of size at most one takes every
integer value between any two of its values. -/
theorem ivt (G : ℕ → ℤ) (hG : ∀ n, |G (n + 1) - G n| ≤ 1) (a b : ℕ) (y : ℤ)
    (h1 : G a ≤ y) (h2 : y ≤ G b) : ∃ n, G n = y := by
  rcases le_total a b with hab | hab
  · exact ivt_up G hG a b hab y h1 h2
  · have hG' : ∀ n, |(fun n => -G n) (n + 1) - (fun n => -G n) n| ≤ 1 := by
      intro n; have := hG n; rw [abs_le] at this ⊢; constructor <;> linarith [this.1, this.2]
    obtain ⟨n, hn⟩ := ivt_up (fun n => -G n) hG' b a hab (-y) (by simp; linarith) (by simp; linarith)
    exact ⟨n, by simp at hn; linarith⟩

/-- Counting a `K`-periodic predicate over a window of `K` consecutive integers does not depend on
where the window starts. -/
theorem count_shift (K : ℕ) (P : ℤ → Prop) [DecidablePred P] (hP : ∀ x, P (x + K) ↔ P x) (t : ℤ) :
    ((range K).filter (fun i : ℕ => P (t + i))).card = ((range K).filter (fun i : ℕ => P i)).card := by
  have step : ∀ s : ℤ, ((range K).filter (fun i : ℕ => P (s + 1 + i))).card =
      ((range K).filter (fun i : ℕ => P (s + i))).card := by
    intro s
    simp only [card_filter]
    have h1 := Finset.sum_range_succ (fun i : ℕ => if P (s + i) then 1 else 0) K
    have h2 := Finset.sum_range_succ' (fun i : ℕ => if P (s + i) then 1 else 0) K
    have hK : P (s + (K : ℕ)) ↔ P (s + ((0 : ℕ) : ℤ)) := by simpa using hP s
    have e : ∀ i : ℕ, (s + ((i + 1 : ℕ) : ℤ)) = s + 1 + i := by intro i; push_cast; ring
    simp only [e] at h2
    rw [if_congr hK rfl rfl] at h1
    omega
  have key : ∀ n : ℕ, ((range K).filter (fun i : ℕ => P ((n : ℤ) + i))).card =
      ((range K).filter (fun i : ℕ => P (0 + i))).card ∧
      ((range K).filter (fun i : ℕ => P (-(n : ℤ) + i))).card =
      ((range K).filter (fun i : ℕ => P (0 + i))).card := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      constructor
      · have := step (n : ℤ)
        push_cast
        rw [this, ih.1]
      · have := step (-((n + 1 : ℕ) : ℤ))
        have e : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
        rw [e] at this
        rw [← this, ih.2]
  have h0 : ((range K).filter (fun i : ℕ => P (0 + i))).card =
      ((range K).filter (fun i : ℕ => P i)).card := by simp
  rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
  · rw [(key n).1, h0]
  · rw [(key n).2, h0]

section Profile

variable (K q : ℕ) (H : ℤ → ℤ)

/-- The jump of the profile at `t`. -/
def L (t : ℤ) : ℤ := H t - H (t - 1)

/-- The jump function is `K`-periodic. -/
theorem L_periodic (hper : ∀ t, H (t + K) = H t - 1) (t : ℤ) : L H (t + K) = L H t := by
  unfold L
  have := hper (t - 1)
  rw [show t - 1 + (K : ℤ) = t + K - 1 by ring] at this
  rw [hper t, this]; ring

/-- The window `t₀, …, t₀ + K - 1` takes at most one new height per jump: every height on it is
attained at `i = 0` or at a jump. -/
theorem height_at_jump (t₀ : ℤ) :
    ∀ i : ℕ, ∃ j ≤ i, (j = 0 ∨ L H (t₀ + j) ≠ 0) ∧ H (t₀ + j) = H (t₀ + i) := by
  intro i
  induction i with
  | zero => exact ⟨0, le_rfl, Or.inl rfl, rfl⟩
  | succ i ih =>
    by_cases h : L H (t₀ + ((i + 1 : ℕ) : ℤ)) = 0
    · obtain ⟨j, hj, hj', hj''⟩ := ih
      refine ⟨j, by omega, hj', ?_⟩
      unfold L at h
      rw [hj'']
      have : t₀ + ((i + 1 : ℕ) : ℤ) - 1 = t₀ + i := by push_cast; ring
      rw [this] at h; linarith
    · exact ⟨i + 1, le_rfl, Or.inr h, rfl⟩

variable {K q H}

/-- Along the `q`-cycle the profile moves by at most one per step. -/
theorem cycle_step (hq : q < K) (hper : ∀ t, H (t + K) = H t - 1)
    (hwin : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0) (t₀ : ℤ) (n : ℕ) :
    |H (t₀ + (((n + 1) * q % K : ℕ) : ℤ)) - H (t₀ + ((n * q % K : ℕ) : ℤ))| ≤ 1 := by
  have hK : 0 < K := by omega
  set d := n * q % K with hd
  have hdK : d < K := Nat.mod_lt _ hK
  have e : (n + 1) * q % K = (d + q) % K := by
    rw [hd, Nat.mod_add_mod, Nat.add_mul, one_mul]
  rw [e]
  have hw := hwin (t₀ + d)
  rw [abs_le]
  by_cases hlt : d + q < K
  · rw [Nat.mod_eq_of_lt hlt]
    push_cast
    rw [show t₀ + ((d : ℤ) + q) = t₀ + d + q by ring]
    constructor <;> rcases hw with hw | hw <;> linarith
  · have h2 : (d + q) % K = d + q - K := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [h2]
    have h3 := hper (t₀ + ((d + q - K : ℕ) : ℤ))
    have h4 : t₀ + ((d + q - K : ℕ) : ℤ) + K = t₀ + d + q := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h4] at h3
    constructor <;> rcases hw with hw | hw <;> linarith

/-- Every residue `i < K` lies on the `q`-cycle. -/
theorem cycle_surj (hcop : Nat.Coprime q K) (hK : 0 < K) (i : ℕ) (hi : i < K) :
    ∃ n, n * q % K = i := by
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_of_coprime i hcop (by omega)
  exact ⟨m, by rw [mul_comm, hm, Nat.mod_eq_of_lt hi]⟩

/-- **Interval property.** On a window of length `K` the set of heights is an integer interval. -/
theorem heights_interval (hq : q < K) (hcop : Nat.Coprime q K) (hper : ∀ t, H (t + K) = H t - 1)
    (hwin : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0) (t₀ : ℤ) (i j : ℕ) (hi : i < K)
    (hj : j < K) (y : ℤ) (h1 : H (t₀ + j) ≤ y) (h2 : y ≤ H (t₀ + i)) :
    ∃ k < K, H (t₀ + k) = y := by
  have hK : 0 < K := by omega
  let G : ℕ → ℤ := fun n => H (t₀ + ((n * q % K : ℕ) : ℤ))
  obtain ⟨a, ha⟩ := cycle_surj hcop hK j hj
  obtain ⟨b, hb⟩ := cycle_surj hcop hK i hi
  obtain ⟨n, hn⟩ := ivt G (fun n => cycle_step hq hper hwin t₀ n) a b y
    (by simp only [G, ha]; exact h1) (by simp only [G, hb]; exact h2)
  exact ⟨n * q % K, Nat.mod_lt _ hK, hn⟩

/-- **Core width bound.** On the window `t₀, …, t₀ + K - 1`, any two heights differ by at most the
number of positions `i < K` with `i = 0` or `L (t₀ + i) ≠ 0`, minus one. -/
theorem width_le_count (hq : q < K) (hcop : Nat.Coprime q K) (hper : ∀ t, H (t + K) = H t - 1)
    (hwin : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0) (t₀ : ℤ) (i j : ℕ) (hi : i < K)
    (hj : j < K) :
    H (t₀ + i) - H (t₀ + j) ≤
      (((range K).filter (fun k : ℕ => k = 0 ∨ L H (t₀ + k) ≠ 0)).card : ℤ) - 1 := by
  set A := (range K).filter (fun k : ℕ => k = 0 ∨ L H (t₀ + k) ≠ 0)
  rcases lt_or_ge (H (t₀ + i)) (H (t₀ + j)) with hlt | hle
  · have : 0 < A.card := card_pos.mpr ⟨0, by simp [A]; omega⟩
    omega
  have sub : Icc (H (t₀ + j)) (H (t₀ + i)) ⊆ A.image (fun k : ℕ => H (t₀ + k)) := by
    intro y hy
    rw [mem_Icc] at hy
    obtain ⟨k, hk, hky⟩ := heights_interval hq hcop hper hwin t₀ i j hi hj y hy.1 hy.2
    obtain ⟨l, hl, hl', hl''⟩ := height_at_jump H t₀ k
    rw [mem_image]
    exact ⟨l, by simp [A]; exact ⟨by omega, hl'⟩, by rw [hl'', hky]⟩
  have c1 := card_le_card sub
  have c2 := card_image_le (s := A) (f := fun k : ℕ => H (t₀ + k))
  have c3 := Int.card_Icc_of_le (a := H (t₀ + j)) (b := H (t₀ + i)) (by omega)
  omega

/-- The number of jumps in any window of length `K` is `J`. -/
theorem count_jumps (hper : ∀ t, H (t + K) = H t - 1) (J : ℕ)
    (hJ : ((range K).filter (fun i : ℕ => H i ≠ H (i - 1))).card = J) (t₀ : ℤ) :
    ((range K).filter (fun k : ℕ => L H (t₀ + k) ≠ 0)).card = J := by
  rw [count_shift K (fun x => L H x ≠ 0) (fun x => by rw [L_periodic K H hper]) t₀, ← hJ]
  congr 1
  apply filter_congr
  intro i _
  unfold L; constructor <;> intro h <;> omega

/-- **Width `≤ J`** on every window of length `K`. -/
theorem width_le_J (hq : q < K) (hcop : Nat.Coprime q K) (hper : ∀ t, H (t + K) = H t - 1)
    (hwin : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0) (J : ℕ)
    (hJ : ((range K).filter (fun i : ℕ => H i ≠ H (i - 1))).card = J) (t₀ : ℤ) (i j : ℕ)
    (hi : i < K) (hj : j < K) : H (t₀ + i) - H (t₀ + j) ≤ J := by
  have h := width_le_count hq hcop hper hwin t₀ i j hi hj
  have hc : ((range K).filter (fun k : ℕ => k = 0 ∨ L H (t₀ + k) ≠ 0)).card ≤ 1 + J := by
    rw [filter_or, ← count_jumps hper J hJ t₀]
    refine (card_union_le _ _).trans ?_
    have : ((range K).filter (fun k : ℕ => k = 0)).card ≤ 1 := by
      rw [filter_eq']; split_ifs <;> simp
    omega
  omega

/-- **Width `≤ J - 1`** on every window of length `K` that starts at a jump. -/
theorem width_le_J_sub_one (hq : q < K) (hcop : Nat.Coprime q K) (hper : ∀ t, H (t + K) = H t - 1)
    (hwin : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0) (J : ℕ)
    (hJ : ((range K).filter (fun i : ℕ => H i ≠ H (i - 1))).card = J) (t₀ : ℤ)
    (ht₀ : H t₀ ≠ H (t₀ - 1)) (i j : ℕ) (hi : i < K) (hj : j < K) :
    H (t₀ + i) - H (t₀ + j) ≤ (J : ℤ) - 1 := by
  have h := width_le_count hq hcop hper hwin t₀ i j hi hj
  have e : (range K).filter (fun k : ℕ => k = 0 ∨ L H (t₀ + k) ≠ 0) =
      (range K).filter (fun k : ℕ => L H (t₀ + k) ≠ 0) := by
    apply filter_congr
    intro k _
    constructor
    · rintro (rfl | h)
      · simp only [L, Nat.cast_zero, add_zero]; omega
      · exact h
    · exact Or.inr
  rw [e, count_jumps hper J hJ t₀] at h
  exact h

/-- **Closed-window width `≤ J`.** On `t₀, …, t₀ + K` (both endpoints), starting at a jump. -/
theorem width_closed_le_J (hq : q < K) (hcop : Nat.Coprime q K) (hper : ∀ t, H (t + K) = H t - 1)
    (hwin : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0) (J : ℕ)
    (hJ : ((range K).filter (fun i : ℕ => H i ≠ H (i - 1))).card = J) (t₀ : ℤ)
    (ht₀ : H t₀ ≠ H (t₀ - 1)) (i j : ℕ) (hi : i ≤ K) (hj : j ≤ K) :
    H (t₀ + i) - H (t₀ + j) ≤ J := by
  have hK : 0 < K := by omega
  have hend : H (t₀ + (K : ℕ)) = H (t₀ + ((0 : ℕ) : ℤ)) - 1 := by simpa using hper t₀
  have w := width_le_J_sub_one hq hcop hper hwin J hJ t₀ ht₀
  rcases eq_or_lt_of_le hi with rfl | hi'
  · rcases eq_or_lt_of_le hj with rfl | hj'
    · simp
    · have := w 0 j hK hj'; rw [hend]; omega
  · rcases eq_or_lt_of_le hj with rfl | hj'
    · have := w i 0 hi' hK; rw [hend]; omega
    · have := w i j hi' hj'; omega

/-- `|2^a - 2^b| ≤ 2^J - 1` for `a, b ≤ J`. -/
theorem pow_sub_le (a b J : ℕ) (ha : a ≤ J) (hb : b ≤ J) :
    |(2 : ℤ) ^ a - 2 ^ b| ≤ 2 ^ J - 1 := by
  have pa : (2 : ℤ) ^ a ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) ha
  have pb : (2 : ℤ) ^ b ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hb
  have qa : (1 : ℤ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have qb : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  rw [abs_le]; constructor <;> linarith

/-- **Defect-sum bound.** If `L t₀ ≠ 0` and `m` is the minimum height on the closed window
`t₀, …, t₀ + K`, then `C(t₀) = ∑_{i<K} |2^(H(t₀+i) - m) - 2^(H(t₀+i+1) - m)| ≤ J (2^J - 1)`. -/
theorem defect_sum_le (hq : q < K) (hcop : Nat.Coprime q K) (hper : ∀ t, H (t + K) = H t - 1)
    (hwin : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0) (J : ℕ)
    (hJ : ((range K).filter (fun i : ℕ => H i ≠ H (i - 1))).card = J) (t₀ : ℤ)
    (ht₀ : H t₀ ≠ H (t₀ - 1)) (m : ℤ) (hm : ∀ i ≤ K, m ≤ H (t₀ + i))
    (hm' : ∃ i ≤ K, H (t₀ + i) = m) :
    ∑ i ∈ range K, |(2 : ℤ) ^ (H (t₀ + i) - m).toNat - 2 ^ (H (t₀ + (i + 1 : ℕ)) - m).toNat| ≤
      J * (2 ^ J - 1) := by
  obtain ⟨i₀, hi₀, hi₀'⟩ := hm'
  have hexp : ∀ i ≤ K, (H (t₀ + i) - m).toNat ≤ J := by
    intro i hi
    have := width_closed_le_J hq hcop hper hwin J hJ t₀ ht₀ i i₀ hi hi₀
    have := hm i hi
    omega
  have term : ∀ i ∈ range K,
      |(2 : ℤ) ^ (H (t₀ + i) - m).toNat - 2 ^ (H (t₀ + (i + 1 : ℕ)) - m).toNat| ≤
        if L H (t₀ + (1 + i : ℕ)) ≠ 0 then 2 ^ J - 1 else 0 := by
    intro i hi
    rw [mem_range] at hi
    split_ifs with h
    · exact pow_sub_le _ _ _ (hexp i (by omega)) (hexp (i + 1) (by omega))
    · simp only [ne_eq, not_not] at h
      unfold L at h
      have e1 : t₀ + ((1 + i : ℕ) : ℤ) = t₀ + ((i + 1 : ℕ) : ℤ) := by push_cast; ring
      have e2 : t₀ + ((1 + i : ℕ) : ℤ) - 1 = t₀ + i := by push_cast; ring
      rw [e2, e1] at h
      rw [show H (t₀ + ((i + 1 : ℕ) : ℤ)) = H (t₀ + i) by linarith]
      simp
  refine (sum_le_sum term).trans (le_of_eq ?_)
  rw [sum_ite, sum_const, sum_const_zero, add_zero, nsmul_eq_mul]
  have hc := count_jumps hper J hJ (t₀ + 1)
  have e : (range K).filter (fun i : ℕ => L H (t₀ + (1 + i : ℕ)) ≠ 0) =
      (range K).filter (fun k : ℕ => L H (t₀ + 1 + k) ≠ 0) := by
    apply filter_congr; intro x _; push_cast; rw [add_assoc]
  rw [e, hc]

/-- **`C_min ≤ J (2^J - 1)`.** If the profile has at least one jump, some basepoint `t₀ ∈ [0, K)`
(a jump) has normalized defect sum at most `J (2^J - 1)`. -/
theorem exists_defect_sum_le (hq : q < K) (hcop : Nat.Coprime q K)
    (hper : ∀ t, H (t + K) = H t - 1)
    (hwin : ∀ d, H (d + q) - H d = -1 ∨ H (d + q) - H d = 0) (J : ℕ)
    (hJ : ((range K).filter (fun i : ℕ => H i ≠ H (i - 1))).card = J) (hJ1 : 1 ≤ J) :
    ∃ t₀ : ℕ, t₀ < K ∧ H t₀ ≠ H (t₀ - 1) ∧ ∃ m : ℤ, (∀ i ≤ K, m ≤ H (t₀ + i)) ∧
      (∃ i ≤ K, H (t₀ + i) = m) ∧
      ∑ i ∈ range K, |(2 : ℤ) ^ (H (t₀ + i) - m).toNat - 2 ^ (H (t₀ + (i + 1 : ℕ)) - m).toNat| ≤
        J * (2 ^ J - 1) := by
  obtain ⟨t₀, ht₀⟩ : ((range K).filter (fun i : ℕ => H i ≠ H (i - 1))).Nonempty := by
    rw [← card_pos]; omega
  rw [mem_filter, mem_range] at ht₀
  let S := (range (K + 1)).image (fun i : ℕ => H ((t₀ : ℤ) + i))
  have hS : S.Nonempty := ⟨_, mem_image_of_mem _ (mem_range.mpr (Nat.succ_pos K))⟩
  have hmin := S.min'_mem hS
  rw [mem_image] at hmin
  obtain ⟨i₀, hi₀, hi₀'⟩ := hmin
  have hm : ∀ i ≤ K, S.min' hS ≤ H ((t₀ : ℤ) + i) := fun i hi =>
    S.min'_le _ (mem_image_of_mem _ (mem_range.mpr (by omega)))
  refine ⟨t₀, ht₀.1, ht₀.2, S.min' hS, hm, ⟨i₀, by rw [mem_range] at hi₀; omega, hi₀'⟩, ?_⟩
  exact defect_sum_le hq hcop hper hwin J hJ t₀ ht₀.2 _ hm ⟨i₀, by rw [mem_range] at hi₀; omega, hi₀'⟩

end Profile

end UniversalJWidth
