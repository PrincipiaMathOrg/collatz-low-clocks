import Collatz.Community.Ledger.AdjSqrtDilation

/-!
# Chaining dilations `x ↦ 3^H x / 4^H` down to a fixed scale

Label-blind step (S3) for the core of `collatz_of_adjChanges_sqrt_saving`
(part lean-15b24a1b4fab; paper route @anton n-221245c85d pp. 2, 4, 5; finite-grid form of
@matthewhart n-68676185e9 Part IV, step (c)).

`Dis g H Z = #{x < Z : g x ≠ g (3^H x / 4^H)}`. The dilations are always compared through the
single floor `Q H x = 3^H x / 4^H`: one more step `h` is charged by
`step_le : Dis g (H+h) X ≤ Dis g H X + (4^H/3^H + 2) · Dis g h (Q H X + 1)
  + (4^(H+h)/3^(H+h) + 2) · adjCount g 0 (Q (H+h) X)`,
using `Q h (Q H x) ∈ {Q (H+h) x - 1, Q (H+h) x}` (`nest`). The adjacency cost of each step
therefore sits at that step's own scale.

`chain` takes a power-saving bound for one dilation (`Dis g h Z ≤ K h^(-γ) Z` for
`16^h ≤ Z`) and a power-saving adjacency bound, and gives for every `ε > 0` a scale `2^L`
such that every `X ≥ 2^L` is carried below `2^L` by some `Q H` with `Dis g H X ≤ ε X`.
The greedy step `h = ⌊log₂(Q H X)⌋ / 4` lowers `ℓ = log₂` of the scale by a factor
`≤ 15/16` and at most to `3ℓ/4`, so the step errors `O(ℓ'^(-γ))` sum geometrically
(potential `M ℓ^(-γ)`).

No property of `g` beyond the two displayed bounds is used. This alone proves neither
`noNontrivialCycle` nor `noDivergentOrbit`.
-/

namespace CollatzConjecture.AdjSqrtChain

open Finset CollatzConjecture.AdjSqrtDilation

/-- The single-floor dilation `x ↦ 3^H x / 4^H`. -/
abbrev Q (H x : ℕ) : ℕ := 3 ^ H * x / 4 ^ H

/-- Disagreements of `g` with its dilation by `(3/4)^H` below `Z`. -/
def Dis (g : ℕ → Bool) (H Z : ℕ) : ℕ :=
  ((range Z).filter (fun x => g x ≠ g (Q H x))).card

theorem Q_mono (H : ℕ) {x y : ℕ} (h : x ≤ y) : Q H x ≤ Q H y :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ h)

theorem Q_zero (x : ℕ) : Q 0 x = x := by simp [Q]

theorem Dis_zero (g : ℕ → Bool) (Z : ℕ) : Dis g 0 Z = 0 := by
  unfold Dis
  simp [Q_zero]

/-- Nested floors differ from the single floor by at most one. -/
theorem nest (H h x : ℕ) : Q h (Q H x) ≤ Q (H + h) x ∧ Q (H + h) x ≤ Q h (Q H x) + 1 := by
  have hM : 0 < 4 ^ H := by positivity
  have hm : 0 < 4 ^ h := by positivity
  have ea : 3 ^ (H + h) * x = 3 ^ h * (3 ^ H * x) := by rw [pow_add]; ring
  have e4 : 4 ^ (H + h) = 4 ^ H * 4 ^ h := pow_add _ _ _
  simp only [Q]
  rw [ea, e4, ← Nat.div_div_eq_div_mul]
  generalize 3 ^ H * x = a
  have hda := Nat.div_add_mod a (4 ^ H)
  have hlt := Nat.mod_lt a hM
  have e : 3 ^ h * a = 3 ^ h * (a % 4 ^ H) + 4 ^ H * (3 ^ h * (a / 4 ^ H)) := by
    calc 3 ^ h * a = 3 ^ h * (4 ^ H * (a / 4 ^ H) + a % 4 ^ H) := by rw [hda]
      _ = _ := by ring
  have hw : 3 ^ h * a / 4 ^ H = 3 ^ h * (a / 4 ^ H) + 3 ^ h * (a % 4 ^ H) / 4 ^ H := by
    rw [e, Nat.add_mul_div_left _ _ hM]; ring
  have hwlt : 3 ^ h * (a % 4 ^ H) / 4 ^ H < 3 ^ h := by
    apply Nat.div_lt_of_lt_mul
    calc 3 ^ h * (a % 4 ^ H) < 3 ^ h * 4 ^ H := Nat.mul_lt_mul_of_pos_left hlt (by positivity)
      _ = 4 ^ H * 3 ^ h := by ring
  have h34 : 3 ^ h ≤ 4 ^ h := Nat.pow_le_pow_left (by norm_num) h
  rw [hw]
  generalize 3 ^ h * (a / 4 ^ H) = b at *
  generalize 3 ^ h * (a % 4 ^ H) / 4 ^ H = w at *
  constructor
  · exact Nat.div_le_div_right (Nat.le_add_right _ _)
  · rw [Nat.add_div hm]
    have : w / 4 ^ h = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]
    split_ifs <;> omega

theorem nest_ne {g : ℕ → Bool} {H h x : ℕ} (hne : g (Q h (Q H x)) ≠ g (Q (H + h) x)) :
    Q (H + h) x = Q h (Q H x) + 1 := by
  obtain ⟨n1, n2⟩ := nest H h x
  rcases Nat.lt_or_ge (Q h (Q H x)) (Q (H + h) x) with hl | hl
  · omega
  · exfalso
    apply hne
    rw [show Q h (Q H x) = Q (H + h) x by omega]

/-! ### Counting along compositions -/

theorem card_ne_triangle (s : Finset ℕ) (a b c : ℕ → Bool) :
    (s.filter (fun x => a x ≠ c x)).card
      ≤ (s.filter (fun x => a x ≠ b x)).card + (s.filter (fun x => b x ≠ c x)).card := by
  calc (s.filter (fun x => a x ≠ c x)).card
      ≤ ((s.filter (fun x => a x ≠ b x)) ∪ (s.filter (fun x => b x ≠ c x))).card := by
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_union] at hx ⊢
        by_cases hab : a x = b x
        · right; exact ⟨hx.1, by rw [← hab]; exact hx.2⟩
        · left; exact ⟨hx.1, hab⟩
    _ ≤ _ := card_union_le _ _

theorem card_ne_comm (s : Finset ℕ) (a b : ℕ → Bool) :
    (s.filter (fun x => a x ≠ b x)).card = (s.filter (fun x => b x ≠ a x)).card := by
  congr 1
  exact filter_congr (fun x _ => ne_comm)

/-- Pulling a dilation back through `Q H`. -/
theorem pull_le (g : ℕ → Bool) (H h X : ℕ) :
    ((range X).filter (fun x => g (Q H x) ≠ g (Q h (Q H x)))).card
      ≤ (4 ^ H / 3 ^ H + 2) * Dis g h (Q H X + 1) := by
  unfold Dis
  apply card_le_mul_card_image_of_maps_to (f := Q H)
  · intro x hx
    simp only [mem_filter, mem_range] at hx ⊢
    exact ⟨Nat.lt_succ_of_le (Q_mono H hx.1.le), hx.2⟩
  · intro y _
    calc (((range X).filter (fun x => g (Q H x) ≠ g (Q h (Q H x)))).filter
          (fun x => Q H x = y)).card
        ≤ ((range X).filter (fun x => 3 ^ H * x / 4 ^ H = y)).card := by
          apply card_le_card
          intro x hx
          simp only [mem_filter] at hx ⊢
          exact ⟨hx.1.1, hx.2⟩
      _ ≤ 4 ^ H / 3 ^ H + 2 := card_fibre_le _ _ _ (by positivity) (by positivity) _

/-- The `±1` between nested and single floors costs adjacent changes at the new scale. -/
theorem nest_le (g : ℕ → Bool) (H h X : ℕ) :
    ((range X).filter (fun x => g (Q h (Q H x)) ≠ g (Q (H + h) x))).card
      ≤ (4 ^ (H + h) / 3 ^ (H + h) + 2) * adjCount g 0 (Q (H + h) X) := by
  unfold adjCount
  apply card_le_mul_card_image_of_maps_to (f := fun x => Q (H + h) x - 1)
  · intro x hx
    simp only [mem_filter, mem_range, mem_Ico] at hx ⊢
    obtain ⟨hxX, hne⟩ := hx
    have heq := nest_ne hne
    have hle := Q_mono (H + h) hxX.le
    refine ⟨⟨Nat.zero_le _, by omega⟩, ?_⟩
    rw [show Q (H + h) x - 1 + 1 = Q (H + h) x by omega,
      show Q (H + h) x - 1 = Q h (Q H x) by omega]
    exact hne
  · intro y _
    calc (((range X).filter (fun x => g (Q h (Q H x)) ≠ g (Q (H + h) x))).filter
          (fun x => Q (H + h) x - 1 = y)).card
        ≤ ((range X).filter (fun x => 3 ^ (H + h) * x / 4 ^ (H + h) = y + 1)).card := by
          apply card_le_card
          intro x hx
          simp only [mem_filter] at hx ⊢
          have heq := nest_ne hx.1.2
          refine ⟨hx.1.1, ?_⟩
          have h2 : Q (H + h) x - 1 = y := hx.2
          show Q (H + h) x = y + 1
          generalize Q (H + h) x = u at heq h2 ⊢
          generalize Q h (Q H x) = w at heq
          omega
      _ ≤ 4 ^ (H + h) / 3 ^ (H + h) + 2 :=
          card_fibre_le _ _ _ (by positivity) (by positivity) _

/-- One more dilation step, charged at its own scale. -/
theorem step_le (g : ℕ → Bool) (H h X : ℕ) :
    Dis g (H + h) X ≤ Dis g H X + (4 ^ H / 3 ^ H + 2) * Dis g h (Q H X + 1)
      + (4 ^ (H + h) / 3 ^ (H + h) + 2) * adjCount g 0 (Q (H + h) X) := by
  have t1 : Dis g (H + h) X ≤ Dis g H X
      + ((range X).filter (fun x => g (Q H x) ≠ g (Q (H + h) x))).card :=
    card_ne_triangle _ _ _ _
  have t2 : ((range X).filter (fun x => g (Q H x) ≠ g (Q (H + h) x))).card
      ≤ ((range X).filter (fun x => g (Q H x) ≠ g (Q h (Q H x)))).card
        + ((range X).filter (fun x => g (Q h (Q H x)) ≠ g (Q (H + h) x))).card :=
    card_ne_triangle _ _ _ _
  have p := pull_le g H h X
  have n := nest_le g H h X
  have := t1.trans (Nat.add_le_add_left (t2.trans (Nat.add_le_add p n)) _)
  rw [← Nat.add_assoc] at this
  exact this

/-- The reverse comparison: a short dilation `H` through a longer one `H + h`. -/
theorem back_le (g : ℕ → Bool) (H h X : ℕ) :
    Dis g H X ≤ Dis g (H + h) X + (4 ^ H / 3 ^ H + 2) * Dis g h (Q H X + 1)
      + (4 ^ (H + h) / 3 ^ (H + h) + 2) * adjCount g 0 (Q (H + h) X) := by
  have t1 : Dis g H X ≤ Dis g (H + h) X
      + ((range X).filter (fun x => g (Q (H + h) x) ≠ g (Q H x))).card :=
    card_ne_triangle _ _ _ _
  have t2 : ((range X).filter (fun x => g (Q (H + h) x) ≠ g (Q H x))).card
      ≤ ((range X).filter (fun x => g (Q (H + h) x) ≠ g (Q h (Q H x)))).card
        + ((range X).filter (fun x => g (Q h (Q H x)) ≠ g (Q H x))).card :=
    card_ne_triangle _ _ _ _
  have c1 : ((range X).filter (fun x => g (Q (H + h) x) ≠ g (Q h (Q H x)))).card
      = ((range X).filter (fun x => g (Q h (Q H x)) ≠ g (Q (H + h) x))).card :=
    card_ne_comm _ _ _
  have c2 : ((range X).filter (fun x => g (Q h (Q H x)) ≠ g (Q H x))).card
      = ((range X).filter (fun x => g (Q H x) ≠ g (Q h (Q H x)))).card :=
    card_ne_comm _ _ _
  rw [c1, c2] at t2
  have p := pull_le g H h X
  have n := nest_le g H h X
  have := t1.trans (Nat.add_le_add_left (t2.trans (Nat.add_le_add n p)) _)
  calc Dis g H X ≤ _ := this
    _ = _ := by ring

/-! ### Scale bookkeeping -/

/-- `(4^H / 3^H) · (3^H X / 4^H) ≤ X`. -/
theorem fib_mul_le (H X : ℕ) : 4 ^ H / 3 ^ H * Q H X ≤ X := by
  have hpos : 0 < 4 ^ H := by positivity
  have ha : 4 ^ H / 3 ^ H * 3 ^ H ≤ 4 ^ H := Nat.div_mul_le_self _ _
  have hb : Q H X * 4 ^ H ≤ 3 ^ H * X := Nat.div_mul_le_self _ _
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc 4 ^ H / 3 ^ H * Q H X * 4 ^ H = 4 ^ H / 3 ^ H * (Q H X * 4 ^ H) := by ring
    _ ≤ 4 ^ H / 3 ^ H * (3 ^ H * X) := Nat.mul_le_mul_left _ hb
    _ = 4 ^ H / 3 ^ H * 3 ^ H * X := by ring
    _ ≤ 4 ^ H * X := Nat.mul_le_mul_right _ ha
    _ = X * 4 ^ H := by ring

theorem Q_le (H X : ℕ) : Q H X ≤ X := by
  have hpos : 0 < 4 ^ H := by positivity
  apply Nat.div_le_of_le_mul
  calc 3 ^ H * X ≤ 4 ^ H * X := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) H)
    _ = 4 ^ H * X := rfl

theorem one_le_fib (H : ℕ) : 1 ≤ 4 ^ H / 3 ^ H :=
  (Nat.one_le_div_iff (by positivity)).mpr (Nat.pow_le_pow_left (by norm_num) H)

/-- `3^h · 8^(h/8) ≤ 4^h`, from `3^8 · 2^3 ≤ 4^8`. -/
theorem three_pow_mul_le (h : ℕ) : 3 ^ h * 2 ^ (3 * (h / 8)) ≤ 4 ^ h := by
  have hd := Nat.div_add_mod h 8
  set j := h / 8
  set r := h % 8
  have e3 : 3 ^ h = (3 ^ 8) ^ j * 3 ^ r := by rw [← pow_mul, ← pow_add, hd]
  have e4 : 4 ^ h = (4 ^ 8) ^ j * 4 ^ r := by rw [← pow_mul, ← pow_add, hd]
  have e2 : 2 ^ (3 * j) = (2 ^ 3) ^ j := by rw [← pow_mul]
  rw [e3, e4, e2]
  calc (3 ^ 8) ^ j * 3 ^ r * (2 ^ 3) ^ j = (3 ^ 8 * 2 ^ 3) ^ j * 3 ^ r := by rw [mul_pow]; ring
    _ ≤ (4 ^ 8) ^ j * 4 ^ r :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) j) (Nat.pow_le_pow_left (by norm_num) r)

/-- `4^h ≤ 3^h · 2^(h/2 + 1)`. -/
theorem four_pow_le (h : ℕ) : 4 ^ h ≤ 3 ^ h * 2 ^ (h / 2 + 1) := by
  have hd := Nat.div_add_mod h 2
  set i := h / 2
  set r := h % 2
  have hr : r < 2 := Nat.mod_lt _ (by norm_num)
  have e3 : 3 ^ h = (3 ^ 2) ^ i * 3 ^ r := by rw [← pow_mul, ← pow_add, hd]
  have e4 : 4 ^ h = (4 ^ 2) ^ i * 4 ^ r := by rw [← pow_mul, ← pow_add, hd]
  rw [e3, e4, pow_succ]
  have hr4 : 4 ^ r ≤ 3 ^ r * 2 := by interval_cases r <;> norm_num
  calc (4 ^ 2) ^ i * 4 ^ r ≤ (3 ^ 2 * 2) ^ i * (3 ^ r * 2) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) i) hr4
    _ = (3 ^ 2) ^ i * 3 ^ r * (2 ^ i * 2) := by rw [mul_pow]; ring

/-- One greedy step lowers `ℓ = log₂ (Q H X)` to `ℓ'` with `3ℓ ≤ 4ℓ'` and `16ℓ' ≤ 15ℓ`. -/
theorem scale_step (H X : ℕ) (hℓ : 200 ≤ Nat.log 2 (Q H X)) :
    3 * Nat.log 2 (Q H X) ≤ 4 * Nat.log 2 (Q (H + Nat.log 2 (Q H X) / 4) X) ∧
    16 * Nat.log 2 (Q (H + Nat.log 2 (Q H X) / 4) X) ≤ 15 * Nat.log 2 (Q H X) := by
  set E := Q H X with hE
  set ℓ := Nat.log 2 E with hℓdef
  set h := ℓ / 4 with hh
  set E' := Q (H + h) X with hE'
  have hE0 : E ≠ 0 := by
    intro h0; rw [h0, Nat.log_zero_right] at hℓdef; omega
  have hElo : 2 ^ ℓ ≤ E := Nat.pow_log_le_self 2 hE0
  have hEhi : E < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) E
  obtain ⟨n1, n2⟩ := nest H h X
  rw [← hE, ← hE'] at n1 n2
  have hpos : 0 < 4 ^ h := by positivity
  have h3pos : 0 < 3 ^ h := by positivity
  -- lower bound
  have hlow : 3 ^ h * E < 4 ^ h * (E' + 1) := by
    have := Nat.lt_mul_div_succ (3 ^ h * E) hpos
    calc 3 ^ h * E < 4 ^ h * (3 ^ h * E / 4 ^ h + 1) := this
      _ ≤ 4 ^ h * (E' + 1) := Nat.mul_le_mul_left _ (by simp only [Q] at n1; omega)
  have hfp := four_pow_le h
  have hlow2 : 2 ^ ℓ < 2 ^ (h / 2 + 1) * (E' + 1) := by
    have : 3 ^ h * 2 ^ ℓ < 3 ^ h * (2 ^ (h / 2 + 1) * (E' + 1)) := by
      calc 3 ^ h * 2 ^ ℓ ≤ 3 ^ h * E := Nat.mul_le_mul_left _ hElo
        _ < 4 ^ h * (E' + 1) := hlow
        _ ≤ 3 ^ h * 2 ^ (h / 2 + 1) * (E' + 1) := Nat.mul_le_mul_right _ hfp
        _ = 3 ^ h * (2 ^ (h / 2 + 1) * (E' + 1)) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  have hsplit : 2 ^ ℓ = 2 ^ (h / 2 + 1) * 2 ^ (ℓ - (h / 2 + 1)) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit] at hlow2
  have hlow3 : 2 ^ (ℓ - (h / 2 + 1)) < E' + 1 := Nat.lt_of_mul_lt_mul_left hlow2
  have hlow4 : 2 ^ (ℓ - (h / 2 + 2)) ≤ E' := by
    have e2 : 2 ^ (ℓ - (h / 2 + 1)) = 2 * 2 ^ (ℓ - (h / 2 + 2)) := by
      rw [← pow_succ']; congr 1; omega
    have : 1 ≤ 2 ^ (ℓ - (h / 2 + 2)) := Nat.one_le_two_pow
    omega
  have hE'0 : E' ≠ 0 := by
    have : 1 ≤ 2 ^ (ℓ - (h / 2 + 2)) := Nat.one_le_two_pow
    omega
  have hl1 : ℓ - (h / 2 + 2) ≤ Nat.log 2 E' := Nat.le_log_of_pow_le (by norm_num) hlow4
  -- upper bound
  have hup : 4 ^ h * E' ≤ 3 ^ h * E + 4 ^ h := by
    have := Nat.mul_div_le (3 ^ h * E) (4 ^ h)
    calc 4 ^ h * E' ≤ 4 ^ h * (3 ^ h * E / 4 ^ h + 1) :=
          Nat.mul_le_mul_left _ (by simp only [Q] at n2; omega)
      _ = 4 ^ h * (3 ^ h * E / 4 ^ h) + 4 ^ h := by ring
      _ ≤ 3 ^ h * E + 4 ^ h := by omega
  have htp := three_pow_mul_le h
  have hE'lo : 2 ^ Nat.log 2 E' ≤ E' := Nat.pow_log_le_self 2 hE'0
  set ℓ' := Nat.log 2 E' with hℓ'
  set j := h / 8 with hj
  have hup2 : 4 ^ h * 2 ^ (ℓ' + 3 * j) < 4 ^ h * 2 ^ (ℓ + 2) := by
    have h1 : 4 ^ h * 2 ^ ℓ' * 2 ^ (3 * j) ≤ (3 ^ h * E + 4 ^ h) * 2 ^ (3 * j) :=
      Nat.mul_le_mul_right _ (le_trans (Nat.mul_le_mul_left _ hE'lo) hup)
    have h2 : (3 ^ h * E + 4 ^ h) * 2 ^ (3 * j) = 3 ^ h * 2 ^ (3 * j) * E + 4 ^ h * 2 ^ (3 * j) := by
      ring
    have h3 : 3 ^ h * 2 ^ (3 * j) * E < 4 ^ h * 2 ^ (ℓ + 1) := by
      calc 3 ^ h * 2 ^ (3 * j) * E ≤ 4 ^ h * E := Nat.mul_le_mul_right _ htp
        _ < 4 ^ h * 2 ^ (ℓ + 1) := Nat.mul_lt_mul_of_pos_left hEhi hpos
    have h4 : 2 ^ (3 * j) ≤ 2 ^ (ℓ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 4 ^ h * 2 ^ (3 * j) ≤ 4 ^ h * 2 ^ (ℓ + 1) := Nat.mul_le_mul_left _ h4
    calc 4 ^ h * 2 ^ (ℓ' + 3 * j) = 4 ^ h * 2 ^ ℓ' * 2 ^ (3 * j) := by rw [pow_add]; ring
      _ < 4 ^ h * 2 ^ (ℓ + 1) + 4 ^ h * 2 ^ (ℓ + 1) := by omega
      _ = 4 ^ h * 2 ^ (ℓ + 2) := by rw [pow_succ 2 (ℓ + 1)]; ring
  have hup3 : 2 ^ (ℓ' + 3 * j) < 2 ^ (ℓ + 2) := Nat.lt_of_mul_lt_mul_left hup2
  have hup4 : ℓ' + 3 * j < ℓ + 2 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hup3
  constructor <;> omega

/-! ### The chain -/

/-- **Chain (abstract).** A per-step cost `c₀ · u ℓ` with geometric gain `ρ · u ℓ ≤ u ℓ'`
whenever `16 ℓ' ≤ 15 ℓ` sums to at most `c₀ ρ / (ρ - 1) · u L` (potential `A - B · u ℓ`). -/
theorem chain_of_step (g : ℕ → Bool) (L : ℕ) (hL : 200 ≤ L) (u : ℕ → ℝ) {c₀ ρ : ℝ}
    (hρ : 1 < ρ) (hc₀ : 0 ≤ c₀) (hu0 : ∀ ℓ, L ≤ ℓ → 0 ≤ u ℓ)
    (hmono : ∀ a b, L ≤ a → a ≤ b → u b ≤ u a)
    (hgain : ∀ ℓ ℓ', L ≤ ℓ' → 16 * ℓ' ≤ 15 * ℓ → ρ * u ℓ ≤ u ℓ')
    (hstep : ∀ H X, L ≤ Nat.log 2 (Q H X) →
      (Dis g (H + Nat.log 2 (Q H X) / 4) X : ℝ) ≤ Dis g H X + c₀ * u (Nat.log 2 (Q H X)) * X) :
    ∀ X, ∃ H, Q H X < 2 ^ L ∧ (Dis g H X : ℝ) ≤ c₀ * ρ / (ρ - 1) * u L * X := by
  have hρ1 : 0 < ρ - 1 := by linarith
  have hne : ρ - 1 ≠ 0 := ne_of_gt hρ1
  set B : ℝ := c₀ / (ρ - 1) with hB
  have hB0 : 0 ≤ B := div_nonneg hc₀ hρ1.le
  have hB1 : B * (ρ - 1) = c₀ := div_mul_cancel₀ c₀ hne
  have hBρ : B * ρ = B + c₀ := by
    calc B * ρ = B * (ρ - 1) + B := by ring
      _ = B + c₀ := by rw [hB1]; ring
  set A : ℝ := (B + c₀) * u L with hA
  have key : ∀ ℓ, ∀ H X, Nat.log 2 (Q H X) = ℓ → L ≤ ℓ →
      ∃ H', Q H' X < 2 ^ L ∧ (Dis g H' X : ℝ) ≤ Dis g H X + (A - B * u ℓ) * X := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
      intro H X hℓ hLℓ
      have hss := scale_step H X (by omega)
      have hst := hstep H X (by omega)
      rw [hℓ] at hss hst
      obtain ⟨hs1, hs2⟩ := hss
      have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
      have huL : u ℓ ≤ u L := hmono L ℓ le_rfl hLℓ
      by_cases hc : Nat.log 2 (Q (H + ℓ / 4) X) < L
      · refine ⟨H + ℓ / 4, ?_, ?_⟩
        · calc Q (H + ℓ / 4) X < 2 ^ (Nat.log 2 (Q (H + ℓ / 4) X) + 1) :=
                Nat.lt_pow_succ_log_self (by norm_num) _
            _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hc
        · have h1 : (B + c₀) * u ℓ ≤ (B + c₀) * u L :=
            mul_le_mul_of_nonneg_left huL (by linarith)
          have h2 : c₀ * u ℓ ≤ A - B * u ℓ := by rw [hA]; linarith
          have h3 := mul_le_mul_of_nonneg_right h2 hX
          linarith
      · push Not at hc
        obtain ⟨H', hH', hD⟩ := ih _ (by omega) (H + ℓ / 4) X rfl hc
        refine ⟨H', hH', ?_⟩
        have hg := hgain ℓ _ hc hs2
        have h1 := mul_le_mul_of_nonneg_left hg hB0
        have h2 : B * (ρ * u ℓ) = (B + c₀) * u ℓ := by rw [← hBρ]; ring
        have h4 : c₀ * u ℓ + (A - B * u (Nat.log 2 (Q (H + ℓ / 4) X))) ≤ A - B * u ℓ := by
          linarith
        have h5 := mul_le_mul_of_nonneg_right h4 hX
        linarith
  intro X
  by_cases hX : X < 2 ^ L
  · refine ⟨0, by rw [Q_zero]; exact hX, ?_⟩
    rw [Dis_zero, Nat.cast_zero]
    have hM : 0 ≤ c₀ * ρ / (ρ - 1) := div_nonneg (mul_nonneg hc₀ (by linarith)) hρ1.le
    exact mul_nonneg (mul_nonneg hM (hu0 L le_rfl)) (Nat.cast_nonneg _)
  · push Not at hX
    have hXl : L ≤ Nat.log 2 (Q 0 X) := by
      rw [Q_zero]; exact Nat.le_log_of_pow_le (by norm_num) hX
    obtain ⟨H', hH', hD⟩ := key _ 0 X rfl hXl
    refine ⟨H', hH', ?_⟩
    rw [Dis_zero, Nat.cast_zero, zero_add] at hD
    have hul := hu0 _ hXl
    have hAe : A = c₀ * ρ / (ρ - 1) * u L := by
      rw [hA, ← hBρ, hB]; ring
    have h1 : 0 ≤ B * u (Nat.log 2 (Q 0 X)) * X :=
      mul_nonneg (mul_nonneg hB0 hul) (Nat.cast_nonneg _)
    rw [← hAe]
    linarith

theorem rpow_neg_anti {γ : ℝ} (hγ : 0 ≤ γ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-γ) ≤ a ^ (-γ) :=
  Real.rpow_le_rpow_of_nonpos ha hab (by linarith)

theorem rpow_neg_div {γ x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    (x / c) ^ (-γ) = c ^ γ * x ^ (-γ) := by
  rw [Real.div_rpow hx hc.le, Real.rpow_neg hc.le, div_inv_eq_mul, mul_comm]

/-- `(n/4)^(-γ) ≤ 8^γ n^(-γ)` and `m^(-γ) ≤ 2^γ n^(-γ)` for `n ≤ 2m`. -/
theorem rpow_neg_le_of_le_mul {γ : ℝ} (hγ : 0 ≤ γ) {m n c : ℕ} (hc : 0 < c) (hn : 0 < n)
    (h : n ≤ c * m) : (m : ℝ) ^ (-γ) ≤ (c : ℝ) ^ γ * (n : ℝ) ^ (-γ) := by
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (n : ℝ) / c ≤ m := by
    rw [div_le_iff₀ hcR]
    have : ((n : ℕ) : ℝ) ≤ ((c * m : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    linarith
  rw [← rpow_neg_div hnR.le hcR]
  exact rpow_neg_anti hγ (div_pos hnR hcR) hle

open Filter Topology in
/-- **S3.** Power-saving bounds for one dilation and for adjacent changes carry every `X`
below a fixed scale `2^L` with at most `ε X` disagreements. -/
theorem chain {g : ℕ → Bool} {γ K K' : ℝ} (hγ : 0 < γ) (hK : 0 ≤ K) (hK' : 0 ≤ K')
    {h₀ L₀ : ℕ}
    (hdil : ∀ h ≥ h₀, ∀ Z : ℕ, 16 ^ h ≤ Z → (Dis g h Z : ℝ) ≤ K * (h : ℝ) ^ (-γ) * Z)
    (hadj : ∀ B : ℕ, 2 ^ L₀ ≤ B → (adjCount g 0 B : ℝ) ≤ K' * (Nat.log 2 B : ℝ) ^ (-γ) * B) :
    ∀ ε > 0, ∃ L : ℕ, ∀ X : ℕ, ∃ H, Q H X < 2 ^ L ∧ (Dis g H X : ℝ) ≤ ε * X := by
  intro ε hε
  set ρ : ℝ := (16 / 15 : ℝ) ^ γ with hρdef
  have hρ : 1 < ρ := Real.one_lt_rpow (by norm_num) hγ
  have h8 : (0 : ℝ) ≤ (8 : ℝ) ^ γ := Real.rpow_nonneg (by norm_num) γ
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ γ := Real.rpow_nonneg (by norm_num) γ
  set c₀ : ℝ := 6 * K * 8 ^ γ + 3 * K' * 2 ^ γ with hc₀def
  have hc₀ : 0 ≤ c₀ :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) h8)
      (mul_nonneg (mul_nonneg (by norm_num) hK') h2)
  set M : ℝ := c₀ * ρ / (ρ - 1) with hM
  have ht : Tendsto (fun L : ℕ => M * (L : ℝ) ^ (-γ)) atTop (𝓝 (M * 0)) :=
    ((tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul M
  rw [mul_zero] at ht
  obtain ⟨L, hL1, hL2⟩ := ((ht.eventually (eventually_lt_nhds hε)).and
    (eventually_ge_atTop (200 + 4 * h₀ + 2 * L₀))).exists
  have hL1' : M * (L : ℝ) ^ (-γ) < ε := hL1
  have hu0 : ∀ ℓ : ℕ, L ≤ ℓ → (0 : ℝ) ≤ (ℓ : ℝ) ^ (-γ) :=
    fun ℓ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hmono : ∀ a b : ℕ, L ≤ a → a ≤ b → (b : ℝ) ^ (-γ) ≤ (a : ℝ) ^ (-γ) := by
    intro a b ha hab
    exact rpow_neg_anti hγ.le (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hab)
  have hgain : ∀ ℓ ℓ' : ℕ, L ≤ ℓ' → 16 * ℓ' ≤ 15 * ℓ →
      ρ * (ℓ : ℝ) ^ (-γ) ≤ (ℓ' : ℝ) ^ (-γ) := by
    intro ℓ ℓ' hℓ' h16
    have hpos : (0 : ℝ) < ℓ' := by exact_mod_cast (show 0 < ℓ' by omega)
    have hle : (16 / 15 : ℝ) * ℓ' ≤ ℓ := by
      have : ((16 * ℓ' : ℕ) : ℝ) ≤ ((15 * ℓ : ℕ) : ℝ) := by exact_mod_cast h16
      push_cast at this
      linarith
    have h1 : (ℓ : ℝ) ^ (-γ) ≤ ((16 / 15 : ℝ) * ℓ') ^ (-γ) :=
      rpow_neg_anti hγ.le (by positivity) hle
    rw [Real.mul_rpow (by norm_num) hpos.le] at h1
    have hρ0 : ρ * (16 / 15 : ℝ) ^ (-γ) = 1 := by
      rw [hρdef, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    calc ρ * (ℓ : ℝ) ^ (-γ) ≤ ρ * ((16 / 15 : ℝ) ^ (-γ) * (ℓ' : ℝ) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = (ρ * (16 / 15 : ℝ) ^ (-γ)) * (ℓ' : ℝ) ^ (-γ) := by ring
      _ = (ℓ' : ℝ) ^ (-γ) := by rw [hρ0, one_mul]
  have hstep : ∀ H X : ℕ, L ≤ Nat.log 2 (Q H X) →
      (Dis g (H + Nat.log 2 (Q H X) / 4) X : ℝ)
        ≤ Dis g H X + c₀ * ((Nat.log 2 (Q H X) : ℕ) : ℝ) ^ (-γ) * X := by
    intro H X hLℓ
    obtain ⟨hs1, hs2⟩ := scale_step H X (by omega)
    have hst := step_le g H (Nat.log 2 (Q H X) / 4) X
    have hf1 := one_le_fib H
    have hfm := fib_mul_le H X
    have hf1' := one_le_fib (H + Nat.log 2 (Q H X) / 4)
    have hfm' := fib_mul_le (H + Nat.log 2 (Q H X) / 4) X
    have hE0 : Q H X ≠ 0 := by
      intro h0; rw [h0, Nat.log_zero_right] at hLℓ; omega
    have hElo : 2 ^ Nat.log 2 (Q H X) ≤ Q H X := Nat.pow_log_le_self 2 hE0
    have hE'0 : Q (H + Nat.log 2 (Q H X) / 4) X ≠ 0 := by
      intro h0; rw [h0, Nat.log_zero_right] at hs1; omega
    have hE'lo := Nat.pow_log_le_self 2 hE'0
    -- the dilation estimate at the step
    have h16 : 16 ^ (Nat.log 2 (Q H X) / 4) ≤ Q H X + 1 := by
      have e : 16 ^ (Nat.log 2 (Q H X) / 4) = 2 ^ (4 * (Nat.log 2 (Q H X) / 4)) := by
        rw [pow_mul]; norm_num
      rw [e]
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num)
        (show 4 * (Nat.log 2 (Q H X) / 4) ≤ Nat.log 2 (Q H X) by omega)
      omega
    have r1 := hdil _ (by omega) _ h16
    -- the adjacency estimate at the new scale
    have hL0 : 2 ^ L₀ ≤ Q (H + Nat.log 2 (Q H X) / 4) X :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hE'lo
    have r2 := hadj _ hL0
    have r3 := rpow_neg_le_of_le_mul (m := Nat.log 2 (Q H X) / 4) (n := Nat.log 2 (Q H X)) (c := 8) hγ.le
      (by norm_num) (by omega) (by omega)
    have r4 := rpow_neg_le_of_le_mul (m := Nat.log 2 (Q (H + Nat.log 2 (Q H X) / 4) X))
      (n := Nat.log 2 (Q H X)) (c := 2) hγ.le (by norm_num) (by omega) (by omega)
    -- counting bounds
    have n2 : (4 ^ H / 3 ^ H + 2) * (Q H X + 1) ≤ 6 * X := by
      generalize 4 ^ H / 3 ^ H = f at hf1 hfm ⊢
      generalize Q H X = E at hfm hE0 ⊢
      calc (f + 2) * (E + 1) ≤ (3 * f) * (2 * E) := Nat.mul_le_mul (by omega) (by omega)
        _ = 6 * (f * E) := by ring
        _ ≤ 6 * X := Nat.mul_le_mul_left 6 hfm
    have n3 : (4 ^ (H + Nat.log 2 (Q H X) / 4) / 3 ^ (H + Nat.log 2 (Q H X) / 4) + 2)
        * Q (H + Nat.log 2 (Q H X) / 4) X ≤ 3 * X := by
      generalize 4 ^ (H + Nat.log 2 (Q H X) / 4) / 3 ^ (H + Nat.log 2 (Q H X) / 4) = f
        at hf1' hfm' ⊢
      generalize Q (H + Nat.log 2 (Q H X) / 4) X = E at hfm' ⊢
      calc (f + 2) * E ≤ (3 * f) * E := Nat.mul_le_mul_right _ (by omega)
        _ = 3 * (f * E) := by ring
        _ ≤ 3 * X := Nat.mul_le_mul_left 3 hfm'
    have key : (Dis g (H + Nat.log 2 (Q H X) / 4) X : ℝ) ≤ (Dis g H X : ℝ)
        + ((4 ^ H / 3 ^ H + 2 : ℕ) : ℝ) * (Dis g (Nat.log 2 (Q H X) / 4) (Q H X + 1) : ℝ)
        + ((4 ^ (H + Nat.log 2 (Q H X) / 4) / 3 ^ (H + Nat.log 2 (Q H X) / 4) + 2 : ℕ) : ℝ)
          * (adjCount g 0 (Q (H + Nat.log 2 (Q H X) / 4) X) : ℝ) := by
      exact_mod_cast hst
    have n2' : ((4 ^ H / 3 ^ H + 2 : ℕ) : ℝ) * ((Q H X + 1 : ℕ) : ℝ) ≤ 6 * (X : ℝ) := by
      exact_mod_cast n2
    have n3' : ((4 ^ (H + Nat.log 2 (Q H X) / 4) / 3 ^ (H + Nat.log 2 (Q H X) / 4) + 2 : ℕ) : ℝ)
        * ((Q (H + Nat.log 2 (Q H X) / 4) X : ℕ) : ℝ) ≤ 3 * (X : ℝ) := by
      exact_mod_cast n3
    have hF0 : (0 : ℝ) ≤ ((4 ^ H / 3 ^ H + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hF0' : (0 : ℝ) ≤
        ((4 ^ (H + Nat.log 2 (Q H X) / 4) / 3 ^ (H + Nat.log 2 (Q H X) / 4) + 2 : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    have hw0 : (0 : ℝ) ≤ ((Nat.log 2 (Q H X) / 4 : ℕ) : ℝ) ^ (-γ) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hw0' : (0 : ℝ) ≤ ((Nat.log 2 (Q (H + Nat.log 2 (Q H X) / 4) X) : ℕ) : ℝ) ^ (-γ) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    generalize ((4 ^ H / 3 ^ H + 2 : ℕ) : ℝ) = F at key n2' hF0
    generalize ((4 ^ (H + Nat.log 2 (Q H X) / 4) / 3 ^ (H + Nat.log 2 (Q H X) / 4) + 2 : ℕ)
      : ℝ) = F' at key n3' hF0'
    generalize ((Q H X + 1 : ℕ) : ℝ) = E1 at n2' r1
    generalize ((Q (H + Nat.log 2 (Q H X) / 4) X : ℕ) : ℝ) = E' at n3' r2
    generalize (Dis g (Nat.log 2 (Q H X) / 4) (Q H X + 1) : ℝ) = P at key r1
    generalize (adjCount g 0 (Q (H + Nat.log 2 (Q H X) / 4) X) : ℝ) = Aj at key r2
    generalize ((Nat.log 2 (Q H X) / 4 : ℕ) : ℝ) ^ (-γ) = w at r1 r3 hw0
    generalize ((Nat.log 2 (Q (H + Nat.log 2 (Q H X) / 4) X) : ℕ) : ℝ) ^ (-γ) = w' at r2 r4 hw0'
    generalize ((Nat.log 2 (Q H X) : ℕ) : ℝ) ^ (-γ) = v at r3 r4 ⊢
    have r3' : w ≤ 8 ^ γ * v := by exact_mod_cast r3
    have r4' : w' ≤ 2 ^ γ * v := by exact_mod_cast r4
    have hP : F * P ≤ 6 * K * 8 ^ γ * v * X := by
      calc F * P ≤ F * (K * w * E1) := mul_le_mul_of_nonneg_left r1 hF0
        _ = K * w * (F * E1) := by ring
        _ ≤ K * w * (6 * X) := mul_le_mul_of_nonneg_left n2' (mul_nonneg hK hw0)
        _ ≤ K * (8 ^ γ * v) * (6 * X) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r3' hK) (by positivity)
        _ = 6 * K * 8 ^ γ * v * X := by ring
    have hN : F' * Aj ≤ 3 * K' * 2 ^ γ * v * X := by
      calc F' * Aj ≤ F' * (K' * w' * E') := mul_le_mul_of_nonneg_left r2 hF0'
        _ = K' * w' * (F' * E') := by ring
        _ ≤ K' * w' * (3 * X) := mul_le_mul_of_nonneg_left n3' (mul_nonneg hK' hw0')
        _ ≤ K' * (2 ^ γ * v) * (3 * X) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r4' hK') (by positivity)
        _ = 3 * K' * 2 ^ γ * v * X := by ring
    rw [hc₀def]
    linarith
  refine ⟨L, fun X => ?_⟩
  obtain ⟨H, hH, hD⟩ := chain_of_step g L (by omega) (fun ℓ => (ℓ : ℝ) ^ (-γ)) hρ hc₀
    hu0 hmono hgain hstep X
  refine ⟨H, hH, ?_⟩
  have hD' : (Dis g H X : ℝ) ≤ M * (L : ℝ) ^ (-γ) * X := hD
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_right hL1'.le hX
  linarith

#print axioms nest
#print axioms step_le
#print axioms back_le
#print axioms fib_mul_le
#print axioms scale_step
#print axioms chain_of_step
#print axioms chain

end CollatzConjecture.AdjSqrtChain
