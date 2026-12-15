import Collatz.Community.Ledger.ParityCylinder

/-!
# Exact count of starts by parity word and endpoint residue

For any clock `j` and residue precision `l`, the map
`y ↦ (word j y, shortcutStep^[j] y % 2 ^ l)` is a bijection from
`Fin (2 ^ (j + l))` onto `(Fin j → Fin 2) × Fin (2 ^ l)`.

Consequently:
* `start_count`: over `Finset.range (2 ^ (j + l))`, for every set of parity words
  `W : Finset (Fin j → Fin 2)` and every endpoint residue `ρ < 2 ^ l`, the number
  of starts `y` with `word j y ∈ W` and `shortcutStep^[j] y % 2 ^ l = ρ` is
  exactly `W.card`.
* `start_count_le`: over any initial segment `Finset.range Y` with `Y ≤ 2 ^ (j + l)`,
  the count is at most `W.card`.
* `start_count_Ico`: the same exact count holds on any consecutive block
  `Finset.Ico a (a + 2 ^ (j + l))`.

Reuses `CollatzConjecture.ParityCylinder.parityCode`,
`ParityCylinder.parityCode_residue_injective`, `ParityCylinder.parityCode_mod_pow`,
and `shortcutIterate_add_pow`.
-/

namespace CollatzConjecture.ClockStartCount

open CollatzConjecture.ParityCylinder

/-- The length-`j` shortcut parity word of `y`. Definitionally equal to `parityCode j y`. -/
def word (j y : ℕ) : Fin j → Fin 2 :=
  fun i => ⟨shortcutStep^[i] y % 2, Nat.mod_lt _ (by decide)⟩

theorem word_eq_parityCode (j y : ℕ) : word j y = parityCode j y := rfl

private theorem shortcutSlope_odd (k n : ℕ) : Odd (shortcutSlope k n) := by
  induction k generalizing n with
  | zero =>
    simp [shortcutSlope]
  | succ k ih =>
    rw [shortcutSlope]
    have hc : Odd (if Even n then 1 else 3) := by
      split_ifs <;> decide
    exact hc.mul (ih (shortcutStep n))

/-- The joint map sending a start `y < 2 ^ (j + l)` to its length-`j` parity word
and its endpoint residue modulo `2 ^ l`. -/
def wordEndpoint (j l : ℕ) (y : Fin (2 ^ (j + l))) : (Fin j → Fin 2) × Fin (2 ^ l) :=
  (word j y.val, ⟨shortcutStep^[j] y.val % 2 ^ l, Nat.mod_lt _ (by positivity)⟩)

theorem wordEndpoint_injective (j l : ℕ) : Function.Injective (wordEndpoint j l) := by
  intro y₁ y₂ h
  have hword : parityCode j y₁.val = parityCode j y₂.val := congrArg Prod.fst h
  have hend : shortcutStep^[j] y₁.val % 2 ^ l = shortcutStep^[j] y₂.val % 2 ^ l :=
    congrArg (fun p => p.2.val) h
  let r₁ : Fin (2 ^ j) := ⟨y₁.val % 2 ^ j, Nat.mod_lt _ (by positivity)⟩
  let r₂ : Fin (2 ^ j) := ⟨y₂.val % 2 ^ j, Nat.mod_lt _ (by positivity)⟩
  have hreq : r₁ = r₂ := parityCode_residue_injective j (by
    change parityCode j (y₁.val % 2 ^ j) = parityCode j (y₂.val % 2 ^ j)
    rw [parityCode_mod_pow, parityCode_mod_pow]
    exact hword)
  have hmod : y₁.val % 2 ^ j = y₂.val % 2 ^ j := congrArg Fin.val hreq
  set r := y₁.val % 2 ^ j
  set q₁ := y₁.val / 2 ^ j
  set q₂ := y₂.val / 2 ^ j
  have hy₁ : y₁.val = r + 2 ^ j * q₁ := (Nat.mod_add_div y₁.val (2 ^ j)).symm
  have hy₂ : y₂.val = r + 2 ^ j * q₂ := by
    simpa only [r, hmod] using (Nat.mod_add_div y₂.val (2 ^ j)).symm
  have hq₁ : q₁ < 2 ^ l := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ j), Nat.mul_comm, ← pow_add]
    exact y₁.isLt
  have hq₂ : q₂ < 2 ^ l := by
    rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ j), Nat.mul_comm, ← pow_add]
    exact y₂.isLt
  have hT₁ : shortcutStep^[j] y₁.val = shortcutStep^[j] r + shortcutSlope j r * q₁ := by
    rw [hy₁, shortcutIterate_add_pow]
  have hT₂ : shortcutStep^[j] y₂.val = shortcutStep^[j] r + shortcutSlope j r * q₂ := by
    rw [hy₂, shortcutIterate_add_pow]
  have hmodEq :
      Nat.ModEq (2 ^ l)
        (shortcutStep^[j] r + shortcutSlope j r * q₁)
        (shortcutStep^[j] r + shortcutSlope j r * q₂) := by
    simpa only [Nat.ModEq, hT₁, hT₂] using hend
  have hmul :
      Nat.ModEq (2 ^ l) (shortcutSlope j r * q₁) (shortcutSlope j r * q₂) :=
    Nat.ModEq.add_left_cancel' (shortcutStep^[j] r) hmodEq
  have hcop : Nat.Coprime (2 ^ l) (shortcutSlope j r) :=
    (Nat.coprime_two_left.mpr (shortcutSlope_odd j r)).pow_left l
  have hqmod : Nat.ModEq (2 ^ l) q₁ q₂ := hmul.cancel_left_of_coprime hcop
  have hqeq : q₁ = q₂ := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hq₁, Nat.mod_eq_of_lt hq₂] using hqmod
  apply Fin.ext
  rw [hy₁, hy₂, hqeq]

theorem wordEndpoint_bijective (j l : ℕ) : Function.Bijective (wordEndpoint j l) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨wordEndpoint_injective j l, ?_⟩
  simp [Fintype.card_prod, Fintype.card_fin, pow_add]

/-- The bijection `Fin (2 ^ (j + l)) ≃ (Fin j → Fin 2) × Fin (2 ^ l)`. -/
noncomputable def wordEndpointEquiv (j l : ℕ) :
    Fin (2 ^ (j + l)) ≃ (Fin j → Fin 2) × Fin (2 ^ l) :=
  Equiv.ofBijective (wordEndpoint j l) (wordEndpoint_bijective j l)

/-- Exact count of starts in `[0, 2^(j+l))` realizing a word in `W` and endpoint residue `ρ mod 2^l`. -/
theorem start_count (j l : ℕ) (W : Finset (Fin j → Fin 2)) (ρ : ℕ) (hρ : ρ < 2 ^ l) :
    ((Finset.range (2 ^ (j + l))).filter
        (fun y => word j y ∈ W ∧ shortcutStep^[j] y % 2 ^ l = ρ)).card = W.card := by
  refine Finset.card_bij (fun y _ => word j y) ?_ ?_ ?_
  · intro y hy
    exact (Finset.mem_filter.mp hy).2.1
  · intro y₁ hy₁ y₂ hy₂ hEq
    rcases Finset.mem_filter.mp hy₁ with ⟨hr₁, _, he₁⟩
    rcases Finset.mem_filter.mp hy₂ with ⟨hr₂, _, he₂⟩
    have hlt₁ : y₁ < 2 ^ (j + l) := Finset.mem_range.mp hr₁
    have hlt₂ : y₂ < 2 ^ (j + l) := Finset.mem_range.mp hr₂
    have hpair : wordEndpoint j l ⟨y₁, hlt₁⟩ = wordEndpoint j l ⟨y₂, hlt₂⟩ := by
      apply Prod.ext
      · exact hEq
      · apply Fin.ext
        exact he₁.trans he₂.symm
    exact congrArg Fin.val (wordEndpoint_injective j l hpair)
  · intro w hw
    obtain ⟨y, hy⟩ := (wordEndpoint_bijective j l).2 (w, ⟨ρ, hρ⟩)
    refine ⟨y.val, ?_, congrArg Prod.fst hy⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr y.isLt, ?_, ?_⟩
    · rw [show word j y.val = w from congrArg Prod.fst hy]
      exact hw
    · exact congrArg (fun p => p.2.val) hy

/-- Upper bound on any initial segment `[0, Y)` with `Y ≤ 2^(j+l)`. -/
theorem start_count_le (j l Y : ℕ) (hY : Y ≤ 2 ^ (j + l))
    (W : Finset (Fin j → Fin 2)) (ρ : ℕ) (hρ : ρ < 2 ^ l) :
    ((Finset.range Y).filter
        (fun y => word j y ∈ W ∧ shortcutStep^[j] y % 2 ^ l = ρ)).card ≤ W.card := by
  rw [← start_count j l W ρ hρ]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hY))

private theorem word_mod_pow_add (j l y : ℕ) :
    word j (y % 2 ^ (j + l)) = word j y := by
  have h1 : (y % 2 ^ (j + l)) % 2 ^ j = y % 2 ^ j :=
    Nat.mod_mod_of_dvd y ⟨2 ^ l, pow_add 2 j l⟩
  change parityCode j (y % 2 ^ (j + l)) = parityCode j y
  rw [← parityCode_mod_pow j (y % 2 ^ (j + l)), h1, parityCode_mod_pow]

private theorem endpoint_mod_pow_add (j l y : ℕ) :
    shortcutStep^[j] (y % 2 ^ (j + l)) % 2 ^ l = shortcutStep^[j] y % 2 ^ l := by
  have hdiv : y = y % 2 ^ (j + l) + 2 ^ j * (2 ^ l * (y / 2 ^ (j + l))) := by
    have hpow : 2 ^ (j + l) = 2 ^ j * 2 ^ l := pow_add 2 j l
    calc
      y = y % 2 ^ (j + l) + 2 ^ (j + l) * (y / 2 ^ (j + l)) :=
        (Nat.mod_add_div y (2 ^ (j + l))).symm
      _ = y % 2 ^ (j + l) + (2 ^ j * 2 ^ l) * (y / 2 ^ (j + l)) :=
        congrArg (fun m => y % 2 ^ (j + l) + m * (y / 2 ^ (j + l))) hpow
      _ = y % 2 ^ (j + l) + 2 ^ j * (2 ^ l * (y / 2 ^ (j + l))) := by rw [Nat.mul_assoc]
  conv_rhs => rw [hdiv, shortcutIterate_add_pow]
  rw [show shortcutSlope j (y % 2 ^ (j + l)) * (2 ^ l * (y / 2 ^ (j + l))) =
      2 ^ l * (shortcutSlope j (y % 2 ^ (j + l)) * (y / 2 ^ (j + l))) by ring]
  simp [Nat.add_mul_mod_self_left]

/-- Exact count on any block of `2^(j+l)` consecutive starts `[a, a + 2^(j+l))`. -/
theorem start_count_Ico (j l a : ℕ) (W : Finset (Fin j → Fin 2)) (ρ : ℕ) (hρ : ρ < 2 ^ l) :
    ((Finset.Ico a (a + 2 ^ (j + l))).filter
        (fun y => word j y ∈ W ∧ shortcutStep^[j] y % 2 ^ l = ρ)).card = W.card := by
  rw [← start_count j l W ρ hρ]
  refine Finset.card_bij (fun y _ => y % 2 ^ (j + l)) ?_ ?_ ?_
  · intro y hy
    rcases Finset.mem_filter.mp hy with ⟨_, hw, he⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), ?_, ?_⟩
    · rwa [word_mod_pow_add]
    · rwa [endpoint_mod_pow_add]
  · intro y₁ hy₁ y₂ hy₂ hmod
    set M := 2 ^ (j + l)
    have h₁ : a ≤ y₁ ∧ y₁ < a + M := Finset.mem_Ico.mp (Finset.mem_filter.mp hy₁).1
    have h₂ : a ≤ y₂ ∧ y₂ < a + M := Finset.mem_Ico.mp (Finset.mem_filter.mp hy₂).1
    have hM : 0 < M := by positivity
    have hq₁ : y₁ / M = a / M ∨ y₁ / M = a / M + 1 := by
      have hlo : a / M ≤ y₁ / M := Nat.div_le_div_right h₁.1
      have hhi : y₁ / M ≤ (a + M) / M := Nat.div_le_div_right (le_of_lt h₁.2)
      rw [Nat.add_div_right _ hM] at hhi
      omega
    have hq₂ : y₂ / M = a / M ∨ y₂ / M = a / M + 1 := by
      have hlo : a / M ≤ y₂ / M := Nat.div_le_div_right h₂.1
      have hhi : y₂ / M ≤ (a + M) / M := Nat.div_le_div_right (le_of_lt h₂.2)
      rw [Nat.add_div_right _ hM] at hhi
      omega
    have hr₁ := Nat.mod_add_div y₁ M
    have hr₂ := Nat.mod_add_div y₂ M
    rcases hq₁ with hq₁ | hq₁ <;> rcases hq₂ with hq₂ | hq₂
    · rw [hq₁] at hr₁; rw [hq₂] at hr₂; omega
    · rw [hq₁] at hr₁; rw [hq₂, Nat.mul_add, Nat.mul_one] at hr₂; omega
    · rw [hq₁, Nat.mul_add, Nat.mul_one] at hr₁; rw [hq₂] at hr₂; omega
    · rw [hq₁] at hr₁; rw [hq₂] at hr₂; omega
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrlt, hw, he⟩
    set M := 2 ^ (j + l)
    have hr' : r < M := Finset.mem_range.mp hrlt
    have hM : 0 < M := by positivity
    let y := if a % M ≤ r then (a / M) * M + r else (a / M + 1) * M + r
    have hymod : y % M = r := by
      dsimp only [y]
      split_ifs <;> simp [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt hr']
    have hyIco : y ∈ Finset.Ico a (a + M) := by
      have ha : (a / M) * M + a % M = a := by
        simpa [Nat.mul_comm] using Nat.div_add_mod a M
      have ham : a % M < M := Nat.mod_lt a hM
      rw [Finset.mem_Ico]
      dsimp only [y]
      split_ifs with h
      · omega
      · rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨y, Finset.mem_filter.mpr ⟨hyIco, ?_, ?_⟩, hymod⟩
    · rw [← word_mod_pow_add j l y, hymod]; exact hw
    · rw [← endpoint_mod_pow_add j l y, hymod]; exact he

end CollatzConjecture.ClockStartCount
