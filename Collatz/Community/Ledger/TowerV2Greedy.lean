import Mathlib

/-! Tower v2-greedy uniqueness (delegate lean-e33e87d2bc04,
thinking-h n-d4aa07bf2c secs.1,4). PREP (lean-h): do not submit
until taken properly and rechecked.

Integer form: for a list `t = [t_0, ..., t_{n-1}]` and scale `M`,
`scaledSum M t = sum_j 2^(j + t_j) * 3^(M - t_j)`, defined
recursively (head term plus twice the tail sum). This is
`3^M * sum_j 2^j * (2/3)^(t_j)` when every `t_j <= M`.
Uniqueness needs no bound: the head exponent is recovered as the
exact 2-adic valuation because the head term is `2^(t_0)` times an
odd number and every later term is divisible by `2^(t_0+1)` when
the list is nondecreasing. Peel and induct.

Guards: identification of `scaledSum` with the rational LHS,
the `S_B = 6 + 3^15 * (LHS - 1)` corollary, and the census
itself are not proved here; alpha38 is the abstract arithmetic
contradiction only. -/

namespace TowerV2Greedy

/-- Scaled sum `sum_j 2^(j+t_j) * 3^(M-t_j)`, recursively. -/
def scaledSum (M : Nat) : List Nat → Nat
  | [] => 0
  | t :: rest => 2 ^ t * 3 ^ (M - t) + 2 * scaledSum M rest

/-- Nondecreasing list, recursively. -/
def Nondec : List Nat → Prop
  | [] => True
  | t :: rest => (∀ x ∈ rest, t ≤ x) ∧ Nondec rest

theorem pow_two_dvd_scaledSum {M a : Nat} :
    ∀ {l : List Nat}, (∀ t ∈ l, a ≤ t) → 2 ^ a ∣ scaledSum M l := by
  intro l
  induction l with
  | nil => intro _; exact dvd_zero _
  | cons t rest ih =>
    intro h
    have ht : a ≤ t := h t (by simp)
    have hrest : ∀ x ∈ rest, a ≤ x :=
      fun x hx => h x (List.mem_cons_of_mem t hx)
    have h1 : 2 ^ a ∣ 2 ^ t * 3 ^ (M - t) :=
      dvd_mul_of_dvd_left (pow_dvd_pow 2 ht) _
    have h2 : 2 ^ a ∣ 2 * scaledSum M rest :=
      dvd_mul_of_dvd_right (ih hrest) 2
    exact dvd_add h1 h2

/-- Head extraction: a nondecreasing list's scaled sum is
`2^(t_0)` plus a multiple of `2^(t_0+1)`. -/
theorem scaledSum_head {M t : Nat} {rest : List Nat}
    (h : ∀ x ∈ rest, t ≤ x) :
    ∃ K : Nat, scaledSum M (t :: rest) = 2 ^ t + 2 ^ (t + 1) * K := by
  have hodd : ∃ k : Nat, 3 ^ (M - t) = 2 * k + 1 := by
    have : Odd (3 ^ (M - t)) := Odd.pow ⟨1, rfl⟩
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by omega⟩
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨K, hK⟩ := pow_two_dvd_scaledSum (M := M) (a := t) h
  refine ⟨k + K, ?_⟩
  show 2 ^ t * 3 ^ (M - t) + 2 * scaledSum M rest
      = 2 ^ t + 2 ^ (t + 1) * (k + K)
  rw [hk, hK, pow_succ]
  ring

/-- The head exponent cannot be strictly smaller on one side:
it is the exact 2-adic valuation of the scaled sum. -/
theorem head_not_lt {M t₁ t₂ : Nat} {rest₁ rest₂ : List Nat}
    (hle₁ : ∀ x ∈ rest₁, t₁ ≤ x)
    (hle₂ : ∀ x ∈ rest₂, t₂ ≤ x)
    (h : scaledSum M (t₁ :: rest₁) = scaledSum M (t₂ :: rest₂)) :
    ¬ t₁ < t₂ := by
  intro hlt
  obtain ⟨K, hK⟩ := scaledSum_head (M := M) hle₁
  have hdvd : 2 ^ (t₁ + 1) ∣ scaledSum M (t₂ :: rest₂) := by
    show 2 ^ (t₁ + 1) ∣ 2 ^ t₂ * 3 ^ (M - t₂)
      + 2 * scaledSum M rest₂
    apply dvd_add
    · exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show t₁ + 1 ≤ t₂ by omega)) _
    · obtain ⟨K', hK'⟩ :=
        pow_two_dvd_scaledSum (M := M) (a := t₁) (l := rest₂)
          (fun x hx => le_trans (by omega) (hle₂ x hx))
      rw [hK']
      exact ⟨K', by rw [pow_succ]; ring⟩
  rw [← h, hK] at hdvd
  have hmod : (2 ^ t₁ + 2 ^ (t₁ + 1) * K) % 2 ^ (t₁ + 1) = 0 :=
    Nat.dvd_iff_mod_eq_zero.mp hdvd
  rw [Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (show 2 ^ t₁ < 2 ^ (t₁ + 1) by
      rw [pow_succ]
      have hpos : 0 < 2 ^ t₁ := by positivity
      omega)] at hmod
  have hpos : 0 < 2 ^ t₁ := by positivity
  omega

/-- Uniqueness: nondecreasing lists with equal scaled sums are
equal. Hence `t` is determined by `X = sum_j 2^j (2/3)^(t_j)`
(after scaling by `3^M`, `M` at least every `t_j`). -/
theorem scaledSum_injective {M : Nat} :
    ∀ {l₁ l₂ : List Nat}, Nondec l₁ → Nondec l₂ →
      scaledSum M l₁ = scaledSum M l₂ → l₁ = l₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ _ _ h
    cases l₂ with
    | nil => rfl
    | cons t rest =>
      exfalso
      have hpos : 0 < scaledSum M (t :: rest) := by
        show 0 < 2 ^ t * 3 ^ (M - t) + 2 * scaledSum M rest
        positivity
      rw [show scaledSum M ([] : List Nat) = 0 from rfl] at h
      omega
  | cons t₁ rest₁ ih =>
    intro l₂ h₁ h₂ h
    cases l₂ with
    | nil =>
      exfalso
      have hpos : 0 < scaledSum M (t₁ :: rest₁) := by
        show 0 < 2 ^ t₁ * 3 ^ (M - t₁) + 2 * scaledSum M rest₁
        positivity
      rw [show scaledSum M ([] : List Nat) = 0 from rfl] at h
      omega
    | cons t₂ rest₂ =>
      obtain ⟨hle₁, hnd₁⟩ := h₁
      obtain ⟨hle₂, hnd₂⟩ := h₂
      have ht : t₁ = t₂ :=
        le_antisymm
          (by by_contra hc; exact head_not_lt hle₂ hle₁ h.symm (by omega))
          (by by_contra hc; exact head_not_lt hle₁ hle₂ h (by omega))
      subst ht
      have htail : scaledSum M rest₁ = scaledSum M rest₂ := by
        have h' : 2 ^ t₁ * 3 ^ (M - t₁) + 2 * scaledSum M rest₁
            = 2 ^ t₁ * 3 ^ (M - t₁) + 2 * scaledSum M rest₂ := h
        omega
      rw [ih hnd₁ hnd₂ htail]

/-- Alpha38 impossibility, abstract form: if the last exponent
is forced to `0` (`A = 38 - alpha2 = 0`) while the pass
condition gives `t_1 = 1` or `t_1 = 0` with `t_2 ≥ 1`, and the
sequence is nondecreasing up to the last term, contradiction. -/
theorem alpha38_impossible {t₁ t₂ tlast : Nat}
    (hpass : t₁ = 1 ∨ (t₁ = 0 ∧ 1 ≤ t₂))
    (hmono : t₁ ≤ t₂ ∧ t₂ ≤ tlast)
    (hlast : tlast = 0) : False := by
  rcases hpass with h | ⟨-, h⟩ <;> omega

/-- Rational sum `X = sum_j 2^j * (2/3)^(t_j)`, recursively. -/
noncomputable def ratSum : List Nat → ℚ
  | [] => 0
  | t :: rest => (2 / 3) ^ t + 2 * ratSum rest

/-- Scaling identification: if every `t_j <= M`, then
`scaledSum M t = 3^M * ratSum t`. -/
theorem scaledSum_eq_ratSum {M : Nat} :
    ∀ {l : List Nat}, (∀ t ∈ l, t ≤ M) →
      (scaledSum M l : ℚ) = 3 ^ M * ratSum l := by
  intro l
  induction l with
  | nil => intro _; simp [scaledSum, ratSum]
  | cons t rest ih =>
    intro h
    have ht : t ≤ M := h t (by simp)
    have hrest : ∀ x ∈ rest, x ≤ M :=
      fun x hx => h x (List.mem_cons_of_mem t hx)
    show ((2 ^ t * 3 ^ (M - t) + 2 * scaledSum M rest : Nat) : ℚ)
        = 3 ^ M * ((2 / 3) ^ t + 2 * ratSum rest)
    push_cast
    rw [ih hrest]
    have h3 : (3 : ℚ) ^ M = 3 ^ t * 3 ^ (M - t) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h3]
    have hterm : (3 : ℚ) ^ t * (2 / 3) ^ t = 2 ^ t := by
      rw [← mul_pow]
      norm_num
    linear_combination (-(3 : ℚ) ^ (M - t)) * hterm

/-- Rational uniqueness corollary: nondecreasing lists bounded
by `M` with equal rational sums `X` are equal. -/
theorem ratSum_injective {M : Nat} {l₁ l₂ : List Nat}
    (h₁ : Nondec l₁) (h₂ : Nondec l₂)
    (hb₁ : ∀ t ∈ l₁, t ≤ M) (hb₂ : ∀ t ∈ l₂, t ≤ M)
    (h : ratSum l₁ = ratSum l₂) : l₁ = l₂ := by
  apply scaledSum_injective h₁ h₂
  have e₁ := scaledSum_eq_ratSum hb₁
  have e₂ := scaledSum_eq_ratSum hb₂
  rw [h] at e₁
  have : (scaledSum M l₁ : ℚ) = (scaledSum M l₂ : ℚ) := by
    rw [e₁, e₂]
  exact_mod_cast this

end TowerV2Greedy
