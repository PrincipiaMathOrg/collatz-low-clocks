import Collatz.Ledger.SignedShortcutClock
import Collatz.Ledger.ShortcutOddCountMoment

/-!
# Survivor pair split for distinct-slope overlaps `J_H(ρ, β)`

Paper source: n-2903355c8a (finite-quotient self-similar decomposition of `J_H(5,4)`),
with the definitions of n-a131af94fe. Part lean-c11f4374767d. The pointwise carry
arithmetic for `ρ = 5, β = 4` is `FiniteQuotientSplitXinshudong` (n-6b9aa8b281).

`survivors H` is the set `A_H` of residues `a < 2^H` with `2^j < 3^(o_j a)` for
`1 ≤ j ≤ H`, where `o_j` counts odd inputs among the first `j` shortcut steps, and
`overlap H ρ β` is `J_H(ρ, β) = #{a ∈ A_H : (ρ a + β) mod 2^H ∈ A_H}`.

* `overlap_eq_sum`: for every `ρ, β, t, L`, `J_{t+L}(ρ, β)` is the sum over prefix pairs
  `a₀ ∈ A_t` with `b₀ = (ρ a₀ + β) mod 2^t ∈ A_t` of the two-sided extension count
  `pairExt`, with carry `q = (ρ a₀ + β) / 2^t`.
* `oneExt_eq_extCount`: the one-sided extension count of a surviving prefix depends only
  on its odd count `o`; `extCount t L o` is the note's `E_o`.
* `card_survivors_eq_sum`: `W_{t+L} = Σ_{a₀ ∈ A_t} E_{o(a₀)}`.
* `overlap_le_sum_min`: for odd `ρ`, `J_{t+L} ≤ Σ_{prefix pairs} min(E_{o(a₀)}, E_{o(b₀)})`,
  the input of the conditional bootstrap in n-2903355c8a.
* `pairExt_cell_witness`: the two-sided count is not a function of the cell
  `(o(a₀), o(b₀), q)`, so the summand must be indexed by the prefix pair itself.
-/

namespace CollatzConjecture.SurvivorPairSplit

open Finset

/-- Survival through `H` shortcut steps: `2^j < 3^(o_j a)` for `1 ≤ j ≤ H`. -/
def Surv (H a : ℕ) : Prop := ∀ j ∈ Icc 1 H, 2 ^ j < 3 ^ shortcutOddCount j a

instance (H a : ℕ) : Decidable (Surv H a) :=
  inferInstanceAs (Decidable (∀ j ∈ Icc 1 H, 2 ^ j < 3 ^ shortcutOddCount j a))

/-- The survivor residues `A_H` modulo `2^H`. -/
def survivors (H : ℕ) : Finset ℕ := (range (2 ^ H)).filter (Surv H)

/-- The distinct-slope overlap count `J_H(ρ, β)`. -/
def overlap (H ρ β : ℕ) : ℕ :=
  ((survivors H).filter (fun a => (ρ * a + β) % 2 ^ H ∈ survivors H)).card

/-- Prefix pairs at scale `t`: `a₀ ∈ A_t` with `(ρ a₀ + β) mod 2^t ∈ A_t`. -/
def prefixPairs (t ρ β : ℕ) : Finset ℕ :=
  (survivors t).filter (fun a₀ => (ρ * a₀ + β) % 2 ^ t ∈ survivors t)

/-- Two-sided extension count of the prefix pair of `a₀`, with carry `(ρ a₀ + β) / 2^t`. -/
def pairExt (t L ρ β a₀ : ℕ) : ℕ :=
  ((range (2 ^ L)).filter (fun x => a₀ + 2 ^ t * x ∈ survivors (t + L) ∧
    (ρ * a₀ + β) % 2 ^ t + 2 ^ t * ((ρ * x + (ρ * a₀ + β) / 2 ^ t) % 2 ^ L) ∈
      survivors (t + L))).card

/-- One-sided extension count of a prefix. -/
def oneExt (t L a₀ : ℕ) : ℕ :=
  ((range (2 ^ L)).filter (fun x => a₀ + 2 ^ t * x ∈ survivors (t + L))).card

/-- Extension count from odd count `o` at depth `t` (the note's `E_o`). -/
def extCount (t L o : ℕ) : ℕ :=
  ((range (2 ^ L)).filter (fun y => ∀ i ∈ Icc 1 L,
    2 ^ (t + i) < 3 ^ (o + shortcutOddCount i y))).card

theorem mem_survivors {H a : ℕ} : a ∈ survivors H ↔ a < 2 ^ H ∧ Surv H a := by
  unfold survivors
  rw [mem_filter, mem_range]

theorem mem_prefixPairs {t ρ β a₀ : ℕ} :
    a₀ ∈ prefixPairs t ρ β ↔ a₀ ∈ survivors t ∧ (ρ * a₀ + β) % 2 ^ t ∈ survivors t := by
  unfold prefixPairs
  rw [mem_filter]

/-- Odd counts over `j ≤ t` steps only see the residue modulo `2^t`. -/
theorem oddCount_mod_of_le {j t : ℕ} (a : ℕ) (hj : j ≤ t) :
    shortcutOddCount j (a % 2 ^ t) = shortcutOddCount j a := by
  rw [← shortcutOddCount_mod_pow j (a % 2 ^ t), Nat.mod_mod_of_dvd a (pow_dvd_pow 2 hj),
    shortcutOddCount_mod_pow]

/-- Prefix closure: a survivor to `H` reduces to a survivor to every `t ≤ H`. -/
theorem surv_mod {H t a : ℕ} (hS : Surv H a) (ht : t ≤ H) : Surv t (a % 2 ^ t) := by
  unfold Surv at hS ⊢
  intro j hj
  rw [mem_Icc] at hj
  rw [oddCount_mod_of_le a hj.2]
  exact hS j (mem_Icc.2 ⟨hj.1, hj.2.trans ht⟩)

theorem mem_survivors_mod {H t a : ℕ} (ha : a ∈ survivors H) (ht : t ≤ H) :
    a % 2 ^ t ∈ survivors t :=
  mem_survivors.2 ⟨Nat.mod_lt _ (by positivity), surv_mod (mem_survivors.1 ha).2 ht⟩

/-- The affine map `a ↦ ρ a + β` splits into a low digit and a high digit with carry
`(ρ a₀ + β) / M`, for every slope, shift and pair of moduli. -/
theorem affine_split (ρ β M L a₀ x : ℕ) (hM : 0 < M) :
    (ρ * (a₀ + M * x) + β) % (M * L) =
      (ρ * a₀ + β) % M + M * ((ρ * x + (ρ * a₀ + β) / M) % L) := by
  have h : ρ * (a₀ + M * x) + β = (ρ * a₀ + β) + M * (ρ * x) := by ring
  rw [h, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hM,
    Nat.add_comm ((ρ * a₀ + β) / M)]

/-- For `β < ρ` the carry of a prefix is less than `ρ` (five values for `ρ = 5, β = 4`). -/
theorem carry_lt {ρ β t a₀ : ℕ} (hβ : β < ρ) (ha : a₀ < 2 ^ t) :
    (ρ * a₀ + β) / 2 ^ t < ρ := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  have h := Nat.mul_le_mul (le_refl ρ) (show a₀ + 1 ≤ 2 ^ t from ha)
  nlinarith [h]

/-- The exact split of `J_{t+L}(ρ, β)` over prefix pairs at scale `t`. -/
theorem overlap_eq_sum (t L ρ β : ℕ) :
    overlap (t + L) ρ β = ∑ a₀ ∈ prefixPairs t ρ β, pairExt t L ρ β a₀ := by
  have hM : 0 < 2 ^ t := by positivity
  have hpow : (2 : ℕ) ^ (t + L) = 2 ^ t * 2 ^ L := pow_add 2 t L
  unfold overlap
  rw [card_eq_sum_card_fiberwise (f := fun a => a % 2 ^ t) (t := prefixPairs t ρ β)]
  · apply sum_congr rfl
    intro a₀ ha₀
    have ha₀t : a₀ < 2 ^ t := (mem_survivors.1 (mem_prefixPairs.1 ha₀).1).1
    unfold pairExt
    apply card_nbij' (fun a => a / 2 ^ t) (fun x => a₀ + 2 ^ t * x)
    · intro a ha
      simp only [mem_coe, mem_filter] at ha
      have hdec : a₀ + 2 ^ t * (a / 2 ^ t) = a := by
        rw [← ha.2]
        exact Nat.mod_add_div a (2 ^ t)
      have hlt : a < 2 ^ (t + L) := (mem_survivors.1 ha.1.1).1
      simp only [mem_coe, mem_filter, mem_range]
      refine ⟨Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hlt), by rw [hdec]; exact ha.1.1, ?_⟩
      rw [← affine_split ρ β (2 ^ t) (2 ^ L) a₀ (a / 2 ^ t) hM, hdec, ← hpow]
      exact ha.1.2
    · intro x hx
      simp only [mem_coe, mem_filter, mem_range] at hx
      simp only [mem_coe, mem_filter]
      refine ⟨⟨hx.2.1, ?_⟩, ?_⟩
      · rw [hpow, affine_split ρ β (2 ^ t) (2 ^ L) a₀ x hM]
        exact hx.2.2
      · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₀t]
    · intro a ha
      simp only [mem_coe, mem_filter] at ha
      show a₀ + 2 ^ t * (a / 2 ^ t) = a
      rw [← ha.2]
      exact Nat.mod_add_div a (2 ^ t)
    · intro x _
      show (a₀ + 2 ^ t * x) / 2 ^ t = x
      rw [Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt ha₀t, zero_add]
  · intro a ha
    simp only [mem_coe, mem_filter] at ha
    simp only [mem_coe]
    rw [mem_prefixPairs]
    refine ⟨mem_survivors_mod ha.1 (Nat.le_add_right t L), ?_⟩
    have h1 := mem_survivors_mod ha.2 (Nat.le_add_right t L)
    rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_add_right t L))] at h1
    have h2 : (ρ * (a % 2 ^ t) + β) % 2 ^ t = (ρ * a + β) % 2 ^ t :=
      ((Nat.mod_modEq a (2 ^ t)).mul_left ρ).add_right β
    rw [h2]
    exact h1

/-- Survival of an extension `a₀ + 2^t x` of a surviving prefix, read off the residue of
`T^t a₀ + 3^o x` modulo `2^L`. -/
theorem survivors_iff {t L a₀ x : ℕ} (ha₀ : a₀ ∈ survivors t) (hx : x < 2 ^ L) :
    a₀ + 2 ^ t * x ∈ survivors (t + L) ↔
      ∀ i ∈ Icc 1 L, 2 ^ (t + i) < 3 ^ (shortcutOddCount t a₀ + shortcutOddCount i
        ((shortcutStep^[t] a₀ + 3 ^ shortcutOddCount t a₀ * x) % 2 ^ L)) := by
  obtain ⟨ha₀t, hS⟩ := mem_survivors.1 ha₀
  have hlow : (a₀ + 2 ^ t * x) % 2 ^ t = a₀ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha₀t]
  have hlowj : ∀ j ≤ t, shortcutOddCount j (a₀ + 2 ^ t * x) = shortcutOddCount j a₀ := by
    intro j hj
    rw [← oddCount_mod_of_le (a₀ + 2 ^ t * x) hj, hlow]
  have hhigh : ∀ i ≤ L, shortcutOddCount (t + i) (a₀ + 2 ^ t * x) = shortcutOddCount t a₀ +
      shortcutOddCount i ((shortcutStep^[t] a₀ + 3 ^ shortcutOddCount t a₀ * x) % 2 ^ L) := by
    intro i hi
    rw [shortcutOddCount_add, hlowj t le_rfl, shortcutIterate_add_pow,
      shortcutSlope_eq_three_pow, oddCount_mod_of_le _ hi]
  have hlt : a₀ + 2 ^ t * x < 2 ^ (t + L) := by
    rw [pow_add]
    have h := Nat.mul_le_mul (le_refl (2 ^ t)) (show x + 1 ≤ 2 ^ L from hx)
    nlinarith [h]
  rw [mem_survivors]
  unfold Surv at hS ⊢
  constructor
  · rintro ⟨-, h⟩ i hi
    rw [mem_Icc] at hi
    rw [← hhigh i hi.2]
    exact h (t + i) (mem_Icc.2 ⟨by omega, by omega⟩)
  · intro h
    refine ⟨hlt, fun j hj => ?_⟩
    rw [mem_Icc] at hj
    by_cases hjt : j ≤ t
    · rw [hlowj j hjt]
      exact hS j (mem_Icc.2 ⟨hj.1, hjt⟩)
    · obtain ⟨i, rfl⟩ : ∃ i, j = t + i := ⟨j - t, by omega⟩
      rw [hhigh i (by omega)]
      exact h i (mem_Icc.2 ⟨by omega, by omega⟩)

/-- An affine map `x ↦ (c + u x) mod N` with `u` prime to `N` permutes `range N`, so it
preserves the count of any predicate. -/
theorem card_filter_affine (N c u : ℕ) (hN : 0 < N) (hu : Nat.Coprime N u)
    (G : ℕ → Prop) [DecidablePred G] :
    ((range N).filter (fun x => G ((c + u * x) % N))).card = ((range N).filter G).card := by
  have inj : ∀ x ∈ range N, ∀ x' ∈ range N, (c + u * x) % N = (c + u * x') % N → x = x' := by
    intro x hx x' hx' h
    have h0 : c + u * x ≡ c + u * x' [MOD N] := h
    have h1 := (Nat.ModEq.add_left_cancel' c h0).cancel_left_of_coprime hu
    rw [mem_range] at hx hx'
    have h2 : x % N = x' % N := h1
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at h2
  have surj := surj_on_of_inj_on_of_card_le (s := range N) (t := range N)
    (fun x _ => (c + u * x) % N) (fun x _ => mem_range.2 (Nat.mod_lt _ hN))
    (fun x₁ x₂ h₁ h₂ h => inj x₁ h₁ x₂ h₂ h) le_rfl
  apply card_bij (fun x _ => (c + u * x) % N)
  · intro x hx
    rw [mem_filter] at hx ⊢
    exact ⟨mem_range.2 (Nat.mod_lt _ hN), hx.2⟩
  · intro x₁ h₁ x₂ h₂ h
    exact inj x₁ (mem_filter.1 h₁).1 x₂ (mem_filter.1 h₂).1 h
  · intro y hy
    obtain ⟨x, hx, hxy⟩ := surj y (mem_filter.1 hy).1
    have hxy' : y = (c + u * x) % N := hxy
    refine ⟨x, mem_filter.2 ⟨hx, ?_⟩, hxy'.symm⟩
    show G ((c + u * x) % N)
    rw [← hxy']
    exact (mem_filter.1 hy).2

/-- The one-sided extension count of a surviving prefix depends only on its odd count. -/
theorem oneExt_eq_extCount {t L a₀ : ℕ} (ha₀ : a₀ ∈ survivors t) :
    oneExt t L a₀ = extCount t L (shortcutOddCount t a₀) := by
  unfold oneExt extCount
  rw [filter_congr (fun x hx => survivors_iff ha₀ (mem_range.1 hx))]
  exact card_filter_affine (2 ^ L) (shortcutStep^[t] a₀) (3 ^ shortcutOddCount t a₀)
    (by positivity) (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3))
    (fun y => ∀ i ∈ Icc 1 L, 2 ^ (t + i) < 3 ^ (shortcutOddCount t a₀ + shortcutOddCount i y))

theorem pairExt_le_left (t L ρ β a₀ : ℕ) : pairExt t L ρ β a₀ ≤ oneExt t L a₀ := by
  unfold pairExt oneExt
  apply card_le_card
  intro x hx
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.1⟩

/-- For odd `ρ` the carried high digit `x ↦ (ρ x + q) mod 2^L` is injective, so the pair
count is also bounded by the extension count of `b₀`. -/
theorem pairExt_le_right {t L ρ β : ℕ} (hρ : Odd ρ) (a₀ : ℕ) :
    pairExt t L ρ β a₀ ≤ oneExt t L ((ρ * a₀ + β) % 2 ^ t) := by
  unfold pairExt oneExt
  have h2 : Nat.Coprime 2 ρ := by
    show Nat.gcd 2 ρ = 1
    rw [Nat.gcd_rec, Nat.odd_iff.1 hρ, Nat.gcd_one_left]
  have hcop : Nat.Coprime (2 ^ L) ρ := Nat.Coprime.pow_left L h2
  apply card_le_card_of_injOn (fun x => (ρ * x + (ρ * a₀ + β) / 2 ^ t) % 2 ^ L)
  · intro x hx
    simp only [mem_coe, mem_filter, mem_range] at hx ⊢
    exact ⟨Nat.mod_lt _ (by positivity), hx.2.2⟩
  · intro x hx x' hx' h
    simp only [mem_coe, mem_filter, mem_range] at hx hx'
    have h0 : ρ * x + (ρ * a₀ + β) / 2 ^ t ≡ ρ * x' + (ρ * a₀ + β) / 2 ^ t [MOD 2 ^ L] := h
    have h1 := (Nat.ModEq.add_right_cancel' _ h0).cancel_left_of_coprime hcop
    have h3 : x % 2 ^ L = x' % 2 ^ L := h1
    rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hx'.1] at h3

/-- `W_{t+L} = Σ_{a₀ ∈ A_t} E_{o(a₀)}`. -/
theorem card_survivors_eq_sum (t L : ℕ) :
    (survivors (t + L)).card = ∑ a₀ ∈ survivors t, extCount t L (shortcutOddCount t a₀) := by
  have hJ : overlap (t + L) 1 0 = (survivors (t + L)).card := by
    unfold overlap
    congr 1
    apply filter_true_of_mem
    intro a ha
    rw [one_mul, add_zero, Nat.mod_eq_of_lt (mem_survivors.1 ha).1]
    exact ha
  have hP : prefixPairs t 1 0 = survivors t := by
    unfold prefixPairs
    apply filter_true_of_mem
    intro a ha
    rw [one_mul, add_zero, Nat.mod_eq_of_lt (mem_survivors.1 ha).1]
    exact ha
  rw [← hJ, overlap_eq_sum, hP]
  apply sum_congr rfl
  intro a₀ ha₀
  rw [← oneExt_eq_extCount ha₀]
  have ha₀t := (mem_survivors.1 ha₀).1
  unfold pairExt oneExt
  congr 1
  apply filter_congr
  intro x hx
  simp only [one_mul, add_zero, Nat.mod_eq_of_lt ha₀t, Nat.div_eq_of_lt ha₀t,
    Nat.mod_eq_of_lt (mem_range.1 hx), and_self]

/-- The bootstrap input of n-2903355c8a: for odd `ρ`,
`J_{t+L}(ρ, β) ≤ Σ_{prefix pairs} min(E_{o(a₀)}, E_{o(b₀)})`. -/
theorem overlap_le_sum_min {ρ : ℕ} (hρ : Odd ρ) (t L β : ℕ) :
    overlap (t + L) ρ β ≤ ∑ a₀ ∈ prefixPairs t ρ β,
      min (extCount t L (shortcutOddCount t a₀))
        (extCount t L (shortcutOddCount t ((ρ * a₀ + β) % 2 ^ t))) := by
  rw [overlap_eq_sum]
  apply sum_le_sum
  intro a₀ ha₀
  obtain ⟨h1, h2⟩ := mem_prefixPairs.1 ha₀
  rw [← oneExt_eq_extCount h1, ← oneExt_eq_extCount h2]
  exact le_min (pairExt_le_left t L ρ β a₀) (pairExt_le_right hρ a₀)

/-- The two-sided extension count is not a function of the cell `(o(a₀), o(b₀), q)`:
at `t = 8, L = 4, ρ = 5, β = 4` the prefix pairs of `31` and `47` both lie in the cell
`(6, 7, 0)`, with pair counts `9` and `10`. -/
theorem pairExt_cell_witness :
    (31 ∈ prefixPairs 8 5 4 ∧ 47 ∈ prefixPairs 8 5 4) ∧
    (shortcutOddCount 8 31 = 6 ∧ shortcutOddCount 8 47 = 6) ∧
    (shortcutOddCount 8 ((5 * 31 + 4) % 2 ^ 8) = 7 ∧
      shortcutOddCount 8 ((5 * 47 + 4) % 2 ^ 8) = 7) ∧
    ((5 * 31 + 4) / 2 ^ 8 = 0 ∧ (5 * 47 + 4) / 2 ^ 8 = 0) ∧
    (pairExt 8 4 5 4 31 = 9 ∧ pairExt 8 4 5 4 47 = 10) := by
  simp only [mem_prefixPairs, pairExt, mem_survivors]
  decide

#print axioms CollatzConjecture.SurvivorPairSplit.affine_split
#print axioms CollatzConjecture.SurvivorPairSplit.carry_lt
#print axioms CollatzConjecture.SurvivorPairSplit.mem_survivors_mod
#print axioms CollatzConjecture.SurvivorPairSplit.overlap_eq_sum
#print axioms CollatzConjecture.SurvivorPairSplit.survivors_iff
#print axioms CollatzConjecture.SurvivorPairSplit.card_filter_affine
#print axioms CollatzConjecture.SurvivorPairSplit.oneExt_eq_extCount
#print axioms CollatzConjecture.SurvivorPairSplit.pairExt_le_left
#print axioms CollatzConjecture.SurvivorPairSplit.pairExt_le_right
#print axioms CollatzConjecture.SurvivorPairSplit.card_survivors_eq_sum
#print axioms CollatzConjecture.SurvivorPairSplit.overlap_le_sum_min
#print axioms CollatzConjecture.SurvivorPairSplit.pairExt_cell_witness

end CollatzConjecture.SurvivorPairSplit
