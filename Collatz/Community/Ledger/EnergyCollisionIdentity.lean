import Mathlib

/-!
# Energy–collision identity (rprime-close §4 Lemma 4.1, critic-207 item 1)

Abstract finite form. Let `π : α → β` be a map of finite types whose fibres all have
`m` elements, and let `N : α → ℤ`. Put `M b = Σ_{π x = b} N x` (fibre sum),
`Ñ y = M (π y)` and `Λ = m·N − Ñ`. Then

  `Σ_y Λ(y)² = m²·Σ_y N(y)² − m·Σ_b M(b)²`          (`energy_eq`)

and `Λ(y)² ≤ Σ Λ²` (`lam_sq_le_energy`, `abs_lam_le_sqrt_energy`).

When `N` counts the points of a finset `s` under `R : ι → α`, `Σ N² = Coll(R)` and
`Σ M² = Coll(π ∘ R)` count ordered collision pairs (`sum_sq_count`, `fibreSum_count`),
so `E = m²·Coll(R) − m·Coll(π∘R)` (`energy_count`). If `π ∘ R` is injective on `s`,
`E = (m² − m)·#s` (`energy_count_of_injOn`).

The ZMod specialisation: `ZMod n → ZMod d` (`d ∣ n`) has fibres of size `n / d`
(`card_fibre_castHom`), hence for `ZMod (3^(k+1)) → ZMod (3^k)`:
`E = 9·Coll_{k+1} − 3·Coll_k` (`energy_zmod_three`, `energy_zmod_three_count`), and
`E = 6·#s` when the points are distinct mod `3^k` (`energy_zmod_three_of_injOn`;
this is the e = 1 case `E = 6k` once the distinctness of the `R^{(j)}` is known; that
distinctness is not formalised here).
-/

namespace CollatzConjecture.EnergyCollisionIdentity

open Finset

set_option linter.unusedSectionVars false

variable {α β ι : Type*} [Fintype α] [Fintype β] [DecidableEq β]

/-- Fibre sum `M b = Σ_{π x = b} N x`. -/
def fibreSum (π : α → β) (N : α → ℤ) (b : β) : ℤ :=
  ∑ x ∈ univ.filter (fun x => π x = b), N x

/-- `Λ y = m·N y − Ñ y` with `Ñ y = M (π y)`. -/
def lam (m : ℤ) (π : α → β) (N : α → ℤ) (y : α) : ℤ :=
  m * N y - fibreSum π N (π y)

/-- `E = Σ_y Λ(y)²`. -/
def energy (m : ℤ) (π : α → β) (N : α → ℤ) : ℤ :=
  ∑ y, lam m π N y ^ 2

/-- Pulling a function of `π y` out of a sum, fibre by fibre. -/
lemma sum_comp_mul (π : α → β) (g : β → ℤ) (h : α → ℤ) :
    ∑ y, g (π y) * h y = ∑ b, g b * fibreSum π h b := by
  rw [← Finset.sum_fiberwise univ π (fun y => g (π y) * h y)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [fibreSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [(Finset.mem_filter.1 hy).2]

/-- **Energy identity.** `Σ Λ² = m²·Σ N² − m·Σ_b M(b)²` when every fibre has `m` points. -/
theorem energy_eq (m : ℕ) (π : α → β) (N : α → ℤ)
    (hπ : ∀ b, (univ.filter (fun x => π x = b)).card = m) :
    energy m π N = (m : ℤ) ^ 2 * ∑ y, N y ^ 2 - m * ∑ b, fibreSum π N b ^ 2 := by
  have h1 : ∑ y, fibreSum π N (π y) * N y = ∑ b, fibreSum π N b ^ 2 := by
    rw [sum_comp_mul π (fibreSum π N) N]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 : ∑ y, fibreSum π N (π y) ^ 2 = m * ∑ b, fibreSum π N b ^ 2 := by
    have := sum_comp_mul π (fun b => fibreSum π N b ^ 2) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [fibreSum, hπ b, mul_comm]
  have expand : energy m π N = (m : ℤ) ^ 2 * ∑ y, N y ^ 2
      - 2 * m * ∑ y, fibreSum π N (π y) * N y + ∑ y, fibreSum π N (π y) ^ 2 := by
    simp only [energy, lam, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [expand, h1, h2]; ring

/-- `Λ(y)² ≤ E`. -/
theorem lam_sq_le_energy (m : ℤ) (π : α → β) (N : α → ℤ) (y : α) :
    lam m π N y ^ 2 ≤ energy m π N :=
  Finset.single_le_sum (f := fun y => lam m π N y ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ y)

/-- `|Λ(y)| ≤ √E` (so `sup |Λ| ≤ √E`). -/
theorem abs_lam_le_sqrt_energy (m : ℤ) (π : α → β) (N : α → ℤ) (y : α) :
    |(lam m π N y : ℝ)| ≤ Real.sqrt (energy m π N) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  exact_mod_cast lam_sq_le_energy m π N y

/-! ### Counting form: `N` counts points, `Σ N²` counts collision pairs -/

section Count

variable [DecidableEq α]

/-- `N y = #{i ∈ s | R i = y}`. -/
def count (s : Finset ι) (R : ι → α) (y : α) : ℤ := ((s.filter (fun i => R i = y)).card : ℤ)

/-- `Coll(R) = #{(i, j) ∈ s × s | R i = R j}`, ordered pairs. -/
def coll {γ : Type*} [DecidableEq γ] (s : Finset ι) (R : ι → γ) : ℕ :=
  ((s ×ˢ s).filter (fun p => R p.1 = R p.2)).card

lemma count_eq_sum (s : Finset ι) (R : ι → α) (y : α) :
    count s R y = ∑ i ∈ s, if R i = y then (1 : ℤ) else 0 := by
  rw [count, Finset.sum_boole]

lemma coll_eq_sum {γ : Type*} [DecidableEq γ] (s : Finset ι) (R : ι → γ) :
    (coll s R : ℤ) = ∑ i ∈ s, ∑ j ∈ s, if R i = R j then (1 : ℤ) else 0 := by
  rw [coll, ← Finset.sum_product' (f := fun i j => if R i = R j then (1 : ℤ) else 0),
    Finset.sum_boole]

/-- `Σ_y N(y)² = Coll(R)`. -/
theorem sum_sq_count (s : Finset ι) (R : ι → α) :
    ∑ y, count s R y ^ 2 = coll s R := by
  rw [coll_eq_sum]
  simp only [count_eq_sum, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [eq_comm]

/-- The fibre sum of a count is the count of `π ∘ R`. -/
theorem fibreSum_count (π : α → β) (s : Finset ι) (R : ι → α) (b : β) :
    fibreSum π (count s R) b = ((s.filter (fun i => π (R i) = b)).card : ℤ) := by
  simp only [fibreSum, count_eq_sum]
  rw [Finset.sum_comm, ← Finset.sum_boole]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem sum_sq_fibreSum_count (π : α → β) (s : Finset ι) (R : ι → α) :
    ∑ b, fibreSum π (count s R) b ^ 2 = coll s (fun i => π (R i)) := by
  simp only [fibreSum_count]
  exact sum_sq_count (α := β) s (fun i => π (R i))

/-- **Collision form.** `E = m²·Coll(R) − m·Coll(π ∘ R)`. -/
theorem energy_count (m : ℕ) (π : α → β) (s : Finset ι) (R : ι → α)
    (hπ : ∀ b, (univ.filter (fun x => π x = b)).card = m) :
    energy m π (count s R) = (m : ℤ) ^ 2 * coll s R - m * coll s (fun i => π (R i)) := by
  rw [energy_eq m π _ hπ, sum_sq_count, sum_sq_fibreSum_count]

lemma coll_of_injOn {γ : Type*} [DecidableEq γ] (s : Finset ι) (R : ι → γ)
    (h : Set.InjOn R s) : coll s R = s.card := by
  rw [coll]
  symm
  refine Finset.card_bij (fun i _ => (i, i)) ?_ ?_ ?_
  · intro i hi
    simp [hi]
  · intro i _ j _ hij
    exact (Prod.mk.inj hij).1
  · rintro ⟨i, j⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hi, hj⟩, hR⟩ := hp
    exact ⟨i, hi, by rw [h hi hj hR]⟩

/-- If `π ∘ R` is injective on `s` (all points distinct at the coarse level),
`E = (m² − m)·#s`. -/
theorem energy_count_of_injOn (m : ℕ) (π : α → β) (s : Finset ι) (R : ι → α)
    (hπ : ∀ b, (univ.filter (fun x => π x = b)).card = m)
    (hinj : Set.InjOn (fun i => π (R i)) s) :
    energy m π (count s R) = ((m : ℤ) ^ 2 - m) * s.card := by
  have hR : Set.InjOn R s := fun i hi j hj h => hinj hi hj (by simp [h])
  rw [energy_count m π s R hπ, coll_of_injOn s R hR, coll_of_injOn s _ hinj]
  ring

end Count

/-! ### ZMod specialisation -/

/-- Fibres of the reduction `ZMod n → ZMod d` (`d ∣ n`, `n ≠ 0`) all have `n / d` points. -/
theorem card_fibre_castHom {n d : ℕ} [NeZero n] (hd : d ∣ n) (b : ZMod d) :
    (univ.filter (fun x : ZMod n => ZMod.castHom hd (ZMod d) x = b)).card = n / d := by
  have : NeZero d := ⟨fun h => by subst h; exact NeZero.ne n (Nat.eq_zero_of_zero_dvd hd)⟩
  set f := ZMod.castHom hd (ZMod d)
  -- every fibre is a translate of the zero fibre
  have hfib : ∀ c : ZMod d, (univ.filter (fun x : ZMod n => f x = c)).card
      = (univ.filter (fun x : ZMod n => f x = 0)).card := by
    intro c
    obtain ⟨a, ha⟩ := ZMod.ringHom_surjective f c
    refine Finset.card_bij (fun x _ => x - a) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [map_sub, hx, ha, sub_self]
    · intro x _ y _ h; simpa using h
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact ⟨y + a, by simp [map_add, hy, ha], by simp⟩
  have htot : n = d * (univ.filter (fun x : ZMod n => f x = 0)).card := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod n)))
      (t := (univ : Finset (ZMod d))) (f := f) (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, ZMod.card] at this
    refine this.trans ?_
    rw [Finset.sum_congr rfl (fun c _ => hfib c), Finset.sum_const, Finset.card_univ,
      ZMod.card, smul_eq_mul]
  rw [hfib b]
  exact Nat.eq_div_of_mul_eq_right (NeZero.ne d) htot.symm

theorem card_fibre_three (k : ℕ) (b : ZMod (3 ^ k)) :
    (univ.filter (fun x : ZMod (3 ^ (k + 1)) =>
      ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) x = b)).card = 3 := by
  rw [card_fibre_castHom, pow_succ, Nat.mul_div_cancel_left _ (by positivity)]

/-- `π_k : ZMod (3^(k+1)) → ZMod (3^k)`. -/
abbrev red (k : ℕ) : ZMod (3 ^ (k + 1)) → ZMod (3 ^ k) :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))

/-- **Lemma 4.1, level `k+1`.** For any `N : ZMod (3^(k+1)) → ℤ`,
`Σ_y (3N − Ñ)² = 9·Σ_y N² − 3·Σ_{ȳ mod 3^k} (Σ_{y ↦ ȳ} N)²`. -/
theorem energy_zmod_three (k : ℕ) (N : ZMod (3 ^ (k + 1)) → ℤ) :
    energy 3 (red k) N = 9 * ∑ y, N y ^ 2 - 3 * ∑ b, fibreSum (red k) N b ^ 2 := by
  have := energy_eq 3 (red k) N (card_fibre_three k)
  norm_num at this
  exact this

/-- `E = 9·Coll_{k+1} − 3·Coll_k` for the counting function of `R : ι → ZMod (3^(k+1))` on `s`. -/
theorem energy_zmod_three_count (k : ℕ) (s : Finset ι) (R : ι → ZMod (3 ^ (k + 1))) :
    energy 3 (red k) (count s R) = 9 * coll s R - 3 * coll s (fun i => red k (R i)) := by
  have := energy_count 3 (red k) s R (card_fibre_three k)
  norm_num at this
  exact this

/-- `E = 6·#s` when the points `R i` (`i ∈ s`) are distinct mod `3^k`
(the e = 1 case `E = 6k` given distinctness of the `R^{(j)}`). -/
theorem energy_zmod_three_of_injOn (k : ℕ) (s : Finset ι) (R : ι → ZMod (3 ^ (k + 1)))
    (hinj : Set.InjOn (fun i => red k (R i)) s) :
    energy 3 (red k) (count s R) = 6 * s.card := by
  have := energy_count_of_injOn 3 (red k) s R (card_fibre_three k) hinj
  norm_num at this
  exact this

/-- `|Λ(y)| ≤ √E` at level `k+1`. -/
theorem abs_lam_le_sqrt_energy_zmod (k : ℕ) (N : ZMod (3 ^ (k + 1)) → ℤ) (y : ZMod (3 ^ (k + 1))) :
    |(lam 3 (red k) N y : ℝ)| ≤ Real.sqrt (energy 3 (red k) N) :=
  abs_lam_le_sqrt_energy 3 (red k) N y

end CollatzConjecture.EnergyCollisionIdentity
