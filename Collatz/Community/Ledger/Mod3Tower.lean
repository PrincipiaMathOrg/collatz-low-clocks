import Mathlib

/-!
# Mod-3^r ideal Collatz backward transfer operator and exact telescoping at 4

Self-contained formalization of two exact results from the reciprocal-deficit-at-4
approach to the 64-step Collatz target (`SelectedScoreAtFour`):

1. **Exact spectrum of the ideal mod-3^r operator `MT r` (for all `r ≥ 1`).**
   Every eigenvalue `μ ∈ ℂ` of the adjoint transfer operator `MT r` on `ZMod (3 ^ r) → ℂ`
   satisfies `μ = 1 ∨ ‖μ‖ = 1 / 2`.
   Moreover, any fixed vector `v` vanishes identically on multiples of `3`, and any
   nonnegative family with `fiberSumReal (r + 1) v_{r+1} (-1) = 3 * v_r (-1)` satisfies
   `v_{r+1} (-1) ≥ (3 / 2) * v_r (-1)` (no argmax assumption; the fiber-sum compatibility
   `fiberSumReal = 3 * v_r` at `-1` is a hypothesis, not derived here).

2. **Exact two-branch reciprocal recurrence and mod-9 telescoping identity.**
   For any finite set `S` of positive integers, setting
   `preimageStep S = S.image (2 * ·) ∪ (S.filter (· % 3 = 2)).image (fun y => (2 * y - 1) / 3)`,
   we verify `preimageStep` captures the exact `shortcut`-preimages, and prove:
   - `H_step_eq`: `H (preimageStep S) - H S = (3/2) * (H (S.filter (· % 3 = 2)) - (1/3) * H S) + ∑_{y ∈ S, y%3=2} 3/(2y(2y-1))`
   - `Phi1_step_eq`: `Phi1 (preimageStep S) - Phi1 S = (3/2) * (H (S.filter (· % 9 = 8)) - H (S.filter (· % 9 = 5))) + ∑_{y ∈ S, y%9=2} 3/(2y(2y-1)) + ∑_{y ∈ S, y%9=8} 6/(2y(2y-1))`.

Note: This file makes no claim about either open Collatz step.
-/

namespace CollatzConjecture.Mod3Tower

open Finset

/-! ## Part 1: Exact spectrum of the ideal mod-3^r operator -/

/-- Fiber summation from `ZMod (3 ^ (r + 1))` down to `ZMod (3 ^ r)`. -/
def fiberSum (r : ℕ) (g : ZMod (3 ^ (r + 1)) → ℂ) (c : ZMod (3 ^ r)) : ℂ :=
  ∑ t : Fin 3, g ((c.val + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1)))

/-- Adjoint of the ideal mod-`3^r` Collatz backward transfer operator (`M_r^T`).
    For `r ≥ 1`, `a ↦ (1/2) g(2a) + [a ≡ 2 (3)] (1/2) ∑_{t<3} g((2a-1)/3 + t·3^(r-1))`. -/
noncomputable def MT : ∀ (r : ℕ), (ZMod (3 ^ r) → ℂ) → (ZMod (3 ^ r) → ℂ)
  | 0, g => g
  | r + 1, g => fun a =>
      (1 / 2 : ℂ) * g (2 * a) +
        if a.val % 3 = 2 then
          (1 / 2 : ℂ) * ∑ t : Fin 3,
            g ((((2 * a.val - 1) / 3 + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1))))
        else 0

private lemma zmod_val_natCast_pow3 (r x : ℕ) :
    ((x : ZMod (3 ^ r)).val) = x % 3 ^ r :=
  ZMod.val_natCast (3 ^ r) x

private lemma lift_val (r : ℕ) (c : ZMod (3 ^ r)) (t : Fin 3) :
    (((c.val + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1))).val) = c.val + t.val * 3 ^ r := by
  have : NeZero (3 ^ r) := ⟨by positivity⟩
  have : NeZero (3 ^ (r + 1)) := ⟨by positivity⟩
  have hlt : c.val + t.val * 3 ^ r < 3 ^ (r + 1) := by
    have hc : c.val < 3 ^ r := c.val_lt
    have ht : t.val < 3 := t.isLt
    have hp : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ]; ring
    nlinarith
  exact ZMod.val_natCast_of_lt hlt

private lemma sum_fin3_shift {α : Type*} [AddCommMonoid α] (q : ℕ) (f : Fin 3 → α) :
    ∑ t : Fin 3, f ⟨(t.val + q) % 3, Nat.mod_lt _ (by norm_num)⟩ = ∑ t : Fin 3, f t := by
  have hq : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  rcases hq with h | h | h
  · have e0 : (⟨(0 + q) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 :=
      Fin.ext (by dsimp only; change (0 + q) % 3 = 0; omega)
    have e1 : (⟨(1 + q) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 1 :=
      Fin.ext (by dsimp only; change (1 + q) % 3 = 1; omega)
    have e2 : (⟨(2 + q) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 :=
      Fin.ext (by dsimp only; change (2 + q) % 3 = 2; omega)
    rw [e0, e1, e2]
  · have e0 : (⟨(0 + q) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 1 :=
      Fin.ext (by dsimp only; change (0 + q) % 3 = 1; omega)
    have e1 : (⟨(1 + q) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 :=
      Fin.ext (by dsimp only; change (1 + q) % 3 = 2; omega)
    have e2 : (⟨(2 + q) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 :=
      Fin.ext (by dsimp only; change (2 + q) % 3 = 0; omega)
    rw [e0, e1, e2]; ac_rfl
  · have e0 : (⟨(0 + q) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 :=
      Fin.ext (by dsimp only; change (0 + q) % 3 = 2; omega)
    have e1 : (⟨(1 + q) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 :=
      Fin.ext (by dsimp only; change (1 + q) % 3 = 0; omega)
    have e2 : (⟨(2 + q) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 1 :=
      Fin.ext (by dsimp only; change (2 + q) % 3 = 1; omega)
    rw [e0, e1, e2]; ac_rfl

private lemma sum_fin3_mul2 {α : Type*} [AddCommMonoid α] (f : Fin 3 → α) :
    ∑ t : Fin 3, f ⟨(2 * t.val) % 3, Nat.mod_lt _ (by norm_num)⟩ = ∑ t : Fin 3, f t := by
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  have e0 : (⟨(2 * 0) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 0 := Fin.ext (by decide)
  have e1 : (⟨(2 * 1) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 2 := Fin.ext (by decide)
  have e2 : (⟨(2 * 2) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = 1 := Fin.ext (by decide)
  rw [e0, e1, e2]; ac_rfl

private lemma zmod_add_mul_pow_succ (r a b : ℕ) :
    ((a + b * 3 ^ (r + 1) : ℕ) : ZMod (3 ^ (r + 1))) = (a : ZMod (3 ^ (r + 1))) := by
  rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]

/-- Helper: `fiberSum` is invariant under shifting by multiples of `3^r`. -/
private lemma fiberSum_mod (r : ℕ) (g : ZMod (3 ^ (r + 1)) → ℂ) (x : ℕ) :
    fiberSum r g (x : ZMod (3 ^ r)) =
      ∑ t : Fin 3, g ((x + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1))) := by
  unfold fiberSum
  rw [zmod_val_natCast_pow3]
  have hq : x = x % 3 ^ r + (x / 3 ^ r) * 3 ^ r := by
    have := Nat.div_add_mod x (3 ^ r)
    nlinarith
  have hshift : ∀ t : Fin 3,
      g ((x + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1))) =
      g ((x % 3 ^ r + ((t.val + x / 3 ^ r) % 3) * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1))) := by
    intro t
    congr 1
    have hdiv : t.val + x / 3 ^ r = (t.val + x / 3 ^ r) % 3 + 3 * ((t.val + x / 3 ^ r) / 3) := by
      have := Nat.div_add_mod (t.val + x / 3 ^ r) 3
      omega
    have hnat : x + t.val * 3 ^ r =
        (x % 3 ^ r + ((t.val + x / 3 ^ r) % 3) * 3 ^ r) +
        ((t.val + x / 3 ^ r) / 3) * 3 ^ (r + 1) := by
      have hp : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ]; ring
      rw [hp]
      calc x + t.val * 3 ^ r
          = (x % 3 ^ r + (x / 3 ^ r) * 3 ^ r) + t.val * 3 ^ r := by
              exact congrArg (· + t.val * 3 ^ r) hq
        _ = x % 3 ^ r + (t.val + x / 3 ^ r) * 3 ^ r := by ring
        _ = x % 3 ^ r + ((t.val + x / 3 ^ r) % 3 + 3 * ((t.val + x / 3 ^ r) / 3)) * 3 ^ r := by
              rw [← hdiv]
        _ = (x % 3 ^ r + ((t.val + x / 3 ^ r) % 3) * 3 ^ r) +
            ((t.val + x / 3 ^ r) / 3) * (3 * 3 ^ r) := by ring
    rw [hnat, zmod_add_mul_pow_succ]
  simp_rw [hshift]
  exact (sum_fin3_shift (x / 3 ^ r) (fun u : Fin 3 =>
    g ((x % 3 ^ r + u.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1))))).symm

/-- Helper: `fiberSum r g (2 * c)` equals `∑ t, g (2 * (c.val + t * 3^r))`. -/
private lemma fiberSum_two_mul (r : ℕ) (g : ZMod (3 ^ (r + 1)) → ℂ) (c : ZMod (3 ^ r)) :
    ∑ t : Fin 3, g (2 * ((c.val + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1)))) =
      fiberSum r g (2 * c) := by
  have h2c : (2 * c : ZMod (3 ^ r)) = ((2 * c.val : ℕ) : ZMod (3 ^ r)) := by
    push_cast; simp
  rw [h2c, fiberSum_mod]
  have hterm : ∀ t : Fin 3,
      g (2 * ((c.val + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1)))) =
      g ((2 * c.val + ((2 * t.val) % 3) * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1))) := by
    intro t
    congr 1
    have hdiv : 2 * t.val = (2 * t.val) % 3 + 3 * ((2 * t.val) / 3) := by
      have := Nat.div_add_mod (2 * t.val) 3
      omega
    have hnat : 2 * (c.val + t.val * 3 ^ r) =
        (2 * c.val + ((2 * t.val) % 3) * 3 ^ r) + ((2 * t.val) / 3) * 3 ^ (r + 1) := by
      have hp : 3 ^ (r + 1) = 3 * 3 ^ r := by rw [pow_succ]; ring
      rw [hp]
      calc 2 * (c.val + t.val * 3 ^ r)
          = 2 * c.val + (2 * t.val) * 3 ^ r := by ring
        _ = 2 * c.val + ((2 * t.val) % 3 + 3 * ((2 * t.val) / 3)) * 3 ^ r := by
              rw [← hdiv]
        _ = (2 * c.val + ((2 * t.val) % 3) * 3 ^ r) +
              ((2 * t.val) / 3) * (3 * 3 ^ r) := by ring
    have hl : (2 : ZMod (3 ^ (r + 1))) * ((c.val + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1))) =
        ((2 * (c.val + t.val * 3 ^ r) : ℕ) : ZMod (3 ^ (r + 1))) := by push_cast; ring
    rw [hl, hnat, zmod_add_mul_pow_succ]
  simp_rw [hterm]
  exact sum_fin3_mul2 (fun u : Fin 3 =>
    g ((2 * c.val + u.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1))))

/-- Lemma 1a: on the zero-fiber-sum subspace `V_{r+1}`, `MT (r+1)` acts as `(1/2) g(2a)`. -/
theorem MT_on_zeroFiber (r : ℕ) (g : ZMod (3 ^ (r + 1)) → ℂ)
    (hg : ∀ c : ZMod (3 ^ r), fiberSum r g c = 0) (a : ZMod (3 ^ (r + 1))) :
    MT (r + 1) g a = (1 / 2 : ℂ) * g (2 * a) := by
  simp only [MT]
  split_ifs with h
  · have hsum : ∑ t : Fin 3,
        g ((((2 * a.val - 1) / 3 + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1)))) = 0 := by
      rw [← fiberSum_mod, hg]
    rw [hsum, mul_zero, add_zero]
  · simp

/-- Lemma 1b: the zero-fiber-sum subspace `V_{r+1}` is invariant under `MT (r+1)`. -/
theorem MT_preserves_zeroFiber (r : ℕ) (g : ZMod (3 ^ (r + 1)) → ℂ)
    (hg : ∀ c : ZMod (3 ^ r), fiberSum r g c = 0) (c : ZMod (3 ^ r)) :
    fiberSum r (MT (r + 1) g) c = 0 := by
  unfold fiberSum
  simp_rw [MT_on_zeroFiber r g hg]
  rw [← Finset.mul_sum, fiberSum_two_mul, hg, mul_zero]

private lemma isUnit_two_zmod_pow_three (n : ℕ) : IsUnit (2 : ZMod (3 ^ n)) := by
  change IsUnit ((2 : ℕ) : ZMod (3 ^ n))
  rw [ZMod.isUnit_iff_coprime]
  exact Nat.Coprime.pow_right n (by decide : Nat.Coprime 2 3)

private lemma two_pow_orderOf (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ (2 : ZMod (3 ^ n)) ^ m = 1 := by
  let u : (ZMod (3 ^ n))ˣ := (isUnit_two_zmod_pow_three n).unit
  refine ⟨orderOf u, orderOf_pos u, ?_⟩
  have h1 : u ^ orderOf u = 1 := pow_orderOf_eq_one u
  have h2 : ((u : ZMod (3 ^ n)) ^ orderOf u) = ((1 : (ZMod (3 ^ n))ˣ) : ZMod (3 ^ n)) := by
    rw [← Units.val_pow_eq_pow_val, h1]
  simpa [u] using h2

/-- Lemma 1c: every eigenvalue of `MT (r+1)` on `V_{r+1}` has modulus exactly `1/2`. -/
theorem norm_eigenvalue_zeroFiber (r : ℕ) (g : ZMod (3 ^ (r + 1)) → ℂ) (μ : ℂ)
    (hg : ∀ c : ZMod (3 ^ r), fiberSum r g c = 0)
    (heig : ∀ a, MT (r + 1) g a = μ * g a)
    (hne : ∃ a, g a ≠ 0) :
    ‖μ‖ = 1 / 2 := by
  obtain ⟨a₀, ha₀⟩ := hne
  have hiter : ∀ k : ℕ, ∀ a, μ ^ k * g a = (1 / 2 : ℂ) ^ k * g (2 ^ k * a) := by
    intro k
    induction k with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      calc μ ^ (k + 1) * g a
          = μ ^ k * (μ * g a) := by ring
        _ = μ ^ k * MT (r + 1) g a := by rw [heig]
        _ = μ ^ k * ((1 / 2 : ℂ) * g (2 * a)) := by rw [MT_on_zeroFiber r g hg]
        _ = (1 / 2 : ℂ) * (μ ^ k * g (2 * a)) := by ring
        _ = (1 / 2 : ℂ) * ((1 / 2 : ℂ) ^ k * g (2 ^ k * (2 * a))) := by rw [ih]
        _ = (1 / 2 : ℂ) ^ (k + 1) * g (2 ^ (k + 1) * a) := by
            rw [pow_succ (1 / 2 : ℂ), pow_succ (2 : ZMod (3 ^ (r + 1)))]
            ring_nf
  obtain ⟨m, hm_pos, hm_pow⟩ := two_pow_orderOf (r + 1)
  have hpow := hiter m a₀
  rw [hm_pow, one_mul] at hpow
  have hμ_pow : μ ^ m = (1 / 2 : ℂ) ^ m := mul_right_cancel₀ ha₀ hpow
  have hnorm_pow : ‖μ‖ ^ m = (1 / 2 : ℝ) ^ m := by
    have := congrArg norm hμ_pow
    simpa [norm_pow] using this
  exact (pow_left_inj₀ (norm_nonneg μ) (by norm_num : (0 : ℝ) ≤ 1 / 2) hm_pos.ne').mp hnorm_pow

private lemma nat_pow3_succ (r : ℕ) : 3 ^ (r + 1) = 3 * 3 ^ r := by
  rw [pow_succ]; ring

private lemma add_mul_pow3_mod3 (n t r : ℕ) : (n + t * 3 ^ (r + 1)) % 3 = n % 3 := by
  have hp : 3 ^ (r + 1) = 3 * 3 ^ r := nat_pow3_succ r
  have heq : n + t * 3 ^ (r + 1) = n + (t * 3 ^ r) * 3 := by rw [hp]; ring
  rw [heq, Nat.add_mul_mod_self_right]

private lemma odd_preimage_shift_pow3 (n t r : ℕ) (hn : n % 3 = 2) :
    (2 * (n + t * 3 ^ (r + 1)) - 1) / 3 = (2 * n - 1) / 3 + 2 * t * 3 ^ r := by
  have hp : 3 ^ (r + 1) = 3 * 3 ^ r := nat_pow3_succ r
  have h1 : 2 * (n + t * 3 ^ (r + 1)) - 1 = (2 * n - 1) + (2 * t * 3 ^ r) * 3 := by
    have h2 : 2 * (n + t * 3 ^ (r + 1)) = 2 * n + (2 * t * 3 ^ r) * 3 := by rw [hp]; ring
    omega
  rw [h1, Nat.add_mul_div_right _ _ (by norm_num : 0 < 3)]

private lemma lift_rearrange (base t s r : ℕ) :
    base + 2 * t * 3 ^ r + s * 3 ^ (r + 1) =
      (base + ((2 * t) % 3) * 3 ^ r + ((s + 2 * t / 3) % 3) * 3 ^ (r + 1)) +
      ((s + 2 * t / 3) / 3) * 3 ^ (r + 2) := by
  have hdiv : 2 * t = (2 * t) % 3 + 3 * (2 * t / 3) := by
    have := Nat.div_add_mod (2 * t) 3; omega
  have hsdiv : s + 2 * t / 3 = (s + 2 * t / 3) % 3 + 3 * ((s + 2 * t / 3) / 3) := by
    have := Nat.div_add_mod (s + 2 * t / 3) 3; omega
  have hp1 : 3 ^ (r + 1) = 3 * 3 ^ r := nat_pow3_succ r
  have hp2 : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := nat_pow3_succ (r + 1)
  calc base + 2 * t * 3 ^ r + s * 3 ^ (r + 1)
      = base + ((2 * t) % 3 + 3 * (2 * t / 3)) * 3 ^ r + s * 3 ^ (r + 1) := by rw [← hdiv]
    _ = base + ((2 * t) % 3) * 3 ^ r + (s + 2 * t / 3) * 3 ^ (r + 1) := by rw [hp1]; ring
    _ = base + ((2 * t) % 3) * 3 ^ r +
          ((s + 2 * t / 3) % 3 + 3 * ((s + 2 * t / 3) / 3)) * 3 ^ (r + 1) := by rw [← hsdiv]
    _ = (base + ((2 * t) % 3) * 3 ^ r + ((s + 2 * t / 3) % 3) * 3 ^ (r + 1)) +
          ((s + 2 * t / 3) / 3) * 3 ^ (r + 2) := by rw [hp2]; ring

/-- Lemma 2: fiber summation commutes with `MT` (`π ∘ MT_{r+2} = MT_{r+1} ∘ π`). -/
theorem fiberSum_MT (r : ℕ) (g : ZMod (3 ^ (r + 2)) → ℂ) (c : ZMod (3 ^ (r + 1))) :
    fiberSum (r + 1) (MT (r + 2) g) c = MT (r + 1) (fiberSum (r + 1) g) c := by
  unfold fiberSum
  simp only [MT, lift_val]
  have hmod3 : ∀ t : Fin 3, (c.val + t.val * 3 ^ (r + 1)) % 3 = c.val % 3 := fun t =>
    add_mul_pow3_mod3 c.val t.val r
  simp_rw [hmod3]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, fiberSum_two_mul]
  congr 1
  split_ifs with hc
  · rw [← Finset.mul_sum]
    congr 1
    have hdiv_step : ∀ t : Fin 3,
        (2 * (c.val + t.val * 3 ^ (r + 1)) - 1) / 3 =
          (2 * c.val - 1) / 3 + 2 * t.val * 3 ^ r := fun t =>
      odd_preimage_shift_pow3 c.val t.val r hc
    simp_rw [hdiv_step]
    have hinner : ∀ t : Fin 3,
        ∑ s : Fin 3, g ((((2 * c.val - 1) / 3 + 2 * t.val * 3 ^ r + s.val * 3 ^ (r + 1) : ℕ) :
            ZMod (3 ^ (r + 2)))) =
        ∑ s : Fin 3, g ((((2 * c.val - 1) / 3 + ((2 * t.val) % 3) * 3 ^ r + s.val * 3 ^ (r + 1) : ℕ) :
            ZMod (3 ^ (r + 2)))) := by
      intro t
      have hterm : ∀ s : Fin 3,
          g ((((2 * c.val - 1) / 3 + 2 * t.val * 3 ^ r + s.val * 3 ^ (r + 1) : ℕ) :
              ZMod (3 ^ (r + 2)))) =
          g ((((2 * c.val - 1) / 3 + ((2 * t.val) % 3) * 3 ^ r +
              ((s.val + 2 * t.val / 3) % 3) * 3 ^ (r + 1) : ℕ) : ZMod (3 ^ (r + 2)))) := by
        intro s
        congr 1
        rw [lift_rearrange ((2 * c.val - 1) / 3) t.val s.val r, zmod_add_mul_pow_succ]
      simp_rw [hterm]
      exact sum_fin3_shift (2 * t.val / 3) (fun s' : Fin 3 =>
        g ((((2 * c.val - 1) / 3 + ((2 * t.val) % 3) * 3 ^ r + s'.val * 3 ^ (r + 1) : ℕ) :
            ZMod (3 ^ (r + 2)))))
    simp_rw [hinner]
    rw [sum_fin3_mul2 (fun u : Fin 3 =>
      ∑ s : Fin 3, g ((((2 * c.val - 1) / 3 + u.val * 3 ^ r + s.val * 3 ^ (r + 1) : ℕ) :
          ZMod (3 ^ (r + 2)))))]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact (fiberSum_mod (r + 1) g ((2 * c.val - 1) / 3 + u.val * 3 ^ r)).symm
  · simp

/-- Base case `r = 1`: eigenvalues of `MT 1` are `1`, `1/2`, `-1/2`. -/
theorem spectrum_MT_one (g : ZMod (3 ^ 1) → ℂ) (μ : ℂ)
    (heig : ∀ a, MT 1 g a = μ * g a)
    (hne : ∃ a, g a ≠ 0) :
    μ = 1 ∨ ‖μ‖ = 1 / 2 := by
  have h0 := heig 0
  have h1 := heig 1
  have h2 := heig 2
  have hv0 : (0 : ZMod 3).val = 0 := rfl
  have hv1 : (1 : ZMod 3).val = 1 := rfl
  have hv2 : (2 : ZMod 3).val = 2 := rfl
  have h30 : (3 : ZMod 3) = 0 := rfl
  have h22 : (2 * (2 : ZMod 3)) = 1 := rfl
  simp only [MT, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  have e0 : (1 / 2 : ℂ) * g 0 = μ * g 0 := by simpa [hv0] using h0
  have e1 : (1 / 2 : ℂ) * g 2 = μ * g 1 := by simpa [hv1] using h1
  have e2 : (1 / 2 : ℂ) * g 1 + (1 / 2 : ℂ) * (g 1 + g 2 + g 0) = μ * g 2 := by
    have := h2
    simp [hv2, h22, h30] at this
    simpa [one_div, add_assoc] using this
  by_cases hg0 : g 0 ≠ 0
  · right
    have hμ : μ = 1 / 2 := by
      have : (μ - 1 / 2) * g 0 = 0 := by linear_combination -e0
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hg0)
    rw [hμ]; norm_num
  · push Not at hg0
    rw [hg0, add_zero] at e2
    by_cases hg1 : g 1 = 0
    · exfalso
      have hg2 : g 2 = 0 := by
        rw [hg1, mul_zero] at e1
        exact (mul_eq_zero.mp e1).resolve_left (by norm_num)
      obtain ⟨a, ha⟩ := hne
      fin_cases a <;> contradiction
    · have hfac : (μ - 1) * (2 * μ + 1) * g 1 = 0 := by
        linear_combination -e2 + (1 - 2 * μ) * e1
      have hroot : (μ - 1) * (2 * μ + 1) = 0 := (mul_eq_zero.mp hfac).resolve_right hg1
      rcases mul_eq_zero.mp hroot with h | h
      · left; exact sub_eq_zero.mp h
      · right
        have hμ : μ = -1 / 2 := by linear_combination h / 2
        rw [hμ]; norm_num

/-- **Main Theorem (Exact spectrum of `M_r` for all `r ≥ 1`).**
    Every eigenvalue `μ ∈ ℂ` of `MT r` satisfies `μ = 1 ∨ ‖μ‖ = 1 / 2`. -/
theorem spectrum_MT : ∀ (r : ℕ) (g : ZMod (3 ^ (r + 1)) → ℂ) (μ : ℂ),
    (∀ a, MT (r + 1) g a = μ * g a) →
    (∃ a, g a ≠ 0) →
    μ = 1 ∨ ‖μ‖ = 1 / 2
  | 0, g, μ, heig, hne => spectrum_MT_one g μ heig hne
  | r + 1, g, μ, heig, hne => by
    by_cases hfib : ∀ c : ZMod (3 ^ (r + 1)), fiberSum (r + 1) g c = 0
    · right; exact norm_eigenvalue_zeroFiber (r + 1) g μ hfib heig hne
    · push Not at hfib
      have hπ_eig : ∀ c : ZMod (3 ^ (r + 1)),
          MT (r + 1) (fiberSum (r + 1) g) c = μ * fiberSum (r + 1) g c := by
        intro c
        rw [← fiberSum_MT r g c]
        unfold fiberSum
        simp_rw [heig]
        rw [← Finset.mul_sum]
      exact spectrum_MT r (fiberSum (r + 1) g) μ hπ_eig hfib

/-! ## Part 2: Support and unconditional lower bound for the fixed vector `v_r` -/

/-- Any fixed vector of `MT r` vanishes identically on all residues divisible by `3`. -/
theorem fixed_eq_zero_of_dvd_three (r : ℕ) (g : ZMod (3 ^ (r + 1)) → ℂ)
    (hfix : ∀ a, MT (r + 1) g a = g a) (a : ZMod (3 ^ (r + 1))) (ha : 3 ∣ a.val) :
    g a = 0 := by
  have h2_step : ∀ x : ZMod (3 ^ (r + 1)), 3 ∣ x.val → g x = (1 / 2 : ℂ) * g (2 * x) := by
    intro x hx
    have hnot : x.val % 3 ≠ 2 := by omega
    have h := hfix x
    simp only [MT, hnot, ↓reduceIte, add_zero] at h
    exact h.symm
  have hdvd_two : ∀ x : ZMod (3 ^ (r + 1)), 3 ∣ x.val → 3 ∣ (2 * x).val := by
    intro x hx
    have hpow : 3 ∣ 3 ^ (r + 1) := dvd_pow_self 3 (Nat.succ_ne_zero r)
    have hval : (2 * x).val = (2 * x.val) % 3 ^ (r + 1) := by
      have : (2 * x : ZMod (3 ^ (r + 1))) = ((2 * x.val : ℕ) : ZMod (3 ^ (r + 1))) := by
        push_cast; simp
      rw [this, zmod_val_natCast_pow3]
    rw [hval]
    exact (Nat.dvd_mod_iff hpow).mpr (dvd_mul_of_dvd_right hx 2)
  have hiter : ∀ k : ℕ, ∀ x : ZMod (3 ^ (r + 1)), 3 ∣ x.val →
      g x = (1 / 2 : ℂ) ^ k * g (2 ^ k * x) := by
    intro k
    induction k with
    | zero => intro x _; simp
    | succ k ih =>
      intro x hx
      rw [h2_step x hx, ih (2 * x) (hdvd_two x hx)]
      rw [pow_succ (1 / 2 : ℂ), pow_succ (2 : ZMod (3 ^ (r + 1)))]
      ring_nf
  obtain ⟨m, hm_pos, hm_pow⟩ := two_pow_orderOf (r + 1)
  have hpow := hiter m a ha
  rw [hm_pow, one_mul] at hpow
  have hne : (1 / 2 : ℂ) ^ m ≠ 1 := by
    intro heq
    have hnorm : (1 / 2 : ℝ) ^ m = 1 := by
      have := congrArg norm heq
      simpa [norm_pow] using this
    have hlt : (1 / 2 : ℝ) ^ m < 1 :=
      pow_lt_one₀ (by norm_num) (by norm_num) hm_pos.ne'
    linarith
  have hfac : (1 - (1 / 2 : ℂ) ^ m) * g a = 0 := by linear_combination hpow
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Real adjoint operator for nonnegative fixed-vector growth bounds. -/
noncomputable def MTReal : ∀ (r : ℕ), (ZMod (3 ^ r) → ℝ) → (ZMod (3 ^ r) → ℝ)
  | 0, v => v
  | r + 1, v => fun a =>
      (1 / 2 : ℝ) * v (2 * a) +
        if a.val % 3 = 2 then
          (1 / 2 : ℝ) * ∑ t : Fin 3,
            v ((((2 * a.val - 1) / 3 + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1))))
        else 0

def fiberSumReal (r : ℕ) (v : ZMod (3 ^ (r + 1)) → ℝ) (c : ZMod (3 ^ r)) : ℝ :=
  ∑ t : Fin 3, v ((c.val + t.val * 3 ^ r : ℕ) : ZMod (3 ^ (r + 1)))

private lemma zmod_neg_one_val (n : ℕ) (hn : 1 < n) : ((-1 : ZMod n).val) = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have heq : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    symm
    apply eq_neg_of_add_eq_zero_left
    have hnat : n - 1 + 1 = n := by omega
    calc ((n - 1 : ℕ) : ZMod n) + 1 = ((n - 1 + 1 : ℕ) : ZMod n) := by push_cast; ring
      _ = (n : ZMod n) := by rw [hnat]
      _ = 0 := ZMod.natCast_self n
  rw [heq, ZMod.val_natCast_of_lt (by omega)]

/-- Single-step lower bound at `-1 (mod 3^r)`, assuming the fiber-sum compatibility `hfib`:
    if `v_{r+1} ≥ 0` is fixed by `MTReal (r+1)` with `fiberSumReal = 3 • v_r`, then
    `v_{r+1}(-1) ≥ (3 / 2) * v_r(-1)` (no argmax assumption required). -/
theorem fixed_neg_one_ge_three_halves (r : ℕ)
    (v_next : ZMod (3 ^ (r + 2)) → ℝ) (v_prev : ZMod (3 ^ (r + 1)) → ℝ)
    (hnn : ∀ a, 0 ≤ v_next a)
    (hfix : MTReal (r + 2) v_next (-1) = v_next (-1))
    (hfib : fiberSumReal (r + 1) v_next (-1) = 3 * v_prev (-1)) :
    (3 / 2 : ℝ) * v_prev (-1) ≤ v_next (-1) := by
  have hgt1_next : 1 < 3 ^ (r + 2) := by
    calc 1 < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hgt1_prev : 1 < 3 ^ (r + 1) := by
    calc 1 < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hval_next : ((-1 : ZMod (3 ^ (r + 2))).val) = 3 ^ (r + 2) - 1 :=
    zmod_neg_one_val (3 ^ (r + 2)) hgt1_next
  have hval_prev : ((-1 : ZMod (3 ^ (r + 1))).val) = 3 ^ (r + 1) - 1 :=
    zmod_neg_one_val (3 ^ (r + 1)) hgt1_prev
  have hp : 3 ^ (r + 2) = 3 * 3 ^ (r + 1) := nat_pow3_succ (r + 1)
  have hmod3 : ((-1 : ZMod (3 ^ (r + 2))).val) % 3 = 2 := by rw [hval_next]; omega
  have hb_eq : (2 * ((-1 : ZMod (3 ^ (r + 2))).val) - 1) / 3 =
      2 * 3 ^ (r + 1) - 1 := by rw [hval_next]; omega
  have hsum_eq : ∑ t : Fin 3,
      v_next ((((2 * ((-1 : ZMod (3 ^ (r + 2))).val) - 1) / 3 + t.val * 3 ^ (r + 1) : ℕ) :
          ZMod (3 ^ (r + 2)))) =
      fiberSumReal (r + 1) v_next (-1) := by
    unfold fiberSumReal
    rw [hb_eq, hval_prev]
    have hterm : ∀ t : Fin 3,
        v_next (((2 * 3 ^ (r + 1) - 1 + t.val * 3 ^ (r + 1) : ℕ) : ZMod (3 ^ (r + 2)))) =
        v_next (((3 ^ (r + 1) - 1 + ((t.val + 1) % 3) * 3 ^ (r + 1) : ℕ) : ZMod (3 ^ (r + 2)))) := by
      intro t
      congr 1
      have hdiv : t.val + 1 = (t.val + 1) % 3 + 3 * ((t.val + 1) / 3) := by
        have := Nat.div_add_mod (t.val + 1) 3; omega
      have hpos : 0 < 3 ^ (r + 1) := by positivity
      have hs : 2 * 3 ^ (r + 1) - 1 = (3 ^ (r + 1) - 1) + 3 ^ (r + 1) := by omega
      have hnat : 2 * 3 ^ (r + 1) - 1 + t.val * 3 ^ (r + 1) =
          (3 ^ (r + 1) - 1 + ((t.val + 1) % 3) * 3 ^ (r + 1)) +
          ((t.val + 1) / 3) * 3 ^ (r + 2) := by
        rw [hs, hp]
        calc (3 ^ (r + 1) - 1) + 3 ^ (r + 1) + t.val * 3 ^ (r + 1)
            = (3 ^ (r + 1) - 1) + (t.val + 1) * 3 ^ (r + 1) := by ring
          _ = (3 ^ (r + 1) - 1) + ((t.val + 1) % 3 + 3 * ((t.val + 1) / 3)) * 3 ^ (r + 1) := by
                rw [← hdiv]
          _ = (3 ^ (r + 1) - 1 + ((t.val + 1) % 3) * 3 ^ (r + 1)) +
                ((t.val + 1) / 3) * (3 * 3 ^ (r + 1)) := by ring
      rw [hnat, zmod_add_mul_pow_succ]
    simp_rw [hterm]
    exact sum_fin3_shift 1 (fun u : Fin 3 =>
      v_next (((3 ^ (r + 1) - 1 + u.val * 3 ^ (r + 1) : ℕ) : ZMod (3 ^ (r + 2)))))
  have hstep : v_next (-1) = (1 / 2 : ℝ) * v_next (2 * (-1)) +
      (1 / 2 : ℝ) * (3 * v_prev (-1)) := by
    have h := hfix.symm
    simp only [MTReal, hmod3, ↓reduceIte] at h
    rw [hsum_eq, hfib] at h
    exact h
  have hnn2 : (0 : ℝ) ≤ (1 / 2 : ℝ) * v_next (2 * (-1)) :=
    mul_nonneg (by norm_num) (hnn (2 * (-1)))
  have hmul : (1 / 2 : ℝ) * (3 * v_prev (-1)) = (3 / 2 : ℝ) * v_prev (-1) := by ring
  rw [hstep, hmul]
  linarith

/-! ## Part 3: Exact two-branch reciprocal recurrence and mod-9 telescoping identity -/

/-- The shortcut Collatz map: `T(2x) = x`, `T(2x+1) = 3x+2`. -/
def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Exact characterization of positive preimages under `shortcut`. -/
theorem shortcut_preimage_iff (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    shortcut x = y ↔ x = 2 * y ∨ (y % 3 = 2 ∧ x = (2 * y - 1) / 3) := by
  unfold shortcut
  split_ifs with he
  · constructor
    · intro h; left; omega
    · rintro (h | ⟨hm, h⟩) <;> omega
  · constructor
    · intro h; right; omega
    · rintro (h | ⟨hm, h⟩) <;> omega

/-- One exact backward level step on a finite set `S` of positive integers. -/
def preimageStep (S : Finset ℕ) : Finset ℕ :=
  S.image (2 * ·) ∪ (S.filter (· % 3 = 2)).image (fun y => (2 * y - 1) / 3)

/-- Reciprocal sum `H(S) = ∑_{y ∈ S} 1/y`. -/
noncomputable def Hsum (S : Finset ℕ) : ℝ :=
  ∑ y ∈ S, (1 : ℝ) / (y : ℝ)

/-- First mod-3 left-eigenvector functional `Φ₁(S) = ∑_{y ∈ S} (y mod 3)/y`. -/
noncomputable def Phi1 (S : Finset ℕ) : ℝ :=
  ∑ y ∈ S, ((y % 3 : ℕ) : ℝ) / (y : ℝ)

private lemma preimage_disjoint (S : Finset ℕ) (hpos : ∀ y ∈ S, 0 < y) :
    Disjoint (S.image (2 * ·)) ((S.filter (· % 3 = 2)).image (fun y => (2 * y - 1) / 3)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_image, Finset.mem_filter] at hx1 hx2
  obtain ⟨y₁, _, rfl⟩ := hx1
  obtain ⟨y₂, ⟨hy₂, hm⟩, h⟩ := hx2
  have := hpos y₂ hy₂
  omega

private lemma double_injOn (S : Finset ℕ) :
    Set.InjOn (fun y : ℕ => 2 * y) S := by
  intro a _ b _ h
  change 2 * a = 2 * b at h
  omega

private lemma odd_preimage_injOn (S : Finset ℕ) (hpos : ∀ y ∈ S, 0 < y) :
    Set.InjOn (fun y : ℕ => (2 * y - 1) / 3) (S.filter (· % 3 = 2)) := by
  intro a ha b hb h
  change (2 * a - 1) / 3 = (2 * b - 1) / 3 at h
  simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
  have := hpos a ha.1
  have := hpos b hb.1
  omega

private lemma cast_odd_preimage {y : ℕ} (hpy : 0 < y) (hm : y % 3 = 2) :
    (((2 * y - 1) / 3 : ℕ) : ℝ) = (2 * (y : ℝ) - 1) / 3 := by
  have h3 : 3 * ((2 * y - 1) / 3) = 2 * y - 1 := by omega
  have h3r : (3 : ℝ) * (((2 * y - 1) / 3 : ℕ) : ℝ) = 2 * (y : ℝ) - 1 := by
    have : ((3 * ((2 * y - 1) / 3) : ℕ) : ℝ) = ((2 * y - 1 : ℕ) : ℝ) := by rw [h3]
    push_cast at this
    have hsub : ((2 * y - 1 : ℕ) : ℝ) = 2 * (y : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * y)]; push_cast; ring
    linarith
  linarith

/-- Exact two-branch reciprocal recurrence:
    `H(preimageStep S) - H(S) = (3/2) * (H(S_{≡2 mod 3}) - (1/3) H(S)) + ∑_{y ∈ S, y ≡ 2 (3)} 3/(2y(2y-1))`. -/
theorem H_step_eq (S : Finset ℕ) (hpos : ∀ y ∈ S, 0 < y) :
    Hsum (preimageStep S) - Hsum S =
      (3 / 2 : ℝ) * (Hsum (S.filter (· % 3 = 2)) - (1 / 3 : ℝ) * Hsum S) +
        ∑ y ∈ S.filter (· % 3 = 2), (3 : ℝ) / (2 * (y : ℝ) * (2 * (y : ℝ) - 1)) := by
  unfold Hsum preimageStep
  rw [Finset.sum_union (preimage_disjoint S hpos)]
  have hev : ∑ x ∈ S.image (fun y : ℕ => 2 * y), (1 : ℝ) / (x : ℝ) =
      (1 / 2 : ℝ) * ∑ y ∈ S, (1 : ℝ) / (y : ℝ) := by
    rw [Finset.sum_image (double_injOn S), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy0 : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos y hy).ne'
    push_cast; field_simp
  have hod : ∑ x ∈ (S.filter (· % 3 = 2)).image (fun y : ℕ => (2 * y - 1) / 3), (1 : ℝ) / (x : ℝ) =
      (3 / 2 : ℝ) * ∑ y ∈ S.filter (· % 3 = 2), (1 : ℝ) / (y : ℝ) +
        ∑ y ∈ S.filter (· % 3 = 2), (3 : ℝ) / (2 * (y : ℝ) * (2 * (y : ℝ) - 1)) := by
    rw [Finset.sum_image (odd_preimage_injOn S hpos), Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hy => ?_
    simp only [Finset.mem_filter] at hy
    have hpy : 0 < y := hpos y hy.1
    have hy0 : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpy.ne'
    have h2y1 : (2 * (y : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hpy
      linarith
    rw [cast_odd_preimage hpy hy.2]; field_simp; ring
  change (∑ x ∈ S.image (fun y : ℕ => 2 * y), (1 : ℝ) / (x : ℝ)) +
      (∑ x ∈ (S.filter (· % 3 = 2)).image (fun y : ℕ => (2 * y - 1) / 3), (1 : ℝ) / (x : ℝ)) -
      (∑ y ∈ S, (1 : ℝ) / (y : ℝ)) = _
  rw [hev, hod]; ring

/-- Exact mod-9 telescoping identity for `Φ₁(S) = ∑_{y ∈ S} (y mod 3)/y`:
    every `y ≡ 0, 1 (3)` and `y ≡ 2 (9)` cancels identically in the ideal change. -/
theorem Phi1_step_eq (S : Finset ℕ) (hpos : ∀ y ∈ S, 0 < y) :
    Phi1 (preimageStep S) - Phi1 S =
      (3 / 2 : ℝ) * (Hsum (S.filter (· % 9 = 8)) - Hsum (S.filter (· % 9 = 5))) +
        (∑ y ∈ S.filter (· % 9 = 2), (3 : ℝ) / (2 * (y : ℝ) * (2 * (y : ℝ) - 1)) +
         ∑ y ∈ S.filter (· % 9 = 8), (6 : ℝ) / (2 * (y : ℝ) * (2 * (y : ℝ) - 1))) := by
  unfold Phi1 Hsum preimageStep
  rw [Finset.sum_union (preimage_disjoint S hpos)]
  have hev : ∑ x ∈ S.image (fun y : ℕ => 2 * y), ((x % 3 : ℕ) : ℝ) / (x : ℝ) =
      ∑ y ∈ S, (((2 * y) % 3 : ℕ) : ℝ) / (2 * (y : ℝ)) := by
    rw [Finset.sum_image (double_injOn S)]
    refine Finset.sum_congr rfl fun y _ => by push_cast; ring
  have hod : ∑ x ∈ (S.filter (· % 3 = 2)).image (fun y : ℕ => (2 * y - 1) / 3),
        ((x % 3 : ℕ) : ℝ) / (x : ℝ) =
      ∑ y ∈ S, if y % 3 = 2 then
        ((((2 * y - 1) / 3) % 3 : ℕ) : ℝ) / (((2 * y - 1) / 3 : ℕ) : ℝ)
      else 0 := by
    rw [Finset.sum_image (odd_preimage_injOn S hpos), ← Finset.sum_filter]
  change (∑ x ∈ S.image (fun y : ℕ => 2 * y), ((x % 3 : ℕ) : ℝ) / (x : ℝ)) +
      (∑ x ∈ (S.filter (· % 3 = 2)).image (fun y : ℕ => (2 * y - 1) / 3),
        ((x % 3 : ℕ) : ℝ) / (x : ℝ)) -
      (∑ y ∈ S, ((y % 3 : ℕ) : ℝ) / (y : ℝ)) = _
  rw [hev, hod, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp_rw [Finset.sum_filter]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hpy : 0 < y := hpos y hy
  have hy0 : (y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpy.ne'
  have h2y1 : (2 * (y : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hpy
    linarith
  have hmod : y % 9 = 0 ∨ y % 9 = 1 ∨ y % 9 = 2 ∨ y % 9 = 3 ∨ y % 9 = 4 ∨
      y % 9 = 5 ∨ y % 9 = 6 ∨ y % 9 = 7 ∨ y % 9 = 8 := by omega
  rcases hmod with h | h | h | h | h | h | h | h | h
  · have hm3 : y % 3 = 0 := by omega
    have h2m : (2 * y) % 3 = 0 := by omega
    simp [h, hm3, h2m]
  · have hm3 : y % 3 = 1 := by omega
    have h2m : (2 * y) % 3 = 2 := by omega
    simp [h, hm3, h2m]; field_simp; ring
  · have hm3 : y % 3 = 2 := by omega
    have h2m : (2 * y) % 3 = 1 := by omega
    have hbm : ((2 * y - 1) / 3) % 3 = 1 := by omega
    have hge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hpy
    have hd : -1 + (y : ℝ) * 2 ≠ 0 := by linarith
    simp [h, hm3, h2m, hbm, cast_odd_preimage hpy hm3]
    field_simp [hy0, h2y1]
    have hinv : (-1 + (y : ℝ) * 2) * (-1 + (y : ℝ) * 2)⁻¹ = 1 := mul_inv_cancel₀ hd
    linear_combination 3 * hinv
  · have hm3 : y % 3 = 0 := by omega
    have h2m : (2 * y) % 3 = 0 := by omega
    simp [h, hm3, h2m]
  · have hm3 : y % 3 = 1 := by omega
    have h2m : (2 * y) % 3 = 2 := by omega
    simp [h, hm3, h2m]; field_simp; ring
  · have hm3 : y % 3 = 2 := by omega
    have h2m : (2 * y) % 3 = 1 := by omega
    have hbm : ((2 * y - 1) / 3) % 3 = 0 := by omega
    simp [h, hm3, h2m, hbm, cast_odd_preimage hpy hm3]; field_simp; ring
  · have hm3 : y % 3 = 0 := by omega
    have h2m : (2 * y) % 3 = 0 := by omega
    simp [h, hm3, h2m]
  · have hm3 : y % 3 = 1 := by omega
    have h2m : (2 * y) % 3 = 2 := by omega
    simp [h, hm3, h2m]; field_simp; ring
  · have hm3 : y % 3 = 2 := by omega
    have h2m : (2 * y) % 3 = 1 := by omega
    have hbm : ((2 * y - 1) / 3) % 3 = 2 := by omega
    have hge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hpy
    have hd : -1 + (y : ℝ) * 2 ≠ 0 := by linarith
    simp [h, hm3, h2m, hbm, cast_odd_preimage hpy hm3]
    field_simp [hy0, h2y1]
    have hinv : (-1 + (y : ℝ) * 2) * (-1 + (y : ℝ) * 2)⁻¹ = 1 := mul_inv_cancel₀ hd
    linear_combination 6 * hinv

end CollatzConjecture.Mod3Tower
