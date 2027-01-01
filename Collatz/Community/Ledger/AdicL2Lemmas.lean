import Collatz.Community.Ledger.CoalescenceRecursion

/-!
# Finite lemmas of l2dim §2 (Theorem A; confirmed by critic-363, critic-364)

Truncated geometric model for an odd `a` (gaps `1 … A`, gap lists `GS A m` from
`CoalescenceRecursion`, weight `ρ^{|g|}`), `X_g = Σ_j a^j 2^{−b_j} ∈ ZMod (a^m)` (`X`),
`μ_m(z) = Σ_g ρ^{|g|}[X_g = z]` (`mu`, unnormalised), `Λ_d = Σ μ_d²` (`LamA`).

* **Convolution identity** (`massC_emb`, `sum_sq_massC`, `sum_sq_muL`, `sum_sq_muL_conv`,
  `mu_eq_sum_muL`): given first-`n`-gap length `ℓ` and `X ≡ y mod a^n`, at `Y + a^n t`
  the mass is `ρ^ℓ·Σ_s ν_{ℓ,y}(s)·μ_k(2^ℓ(t − s))`.
* **Lemma 0, separation** (`separation`, `separation_log`, `nu_le_one`, `sum_nu`, `sum_nu_sq`):
  `a ≥ 3` odd, same `n` and `ℓ`, `2^ℓ ≤ a^k 2^n` (i.e. `ℓ ≤ n + ⌊log₂ a^k⌋ = ℓ_max`).
* **Lemma 1, exact localisation** (`localisation`): `Σ_{I'⊂I} μ_{l+d}(I')² ≤ μ_l(I)²·Λ_d`;
  corollary `LamA_submul`.
* **Lemma 3, coset lemma** (`coset_lemma`, `subset_sums_fill`, `exists_good_diff`), `a` prime.
-/

namespace CollatzConjecture.Ledger.AdicL2Lemmas

open Finset
open CollatzConjecture.Ledger.CoalescenceRecursion (gw GS mem_GS GS_add append_injOn_GS gfun
  pair_sum_eq gw_append length_gw_cons)

/-! ## Part 0. The affine sums `X_g = Σ_j α^j η^{b_j}` and their numerators -/

section Ring
variable {R S : Type*} [CommRing R] [CommRing S]

/-- `X_g = Σ_j α^j·η^{b_j}`, `b_j = (g_0+1)+⋯+(g_j+1)`; recursively `X_{e::g} = η^{e+1}(1+αX_g)`. -/
def Xr (α η : R) : List ℕ → R
  | [] => 0
  | e :: g => η ^ (e + 1) * (1 + α * Xr α η g)

/-- The integer numerator `c_g = 2^{|g|}·X_g = Σ_j a^j 2^{|g| − b_j}`. -/
def cg (a : ℤ) : List ℕ → ℤ
  | [] => 0
  | _e :: g => 2 ^ (gw g).length + a * cg a g

lemma len_append (u v : List ℕ) : (gw (u ++ v)).length = (gw u).length + (gw v).length := by
  simp [gw_append]

lemma length_le_len (g : List ℕ) : g.length ≤ (gw g).length := by
  induction g with
  | nil => simp [gw]
  | cons e g ih => rw [length_gw_cons]; simp; omega

theorem Xr_append (α η : R) (u v : List ℕ) :
    Xr α η (u ++ v) = Xr α η u + α ^ u.length * η ^ (gw u).length * Xr α η v := by
  induction u with
  | nil => simp [Xr, gw]
  | cons e u ih =>
    simp only [List.cons_append, Xr, ih, length_gw_cons, List.length_cons]; ring

theorem cg_append (a : ℤ) (u v : List ℕ) :
    cg a (u ++ v) = 2 ^ (gw v).length * cg a u + a ^ u.length * cg a v := by
  induction u with
  | nil => simp [cg]
  | cons e u ih =>
    simp only [List.cons_append, cg, ih, len_append, List.length_cons]; ring

theorem Xr_map (f : R →+* S) (α η : R) (g : List ℕ) :
    f (Xr α η g) = Xr (f α) (f η) g := by
  induction g with
  | nil => simp [Xr]
  | cons e g ih => simp [Xr, ih]

theorem Xr_eq_cg (a : ℤ) (η : R) (hη : 2 * η = 1) (g : List ℕ) :
    Xr (a : R) η g = (cg a g : R) * η ^ (gw g).length := by
  induction g with
  | nil => simp [Xr, cg]
  | cons e g ih =>
    have h2 : (2 : R) ^ (gw g).length * η ^ (gw g).length = 1 := by
      rw [← mul_pow, hη, one_pow]
    simp only [Xr, cg, ih, length_gw_cons, pow_add]
    push_cast
    linear_combination (-(η ^ e * η)) * h2

end Ring

/-! ## Part 1. The truncated geometric model in `ZMod (a^m)` -/

section Model
variable (a : ℕ)

/-- `2⁻¹` in `ZMod (a^m)`. -/
noncomputable def hh (m : ℕ) : ZMod (a ^ m) := ((2 : ℕ) : ZMod (a ^ m))⁻¹

lemma two_mul_hh (ha : Odd a) (m : ℕ) : (2 : ZMod (a ^ m)) * hh a m = 1 := by
  have hc : Nat.Coprime 2 (a ^ m) := Nat.Coprime.pow_right _ (Nat.coprime_two_left.mpr ha)
  have := ZMod.coe_mul_inv_eq_one 2 hc
  simpa [hh] using this

lemma two_pow_mul_hh_pow (ha : Odd a) (m ℓ : ℕ) :
    (2 : ZMod (a ^ m)) ^ ℓ * hh a m ^ ℓ = 1 := by
  rw [← mul_pow, two_mul_hh a ha, one_pow]

/-- `X_g mod a^m`, `X_g = Σ_j a^j 2^{−b_j}`. -/
noncomputable def X (m : ℕ) (g : List ℕ) : ZMod (a ^ m) := Xr (a : ZMod (a ^ m)) (hh a m) g

/-- Reduction `ZMod (a^{m'}) → ZMod (a^m)` for `m ≤ m'`. -/
noncomputable def red {m m' : ℕ} (h : m ≤ m') : ZMod (a ^ m') →+* ZMod (a ^ m) :=
  ZMod.castHom (pow_dvd_pow a h) _

lemma red_natCast {m m' : ℕ} (h : m ≤ m') (q : ℕ) : red a h (q : ZMod (a ^ m')) = q :=
  map_natCast _ q

lemma red_hh (ha : Odd a) {m m' : ℕ} (h : m ≤ m') : red a h (hh a m') = hh a m := by
  have h1 : ((2 : ℕ) : ZMod (a ^ m)) * red a h (hh a m') = 1 := by
    have := congrArg (red a h) (two_mul_hh a ha m')
    rw [map_mul, map_one, show (2 : ZMod (a ^ m')) = ((2 : ℕ) : ZMod (a ^ m')) by norm_num,
      map_natCast] at this
    exact this
  unfold hh at h1 ⊢
  rw [ZMod.inv_eq_of_mul_eq_one _ _ _ h1]

theorem red_X (ha : Odd a) {m m' : ℕ} (h : m ≤ m') (g : List ℕ) :
    red a h (X a m' g) = X a m g := by
  unfold X
  rw [Xr_map, map_natCast, red_hh a ha h]

theorem X_eq_cg (ha : Odd a) (m : ℕ) (g : List ℕ) :
    X a m g = (cg a g : ZMod (a ^ m)) * hh a m ^ (gw g).length := by
  have := Xr_eq_cg (R := ZMod (a ^ m)) (a : ℤ) (hh a m) (two_mul_hh a ha m) g
  simpa [X] using this

theorem X_append (m : ℕ) (u v : List ℕ) :
    X a m (u ++ v) = X a m u + (a : ZMod (a ^ m)) ^ u.length * hh a m ^ (gw u).length * X a m v :=
  Xr_append _ _ u v

lemma apow_self (n : ℕ) : (a : ZMod (a ^ n)) ^ n = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

/-- `X_{u++v} ≡ X_u mod a^n` when `u` has `n` gaps. -/
theorem red_X_append (ha : Odd a) {n k : ℕ} {u : List ℕ} (hu : u.length = n) (v : List ℕ) :
    red a (Nat.le_add_right n k) (X a (n + k) (u ++ v)) = X a n u := by
  rw [red_X a ha, X_append, hu, apow_self]; ring

/-! ### The embedding `t ↦ a^n·t`, `ZMod (a^k) → ZMod (a^{n+k})` -/

/-- `ι(t) = a^n·t̃`, an injective additive map onto the ball `a^n ZMod (a^{n+k})`. -/
noncomputable def emb (n k : ℕ) (t : ZMod (a ^ k)) : ZMod (a ^ (n + k)) :=
  (a : ZMod (a ^ (n + k))) ^ n * (t.val : ZMod (a ^ (n + k)))

variable [NeZero a]

theorem emb_red (n k : ℕ) (x : ZMod (a ^ (n + k))) :
    emb a n k (red a (Nat.le_add_left k n) x) = (a : ZMod (a ^ (n + k))) ^ n * x := by
  unfold emb red
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← Nat.mod_add_div x.val (a ^ k)]
  push_cast
  have : (a : ZMod (a ^ (n + k))) ^ n * (a : ZMod (a ^ (n + k))) ^ k = 0 := by
    rw [← pow_add, apow_self]
  linear_combination (-((x.val / a ^ k : ℕ) : ZMod (a ^ (n + k)))) * this

theorem emb_natCast (n k q : ℕ) :
    emb a n k (q : ZMod (a ^ k)) = (a : ZMod (a ^ (n + k))) ^ n * q := by
  rw [← emb_red, red_natCast]

theorem emb_add (n k : ℕ) (s t : ZMod (a ^ k)) :
    emb a n k (s + t) = emb a n k s + emb a n k t := by
  have : s + t = red a (Nat.le_add_left k n) ((s.val : ZMod (a ^ (n + k))) + t.val) := by
    rw [map_add, red_natCast, red_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [this, emb_red]
  unfold emb; ring

theorem emb_injective (n k : ℕ) : Function.Injective (emb a n k) := by
  intro s t hst
  unfold emb at hst
  have h' : ((a ^ n * s.val : ℕ) : ZMod (a ^ (n + k))) = ((a ^ n * t.val : ℕ) : ZMod _) := by
    push_cast; exact hst
  rw [ZMod.natCast_eq_natCast_iff', pow_add, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at h'
  have hpos : 0 < a ^ n := pow_pos (Nat.pos_of_ne_zero (NeZero.ne a)) n
  have h2 := Nat.eq_of_mul_eq_mul_left hpos h'
  rw [Nat.mod_eq_of_lt (ZMod.val_lt s), Nat.mod_eq_of_lt (ZMod.val_lt t)] at h2
  exact ZMod.val_injective _ h2

omit [NeZero a] in
theorem red_emb (n k : ℕ) (t : ZMod (a ^ k)) : red a (Nat.le_add_right n k) (emb a n k t) = 0 := by
  unfold emb; rw [map_mul, map_pow, map_natCast, apow_self, zero_mul]

/-- Every point of the ball `Y + a^n ZMod (a^{n+k})` is `Y + ι(t)` for some `t`. -/
theorem exists_emb {n k : ℕ} (z Y : ZMod (a ^ (n + k)))
    (h : red a (Nat.le_add_right n k) z = red a (Nat.le_add_right n k) Y) :
    ∃ t, z = Y + emb a n k t := by
  have h0 : red a (Nat.le_add_right n k) (z - Y) = 0 := by rw [map_sub, h, sub_self]
  have h1 : ((z - Y).val : ZMod (a ^ n)) = 0 := by
    rw [← red_natCast a (Nat.le_add_right n k), ZMod.natCast_zmod_val]; exact h0
  rw [ZMod.natCast_eq_zero_iff] at h1
  obtain ⟨q, hq⟩ := h1
  refine ⟨(q : ZMod (a ^ k)), ?_⟩
  rw [emb_natCast]
  have : z - Y = ((a ^ n * q : ℕ) : ZMod (a ^ (n + k))) := by
    rw [← hq, ZMod.natCast_zmod_val]
  push_cast at this
  linear_combination this

/-- `a^n·2^{−ℓ}·X_v` (level `n+k`) is `ι(2^{−ℓ}·X_v)` (level `k`). -/
theorem apow_hh_X (ha : Odd a) (n k ℓ : ℕ) (v : List ℕ) :
    (a : ZMod (a ^ (n + k))) ^ n * hh a (n + k) ^ ℓ * X a (n + k) v =
      emb a n k (hh a k ^ ℓ * X a k v) := by
  rw [← red_X a ha (Nat.le_add_left k n), ← red_hh a ha (Nat.le_add_left k n), ← map_pow,
    ← map_mul, emb_red]; ring

end Model

/-! ## Part 2. The exact convolution identity (l2dim §2, proof of Theorem A; critic-363/364) -/

section Conv
variable (a : ℕ) [NeZero a]

/-- The (unnormalised) truncated measure `μ_m(z) = Σ_{g ∈ GS A m} ρ^{|g|}·[X_g = z]`. -/
noncomputable def mu (A : ℕ) (ρ : ℝ) (m : ℕ) (z : ZMod (a ^ m)) : ℝ :=
  gfun (GS A m) (fun g => ρ ^ (gw g).length) (X a m) z

/-- `Λ_d = Σ_t μ_d(t)²` (unnormalised). -/
noncomputable def LamA (A : ℕ) (ρ : ℝ) (d : ℕ) : ℝ := ∑ t, mu a A ρ d t ^ 2

/-- The class `{u : n gaps < A, |u| = ℓ, X_u ≡ y mod a^n}`; its size is `N_ℓ(y)`. -/
noncomputable def cls (A n ℓ : ℕ) (y : ZMod (a ^ n)) : Finset (List ℕ) :=
  (GS A n).filter (fun u => (gw u).length = ℓ ∧ X a n u = y)

/-- `ν_{ℓ,y}` as counts: `ν(s) = #{u ∈ cls_{ℓ,y} : X_u ≡ Y + a^n·s mod a^{n+k}}`, `Y` a lift of `y`. -/
noncomputable def nu (A n k ℓ : ℕ) (Y : ZMod (a ^ (n + k))) (s : ZMod (a ^ k)) : ℕ :=
  ((cls a A n ℓ (red a (Nat.le_add_right n k) Y)).filter
    (fun u => X a (n + k) u = Y + emb a n k s)).card

/-- The part of `μ_{n+k}` coming from the words whose first `n` gaps lie in the class `(ℓ, y)`. -/
noncomputable def massC (A : ℕ) (ρ : ℝ) (n k ℓ : ℕ) (y : ZMod (a ^ n))
    (z : ZMod (a ^ (n + k))) : ℝ :=
  ∑ u ∈ cls a A n ℓ y, ∑ v ∈ GS A k,
    if X a (n + k) (u ++ v) = z then ρ ^ (gw (u ++ v)).length else 0

/-- `μ^{[ℓ]}_{n+k}`: the part of `μ_{n+k}` whose first `n` gaps have total length `ℓ`. -/
noncomputable def muL (A : ℕ) (ρ : ℝ) (n k ℓ : ℕ) (z : ZMod (a ^ (n + k))) : ℝ :=
  ∑ u ∈ (GS A n).filter (fun u => (gw u).length = ℓ), ∑ v ∈ GS A k,
    if X a (n + k) (u ++ v) = z then ρ ^ (gw (u ++ v)).length else 0

/-- **The convolution identity.** Conditioning on the first `n` gaps having length `ℓ` and
`X ≡ y mod a^n`: at the point `Y + a^n·t` of the ball (`Y` any lift of `y`),
`μ_{n+k} = ρ^ℓ·(ν_{ℓ,y} ∗ 2^{−ℓ}μ_k)(t)`, where `(2^{−ℓ}μ_k)(r) = μ_k(2^ℓ r)`. -/
theorem massC_emb (ha : Odd a) (A : ℕ) (ρ : ℝ) (n k ℓ : ℕ) (Y : ZMod (a ^ (n + k)))
    (t : ZMod (a ^ k)) :
    massC a A ρ n k ℓ (red a (Nat.le_add_right n k) Y) (Y + emb a n k t) =
      ρ ^ ℓ * ∑ s, (nu a A n k ℓ Y s : ℝ) * mu a A ρ k (2 ^ ℓ * (t - s)) := by
  have H2 := two_pow_mul_hh_pow a ha k ℓ
  have key : ∀ u ∈ cls a A n ℓ (red a (Nat.le_add_right n k) Y), ∃ s,
      X a (n + k) u = Y + emb a n k s ∧
      (∑ v ∈ GS A k, if X a (n + k) (u ++ v) = Y + emb a n k t then
          ρ ^ (gw (u ++ v)).length else 0) = ρ ^ ℓ * mu a A ρ k (2 ^ ℓ * (t - s)) := by
    intro u hu
    simp only [cls, mem_filter] at hu
    obtain ⟨hGS, hℓ, hy⟩ := hu
    have hun : u.length = n := (mem_GS.mp hGS).1
    have hr : red a (Nat.le_add_right n k) (X a (n + k) u) = red a (Nat.le_add_right n k) Y := by
      rw [red_X a ha, hy]
    obtain ⟨s, hs⟩ := exists_emb a _ _ hr
    refine ⟨s, hs, ?_⟩
    unfold mu gfun
    rw [mul_sum]
    refine sum_congr rfl (fun v _ => ?_)
    have hXv : X a (n + k) (u ++ v) = Y + emb a n k (s + hh a k ^ ℓ * X a k v) := by
      rw [X_append, hun, hs, ← hℓ, apow_hh_X a ha, emb_add, hℓ]; ring
    have hiff : (Y + emb a n k (s + hh a k ^ ℓ * X a k v) = Y + emb a n k t) ↔
        X a k v = 2 ^ ℓ * (t - s) := by
      rw [add_right_inj, (emb_injective a n k).eq_iff]
      constructor
      · intro h; linear_combination (2 : ZMod (a ^ k)) ^ ℓ * h - X a k v * H2
      · intro h; linear_combination hh a k ^ ℓ * h + (t - s) * H2
    rw [hXv, len_append, hℓ, pow_add ρ]
    by_cases hc : X a k v = 2 ^ ℓ * (t - s)
    · have h' := hiff.mpr hc
      simp only [h', ↓reduceIte]
      simp only [hc, ↓reduceIte]
    · have h' : ¬ (Y + emb a n k (s + hh a k ^ ℓ * X a k v) = Y + emb a n k t) :=
        fun h => hc (hiff.mp h)
      simp only [h', hc, ↓reduceIte, mul_zero]
  unfold massC
  simp only [nu, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul,
    mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl (fun u hu => ?_)
  obtain ⟨s, hs, hsum⟩ := key u hu
  rw [hsum, sum_eq_single s]
  · simp [hs]
  · intro s' _ hs'
    have : X a (n + k) u ≠ Y + emb a n k s' := by
      rw [hs]; intro h; exact hs' ((emb_injective a n k) (add_left_cancel h)).symm
    simp [this]
  · simp

omit [NeZero a] in
/-- The class mass lives in the ball `y + a^n ZMod (a^{n+k})`. -/
theorem massC_eq_zero (ha : Odd a) (A : ℕ) (ρ : ℝ) (n k ℓ : ℕ) {y : ZMod (a ^ n)}
    {z : ZMod (a ^ (n + k))} (h : red a (Nat.le_add_right n k) z ≠ y) :
    massC a A ρ n k ℓ y z = 0 := by
  unfold massC
  refine sum_eq_zero (fun u hu => sum_eq_zero (fun v _ => ?_))
  simp only [cls, mem_filter] at hu
  have : X a (n + k) (u ++ v) ≠ z := by
    intro he; apply h; rw [← he, red_X_append a ha (mem_GS.mp hu.1).1, hu.2.2]
  simp [this]

/-- Squared norm of one class: `Σ_z μ_{ℓ,y}(z)² = ρ^{2ℓ}·Σ_t (ν_{ℓ,y} ∗ 2^{−ℓ}μ_k)(t)²`. -/
theorem sum_sq_massC (ha : Odd a) (A : ℕ) (ρ : ℝ) (n k ℓ : ℕ) (Y : ZMod (a ^ (n + k))) :
    ∑ z, massC a A ρ n k ℓ (red a (Nat.le_add_right n k) Y) z ^ 2 =
      ρ ^ (2 * ℓ) * ∑ t, (∑ s, (nu a A n k ℓ Y s : ℝ) * mu a A ρ k (2 ^ ℓ * (t - s))) ^ 2 := by
  have hinj : Function.Injective (fun t : ZMod (a ^ k) => Y + emb a n k t) :=
    fun s t h => emb_injective a n k (add_left_cancel h)
  have hsub := sum_subset (subset_univ (univ.image (fun t : ZMod (a ^ k) => Y + emb a n k t)))
    (f := fun z => massC a A ρ n k ℓ (red a (Nat.le_add_right n k) Y) z ^ 2) ?_
  · rw [← hsub, sum_image (fun s _ t _ h => hinj h), mul_sum]
    refine sum_congr rfl (fun t _ => ?_)
    rw [massC_emb a ha]; ring
  · intro z _ hz
    have : red a (Nat.le_add_right n k) z ≠ red a (Nat.le_add_right n k) Y := by
      intro he
      obtain ⟨t, rfl⟩ := exists_emb a z Y he
      exact hz (mem_image.mpr ⟨t, mem_univ _, rfl⟩)
    rw [massC_eq_zero a ha A ρ n k ℓ this]; ring

theorem muL_eq_sum_massC (A : ℕ) (ρ : ℝ) (n k ℓ : ℕ) (z : ZMod (a ^ (n + k))) :
    muL a A ρ n k ℓ z = ∑ y, massC a A ρ n k ℓ y z := by
  unfold muL massC cls
  rw [← sum_fiberwise ((GS A n).filter (fun u => (gw u).length = ℓ)) (X a n)]
  refine sum_congr rfl (fun y _ => ?_)
  rw [filter_filter]

/-- Disjoint balls: `Σ_z μ^{[ℓ]}(z)² = Σ_y Σ_z μ_{ℓ,y}(z)²`. -/
theorem sum_sq_muL (ha : Odd a) (A : ℕ) (ρ : ℝ) (n k ℓ : ℕ) :
    ∑ z, muL a A ρ n k ℓ z ^ 2 = ∑ y, ∑ z, massC a A ρ n k ℓ y z ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl (fun z _ => ?_)
  rw [muL_eq_sum_massC, sum_eq_single (red a (Nat.le_add_right n k) z),
    sum_eq_single (red a (Nat.le_add_right n k) z)]
  · intro y _ hy; rw [massC_eq_zero a ha A ρ n k ℓ (Ne.symm hy)]; ring
  · simp
  · intro y _ hy; exact massC_eq_zero a ha A ρ n k ℓ (Ne.symm hy)
  · simp

/-- The canonical lift `y ↦ y.val` of `ZMod (a^n)` to `ZMod (a^{n+k})`. -/
noncomputable def lift (n k : ℕ) (y : ZMod (a ^ n)) : ZMod (a ^ (n + k)) := (y.val : ZMod _)

lemma red_lift (n k : ℕ) (y : ZMod (a ^ n)) : red a (Nat.le_add_right n k) (lift a n k y) = y := by
  rw [lift, red_natCast, ZMod.natCast_zmod_val]

/-- **The decomposition of l2dim §2 (proof of Theorem A), exact:**
`Σ_z μ^{[ℓ]}_{n+k}(z)² = ρ^{2ℓ}·Σ_y Σ_t (ν_{ℓ,y} ∗ 2^{−ℓ}μ_k)(t)²`
(`ν_{ℓ,y}` unnormalised counts; dividing by `N_ℓ` gives the form `Σ_y (N_ℓ(y)/N_ℓ)²·‖ν∗…‖²`). -/
theorem sum_sq_muL_conv (ha : Odd a) (A : ℕ) (ρ : ℝ) (n k ℓ : ℕ) :
    ∑ z, muL a A ρ n k ℓ z ^ 2 = ρ ^ (2 * ℓ) * ∑ y : ZMod (a ^ n), ∑ t,
      (∑ s, (nu a A n k ℓ (lift a n k y) s : ℝ) * mu a A ρ k (2 ^ ℓ * (t - s))) ^ 2 := by
  rw [sum_sq_muL a ha, mul_sum]
  refine sum_congr rfl (fun y _ => ?_)
  have := sum_sq_massC a ha A ρ n k ℓ (lift a n k y)
  rw [red_lift] at this
  exact this

omit [NeZero a] in
/-- `μ_{n+k}` as a sum over pairs (first `n` gaps, last `k` gaps). -/
theorem mu_add (A : ℕ) (ρ : ℝ) (n k : ℕ) (z : ZMod (a ^ (n + k))) :
    mu a A ρ (n + k) z = ∑ u ∈ GS A n, ∑ v ∈ GS A k,
      if X a (n + k) (u ++ v) = z then ρ ^ (gw (u ++ v)).length else 0 := by
  unfold mu gfun
  rw [GS_add, sum_image (append_injOn_GS A n k), sum_product]

omit [NeZero a] in
/-- `μ_{n+k} = Σ_ℓ μ^{[ℓ]}_{n+k}`. -/
theorem mu_eq_sum_muL (A : ℕ) (ρ : ℝ) (n k : ℕ) (z : ZMod (a ^ (n + k))) :
    mu a A ρ (n + k) z = ∑ ℓ ∈ (GS A n).image (fun u => (gw u).length), muL a A ρ n k ℓ z := by
  rw [mu_add]
  unfold muL
  rw [sum_fiberwise_of_maps_to (fun u hu => mem_image_of_mem _ hu)]

end Conv

/-! ## Part 3. Separation (Lemma 0 of l2dim §2, with critic-364's range `ℓ ≤ ℓ_max`) -/

section Sep

lemma cg_nonneg {a : ℤ} (ha : 0 ≤ a) (g : List ℕ) : 0 ≤ cg a g := by
  induction g with
  | nil => simp [cg]
  | cons e g ih => simp only [cg]; positivity

/-- `2^n c_g + 2^{|g|} 2^n ≤ 2^{|g|} a^n` (`n` gaps, `a ≥ 3`); in particular `c_g < a^n 2^{|g|−n}`. -/
lemma cg_bound {a : ℤ} (ha : 3 ≤ a) (g : List ℕ) :
    2 ^ g.length * cg a g + 2 ^ (gw g).length * 2 ^ g.length ≤
      2 ^ (gw g).length * a ^ g.length := by
  induction g with
  | nil => simp [cg]
  | cons e g ih =>
    simp only [cg, length_gw_cons, List.length_cons, pow_succ, pow_add]
    have hP : (0 : ℤ) < 2 ^ (gw g).length := by positivity
    have hE : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
    have hTB : (2 : ℤ) ^ g.length ≤ a ^ g.length := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hT : (0 : ℤ) < 2 ^ g.length := by positivity
    have hc : 0 ≤ cg a g := cg_nonneg (by linarith) g
    have hAB : 2 * 2 ^ g.length ≤ a * a ^ g.length := by nlinarith
    have h1 := mul_nonneg (mul_nonneg hP.le (sub_nonneg.2 hE)) (sub_nonneg.2 hAB)
    have h2 := mul_nonneg (mul_nonneg hP.le (by linarith : (0 : ℤ) ≤ a - 3)) hT.le
    have h3 := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℤ) ≤ 2 * a)
    nlinarith

lemma cg_odd {a : ℤ} (ha : Odd a) : ∀ g : List ℕ, g ≠ [] → Odd (cg a g)
  | [_e], _ => by simp [cg, gw]
  | _e :: f :: g, _ => by
    have ih := cg_odd ha (f :: g) (by simp)
    simp only [cg] at ih ⊢
    refine Even.add_odd (Int.even_pow.mpr ⟨even_two, ?_⟩) (ha.mul ih)
    rw [length_gw_cons]; omega

lemma cg_snoc (a : ℤ) (g : List ℕ) (e : ℕ) :
    cg a (g ++ [e]) = 2 ^ (e + 1) * cg a g + a ^ g.length := by
  rw [cg_append]; simp [cg, gw, CollatzConjecture.Ledger.CoalescenceRecursion.blk]

lemma pow_two_odd_cancel {i j : ℕ} {x y : ℤ} (hx : Odd x) (hy : Odd y)
    (h : 2 ^ i * x = 2 ^ j * y) : i = j := by
  have key : ∀ {i j : ℕ} {x y : ℤ}, Odd x → i ≤ j → 2 ^ i * x = 2 ^ j * y → i = j := by
    intro i j x y hx hij h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [pow_add, mul_assoc] at h
    have h' := mul_left_cancel₀ (pow_ne_zero i two_ne_zero) h
    rcases d with _ | d
    · rfl
    · exfalso
      rw [h'] at hx
      exact (Int.not_even_iff_odd.mpr hx) ((Int.even_pow.mpr ⟨even_two, by omega⟩).mul_right y)
  rcases le_total i j with hij | hij
  · exact key hx hij h
  · exact (key hy hij h.symm).symm

/-- `c_g` determines `g` among gap lists with the same number of gaps and the same length. -/
theorem cg_inj {a : ℤ} (ha : Odd a) : ∀ (n : ℕ) (u u' : List ℕ), u.length = n →
    u'.length = n → (gw u).length = (gw u').length → cg a u = cg a u' → u = u'
  | 0, u, u', hu, hu', _, _ => by
    rw [List.length_eq_zero_iff.mp hu, List.length_eq_zero_iff.mp hu']
  | n + 1, u, u', hu, hu', hl, hc => by
    have hne : u ≠ [] := by intro h; rw [h] at hu; simp at hu
    have hne' : u' ≠ [] := by intro h; rw [h] at hu'; simp at hu'
    rw [← List.dropLast_append_getLast hne, ← List.dropLast_append_getLast hne'] at hc hl ⊢
    set p := u.dropLast
    set p' := u'.dropLast
    set e := u.getLast hne
    set e' := u'.getLast hne'
    have hp : p.length = n := by simp [p, hu]
    have hp' : p'.length = n := by simp [p', hu']
    rw [cg_snoc, cg_snoc, hp, hp'] at hc
    have hc' : 2 ^ (e + 1) * cg a p = 2 ^ (e' + 1) * cg a p' := by linarith
    have hlen : ∀ (q : List ℕ) (f : ℕ), (gw (q ++ [f])).length = (gw q).length + (f + 1) := by
      intro q f; rw [len_append, length_gw_cons]; simp [gw]
    rw [hlen, hlen] at hl
    have hee : e = e' := by
      rcases n with _ | n
      · rw [List.length_eq_zero_iff.mp hp, List.length_eq_zero_iff.mp hp'] at hl
        simp [gw] at hl; omega
      · have h1 : p ≠ [] := by intro h; rw [h] at hp; simp at hp
        have h2 : p' ≠ [] := by intro h; rw [h] at hp'; simp at hp'
        have := pow_two_odd_cancel (cg_odd ha p h1) (cg_odd ha p' h2) hc'
        omega
    rw [← hee] at hc' hl ⊢
    have hcp : cg a p = cg a p' := mul_left_cancel₀ (pow_ne_zero _ two_ne_zero) hc'
    rw [cg_inj ha n p p' hp hp' (by omega) hcp]

/-- **Lemma 0 (separation).** Two gap lists with `n` gaps and the same length `ℓ`, with
`2^{ℓ−n} ≤ a^k` (stated as `2^ℓ ≤ a^k·2^n`), have distinct `X mod a^{n+k}` unless equal. -/
theorem separation (a : ℕ) (ha3 : 3 ≤ a) (ha : Odd a) {n k ℓ : ℕ} {u u' : List ℕ}
    (hu : u.length = n) (hu' : u'.length = n) (hℓ : (gw u).length = ℓ)
    (hℓ' : (gw u').length = ℓ) (hk : 2 ^ ℓ ≤ a ^ k * 2 ^ n)
    (hX : X a (n + k) u = X a (n + k) u') : u = u' := by
  have haZ : Odd (a : ℤ) := by exact_mod_cast ha
  rw [X_eq_cg a ha, X_eq_cg a ha, hℓ, hℓ'] at hX
  have H2 := two_pow_mul_hh_pow a ha (n + k) ℓ
  have hc : ((cg a u : ℤ) : ZMod (a ^ (n + k))) = ((cg a u' : ℤ) : ZMod (a ^ (n + k))) := by
    linear_combination (2 : ZMod (a ^ (n + k))) ^ ℓ * hX + ((cg a u' : ℤ) - (cg a u : ℤ) :
      ZMod (a ^ (n + k))) * H2
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hc
  have hkZ : (2 : ℤ) ^ ℓ ≤ (a : ℤ) ^ k * 2 ^ n := by exact_mod_cast hk
  have ha3Z : (3 : ℤ) ≤ a := by exact_mod_cast ha3
  have bnd : ∀ w : List ℕ, w.length = n → (gw w).length = ℓ →
      0 ≤ cg a w ∧ cg a w < (a : ℤ) ^ (n + k) := by
    intro w hw hwl
    have hb := cg_bound ha3Z w
    rw [hw, hwl] at hb
    have hc0 := cg_nonneg (by linarith : (0 : ℤ) ≤ a) w
    refine ⟨hc0, ?_⟩
    have hT : (0 : ℤ) < 2 ^ n := by positivity
    have hP : (0 : ℤ) < 2 ^ ℓ := by positivity
    have hB : (0 : ℤ) ≤ (a : ℤ) ^ n := by positivity
    have : (2 : ℤ) ^ n * cg a w < 2 ^ n * ((a : ℤ) ^ n * a ^ k) := by
      nlinarith [mul_le_mul_of_nonneg_left hkZ hB]
    rw [pow_add]
    nlinarith [lt_of_mul_lt_mul_left this hT.le]
  obtain ⟨h0, h1⟩ := bnd u hu hℓ
  obtain ⟨h0', h1'⟩ := bnd u' hu' hℓ'
  have hd : cg (a : ℤ) u' - cg a u = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (by exact_mod_cast hc) ?_
    rw [abs_lt]; push_cast; constructor <;> linarith
  exact cg_inj haZ n u u' hu hu' (by rw [hℓ, hℓ']) (by linarith)

/-- Lemma 0 in the `ℓ_max` form: `ℓ ≤ ℓ_max = n + ⌊log₂ a^k⌋` (`= n + ⌊k·log₂ a⌋`). -/
theorem separation_log (a : ℕ) (ha3 : 3 ≤ a) (ha : Odd a) {n k ℓ : ℕ} {u u' : List ℕ}
    (hu : u.length = n) (hu' : u'.length = n) (hℓ : (gw u).length = ℓ)
    (hℓ' : (gw u').length = ℓ) (hk : ℓ ≤ n + Nat.log 2 (a ^ k))
    (hX : X a (n + k) u = X a (n + k) u') : u = u' := by
  refine separation a ha3 ha hu hu' hℓ hℓ' ?_ hX
  calc 2 ^ ℓ ≤ 2 ^ (n + Nat.log 2 (a ^ k)) := Nat.pow_le_pow_right (by norm_num) hk
    _ = 2 ^ n * 2 ^ Nat.log 2 (a ^ k) := pow_add _ _ _
    _ ≤ 2 ^ n * a ^ k :=
        Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (pow_ne_zero k (by omega)))
    _ = a ^ k * 2 ^ n := mul_comm _ _

variable (a : ℕ) [NeZero a]

lemma exists_s_of_mem_cls (ha : Odd a) {A n k ℓ : ℕ} {Y : ZMod (a ^ (n + k))} {u : List ℕ}
    (hu : u ∈ cls a A n ℓ (red a (Nat.le_add_right n k) Y)) :
    ∃ s, X a (n + k) u = Y + emb a n k s := by
  simp only [cls, mem_filter] at hu
  exact exists_emb a _ _ (by rw [red_X a ha, hu.2.2])

/-- `Σ_s ν_{ℓ,y}(s) = N_ℓ(y)`. -/
theorem sum_nu (ha : Odd a) (A n k ℓ : ℕ) (Y : ZMod (a ^ (n + k))) :
    ∑ s, nu a A n k ℓ Y s = (cls a A n ℓ (red a (Nat.le_add_right n k) Y)).card := by
  simp only [nu, card_filter]
  rw [sum_comm, card_eq_sum_ones]
  refine sum_congr rfl (fun u hu => ?_)
  obtain ⟨s, hs⟩ := exists_s_of_mem_cls a ha hu
  rw [sum_eq_single s]
  · simp [hs]
  · intro s' _ hs'
    have : X a (n + k) u ≠ Y + emb a n k s' := by
      rw [hs]; intro h; exact hs' ((emb_injective a n k) (add_left_cancel h)).symm
    simp [this]
  · simp

omit [NeZero a] in
/-- Under separation, `ν_{ℓ,y}` is a set: `ν(s) ≤ 1`. -/
theorem nu_le_one (ha3 : 3 ≤ a) (ha : Odd a) {A n k ℓ : ℕ} (hk : 2 ^ ℓ ≤ a ^ k * 2 ^ n)
    (Y : ZMod (a ^ (n + k))) (s : ZMod (a ^ k)) : nu a A n k ℓ Y s ≤ 1 := by
  unfold nu
  rw [card_le_one]
  intro u hu u' hu'
  simp only [mem_filter, cls] at hu hu'
  exact separation a ha3 ha (mem_GS.mp hu.1.1).1 (mem_GS.mp hu'.1.1).1 hu.1.2.1 hu'.1.2.1 hk
    (hu.2.trans hu'.2.symm)

/-- Under separation, `Σ_s ν_{ℓ,y}(s)² = N_ℓ(y)` (i.e. `‖ν/N‖₂² = 1/N_ℓ(y)`). -/
theorem sum_nu_sq (ha3 : 3 ≤ a) (ha : Odd a) {A n k ℓ : ℕ} (hk : 2 ^ ℓ ≤ a ^ k * 2 ^ n)
    (Y : ZMod (a ^ (n + k))) :
    ∑ s, nu a A n k ℓ Y s ^ 2 = (cls a A n ℓ (red a (Nat.le_add_right n k) Y)).card := by
  rw [← sum_nu a ha]
  refine sum_congr rfl (fun s _ => ?_)
  have := nu_le_one a ha3 ha (A := A) hk Y s
  interval_cases (nu a A n k ℓ Y s) <;> rfl

end Sep

/-! ## Part 4. Exact localisation (Lemma 1 of l2dim §2): ratio ≤ 1 -/

section Loc
variable (a : ℕ) [NeZero a]

/-- `f_u(z) = Σ_v ρ^{|v|}·[X_u + a^l 2^{−|u|} X_v = z]`, a translated, rotated copy of `μ_d`. -/
noncomputable def fcopy (A : ℕ) (ρ : ℝ) (l d : ℕ) (u : List ℕ) (z : ZMod (a ^ (l + d))) : ℝ :=
  gfun (GS A d) (fun v => ρ ^ (gw v).length)
    (fun v => X a (l + d) u + (a : ZMod (a ^ (l + d))) ^ l * hh a (l + d) ^ (gw u).length *
      X a (l + d) v) z

lemma sum_sq_fcopy (ha : Odd a) (A : ℕ) (ρ : ℝ) (l d : ℕ) (u : List ℕ) :
    ∑ z, fcopy a A ρ l d u z ^ 2 = LamA a A ρ d := by
  unfold fcopy LamA mu
  have h1 := pair_sum_eq (GS A d) (fun v => ρ ^ (gw v).length)
    (fun v => X a (l + d) u + (a : ZMod (a ^ (l + d))) ^ l * hh a (l + d) ^ (gw u).length *
      X a (l + d) v) id
  have h2 := pair_sum_eq (GS A d) (fun v => ρ ^ (gw v).length) (X a d) id
  simp only [id] at h1 h2
  simp_rw [sq]
  rw [← h1, ← h2]
  refine sum_congr rfl (fun v _ => sum_congr rfl (fun v' _ => ?_))
  congr 2
  apply propext
  rw [add_right_inj, apow_hh_X a ha, apow_hh_X a ha, (emb_injective a l d).eq_iff]
  constructor
  · intro h
    have := congrArg (fun x => (2 : ZMod (a ^ d)) ^ (gw u).length * x) h
    have H2 := two_pow_mul_hh_pow a ha d (gw u).length
    linear_combination this - (X a d v' - X a d v) * H2
  · intro h; rw [h]

lemma sum_mul_fcopy_le (ha : Odd a) (A : ℕ) (ρ : ℝ) (l d : ℕ) (u u' : List ℕ) :
    ∑ z, fcopy a A ρ l d u z * fcopy a A ρ l d u' z ≤ LamA a A ρ d := by
  have hu := sum_sq_fcopy a ha A ρ l d u
  have hu' := sum_sq_fcopy a ha A ρ l d u'
  have : ∀ z, fcopy a A ρ l d u z * fcopy a A ρ l d u' z ≤
      (fcopy a A ρ l d u z ^ 2 + fcopy a A ρ l d u' z ^ 2) / 2 := by
    intro z; nlinarith [sq_nonneg (fcopy a A ρ l d u z - fcopy a A ρ l d u' z)]
  calc ∑ z, fcopy a A ρ l d u z * fcopy a A ρ l d u' z
      ≤ ∑ z, (fcopy a A ρ l d u z ^ 2 + fcopy a A ρ l d u' z ^ 2) / 2 :=
        sum_le_sum (fun z _ => this z)
    _ = LamA a A ρ d := by rw [← sum_div, sum_add_distrib, hu, hu']; ring

omit [NeZero a] in
/-- On the ball `y`, `μ_{l+d} = Σ_{u : X_u = y} ρ^{|u|}·f_u`. -/
lemma mu_ball (ha : Odd a) (A : ℕ) (ρ : ℝ) (l d : ℕ) (y : ZMod (a ^ l))
    (z : ZMod (a ^ (l + d))) (hz : red a (Nat.le_add_right l d) z = y) :
    mu a A ρ (l + d) z =
      ∑ u ∈ (GS A l).filter (fun u => X a l u = y), ρ ^ (gw u).length * fcopy a A ρ l d u z := by
  rw [mu_add, sum_filter]
  refine sum_congr rfl (fun u hu => ?_)
  have hul : u.length = l := (mem_GS.mp hu).1
  split_ifs with hy
  · unfold fcopy gfun
    rw [mul_sum]
    refine sum_congr rfl (fun v _ => ?_)
    rw [X_append, hul, len_append, pow_add ρ]
    split_ifs <;> simp
  · refine sum_eq_zero (fun v _ => ?_)
    have : X a (l + d) (u ++ v) ≠ z := by
      intro he; apply hy; rw [← hz, ← he, red_X_append a ha hul]
    simp [this]

/-- **Lemma 1 (exact localisation).** For every ball `I = y + a^l ZMod` and every `d`:
`Σ_{I' ⊂ I at level l+d} μ(I')² ≤ μ(I)²·Λ_d` (`ρ ≥ 0`). -/
theorem localisation (ha : Odd a) (A : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (l d : ℕ) (y : ZMod (a ^ l)) :
    ∑ z ∈ univ.filter (fun z : ZMod (a ^ (l + d)) => red a (Nat.le_add_right l d) z = y),
      mu a A ρ (l + d) z ^ 2 ≤ mu a A ρ l y ^ 2 * LamA a A ρ d := by
  set C := (GS A l).filter (fun u => X a l u = y)
  set w : List ℕ → ℝ := fun u => ρ ^ (gw u).length
  set F : ZMod (a ^ (l + d)) → ℝ := fun z => ∑ u ∈ C, w u * fcopy a A ρ l d u z
  have hw : ∀ u, 0 ≤ w u := fun u => pow_nonneg hρ _
  have hmuy : mu a A ρ l y = ∑ u ∈ C, w u := by
    unfold mu gfun; rw [sum_filter]
  calc ∑ z ∈ univ.filter (fun z : ZMod (a ^ (l + d)) => red a (Nat.le_add_right l d) z = y),
        mu a A ρ (l + d) z ^ 2
      = ∑ z ∈ univ.filter (fun z : ZMod (a ^ (l + d)) => red a (Nat.le_add_right l d) z = y),
          F z ^ 2 := by
        refine sum_congr rfl (fun z hz => ?_)
        rw [mu_ball a ha A ρ l d y z (mem_filter.mp hz).2]
    _ ≤ ∑ z, F z ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun z _ _ => sq_nonneg _)
    _ = ∑ u ∈ C, ∑ u' ∈ C, w u * w u' *
          ∑ z, fcopy a A ρ l d u z * fcopy a A ρ l d u' z := by
        have hF : ∀ z, F z ^ 2 = ∑ u ∈ C, ∑ u' ∈ C,
            w u * w u' * (fcopy a A ρ l d u z * fcopy a A ρ l d u' z) := by
          intro z
          simp only [F]
          rw [sq, sum_mul_sum]
          exact sum_congr rfl (fun u _ => sum_congr rfl (fun u' _ => by ring))
        simp_rw [hF, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl (fun u _ => ?_)
        rw [sum_comm]
    _ ≤ ∑ u ∈ C, ∑ u' ∈ C, w u * w u' * LamA a A ρ d := by
        refine sum_le_sum (fun u _ => sum_le_sum (fun u' _ => ?_))
        exact mul_le_mul_of_nonneg_left (sum_mul_fcopy_le a ha A ρ l d u u')
          (mul_nonneg (hw u) (hw u'))
    _ = mu a A ρ l y ^ 2 * LamA a A ρ d := by
        rw [hmuy, sq, sum_mul_sum, sum_mul]
        refine sum_congr rfl (fun u _ => ?_)
        rw [sum_mul]

/-- Corollary: sub-multiplicativity `Λ_{l+d} ≤ Λ_l·Λ_d` for every odd `a` (sum Lemma 1 over `y`). -/
theorem LamA_submul (ha : Odd a) (A : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (l d : ℕ) :
    LamA a A ρ (l + d) ≤ LamA a A ρ l * LamA a A ρ d := by
  unfold LamA
  rw [← sum_fiberwise univ (red a (Nat.le_add_right l d)), sum_mul]
  exact sum_le_sum (fun y _ => localisation a ha A hρ l d y)

end Loc

/-! ## Part 5. Many-fold sums contain a coset (Lemma 3 of l2dim §2)

In `ZMod (a^D)` (`a` prime) the subgroups are the chain `a^t·ZMod (a^D)`; the subgroup of order
`a^e` is `a^{D−e}·ZMod (a^D)`. -/

section Coset
variable (a : ℕ) [NeZero a]

/-- Subset sums of elements `a^t·(unit)` fill `a^t·ZMod (a^D)` once there are `≥ a^D` of them. -/
theorem subset_sums_fill {ι : Type*} [DecidableEq ι] (D t : ℕ) (δ : ι → ZMod (a ^ D))
    (J : Finset ι) (hδ : ∀ i ∈ J, ∃ w : ZMod (a ^ D), IsUnit w ∧ δ i = (a : ZMod (a ^ D)) ^ t * w)
    (hJ : a ^ D ≤ J.card) (y : ZMod (a ^ D)) :
    ∃ S ⊆ J, ∑ i ∈ S, δ i = (a : ZMod (a ^ D)) ^ t * y := by
  classical
  set T : Finset (ZMod (a ^ D)) := univ.image (fun y => (a : ZMod (a ^ D)) ^ t * y)
  let SS : Finset ι → Finset (ZMod (a ^ D)) := fun J' => J'.powerset.image (fun S => ∑ i ∈ S, δ i)
  have hT_add : ∀ x ∈ T, ∀ x' ∈ T, x + x' ∈ T := by
    intro x hx x' hx'
    obtain ⟨y, -, rfl⟩ := mem_image.mp hx
    obtain ⟨y', -, rfl⟩ := mem_image.mp hx'
    exact mem_image.mpr ⟨y + y', mem_univ _, by ring⟩
  have hT0 : (0 : ZMod (a ^ D)) ∈ T := mem_image.mpr ⟨0, mem_univ _, by ring⟩
  have hSS_T : ∀ J' ⊆ J, SS J' ⊆ T := by
    intro J' hJ' x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    refine sum_induction _ (· ∈ T) (fun x x' hx hx' => hT_add x hx x' hx') hT0 (fun i hi => ?_)
    obtain ⟨w, -, hw⟩ := hδ i (hJ' (mem_powerset.mp hS hi))
    exact mem_image.mpr ⟨w, mem_univ _, hw.symm⟩
  have hmono : ∀ J' (i : ι), SS J' ⊆ SS (insert i J') := by
    intro J' i x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    exact mem_image.mpr ⟨S, mem_powerset.mpr ((mem_powerset.mp hS).trans (subset_insert _ _)), rfl⟩
  have hshift : ∀ J' (i : ι), i ∉ J' → ∀ x ∈ SS J', x + δ i ∈ SS (insert i J') := by
    intro J' i hi x hx
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hx
    have hiS : i ∉ S := fun h => hi (mem_powerset.mp hS h)
    refine mem_image.mpr ⟨insert i S, mem_powerset.mpr (insert_subset_insert _
      (mem_powerset.mp hS)), ?_⟩
    rw [sum_insert hiS, add_comm]
  have h0 : ∀ J', (0 : ZMod (a ^ D)) ∈ SS J' :=
    fun J' => mem_image.mpr ⟨∅, empty_mem_powerset _, sum_empty⟩
  have main : ∀ J' ⊆ J, SS J' = T ∨ J'.card < (SS J').card := by
    intro J' hJ'
    induction J' using Finset.induction_on with
    | empty => right; simp only [card_empty]; exact card_pos.mpr ⟨0, h0 ∅⟩
    | insert i J' hi ih =>
      have hJ'' : J' ⊆ J := (subset_insert _ _).trans hJ'
      have hsub := hSS_T _ hJ'
      rcases ih hJ'' with h | h
      · left; exact Subset.antisymm hsub (h ▸ hmono J' i)
      · by_cases hT : SS (insert i J') = T
        · left; exact hT
        · right
          have hne : SS J' ≠ T := fun h' => hT (Subset.antisymm hsub (h' ▸ hmono J' i))
          -- some shift leaves `SS J'`
          have hex : ∃ x ∈ SS J', x + δ i ∉ SS J' := by
            by_contra hcon
            push Not at hcon
            obtain ⟨w, hw, hδi⟩ := hδ i (hJ' (mem_insert_self _ _))
            have hn : ∀ n : ℕ, (n : ZMod (a ^ D)) * δ i ∈ SS J' := by
              intro n
              induction n with
              | zero => simp only [Nat.cast_zero, zero_mul]; exact h0 J'
              | succ n ihn => have := hcon _ ihn; rw [Nat.cast_succ, add_mul, one_mul]; exact this
            apply hne
            refine Subset.antisymm (hSS_T _ hJ'') (fun x hx => ?_)
            obtain ⟨y, -, rfl⟩ := mem_image.mp hx
            obtain ⟨u, rfl⟩ := hw
            have := hn ((↑u⁻¹ : ZMod (a ^ D)) * y).val
            rw [ZMod.natCast_zmod_val, hδi] at this
            have e : (↑u⁻¹ : ZMod (a ^ D)) * y * ((a : ZMod (a ^ D)) ^ t * ↑u) =
                (a : ZMod (a ^ D)) ^ t * y := by
              rw [show (↑u⁻¹ : ZMod (a ^ D)) * y * ((a : ZMod (a ^ D)) ^ t * ↑u) =
                (a : ZMod (a ^ D)) ^ t * y * (↑u⁻¹ * ↑u) by ring, Units.inv_mul, mul_one]
            rwa [e] at this
          obtain ⟨x, hx, hx'⟩ := hex
          have hsub2 : insert (x + δ i) (SS J') ⊆ SS (insert i J') :=
            insert_subset (hshift J' i hi x hx) (hmono J' i)
          have := card_le_card hsub2
          rw [card_insert_of_notMem hx', card_insert_of_notMem hi] at *
          omega
  have hSST : SS J = T := by
    rcases main J Subset.rfl with h | h
    · exact h
    · exfalso
      have := card_le_univ (SS J)
      rw [ZMod.card] at this
      omega
  have hy : (a : ZMod (a ^ D)) ^ t * y ∈ SS J := hSST ▸ mem_image.mpr ⟨y, mem_univ _, rfl⟩
  obtain ⟨S, hS, hS'⟩ := mem_image.mp hy
  exact ⟨S, mem_powerset.mp hS, hS'⟩

/-- A set with more than `a^{e−1}` elements (`1 ≤ e ≤ D`) contains two elements whose
difference is `a^t·(unit)` with `t ≤ D − e`. -/
theorem exists_good_diff (hp : a.Prime) {D e : ℕ} (he1 : 1 ≤ e) (he : e ≤ D)
    (C : Finset (ZMod (a ^ D))) (hC : a ^ e < a * C.card) :
    ∃ c ∈ C, ∃ c' ∈ C, ∃ t ≤ D - e, ∃ w : ZMod (a ^ D), IsUnit w ∧
      c' - c = (a : ZMod (a ^ D)) ^ t * w := by
  have hCne : C.Nonempty := by
    rw [← card_pos]; by_contra h; push Not at h
    have : C.card = 0 := by omega
    rw [this] at hC; simp at hC
  obtain ⟨c0, hc0⟩ := hCne
  have hsplit : a ^ D = a ^ (D - e + 1) * a ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  by_cases hall : ∀ c ∈ C, a ^ (D - e + 1) ∣ (c - c0).val
  · exfalso
    have hsub : C ⊆ (range (a ^ (e - 1))).image
        (fun j => c0 + ((a ^ (D - e + 1) * j : ℕ) : ZMod (a ^ D))) := by
      intro c hc
      obtain ⟨j, hj⟩ := hall c hc
      have hlt := ZMod.val_lt (c - c0)
      rw [hj, hsplit] at hlt
      refine mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_of_mul_lt_mul_left hlt), ?_⟩
      rw [← hj, ZMod.natCast_zmod_val]; ring
    have h1 := card_le_card hsub
    have h2 := card_image_le (s := range (a ^ (e - 1)))
      (f := fun j => c0 + ((a ^ (D - e + 1) * j : ℕ) : ZMod (a ^ D)))
    rw [card_range] at h2
    have h3 : a ^ e = a * a ^ (e - 1) := by rw [← pow_succ']; congr 1; omega
    have : a * C.card ≤ a * a ^ (e - 1) := Nat.mul_le_mul_left _ (h1.trans h2)
    omega
  · push Not at hall
    obtain ⟨c, hc, hnd⟩ := hall
    have hv0 : (c - c0).val ≠ 0 := by intro h; rw [h] at hnd; exact hnd (dvd_zero _)
    obtain ⟨t, m, hm, hvm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv0 a hp.one_lt.ne'
    refine ⟨c0, hc0, c, hc, t, ?_, (m : ZMod (a ^ D)), ?_, ?_⟩
    · by_contra ht; push Not at ht
      exact hnd (hvm ▸ Dvd.dvd.mul_right (pow_dvd_pow a (by omega)) m)
    · rw [ZMod.isUnit_iff_coprime]
      exact Nat.Coprime.pow_right _ ((Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hm))
    · rw [← ZMod.natCast_zmod_val (c - c0), hvm]; push_cast; ring

/-- **Lemma 3 (many-fold sums contain a coset).** `a` prime, `e ≤ D`, `C_1, …, C_k ⊂ ZMod (a^D)`
with `|C_i| > a^{e−1}` (stated `a^e < a·|C_i|`, which for `e = 0` means `C_i ≠ ∅`) and
`k ≥ D·a^D`. Then `C_1 + ⋯ + C_k` contains a coset `x + a^{D−e}·ZMod (a^D)` of the subgroup of
order `a^e`. -/
theorem coset_lemma (hp : a.Prime) {D e k : ℕ} (he : e ≤ D) (C : Fin k → Finset (ZMod (a ^ D)))
    (hC : ∀ i, a ^ e < a * (C i).card) (hk : D * a ^ D ≤ k) :
    ∃ x : ZMod (a ^ D), ∀ z : ZMod (a ^ D), ∃ c : Fin k → ZMod (a ^ D),
      (∀ i, c i ∈ C i) ∧ ∑ i, c i = x + (a : ZMod (a ^ D)) ^ (D - e) * z := by
  classical
  rcases Nat.eq_zero_or_pos e with rfl | he1
  · -- the coset is a point
    have hne : ∀ i, (C i).Nonempty := by
      intro i; rw [← card_pos]; by_contra h; push Not at h
      have : (C i).card = 0 := by omega
      have := hC i; simp_all
    choose c hc using hne
    refine ⟨∑ i, c i, fun z => ⟨c, hc, ?_⟩⟩
    rw [Nat.sub_zero, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]
  · choose c hc c' hc' t ht w hw hδ using fun i => exists_good_diff a hp he1 he (C i) (hC i)
    have hD : 1 ≤ D := le_trans he1 he
    have hmaps : ∀ i ∈ (univ : Finset (Fin k)), t i ∈ range (D - e + 1) :=
      fun i _ => mem_range.mpr (Nat.lt_succ_of_le (ht i))
    have hcard : (range (D - e + 1)).card * (a ^ D - 1) < (univ : Finset (Fin k)).card := by
      rw [card_range, card_univ, Fintype.card_fin]
      have h1 : 1 ≤ a ^ D := Nat.one_le_pow _ _ hp.pos
      calc (D - e + 1) * (a ^ D - 1) ≤ D * (a ^ D - 1) := Nat.mul_le_mul_right _ (by omega)
        _ < D * a ^ D := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ ≤ k := hk
    obtain ⟨t0, ht0, hfib⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hcard
    have ht0le : t0 ≤ D - e := Nat.lt_succ_iff.mp (mem_range.mp ht0)
    set J := (univ : Finset (Fin k)).filter (fun i => t i = t0)
    have hJ : a ^ D ≤ J.card := by have := Nat.one_le_pow D a hp.pos; omega
    refine ⟨∑ i, c i, fun z => ?_⟩
    obtain ⟨S, hSJ, hS⟩ := subset_sums_fill a D t0 (fun i => c' i - c i) J
      (fun i hi => ⟨w i, hw i, by rw [hδ i, (mem_filter.mp hi).2]⟩) hJ
      ((a : ZMod (a ^ D)) ^ (D - e - t0) * z)
    refine ⟨fun i => if i ∈ S then c' i else c i, fun i => ?_, ?_⟩
    · show (if i ∈ S then c' i else c i) ∈ C i
      split_ifs; exacts [hc' i, hc i]
    · have : ∀ i, (if i ∈ S then c' i else c i) = c i + if i ∈ S then c' i - c i else 0 := by
        intro i; split_ifs <;> ring
      simp_rw [this]
      rw [sum_add_distrib, sum_ite_mem, univ_inter, hS, ← mul_assoc, ← pow_add,
        Nat.add_sub_cancel' ht0le]

end Coset

end CollatzConjecture.Ledger.AdicL2Lemmas
