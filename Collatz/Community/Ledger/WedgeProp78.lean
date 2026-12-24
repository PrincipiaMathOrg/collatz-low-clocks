import Mathlib
import Collatz.Community.Ledger.TaoProp78Slack
import Collatz.Community.Ledger.SlopedProp78Depth
import Collatz.Community.Ledger.RealPlaceBlocks

/-! # Real-place wedge theorem: line-relative block depth (n-2129967883 §2, Theorem R)

Part lean-3583b0b09010. Let `σ = log₂ 9`, `Λ(a) = σ a + β`, `e = x + K`. If below the line `Λ`, in
the window `x ≤ a < e`, `Bad` agrees with `B0` (R1), and every point of `B0` lies in a `5`-collared
block of `B0` whose top row is below `Λ(a) + 1` at window points (R2), then for `4 ≤ S ≤ 2K` and a
start at line distance `d₀ = Λ(x) - y ∈ [(4-σ)K + S/4, (4-σ)K + 3S/4 - 1]`:
`K^A Q_K(x, y) ≤ C (S+1)^A + 2 K^A e^{-S²/(192K)}` (`wedge_prop78`). No digit-run input is used.

**Proof** (paper: @mali, n-2129967883 §2).
* (i) `Shr B0 e S`: the union of the shrunk triangles `Tri j l (max u (9^{j-e} 2^{-S}))` of the blocks
  of `B0`; each is a `5`-collared block of `Shr` (`shr_blocks`, via `blk_corner`).
* (ii) A window point of a shrunk triangle has `2^{l-c-S} ≤ 9^{e-a}`, hence `5 (l-c) < 16 (e-a) + 5S`
  since `9^5 < 2^16` (`five_lt`): the slack clause of `TaoProp78Slack.tao_prop78_slack`.
* (iii) On the wedge `P = {x ≤ a < e, Λ(a) + 1 - S - σ(e-a) ≤ c < Λ(a)}`, `Bad = Shr` (`agree_wedge`).
* (iv) `Ψ_k = ρ₊^k e^{θ(c-Λ(a))} + ρ₋^k e^{-θ(c-Λ(a)-1+S+σ(e-a))}`, `ρ₊ = e^{-σθ} ρ(e^θ)`,
  `ρ₋ = e^{2σθ} ρ(e^{-θ})`, `ρ(z) = z²/(2-z)²`, solves the walk exactly (`psi_step`), is `≥ 1`
  off `P` (`psi_ge_one`, from `ρ(e^{±θ}) ≥ e^{±4θ}`), and for `θ = S/(24K) ≤ 1/10` its start value is
  `≤ 2 e^{-S²/(192K)}` (`psi_start`, from `ρ(e^θ) ≤ e^{4θ+3θ²}`, `ρ(e^{-θ}) ≤ e^{-4θ+3θ²}`).
* (v) `SlopedProp78Depth.qrec_compare` and `tao_prop78_slack` for `Shr`.

`real_place_wedge`: the instance `Bad = {j, l ≥ 1, |thZ t j l| ≤ eps}`, `B0 = RBlack t`,
`β = (t-2) log₂ 3` ((R1) from `half_lt_rawZ_iff_line`, (R2) from `rblack_blk`).

Collatz is not proved; `noNontrivialCycle` and `noDivergentOrbit` are not discharged. -/

namespace CollatzConjecture.WedgeProp78
open Real CollatzConjecture.TaoGeom CollatzConjecture.TaoWalk

/-! ### Calculus: the Pascal moment generating function near `0` -/

lemma exp_up {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    exp θ ≤ 1 + θ + θ ^ 2 / 2 + 2 / 9 * θ ^ 3 := by
  have h := Real.exp_bound (x := θ) (by rw [abs_of_nonneg h0]; exact h1) (n := 3) (by norm_num)
  have hs : ∑ i ∈ Finset.range 3, θ ^ i / (Nat.factorial i : ℝ) = 1 + θ + θ ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hs, abs_of_nonneg h0] at h
  have := (abs_le.mp h).2
  norm_num [Nat.factorial] at this
  linarith

lemma exp_neg_up {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    exp (-θ) ≤ 1 - θ + θ ^ 2 / 2 + 2 / 9 * θ ^ 3 := by
  have h := Real.exp_bound (x := -θ) (by rw [abs_neg, abs_of_nonneg h0]; exact h1) (n := 3)
    (by norm_num)
  have hs : ∑ i ∈ Finset.range 3, (-θ) ^ i / (Nat.factorial i : ℝ) = 1 - θ + θ ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  rw [hs, abs_neg, abs_of_nonneg h0] at h
  have := (abs_le.mp h).2
  norm_num [Nat.factorial] at this
  linarith

/-- `ρ(e^θ) ≤ e^{4θ + 3θ²}` for `0 ≤ θ ≤ 1/10`. -/
lemma rho_plus_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10) :
    exp θ ^ 2 / (2 - exp θ) ^ 2 ≤ exp (4 * θ + 3 * θ ^ 2) := by
  have hz := exp_up h0 (by linarith)
  have hz1 : 1 ≤ exp θ := one_le_exp h0
  set v := θ + 3 / 2 * θ ^ 2 with hv
  have hF : 1 + v + v ^ 2 / 2 ≤ exp v := quadratic_le_exp_of_nonneg (by positivity)
  have hp : 0 < 2 - exp θ := by nlinarith
  have hkey : 1 ≤ (2 - exp θ) * exp v := by
    have hp' : 1 - θ - θ ^ 2 / 2 - 2 / 9 * θ ^ 3 ≤ 2 - exp θ := by linarith
    have hpos : 0 < 1 - θ - θ ^ 2 / 2 - 2 / 9 * θ ^ 3 := by nlinarith
    calc (1 : ℝ) ≤ (1 - θ - θ ^ 2 / 2 - 2 / 9 * θ ^ 3) * (1 + v + v ^ 2 / 2) := by
          rw [hv]; nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5, pow_nonneg h0 6,
            mul_nonneg h0 (pow_nonneg h0 2)]
      _ ≤ (2 - exp θ) * exp v := mul_le_mul hp' hF (by positivity) hp.le
  have he : exp (4 * θ + 3 * θ ^ 2) = (exp θ * exp v) ^ 2 := by
    rw [← exp_add, ← exp_nat_mul]; congr 1; rw [hv]; push_cast; ring
  rw [he, div_le_iff₀ (by positivity)]
  have : exp θ ≤ exp θ * exp v * (2 - exp θ) := by nlinarith [exp_pos θ]
  have h2 : exp θ ^ 2 ≤ (exp θ * exp v * (2 - exp θ)) ^ 2 :=
    pow_le_pow_left₀ (exp_pos θ).le this 2
  nlinarith [h2]

/-- `ρ(e^{-θ}) ≤ e^{-4θ + 3θ²}` for `0 ≤ θ ≤ 1/10`. -/
lemma rho_minus_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10) :
    exp (-θ) ^ 2 / (2 - exp (-θ)) ^ 2 ≤ exp (-4 * θ + 3 * θ ^ 2) := by
  have hw := exp_neg_up h0 (by linarith)
  have hz := exp_up h0 (by linarith)
  have hw1 : exp (-θ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hF : 1 + 3 / 2 * θ ^ 2 ≤ exp (3 / 2 * θ ^ 2) := by
    have := add_one_le_exp (3 / 2 * θ ^ 2); linarith
  have hp : 0 < 2 - exp (-θ) := by linarith
  -- key: e^θ ≤ (2 - e^{-θ}) e^{3θ²/2}
  have hkey : exp θ ≤ (2 - exp (-θ)) * exp (3 / 2 * θ ^ 2) := by
    have hp' : 1 + θ - θ ^ 2 / 2 - 2 / 9 * θ ^ 3 ≤ 2 - exp (-θ) := by linarith
    have hpos : 0 < 1 + θ - θ ^ 2 / 2 - 2 / 9 * θ ^ 3 := by nlinarith
    calc exp θ ≤ 1 + θ + θ ^ 2 / 2 + 2 / 9 * θ ^ 3 := hz
      _ ≤ (1 + θ - θ ^ 2 / 2 - 2 / 9 * θ ^ 3) * (1 + 3 / 2 * θ ^ 2) := by
          nlinarith [pow_nonneg h0 3, pow_nonneg h0 4, pow_nonneg h0 5,
            mul_nonneg h0 (pow_nonneg h0 2)]
      _ ≤ (2 - exp (-θ)) * exp (3 / 2 * θ ^ 2) := mul_le_mul hp' hF (by positivity) hp.le
  -- e^{-2θ + 3θ²/2} = e^{-θ} e^{-θ} e^{3θ²/2}; want e^{-θ} ≤ (2-e^{-θ}) e^{-2θ+3θ²/2}
  have hw' : exp (-θ) ≤ (2 - exp (-θ)) * exp (-2 * θ + 3 / 2 * θ ^ 2) := by
    have e1 : exp (-2 * θ + 3 / 2 * θ ^ 2) = exp (-θ) * exp (-θ) * exp (3 / 2 * θ ^ 2) := by
      rw [← exp_add, ← exp_add]; ring_nf
    have e2 : exp (-θ) * exp θ = 1 := by rw [← exp_add]; simp
    rw [e1]
    have hpos := exp_pos (-θ)
    calc exp (-θ) = exp (-θ) * exp (-θ) * exp θ := by rw [mul_assoc, e2, mul_one]
      _ ≤ exp (-θ) * exp (-θ) * ((2 - exp (-θ)) * exp (3 / 2 * θ ^ 2)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = _ := by ring
  have he : exp (-4 * θ + 3 * θ ^ 2) = (exp (-2 * θ + 3 / 2 * θ ^ 2)) ^ 2 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [he, div_le_iff₀ (by positivity)]
  have h2 : exp (-θ) ^ 2 ≤ ((2 - exp (-θ)) * exp (-2 * θ + 3 / 2 * θ ^ 2)) ^ 2 :=
    pow_le_pow_left₀ (exp_pos _).le hw' 2
  nlinarith [h2]

/-- `e^{4t} ≤ ρ(e^t)` when `0 < e^t < 2`. -/
lemma rho_ge (t : ℝ) (h2 : exp t < 2) : exp (4 * t) ≤ exp t ^ 2 / (2 - exp t) ^ 2 := by
  have hz := exp_pos t
  have hp : 0 < 2 - exp t := by linarith
  have h4 : exp (4 * t) = exp t ^ 4 := by rw [← exp_nat_mul]; norm_num
  rw [h4, le_div_iff₀ (by positivity)]
  have hq : exp t * (2 - exp t) ≤ 1 := by nlinarith [sq_nonneg (exp t - 1)]
  have hq0 : 0 ≤ exp t * (2 - exp t) := by positivity
  have : (exp t * (2 - exp t)) ^ 2 ≤ 1 := by nlinarith
  nlinarith [pow_pos hz 2]

/-! ### Shrunk blocks -/

/-- The shrink factor `9^{j-e} 2^{-S}`. -/
noncomputable def sh (e : ℤ) (S : ℕ) (j : ℤ) : ℝ := (9 : ℝ) ^ (j - e) * (2 : ℝ) ^ (-(S : ℤ))

lemma sh_pos (e : ℤ) (S : ℕ) (j : ℤ) : 0 < sh e S j := by unfold sh; positivity

lemma tri_max {j l a c : ℤ} {u v : ℝ} :
    Tri j l (max u v) a c ↔ Tri j l u a c ∧ Tri j l v a c := by
  simp only [tri_iff]
  have h0 : ∀ p q : ℕ, (0 : ℝ) ≤ (9 : ℝ) ^ p * 2 ^ q := fun p q => by positivity
  rw [mul_max_of_nonneg _ _ (h0 _ _), max_le_iff]
  tauto

/-- Membership in the triangle of size `sh`: `2^{l-c-S} ≤ 9^{e-a}`. -/
lemma tri_sh {e : ℤ} {S : ℕ} {j l a c : ℤ} :
    Tri j l (sh e S j) a c ↔ j ≤ a ∧ c ≤ l ∧ (2 : ℝ) ^ (l - c - S) ≤ (9 : ℝ) ^ (e - a) := by
  rw [tri_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have e1 : (9 : ℝ) ^ (a - j).toNat = (9 : ℝ) ^ (a - j) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    have e2 : (2 : ℝ) ^ (l - c).toNat = (2 : ℝ) ^ (l - c) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [e1, e2] at h3
    unfold sh at h3
    have hx : (9 : ℝ) ^ (a - j) * 2 ^ (l - c) * ((9 : ℝ) ^ (j - e) * 2 ^ (-(S : ℤ))) =
        (2 : ℝ) ^ (l - c - S) / (9 : ℝ) ^ (e - a) := by
      rw [div_eq_mul_inv, ← zpow_neg]
      rw [show l - c - (S : ℤ) = (l - c) + (-(S : ℤ)) by ring, zpow_add₀ (by norm_num),
        show -(e - a) = (a - j) + (j - e) by ring, zpow_add₀ (by norm_num)]
      ring
    rw [hx, div_le_one (by positivity)] at h3
    exact h3
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    have e1 : (9 : ℝ) ^ (a - j).toNat = (9 : ℝ) ^ (a - j) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    have e2 : (2 : ℝ) ^ (l - c).toNat = (2 : ℝ) ^ (l - c) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [e1, e2]
    unfold sh
    have hx : (9 : ℝ) ^ (a - j) * 2 ^ (l - c) * ((9 : ℝ) ^ (j - e) * 2 ^ (-(S : ℤ))) =
        (2 : ℝ) ^ (l - c - S) / (9 : ℝ) ^ (e - a) := by
      rw [div_eq_mul_inv, ← zpow_neg]
      rw [show l - c - (S : ℤ) = (l - c) + (-(S : ℤ)) by ring, zpow_add₀ (by norm_num),
        show -(e - a) = (a - j) + (j - e) by ring, zpow_add₀ (by norm_num)]
      ring
    rw [hx, div_le_one (by positivity)]
    exact h3

/-- `2^m ≤ 9^n` with `n ≥ 1` gives `5 m < 16 n`, since `9^5 < 2^16`. -/
lemma five_lt {m n : ℤ} (hn : 1 ≤ n) (h : (2 : ℝ) ^ m ≤ (9 : ℝ) ^ n) : 5 * m < 16 * n := by
  rcases le_or_gt m 0 with hm | hm
  · omega
  · obtain ⟨M, rfl⟩ : ∃ M : ℕ, m = M := ⟨m.toNat, by omega⟩
    obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by omega⟩
    rw [zpow_natCast, zpow_natCast] at h
    have h' : 2 ^ M ≤ 9 ^ N := by exact_mod_cast h
    have h5 : 2 ^ (5 * M) ≤ 9 ^ (5 * N) := by
      rw [pow_mul', pow_mul']; exact Nat.pow_le_pow_left h' 5
    have hN : 1 ≤ N := by omega
    have h9 : 9 ^ (5 * N) < 2 ^ (16 * N) := by
      rw [pow_mul, pow_mul]; exact Nat.pow_lt_pow_left (by norm_num) (by omega)
    have := lt_of_le_of_lt h5 h9
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
    omega

/-- The union of the shrunk blocks of `B0`. -/
def Shr (B0 : ℤ → ℤ → Prop) (e : ℤ) (S : ℕ) (a c : ℤ) : Prop :=
  ∃ j l : ℤ, ∃ u : ℝ, Blk B0 5 j l u ∧ Tri j l (max u (sh e S j)) a c

/-- Steps (i), (ii): every point of `Shr` lies in a block of `Shr` that meets the slack clause. -/
theorem shr_blocks (B0 : ℤ → ℤ → Prop) (e x0 : ℤ) (S : ℕ) :
    ∀ a c, Shr B0 e S a c → ∃ j l : ℤ, ∃ u : ℝ, Blk (Shr B0 e S) 5 j l u ∧ Tri j l u a c ∧
      (x0 ≤ a → a < e → 5 * (l - c) < 16 * (e - a) + 5 * (S : ℤ)) := by
  rintro a c ⟨j, l, u, B, hT⟩
  refine ⟨j, l, max u (sh e S j), ⟨lt_max_of_lt_left B.pos, fun a' c' h => ⟨j, l, u, B, h⟩, ?_⟩,
    hT, fun _ hae => ?_⟩
  · intro x y x0' y0' h0 hx hy hb
    obtain ⟨j2, l2, u2, B2, hT2⟩ := hb
    have hT2u := (tri_max.mp hT2).1
    have hT2s := (tri_max.mp hT2).2
    have hxy : Tri j l u x y := B.collar x y x0' y0' (tri_max.mp h0).1 hx hy (B2.sub x y hT2u)
    obtain ⟨rfl, rfl⟩ := blk_corner B B2 (by norm_num) hxy hT2u
    exact tri_max.mpr ⟨hxy, hT2s⟩
  · obtain ⟨-, -, h⟩ := tri_sh.mp (tri_max.mp hT).2
    have := five_lt (by omega) h
    omega

/-! ### The line `c = σ a + β` -/

lemma sig_lt_four : Real.logb 2 9 < 4 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]; norm_num

lemma two_lt_sig : 2 < Real.logb 2 9 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]; norm_num

lemma two_rpow_sig (n : ℤ) : (2 : ℝ) ^ (Real.logb 2 9 * n) = (9 : ℝ) ^ n := by
  rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_intCast]

/-- Step (iii): on the wedge, `Bad = Shr B0`. -/
theorem agree_wedge {Bad B0 : ℤ → ℤ → Prop} {β : ℝ} {S : ℕ} {x e : ℤ}
    (hR1 : ∀ a c : ℤ, x ≤ a → a < e → (c : ℝ) < Real.logb 2 9 * a + β → (Bad a c ↔ B0 a c))
    (hR2 : ∀ a c : ℤ, B0 a c → ∃ j l : ℤ, ∃ u : ℝ, Blk B0 5 j l u ∧ Tri j l u a c ∧
      (x ≤ a → a < e → (l : ℝ) < Real.logb 2 9 * a + β + 1))
    {a c : ℤ} (hxa : x ≤ a) (hae : a < e)
    (hlo : Real.logb 2 9 * a + β + 1 - S - Real.logb 2 9 * (e - a) ≤ c)
    (hhi : (c : ℝ) < Real.logb 2 9 * a + β) : Bad a c ↔ Shr B0 e S a c := by
  constructor
  · intro hb
    obtain ⟨j, l, u, B, hT, hl⟩ := hR2 a c ((hR1 a c hxa hae hhi).mp hb)
    have hl' := hl hxa hae
    refine ⟨j, l, u, B, tri_max.mpr ⟨hT, tri_sh.mpr ⟨(tri_iff.mp hT).1, (tri_iff.mp hT).2.1, ?_⟩⟩⟩
    have hlt : (((l - c - S : ℤ)) : ℝ) < Real.logb 2 9 * ((e - a : ℤ) : ℝ) := by
      push_cast; linarith
    rw [← two_rpow_sig, ← Real.rpow_intCast]
    exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hlt).le
  · rintro ⟨j, l, u, B, hT⟩
    exact (hR1 a c hxa hae hhi).mpr (B.sub a c (tri_max.mp hT).1)

/-! ### The two exit potentials -/

/-- `ρ₊ = e^{-σθ} ρ(e^θ)` and `ρ₋ = e^{2σθ} ρ(e^{-θ})`, `ρ(z) = z²/(2-z)²`. -/
noncomputable def rp (θ : ℝ) : ℝ := exp (-(Real.logb 2 9 * θ)) * (exp θ ^ 2 / (2 - exp θ) ^ 2)
noncomputable def rm (θ : ℝ) : ℝ :=
  exp (2 * Real.logb 2 9 * θ) * (exp (-θ) ^ 2 / (2 - exp (-θ)) ^ 2)

/-- `Φ_k(a,c) = ρ₊^k e^{θ(c - σa - β)} + ρ₋^k e^{-θ(c - σa - β - 1 + S + σ(e-a))}`. -/
noncomputable def Psi (β θ : ℝ) (S : ℕ) (e : ℤ) (k : ℕ) (a c : ℤ) : ℝ :=
  rp θ ^ k * exp (θ * ((c : ℝ) - Real.logb 2 9 * a - β)) +
    rm θ ^ k * exp (-(θ * ((c : ℝ) - Real.logb 2 9 * a - β - 1 + S + Real.logb 2 9 * (e - a))))

lemma exp_lt_two {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10) : exp θ < 2 := by
  have := exp_up h0 (by linarith); nlinarith

lemma exp_neg_lt_two (θ : ℝ) (h0 : 0 ≤ θ) : exp (-θ) < 2 := by
  have : exp (-θ) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  linarith

lemma one_le_rp {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10) : 1 ≤ rp θ := by
  unfold rp
  have := rho_ge θ (exp_lt_two h0 h1)
  have hs := sig_lt_four
  calc (1 : ℝ) ≤ exp (-(Real.logb 2 9 * θ)) * exp (4 * θ) := by
        rw [← exp_add]; exact one_le_exp (by nlinarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left this (exp_pos _).le

lemma one_le_rm {θ : ℝ} (h0 : 0 ≤ θ) : 1 ≤ rm θ := by
  unfold rm
  have := rho_ge (-θ) (exp_neg_lt_two θ h0)
  have hs := two_lt_sig
  calc (1 : ℝ) ≤ exp (2 * Real.logb 2 9 * θ) * exp (4 * -θ) := by
        rw [← exp_add]; exact one_le_exp (by nlinarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left this (exp_pos _).le

lemma rp_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10) :
    rp θ ≤ exp ((4 - Real.logb 2 9) * θ + 3 * θ ^ 2) := by
  unfold rp
  calc _ ≤ exp (-(Real.logb 2 9 * θ)) * exp (4 * θ + 3 * θ ^ 2) :=
        mul_le_mul_of_nonneg_left (rho_plus_le h0 h1) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

lemma rm_le {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10) :
    rm θ ≤ exp ((2 * Real.logb 2 9 - 4) * θ + 3 * θ ^ 2) := by
  unfold rm
  calc _ ≤ exp (2 * Real.logb 2 9 * θ) * exp (-4 * θ + 3 * θ ^ 2) :=
        mul_le_mul_of_nonneg_left (rho_minus_le h0 h1) (exp_pos _).le
    _ = _ := by rw [← exp_add]; ring_nf

lemma psi_nonneg (β θ : ℝ) (S : ℕ) (e : ℤ) (k : ℕ) (a c : ℤ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10) :
    0 ≤ Psi β θ S e k a c := by
  unfold Psi
  have := one_le_rp h0 h1; have := one_le_rm h0
  positivity

/-- `Ψ` solves the walk exactly. -/
theorem psi_step (β θ : ℝ) (S : ℕ) (e : ℤ) (k : ℕ) (a c : ℤ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10) :
    HasSum (fun b : ℕ => pas b * Psi β θ S e k (a + 1) (c + b)) (Psi β θ S e (k + 1) a c) := by
  set σ := Real.logb 2 9
  set E1 := rp θ ^ k * exp (θ * ((c : ℝ) - σ * a - β)) * exp (-(σ * θ)) with hE1
  set E2 := rm θ ^ k *
    exp (-(θ * ((c : ℝ) - σ * a - β - 1 + S + σ * (e - a)))) * exp (2 * σ * θ) with hE2
  have m1 := (hasSum_pas_mgf (exp_pos θ).le (exp_lt_two h0 h1)).mul_left E1
  have m2 := (hasSum_pas_mgf (exp_pos (-θ)).le (exp_neg_lt_two θ h0)).mul_left E2
  have hsum := m1.add m2
  convert hsum using 1
  · funext b
    unfold Psi
    have q1 : exp (θ * (((c + b : ℤ) : ℝ) - σ * ((a + 1 : ℤ) : ℝ) - β)) =
        exp (θ * ((c : ℝ) - σ * a - β)) * exp (-(σ * θ)) * exp θ ^ b := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    have q2 : exp (-(θ * (((c + b : ℤ) : ℝ) - σ * ((a + 1 : ℤ) : ℝ) - β - 1 + S +
        σ * (e - ((a + 1 : ℤ) : ℝ))))) =
        exp (-(θ * ((c : ℝ) - σ * a - β - 1 + S + σ * (e - a)))) * exp (2 * σ * θ) *
          exp (-θ) ^ b := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    rw [q1, q2, hE1, hE2]; ring
  · rw [hE1, hE2]; unfold Psi rp rm; simp only [σ]; ring

/-- Off the wedge (in any column), `Ψ_{k+1} ≥ 1`. -/
theorem psi_ge_one {β θ : ℝ} {S : ℕ} {e : ℤ} (k : ℕ) {a c : ℤ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1 / 10)
    (hP : ¬ (Real.logb 2 9 * a + β + 1 - S - Real.logb 2 9 * (e - a) ≤ c ∧
      (c : ℝ) < Real.logb 2 9 * a + β)) : 1 ≤ Psi β θ S e (k + 1) a c := by
  have hp := one_le_rp h0 h1
  have hm := one_le_rm h0
  have hp1 : 1 ≤ rp θ ^ (k + 1) := one_le_pow₀ hp
  have hm1 : 1 ≤ rm θ ^ (k + 1) := one_le_pow₀ hm
  unfold Psi
  rcases not_and_or.mp hP with h | h
  · have h' := lt_of_not_ge h
    have : 1 ≤ exp (-(θ * ((c : ℝ) - Real.logb 2 9 * a - β - 1 + S +
        Real.logb 2 9 * (e - a)))) := one_le_exp (by nlinarith)
    have := mul_le_mul hm1 this zero_le_one (by linarith)
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ rp θ ^ (k + 1))
      (exp_pos (θ * ((c : ℝ) - Real.logb 2 9 * a - β))).le
    linarith
  · have h' := le_of_not_gt h
    have : 1 ≤ exp (θ * ((c : ℝ) - Real.logb 2 9 * a - β)) := one_le_exp (by nlinarith)
    have := mul_le_mul hp1 this zero_le_one (by linarith)
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ rm θ ^ (k + 1))
      (exp_pos (-(θ * ((c : ℝ) - Real.logb 2 9 * a - β - 1 + S +
        Real.logb 2 9 * (e - a))))).le
    linarith

lemma pow_exp_le {r q : ℝ} (hr : 0 ≤ r) (h : r ≤ exp q) (K : ℕ) : r ^ K ≤ exp (K * q) := by
  rw [exp_nat_mul]; exact pow_le_pow_left₀ hr h K

/-- At the start, with `θ = S/(24K)`: `Ψ_K(x, y) ≤ 2 e^{-S²/(192K)}`. -/
theorem psi_start {β : ℝ} {S K : ℕ} {x y : ℤ} (hK : 1 ≤ K) (hS : 1 ≤ S) (hSK : S ≤ 2 * K)
    (hd1 : (4 - Real.logb 2 9) * K + S / 4 ≤ Real.logb 2 9 * x + β - y)
    (hd2 : Real.logb 2 9 * x + β - y ≤ (4 - Real.logb 2 9) * K + 3 * S / 4 - 1) :
    Psi β ((S : ℝ) / (24 * K)) S (x + K) K x y ≤ 2 * exp (-((S : ℝ) ^ 2) / (192 * K)) := by
  set σ := Real.logb 2 9
  set θ : ℝ := (S : ℝ) / (24 * K) with hθ
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hSr : (S : ℝ) ≤ 2 * K := by exact_mod_cast hSK
  have h0 : 0 ≤ θ := by positivity
  have h1 : θ ≤ 1 / 10 := by
    rw [hθ, div_le_iff₀ (by positivity)]; linarith
  have hfin : (K : ℝ) * (3 * θ ^ 2) - θ * (S / 4) = -((S : ℝ) ^ 2) / (192 * K) := by
    rw [hθ]; field_simp; ring
  have hA := pow_exp_le (le_trans zero_le_one (one_le_rp h0 h1)) (rp_le h0 h1) K
  have hB := pow_exp_le (le_trans zero_le_one (one_le_rm h0)) (rm_le h0 h1) K
  unfold Psi
  have t1 : rp θ ^ K * exp (θ * ((y : ℝ) - σ * x - β)) ≤ exp (-((S : ℝ) ^ 2) / (192 * K)) := by
    calc _ ≤ exp (K * ((4 - σ) * θ + 3 * θ ^ 2)) * exp (θ * ((y : ℝ) - σ * x - β)) :=
          mul_le_mul_of_nonneg_right hA (exp_pos _).le
      _ = exp (K * ((4 - σ) * θ + 3 * θ ^ 2) + θ * ((y : ℝ) - σ * x - β)) := by rw [exp_add]
      _ ≤ _ := by
          rw [← hfin]; apply exp_le_exp.mpr; nlinarith
  have t2 : rm θ ^ K * exp (-(θ * ((y : ℝ) - σ * x - β - 1 + S + σ * (((x + K : ℤ) : ℝ) - x)))) ≤
      exp (-((S : ℝ) ^ 2) / (192 * K)) := by
    calc _ ≤ exp (K * ((2 * σ - 4) * θ + 3 * θ ^ 2)) *
            exp (-(θ * ((y : ℝ) - σ * x - β - 1 + S + σ * (((x + K : ℤ) : ℝ) - x)))) :=
          mul_le_mul_of_nonneg_right hB (exp_pos _).le
      _ = exp (K * ((2 * σ - 4) * θ + 3 * θ ^ 2) +
            -(θ * ((y : ℝ) - σ * x - β - 1 + S + σ * (((x + K : ℤ) : ℝ) - x)))) := by
          rw [exp_add]
      _ ≤ _ := by
          rw [← hfin]; apply exp_le_exp.mpr; push_cast; nlinarith
  linarith

/-! ### Main theorem -/

/-- **Real-place wedge theorem** (n-2129967883 §2, Theorem R). Let `σ = log₂ 9`. For `A ≥ 1`,
`λ > 0` there is `C` such that: if below the line `c = σ a + β`, in the window `x ≤ a < x + K`,
`Bad` agrees with `B0` (R1), and every point of `B0` lies in a `5`-collared block of `B0` whose top
row is below `σ a + β + 1` at window points (R2), and the start lies at line distance
`d₀ = σ x + β - y ∈ [(4-σ)K + S/4, (4-σ)K + 3S/4 - 1]` with `4 ≤ S ≤ 2K`, then
`K^A Q_K(x, y) ≤ C (S+1)^A + 2 K^A e^{-S²/(192K)}`. -/
theorem wedge_prop78 {A lam : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ (Bad B0 : ℤ → ℤ → Prop) (β : ℝ) (S K : ℕ) (x y : ℤ), 1 ≤ K → 4 ≤ S → S ≤ 2 * K →
      (∀ a c : ℤ, x ≤ a → a < x + K → (c : ℝ) < Real.logb 2 9 * a + β → (Bad a c ↔ B0 a c)) →
      (∀ a c : ℤ, B0 a c → ∃ j l : ℤ, ∃ u : ℝ, Blk B0 5 j l u ∧ Tri j l u a c ∧
        (x ≤ a → a < x + K → (l : ℝ) < Real.logb 2 9 * a + β + 1)) →
      (4 - Real.logb 2 9) * K + S / 4 ≤ Real.logb 2 9 * x + β - y →
      Real.logb 2 9 * x + β - y ≤ (4 - Real.logb 2 9) * K + 3 * S / 4 - 1 →
      (K : ℝ) ^ A * Qrec (wt (WB Bad) lam) (fun _ _ => 1) K x y
        ≤ C * ((S : ℝ) + 1) ^ A + 2 * (K : ℝ) ^ A * Real.exp (-((S : ℝ) ^ 2) / (192 * K)) := by
  obtain ⟨C, hC⟩ := TaoProp78Slack.tao_prop78_slack hA hlam
  refine ⟨C, fun Bad B0 β S K x y hK hS hSK hR1 hR2 hd1 hd2 => ?_⟩
  set θ : ℝ := (S : ℝ) / (24 * K) with hθ
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hSr : (S : ℝ) ≤ 2 * K := by exact_mod_cast hSK
  have h0 : 0 ≤ θ := by positivity
  have h1 : θ ≤ 1 / 10 := by
    rw [hθ, div_le_iff₀ (by positivity)]; linarith
  have h1' := hC S (Shr B0 (x + K) S) (x + K) x (shr_blocks B0 (x + K) x S) K x y hK rfl le_rfl
  have hagree : ∀ (a c : ℤ) (b : ℕ), x ≤ a → a < x + K →
      (Real.logb 2 9 * a + β + 1 - S - Real.logb 2 9 * (((x + K : ℤ) : ℝ) - a) ≤ c ∧
        (c : ℝ) < Real.logb 2 9 * a + β) →
      wt (WB Bad) lam a c b = wt (WB (Shr B0 (x + K) S)) lam a c b :=
    fun a c b hxa hae hP => SlopedProp78Depth.wt_congr lam (agree_wedge hR1 hR2 hxa hae hP.1 hP.2) b
  have hcmp := SlopedProp78Depth.qrec_compare (wt_nonneg _ lam) (wt_le_one _ hlam.le)
    (wt_nonneg _ lam) (wt_le_one _ hlam.le) hagree (Psi β θ S (x + K))
    (fun k a c => psi_nonneg β θ S (x + K) k a c h0 h1)
    (fun k a c _ _ hP => psi_ge_one k h0 h1 hP)
    (fun k a c => psi_step β θ S (x + K) k a c h0 h1) K x y le_rfl le_rfl
  have hstart := psi_start (β := β) (x := x) (y := y) hK (by omega) hSK hd1 hd2
  have hKA : 0 ≤ (K : ℝ) ^ A := Real.rpow_nonneg (Nat.cast_nonneg _) A
  calc (K : ℝ) ^ A * Qrec (wt (WB Bad) lam) (fun _ _ => 1) K x y
      ≤ (K : ℝ) ^ A * (Qrec (wt (WB (Shr B0 (x + K) S)) lam) (fun _ _ => 1) K x y +
          Psi β θ S (x + K) K x y) := mul_le_mul_of_nonneg_left hcmp hKA
    _ = (K : ℝ) ^ A * Qrec (wt (WB (Shr B0 (x + K) S)) lam) (fun _ _ => 1) K x y +
          (K : ℝ) ^ A * Psi β θ S (x + K) K x y := by ring
    _ ≤ C * ((S : ℝ) + 1) ^ A + (K : ℝ) ^ A * (2 * Real.exp (-((S : ℝ) ^ 2) / (192 * K))) :=
        add_le_add h1' (mul_le_mul_of_nonneg_left hstart hKA)
    _ = _ := by ring

end CollatzConjecture.WedgeProp78

namespace CollatzConjecture.WedgeProp78
open Real CollatzConjecture.TaoGeom CollatzConjecture.TaoWalk CollatzConjecture.RealPlaceBlocks
open CollatzConjecture.RealPlaceThetaCore (eps)

/-! ### The real-place instance -/

lemma logb_nine : Real.logb 2 9 = 2 * Real.logb 2 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.logb_pow]; norm_num

/-- The line `c = σ a + (t-2) log₂ 3` is `c = e(a) log₂ 3` with `e(a) = t + 2a - 2`. -/
lemma line_eq (t : ℕ) {a : ℤ} (ha : 1 ≤ a) :
    Real.logb 2 9 * a + ((t : ℝ) - 2) * Real.logb 2 3 = (ex t a : ℝ) * Real.logb 2 3 := by
  have : ((ex t a : ℕ) : ℝ) = (t : ℝ) + 2 * a - 2 := by
    unfold ex
    have h : (((t : ℤ) + 2 * a - 2).toNat : ℤ) = (t : ℤ) + 2 * a - 2 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h
  rw [this, logb_nine]; ring

lemma logb_three_pos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)

lemma line_mono (t : ℕ) {j a : ℤ} (hj : 1 ≤ j) (hja : j ≤ a) :
    (ex t j : ℝ) * Real.logb 2 3 ≤ (ex t a : ℝ) * Real.logb 2 3 := by
  rw [← line_eq t hj, ← line_eq t (by omega)]
  have : (j : ℝ) ≤ a := by exact_mod_cast hja
  have := two_lt_sig
  nlinarith

/-- **Real-place wedge bound.** For the true black set `{j, l ≥ 1, |θ(j,l)| ≤ ε}` of
`3^{t+2j-2}/2^l`, with `B0 = RBlack t` and `β = (t-2) log₂ 3`, hypotheses (R1), (R2) of
`wedge_prop78` hold, so `K^A Q_K(x, y) ≤ C (S+1)^A + 2 K^A e^{-S²/(192K)}` whenever the start is
at line distance in `[(4-σ)K + S/4, (4-σ)K + 3S/4 - 1]` and `4 ≤ S ≤ 2K`. -/
theorem real_place_wedge {A lam : ℝ} (hA : 1 ≤ A) (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ (t S K : ℕ) (x y : ℤ), 1 ≤ K → 4 ≤ S → S ≤ 2 * K →
      (4 - Real.logb 2 9) * K + S / 4 ≤
        Real.logb 2 9 * x + ((t : ℝ) - 2) * Real.logb 2 3 - y →
      Real.logb 2 9 * x + ((t : ℝ) - 2) * Real.logb 2 3 - y ≤
        (4 - Real.logb 2 9) * K + 3 * S / 4 - 1 →
      (K : ℝ) ^ A * Qrec (wt (WB (fun j l => 1 ≤ j ∧ 1 ≤ l ∧ |thZ t j l| ≤ eps)) lam)
          (fun _ _ => 1) K x y
        ≤ C * ((S : ℝ) + 1) ^ A + 2 * (K : ℝ) ^ A * Real.exp (-((S : ℝ) ^ 2) / (192 * K)) := by
  obtain ⟨C, hC⟩ := wedge_prop78 hA hlam
  refine ⟨C, fun t S K x y hK hS hSK hd1 hd2 => hC _ (RBlack t) _ S K x y hK hS hSK ?_ ?_ hd1 hd2⟩
  · intro a c _ _ hc
    constructor
    · rintro ⟨ha, hc1, hth⟩
      refine ⟨ha, hc1, hth, (half_lt_rawZ_iff_line t a c).mpr ?_⟩
      rw [← line_eq t ha]; linarith
    · rintro ⟨ha, hc1, hth, -⟩
      exact ⟨ha, hc1, hth⟩
  · intro a c hb
    obtain ⟨j0, l0, u, B, hT⟩ := rblack_blk t hb
    refine ⟨j0, l0, u, B, hT, fun _ _ => ?_⟩
    have hc := B.sub j0 l0 (tri_mono B.pos.le hT le_rfl (tri_iff.mp hT).1 (tri_iff.mp hT).2.1 le_rfl)
    obtain ⟨hj0, -, -, hraw⟩ := hc
    have hl := (half_lt_rawZ_iff_line t j0 l0).mp hraw
    have hm := line_mono t hj0 (tri_iff.mp hT).1
    rw [line_eq t (by have := (tri_iff.mp hT).1; omega)]
    linarith

end CollatzConjecture.WedgeProp78
