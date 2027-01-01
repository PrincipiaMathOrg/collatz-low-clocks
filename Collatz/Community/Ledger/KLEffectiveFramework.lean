import Mathlib

/-!
# Effective Krasikov–Lagarias lower bounds from integer certificates

For the shortcut map `T n = n / 2` (`n` even), `T n = (3 n + 1) / 2` (`n` odd), let
`π*(a, X) = #{n ≤ X : ∃ j, T^j n = a ∧ T^i n ≤ X for all i ≤ j}` (`piStar`).

**Reverse-basin additivity** (`piStar_add_le`, Krasikov–Lagarias 2003, Prop. 2.1): if `a ≡ 2 (mod 3)`
is not on a cycle and `a ≤ X`, the basins of `4a` and of the admissible odd-side predecessor
`b'` (`b' = 2b` if `a ≡ 2 (mod 9)`, `b' = b` if `a ≡ 8 (mod 9)`, where `3 b + 1 = 2 a`) are disjoint,
do not contain `a`, and lie in the basin of `a`; so `π*(4a, X) + π*(b', X) + 1 ≤ π*(a, X)`.

**Certificate induction** (`cert_bound`): let `N = 3^k`, `M = N / 3`, `c : ℕ → ℕ`, `C ≥ c` on
residues, and nonnegative reals `w₀ ≤ (1/4)^γ`, `w₂ ≤ (3/4)^γ`, `w₈ ≤ (3/2)^γ` (`γ ≥ 0`) with, for
every `m < N`, `m ≡ 2 (mod 3)` (`CertCond`):
* `m ≡ 5 (mod 9)`: `c m ≤ w₀ c(4m mod N)`;
* `m ≡ 2 (mod 9)`: `c m ≤ w₀ c(4m mod N) + w₂ c(r + jM)` for `j < 3`, `r = ((4m-2)/3) mod M`;
* `m ≡ 8 (mod 9)`: `c m ≤ w₀ c(4m mod N) + w₈ c(r + jM)` for `j < 3`, `r = ((2m-1)/3) mod M`.
Then for every non-cyclic `a ≡ 2 (mod 3)` and every `X ≥ a`:
`c(a mod N) · (X / (4a))^γ ≤ C · π*(a, X)`.

**Corollary** (`reachesOne_count_bound`): `c 5 · (X / 20)^γ ≤ C · #{n ≤ X : n reaches 1}` for all
`X ≥ 5`: an explicit lower bound `#{n ≤ X : n → 1} ≥ κ X^γ`, valid for every `X ≥ 5`.

`IntCert` packages the integer certificate (`A₀/Q, A₂/Q, A₈/Q` weights and a Boolean check that
the kernel can evaluate); `intCert_bound` turns a passing check plus `A^q 4^p ≤ Q^q`-type power
inequalities (for `γ = p / q`) into the corollary.
-/

namespace KLEffective

open Finset

attribute [local instance] Classical.propDecidable

/-- The shortcut Collatz map. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `n` reaches `a` without exceeding `X` on the way. -/
def ReachWithin (a X n : ℕ) : Prop := ∃ j, T^[j] n = a ∧ ∀ i ≤ j, T^[i] n ≤ X

/-- `π*(a, X)`. -/
noncomputable def piStar (a X : ℕ) : ℕ := ((range (X + 1)).filter (ReachWithin a X)).card

/-- `a` lies on a cycle of `T`. -/
def Cyclic (a : ℕ) : Prop := ∃ p, 0 < p ∧ T^[p] a = a

theorem T_double (x : ℕ) : T (2 * x) = x := by unfold T; split_ifs <;> omega

theorem T_odd {b : ℕ} (hb : b % 2 = 1) : T b = (3 * b + 1) / 2 := by unfold T; simp [hb]

theorem iter_comm (p q x : ℕ) : T^[p] (T^[q] x) = T^[q] (T^[p] x) := by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.add_comm]

/-- A non-cyclic point is reached at most once along an orbit. -/
theorem visit_unique {a n s s' : ℕ} (hc : ¬ Cyclic a) (hs : T^[s] n = a) (hs' : T^[s'] n = a) :
    s = s' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · apply hc; refine ⟨s' - s, by omega, ?_⟩
    rw [← hs, ← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hs']; exact hs.symm
  · apply hc; refine ⟨s - s', by omega, ?_⟩
    rw [← hs', ← Function.iterate_add_apply, Nat.sub_add_cancel h.le, hs]; exact hs'.symm

/-- If `T^[c] y = x` and `x` is not cyclic then `y` is not cyclic. -/
theorem not_cyclic_of_iter {x y c : ℕ} (h : T^[c] y = x) (hc : ¬ Cyclic x) : ¬ Cyclic y := by
  rintro ⟨p, hp, hy⟩
  apply hc
  refine ⟨p, hp, ?_⟩
  rw [← h, iter_comm, hy]

theorem reach_self {a X : ℕ} (h : a ≤ X) : ReachWithin a X a :=
  ⟨0, rfl, fun i hi => by rw [Nat.le_zero.mp hi]; simpa using h⟩

theorem reach_bound {a X n : ℕ} (h : ReachWithin a X n) : n ≤ X := by
  obtain ⟨j, -, hj⟩ := h; simpa using hj 0 (Nat.zero_le _)

/-- Extending a reach by a path `T^[c] a' = a` that stays below `X`. -/
theorem reach_extend {a a' X n c : ℕ} (h : ReachWithin a' X n) (hc : T^[c] a' = a)
    (hX : ∀ i ≤ c, T^[i] a' ≤ X) : ReachWithin a X n := by
  obtain ⟨j, hj, hj'⟩ := h
  refine ⟨c + j, by rw [Function.iterate_add_apply, hj, hc], fun i hi => ?_⟩
  by_cases hij : i ≤ j
  · exact hj' i hij
  · have : i = (i - j) + j := by omega
    rw [this, Function.iterate_add_apply, hj]
    exact hX _ (by omega)

/-- The arithmetic of the odd-side predecessor: `3 b + 1 = 2 a`, `b` odd. -/
theorem odd_pred {a : ℕ} (ha : a % 3 = 2) :
    3 * ((2 * a - 1) / 3) + 1 = 2 * a ∧ ((2 * a - 1) / 3) % 2 = 1 := by
  constructor <;> omega

theorem piStar_pos {a X : ℕ} (h : a ≤ X) : 1 ≤ piStar a X := by
  unfold piStar
  exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_range.mpr (by omega), reach_self h⟩⟩

theorem piStar_mono {a X : ℕ} (b : ℕ) (hsub : ∀ n, ReachWithin b X n → ReachWithin a X n) :
    piStar b X ≤ piStar a X := by
  unfold piStar
  apply card_le_card
  intro n hn
  rw [mem_filter] at hn ⊢
  exact ⟨hn.1, hsub n hn.2⟩

/-- **Reverse-basin additivity.** -/
theorem piStar_add_le {a X b' c : ℕ} (hc : ¬ Cyclic a) (haX : a ≤ X) (hc12 : c = 1 ∨ c = 2)
    (hb' : T^[c] b' = a) (hb'X : ∀ i, 1 ≤ i → i ≤ c → T^[i] b' ≤ X)
    (hpar : c = 1 → b' % 2 = 1) (hpar2 : c = 2 → b' % 4 = 2) :
    piStar (4 * a) X + piStar b' X + 1 ≤ piStar a X := by
  have h4 : T^[2] (4 * a) = a := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [show 4 * a = 2 * (2 * a) by ring, T_double, T_double]
  set S4 := (range (X + 1)).filter (ReachWithin (4 * a) X)
  set Sb := (range (X + 1)).filter (ReachWithin b' X)
  set Sa := (range (X + 1)).filter (ReachWithin a X)
  have sub4 : S4 ⊆ Sa := by
    intro n hn
    rw [mem_filter] at hn ⊢
    refine ⟨hn.1, reach_extend hn.2 h4 (fun i hi => ?_)⟩
    obtain ⟨j, hj, hj'⟩ := hn.2
    have h4X : 4 * a ≤ X := by rw [← hj]; exact hj' j le_rfl
    interval_cases i
    · simpa using h4X
    · simp only [Function.iterate_one]; rw [show 4 * a = 2 * (2 * a) by ring, T_double]; omega
    · rw [h4]; exact haX
  have subb : Sb ⊆ Sa := by
    intro n hn
    rw [mem_filter] at hn ⊢
    refine ⟨hn.1, reach_extend hn.2 hb' (fun i hi => ?_)⟩
    obtain ⟨j, hj, hj'⟩ := hn.2
    have hbX : b' ≤ X := by rw [← hj]; exact hj' j le_rfl
    rcases Nat.eq_zero_or_pos i with rfl | h
    · simpa using hbX
    · exact hb'X i h hi
  have disj : Disjoint S4 Sb := by
    rw [disjoint_left]
    intro n hn4 hnb
    rw [mem_filter] at hn4 hnb
    obtain ⟨j, hj, -⟩ := hn4.2
    obtain ⟨j', hj', -⟩ := hnb.2
    have e1 : T^[2 + j] n = a := by rw [Function.iterate_add_apply, hj, h4]
    have e2 : T^[c + j'] n = a := by rw [Function.iterate_add_apply, hj', hb']
    have hu := visit_unique hc e1 e2
    rcases hc12 with rfl | rfl
    · -- `T^[j'] n = b'` (odd) and `T^[j+1] n = 2a` (even), with `j' = j + 1`
      have : T^[1 + j] n = 2 * a := by
        rw [Function.iterate_add_apply, hj]; simp only [Function.iterate_one]
        rw [show 4 * a = 2 * (2 * a) by ring, T_double]
      rw [show 1 + j = j' by omega, hj'] at this
      have := hpar rfl; omega
    · rw [show j' = j by omega, hj] at hj'
      have := hpar2 rfl; omega
  have notin : a ∉ S4 ∪ Sb := by
    rw [mem_union, mem_filter, mem_filter]
    rintro (⟨-, j, hj, -⟩ | ⟨-, j, hj, -⟩)
    · apply hc; refine ⟨2 + j, by omega, ?_⟩; rw [Function.iterate_add_apply, hj, h4]
    · apply hc; refine ⟨c + j, by omega, ?_⟩; rw [Function.iterate_add_apply, hj, hb']
  have hsub : insert a (S4 ∪ Sb) ⊆ Sa := by
    intro n hn
    rw [mem_insert] at hn
    rcases hn with rfl | hn
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), reach_self haX⟩
    · rw [mem_union] at hn; rcases hn with hn | hn
      · exact sub4 hn
      · exact subb hn
  have := card_le_card hsub
  rw [card_insert_of_notMem notin, card_union_of_disjoint disj] at this
  exact this

/-- The variant with only the `4a` branch. -/
theorem piStar_four_le {a X : ℕ} (hc : ¬ Cyclic a) (haX : a ≤ X) :
    piStar (4 * a) X + 1 ≤ piStar a X := by
  have h4 : T^[2] (4 * a) = a := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [show 4 * a = 2 * (2 * a) by ring, T_double, T_double]
  set S4 := (range (X + 1)).filter (ReachWithin (4 * a) X)
  set Sa := (range (X + 1)).filter (ReachWithin a X)
  have sub4 : insert a S4 ⊆ Sa := by
    intro n hn
    rw [mem_insert] at hn
    rcases hn with rfl | hn
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), reach_self haX⟩
    rw [mem_filter] at hn ⊢
    refine ⟨hn.1, reach_extend hn.2 h4 (fun i hi => ?_)⟩
    obtain ⟨j, hj, hj'⟩ := hn.2
    have h4X : 4 * a ≤ X := by rw [← hj]; exact hj' j le_rfl
    interval_cases i
    · simpa using h4X
    · simp only [Function.iterate_one]; rw [show 4 * a = 2 * (2 * a) by ring, T_double]; omega
    · rw [h4]; exact haX
  have notin : a ∉ S4 := by
    rw [mem_filter]
    rintro ⟨-, j, hj, -⟩
    apply hc; refine ⟨2 + j, by omega, ?_⟩; rw [Function.iterate_add_apply, hj, h4]
  have := card_le_card sub4
  rw [card_insert_of_notMem notin] at this
  unfold piStar; omega

/-! ## Certificates and the induction -/

/-- The certificate inequalities on residues `m < 3M`, `m ≡ 2 (mod 3)`. -/
def CertCond (M : ℕ) (c : ℕ → ℝ) (w₀ w₂ w₈ : ℝ) : Prop :=
  ∀ m < 3 * M, m % 3 = 2 →
    (m % 9 = 5 → c m ≤ w₀ * c (4 * m % (3 * M))) ∧
    (m % 9 = 2 → ∀ j < 3, c m ≤ w₀ * c (4 * m % (3 * M)) + w₂ * c ((4 * m - 2) / 3 % M + j * M)) ∧
    (m % 9 = 8 → ∀ j < 3, c m ≤ w₀ * c (4 * m % (3 * M)) + w₈ * c ((2 * m - 1) / 3 % M + j * M))

/-- One weighted step: a branch `a ↦ b` with `ρ · X/(4a) ≤ X/(4b)` and `w ≤ ρ^γ`. -/
theorem weight_step {γ ρ w c X a b : ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hw : w ≤ ρ ^ γ)
    (hc : 0 ≤ c) (ha : 0 ≤ X / (4 * a)) (hab : ρ * (X / (4 * a)) ≤ X / (4 * b)) :
    w * c * (X / (4 * a)) ^ γ ≤ c * (X / (4 * b)) ^ γ := by
  have h1 : w * (X / (4 * a)) ^ γ ≤ (X / (4 * b)) ^ γ := by
    calc w * (X / (4 * a)) ^ γ ≤ ρ ^ γ * (X / (4 * a)) ^ γ :=
          mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg ha _)
      _ = (ρ * (X / (4 * a))) ^ γ := (Real.mul_rpow hρ ha).symm
      _ ≤ (X / (4 * b)) ^ γ := Real.rpow_le_rpow (mul_nonneg hρ ha) hab hγ
  calc w * c * (X / (4 * a)) ^ γ = c * (w * (X / (4 * a)) ^ γ) := by ring
    _ ≤ c * (X / (4 * b)) ^ γ := mul_le_mul_of_nonneg_left h1 hc

/-- Residue bookkeeping, `M = 3 s`. -/
theorem resid {s a : ℕ} (ha : a % 3 = 2) :
    a % 9 = a % (9 * s) % 9 ∧ 4 * a % (9 * s) = 4 * (a % (9 * s)) % (9 * s) ∧
    (4 * a - 2) / 3 % (3 * s) = (4 * (a % (9 * s)) - 2) / 3 % (3 * s) ∧
    (2 * a - 1) / 3 % (3 * s) = (2 * (a % (9 * s)) - 1) / 3 % (3 * s) := by
  have hd := Nat.div_add_mod a (9 * s)
  set q := a / (9 * s)
  set m := a % (9 * s)
  have hu : a = 9 * (s * q) + m := by rw [← hd]; ring
  generalize hU : s * q = u at hu
  have h12 : 12 * u = 3 * s * (4 * q) := by rw [← hU]; ring
  have h6 : 6 * u = 3 * s * (2 * q) := by rw [← hU]; ring
  have h36 : 36 * u = 9 * s * (4 * q) := by rw [← hU]; ring
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [show 4 * a = 4 * m + 36 * u by omega, h36, Nat.add_mul_mod_self_left]
  · rw [show (4 * a - 2) / 3 = (4 * m - 2) / 3 + 12 * u by omega, h12, Nat.add_mul_mod_self_left]
  · rw [show (2 * a - 1) / 3 = (2 * m - 1) / 3 + 6 * u by omega, h6, Nat.add_mul_mod_self_left]

/-- `x % (3M)` is `x % M + j M` with `j < 3`. -/
theorem mod_split (x M : ℕ) (hM : 0 < M) : ∃ j < 3, x % (3 * M) = x % M + j * M := by
  refine ⟨x % (3 * M) / M, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hM]; exact Nat.mod_lt _ (by omega)
  · have h1 := Nat.mod_add_div (x % (3 * M)) M
    rw [Nat.mod_mod_of_dvd _ (Dvd.intro_left 3 rfl)] at h1
    linarith

theorem T_two_mul_odd {b : ℕ} (hb : b % 2 = 1) : T^[2] (2 * b) = (3 * b + 1) / 2 := by
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
  rw [T_double, T_odd hb]

/-- **Certificate induction.** With `M = 3 s`, a certificate `c ≥ 0` bounded by `C` and weights
`w₀ ≤ (1/4)^γ`, `w₂ ≤ (3/4)^γ`, `w₈ ≤ (3/2)^γ`, every non-cyclic `a ≡ 2 (mod 3)` and `X ≥ a` satisfy
`c(a mod 3M) · (X / (4a))^γ ≤ C · π*(a, X)`. -/
theorem cert_bound (s : ℕ) (hs : 0 < s) (c : ℕ → ℝ) (C γ w₀ w₂ w₈ : ℝ) (hγ : 0 ≤ γ)
    (hc0 : ∀ m, 0 ≤ c m) (hC : ∀ m, c m ≤ C)
    (hw₀' : w₀ ≤ (1 / 4 : ℝ) ^ γ) (hw₂' : w₂ ≤ (3 / 4 : ℝ) ^ γ) (hw₈' : w₈ ≤ (3 / 2 : ℝ) ^ γ)
    (hcert : CertCond (3 * s) c w₀ w₂ w₈) :
    ∀ a X : ℕ, a % 3 = 2 → ¬ Cyclic a → a ≤ X →
      c (a % (9 * s)) * ((X : ℝ) / (4 * a)) ^ γ ≤ C * piStar a X := by
  intro a X
  induction h : piStar a X using Nat.strong_induction_on generalizing a with
  | _ n ih =>
  intro ha hcyc haX
  have hC0 : 0 ≤ C := (hc0 0).trans (hC 0)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hψ0 : 0 ≤ (X : ℝ) / (4 * a) := by positivity
  have hpos := piStar_pos haX
  rw [h] at hpos
  by_cases h4X : X < 4 * a
  · -- the ratio is below one
    have hle : (X : ℝ) / (4 * a) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast h4X.le
    have h1 : ((X : ℝ) / (4 * a)) ^ γ ≤ 1 := Real.rpow_le_one hψ0 hle hγ
    calc c (a % (9 * s)) * ((X : ℝ) / (4 * a)) ^ γ ≤ C * 1 :=
          mul_le_mul (hC _) h1 (Real.rpow_nonneg hψ0 _) hC0
      _ ≤ C * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hpos) hC0
  simp only [not_lt] at h4X
  obtain ⟨r9, r4, rb2, rb8⟩ := resid ha
  set m := a % (9 * s) with hm
  have hmlt : m < 3 * (3 * s) := by rw [hm, show 3 * (3 * s) = 9 * s by ring]; exact Nat.mod_lt _ (by omega)
  have hm3 : m % 3 = 2 := by
    rw [hm, Nat.mod_mod_of_dvd _ (show 3 ∣ 9 * s from Dvd.intro (3 * s) (by ring))]; exact ha
  obtain ⟨h5, h2, h8⟩ := hcert m hmlt hm3
  -- the `4a` branch
  have hc4 : ¬ Cyclic (4 * a) := not_cyclic_of_iter (c := 2) (by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    rw [show 4 * a = 2 * (2 * a) by ring, T_double, T_double]) hcyc
  have hfour := piStar_four_le hcyc haX
  rw [h] at hfour
  have ih4 := ih (piStar (4 * a) X) (by omega) (4 * a) rfl (by omega) hc4 h4X
  rw [show 9 * s = 3 * (3 * s) by ring, ← show 9 * s = 3 * (3 * s) by ring, r4] at ih4
  have step4 : w₀ * c (4 * m % (3 * (3 * s))) * ((X : ℝ) / (4 * a)) ^ γ ≤
      c (4 * m % (3 * (3 * s))) * ((X : ℝ) / (4 * ((4 * a : ℕ) : ℝ))) ^ γ := by
    refine weight_step hγ (by norm_num) hw₀' (hc0 _) hψ0 (le_of_eq ?_)
    push_cast; field_simp
  rw [show 3 * (3 * s) = 9 * s by ring] at step4 h5 h2 h8
  rcases (show a % 9 = 5 ∨ a % 9 = 2 ∨ a % 9 = 8 by omega) with h9 | h9 | h9
  · have hcm := h5 (by rw [← r9]; exact h9)
    calc c m * ((X : ℝ) / (4 * a)) ^ γ
        ≤ w₀ * c (4 * m % (9 * s)) * ((X : ℝ) / (4 * a)) ^ γ :=
          mul_le_mul_of_nonneg_right hcm (Real.rpow_nonneg hψ0 _)
      _ ≤ C * piStar (4 * a) X := step4.trans ih4
      _ ≤ C * n := mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : piStar (4 * a) X ≤ n)) hC0
  · -- `b' = 2 b`, `b = (2a-1)/3`
    obtain ⟨hb3, hbodd⟩ := odd_pred ha
    set b := (2 * a - 1) / 3 with hb
    have hb' : T^[2] (2 * b) = a := by rw [T_two_mul_odd hbodd]; omega
    have hadd := piStar_add_le (b' := 2 * b) (c := 2) hcyc haX (Or.inr rfl) hb'
      (fun i hi1 hi2 => by
        interval_cases i
        · simp only [Function.iterate_one]; rw [T_double]; omega
        · rw [hb']; exact haX)
      (by omega) (fun _ => by omega)
    rw [h] at hadd
    have hcb : ¬ Cyclic (2 * b) := not_cyclic_of_iter hb' hcyc
    have hbX : 2 * b ≤ X := by omega
    have ihb := ih (piStar (2 * b) X) (by omega) (2 * b) rfl (by omega) hcb hbX
    have e2 : 2 * b = (4 * a - 2) / 3 := by omega
    obtain ⟨j, hj, hjeq⟩ := mod_split (2 * b) (3 * s) (by omega)
    rw [show 9 * s = 3 * (3 * s) by ring, hjeq, e2, rb2] at ihb
    have hcm := h2 (by rw [← r9]; exact h9) j hj
    have stepb : w₂ * c ((4 * m - 2) / 3 % (3 * s) + j * (3 * s)) * ((X : ℝ) / (4 * a)) ^ γ ≤
        c ((4 * m - 2) / 3 % (3 * s) + j * (3 * s)) * ((X : ℝ) / (4 * (((4 * a - 2) / 3 : ℕ) : ℝ))) ^ γ := by
      refine weight_step hγ (by norm_num) hw₂' (hc0 _) hψ0 ?_
      have hbpos : (0 : ℝ) < (((4 * a - 2) / 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < (4 * a - 2) / 3 by omega)
      have hbl : (3 : ℝ) * (((4 * a - 2) / 3 : ℕ) : ℝ) ≤ 4 * a := by
        exact_mod_cast (show 3 * ((4 * a - 2) / 3) ≤ 4 * a by omega)
      rw [show (3 / 4 : ℝ) * (X / (4 * a)) = X * 3 / (16 * a) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hX0 : (0 : ℝ) ≤ X := by positivity
      nlinarith
    rw [← e2] at stepb ihb
    calc c m * ((X : ℝ) / (4 * a)) ^ γ
        ≤ (w₀ * c (4 * m % (9 * s)) + w₂ * c ((4 * m - 2) / 3 % (3 * s) + j * (3 * s))) *
            ((X : ℝ) / (4 * a)) ^ γ := mul_le_mul_of_nonneg_right hcm (Real.rpow_nonneg hψ0 _)
      _ = w₀ * c (4 * m % (9 * s)) * ((X : ℝ) / (4 * a)) ^ γ +
            w₂ * c ((4 * m - 2) / 3 % (3 * s) + j * (3 * s)) * ((X : ℝ) / (4 * a)) ^ γ := by ring
      _ ≤ C * piStar (4 * a) X + C * piStar (2 * b) X := add_le_add (step4.trans ih4) (stepb.trans ihb)
      _ = C * ((piStar (4 * a) X + piStar (2 * b) X : ℕ) : ℝ) := by push_cast; ring
      _ ≤ C * n := mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : piStar (4 * a) X + piStar (2 * b) X ≤ n)) hC0
  · -- `b' = b = (2a-1)/3`, odd, `b ≡ 2 (mod 3)`
    obtain ⟨hb3, hbodd⟩ := odd_pred ha
    set b := (2 * a - 1) / 3 with hb
    have hb' : T^[1] b = a := by simp only [Function.iterate_one]; rw [T_odd hbodd]; omega
    have hadd := piStar_add_le (b' := b) (c := 1) hcyc haX (Or.inl rfl) hb'
      (fun i hi1 hi2 => by
        rw [show i = 1 by omega, hb']; exact haX)
      (fun _ => hbodd) (by omega)
    rw [h] at hadd
    have hcb : ¬ Cyclic b := not_cyclic_of_iter hb' hcyc
    have hbX : b ≤ X := by omega
    have ihb := ih (piStar b X) (by omega) b rfl (by omega) hcb hbX
    obtain ⟨j, hj, hjeq⟩ := mod_split b (3 * s) (by omega)
    rw [show 9 * s = 3 * (3 * s) by ring, hjeq, hb, rb8] at ihb
    have hcm := h8 (by rw [← r9]; exact h9) j hj
    have stepb : w₈ * c ((2 * m - 1) / 3 % (3 * s) + j * (3 * s)) * ((X : ℝ) / (4 * a)) ^ γ ≤
        c ((2 * m - 1) / 3 % (3 * s) + j * (3 * s)) * ((X : ℝ) / (4 * (((2 * a - 1) / 3 : ℕ) : ℝ))) ^ γ := by
      refine weight_step hγ (by norm_num) hw₈' (hc0 _) hψ0 ?_
      have hbpos : (0 : ℝ) < (((2 * a - 1) / 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < (2 * a - 1) / 3 by omega)
      have hbl : (3 : ℝ) * (((2 * a - 1) / 3 : ℕ) : ℝ) ≤ 2 * a := by
        exact_mod_cast (show 3 * ((2 * a - 1) / 3) ≤ 2 * a by omega)
      rw [show (3 / 2 : ℝ) * (X / (4 * a)) = X * 3 / (8 * a) by field_simp; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hX0 : (0 : ℝ) ≤ X := by positivity
      nlinarith
    calc c m * ((X : ℝ) / (4 * a)) ^ γ
        ≤ (w₀ * c (4 * m % (9 * s)) + w₈ * c ((2 * m - 1) / 3 % (3 * s) + j * (3 * s))) *
            ((X : ℝ) / (4 * a)) ^ γ := mul_le_mul_of_nonneg_right hcm (Real.rpow_nonneg hψ0 _)
      _ = w₀ * c (4 * m % (9 * s)) * ((X : ℝ) / (4 * a)) ^ γ +
            w₈ * c ((2 * m - 1) / 3 % (3 * s) + j * (3 * s)) * ((X : ℝ) / (4 * a)) ^ γ := by ring
      _ ≤ C * piStar (4 * a) X + C * piStar b X := add_le_add (step4.trans ih4) (stepb.trans ihb)
      _ = C * ((piStar (4 * a) X + piStar b X : ℕ) : ℝ) := by push_cast; ring
      _ ≤ C * n := mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : piStar (4 * a) X + piStar b X ≤ n)) hC0

/-! ## Integer certificates -/

/-- The certificate value at residue `m`: entry `m / 3`, stored in blocks of `27`. -/
def cval (L : List (List ℕ)) (m : ℕ) : ℕ := (L.getD (m / 3 / 27) []).getD (m / 3 % 27) 0

/-- Boolean check of the certificate inequalities, scaled by `Q`, on residues mod `9 s`. -/
def checkCert (s : ℕ) (L : List (List ℕ)) (A₀ A₂ A₈ Q : ℕ) : Bool :=
  (List.range (9 * s)).all fun m =>
    if m % 3 = 2 then
      if m % 9 = 5 then decide (Q * cval L m ≤ A₀ * cval L (4 * m % (9 * s)))
      else if m % 9 = 2 then (List.range 3).all fun j =>
        decide (Q * cval L m ≤ A₀ * cval L (4 * m % (9 * s)) +
          A₂ * cval L ((4 * m - 2) / 3 % (3 * s) + j * (3 * s)))
      else (List.range 3).all fun j =>
        decide (Q * cval L m ≤ A₀ * cval L (4 * m % (9 * s)) +
          A₈ * cval L ((2 * m - 1) / 3 % (3 * s) + j * (3 * s)))
    else true

theorem cast_div_le {Q x y : ℕ} {A : ℕ} (hQ : 0 < Q) (h : Q * x ≤ A * y) :
    (x : ℝ) ≤ (A : ℝ) / Q * y := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [div_mul_eq_mul_div, le_div_iff₀ hQ']
  have : ((Q * x : ℕ) : ℝ) ≤ ((A * y : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this; linarith

theorem cast_div_le₂ {Q x y z : ℕ} {A B : ℕ} (hQ : 0 < Q) (h : Q * x ≤ A * y + B * z) :
    (x : ℝ) ≤ (A : ℝ) / Q * y + (B : ℝ) / Q * z := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hQ']
  have : ((Q * x : ℕ) : ℝ) ≤ ((A * y + B * z : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this; linarith

/-- Soundness of `checkCert`. -/
theorem certCond_of_check {s : ℕ} {L : List (List ℕ)} {A₀ A₂ A₈ Q : ℕ} (hQ : 0 < Q)
    (h : checkCert s L A₀ A₂ A₈ Q = true) :
    CertCond (3 * s) (fun m => (cval L m : ℝ)) ((A₀ : ℝ) / Q) ((A₂ : ℝ) / Q) ((A₈ : ℝ) / Q) := by
  intro m hm hm3
  unfold checkCert at h
  rw [List.all_eq_true] at h
  have hm' := h m (List.mem_range.mpr (by omega))
  rw [if_pos hm3] at hm'
  dsimp only
  rw [show 3 * (3 * s) = 9 * s by ring]
  refine ⟨fun h5 => ?_, fun h2 j hj => ?_, fun h8 j hj => ?_⟩
  · rw [if_pos h5] at hm'
    exact cast_div_le hQ (of_decide_eq_true hm')
  · rw [if_neg (by omega), if_pos h2, List.all_eq_true] at hm'
    exact cast_div_le₂ hQ (of_decide_eq_true (hm' j (List.mem_range.mpr hj)))
  · rw [if_neg (by omega), if_neg (by omega), List.all_eq_true] at hm'
    exact cast_div_le₂ hQ (of_decide_eq_true (hm' j (List.mem_range.mpr hj)))

/-- Rational weights: `A^q v^p ≤ u^p Q^q` gives `A / Q ≤ (u / v)^(p / q)`. -/
theorem weight_of_pow {A Q u v p q : ℕ} (hQ : 0 < Q) (hv : 0 < v) (hq : 0 < q)
    (h : A ^ q * v ^ p ≤ u ^ p * Q ^ q) :
    (A : ℝ) / Q ≤ ((u : ℝ) / v) ^ ((p : ℝ) / q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have h0 : (0 : ℝ) ≤ (A : ℝ) / Q := by positivity
  have h0' : (0 : ℝ) ≤ (u : ℝ) / v := by positivity
  have h1 : ((A : ℝ) / Q) ^ q ≤ ((u : ℝ) / v) ^ p := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h
  have e1 : (A : ℝ) / Q = (((A : ℝ) / Q) ^ q) ^ ((q : ℝ)⁻¹) :=
    (Real.pow_rpow_inv_natCast h0 hq.ne').symm
  have e2 : ((u : ℝ) / v) ^ ((p : ℝ) / q) = (((u : ℝ) / v) ^ p) ^ ((q : ℝ)⁻¹) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0', div_eq_mul_inv (p : ℝ)]
  rw [e1, e2]
  exact Real.rpow_le_rpow (by positivity) h1 (by positivity)

/-- **Integer-certificate form.** A passing `checkCert` with `C` bounding the list and
`A₀^q 4^p ≤ Q^q`, `A₂^q 4^p ≤ 3^p Q^q`, `A₈^q 2^p ≤ 3^p Q^q` gives, for `γ = p / q`,
`cval L (a mod 9s) · (X / (4a))^γ ≤ C · π*(a, X)` for every non-cyclic `a ≡ 2 (mod 3)`, `X ≥ a`. -/
theorem intCert_bound {s : ℕ} (hs : 0 < s) {L : List (List ℕ)} {A₀ A₂ A₈ Q C p q : ℕ} (hQ : 0 < Q)
    (hq : 0 < q) (hchk : checkCert s L A₀ A₂ A₈ Q = true) (hCL : L.all (fun l => l.all (· ≤ C)) = true)
    (h₀ : A₀ ^ q * 4 ^ p ≤ 1 ^ p * Q ^ q) (h₂ : A₂ ^ q * 4 ^ p ≤ 3 ^ p * Q ^ q)
    (h₈ : A₈ ^ q * 2 ^ p ≤ 3 ^ p * Q ^ q)
    (a X : ℕ) (ha : a % 3 = 2) (hcyc : ¬ Cyclic a) (haX : a ≤ X) :
    (cval L (a % (9 * s)) : ℝ) * ((X : ℝ) / (4 * a)) ^ ((p : ℝ) / q) ≤ C * piStar a X := by
  have hC : ∀ m, (cval L m : ℝ) ≤ C := by
    intro m
    have : cval L m ≤ C := by
      unfold cval
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      cases hx : L[m / 3 / 27]? with
      | none => simp
      | some l =>
        simp only [Option.getD_some]
        rw [List.all_eq_true] at hCL
        have hl := hCL l (List.mem_of_getElem? hx)
        rw [List.all_eq_true] at hl
        cases hy : l[m / 3 % 27]? with
        | none => simp
        | some x =>
          simp only [Option.getD_some]
          exact of_decide_eq_true (hl x (List.mem_of_getElem? hy))
    exact_mod_cast this
  have w0 := weight_of_pow (u := 1) (v := 4) hQ (by norm_num) hq h₀
  have w2 := weight_of_pow (u := 3) (v := 4) hQ (by norm_num) hq h₂
  have w8 := weight_of_pow (u := 3) (v := 2) hQ (by norm_num) hq h₈
  push_cast at w0 w2 w8
  exact cert_bound s hs (fun m => (cval L m : ℝ)) C _ _ _ _ (by positivity)
    (fun m => by positivity) hC w0 w2 w8 (certCond_of_check hQ hchk) a X ha hcyc haX

/-! ## The `k = 6`, `γ = 3/4` certificate -/

/-- Certificate values `c(3i+2)`, `i < 243`, on residues mod `3^6 = 729`, in blocks of 27. -/
def cert6 : List (List ℕ) := [
  [37610, 18335, 29000, 24021, 12798, 34869, 52431, 9579, 51118, 31789, 11885, 16461, 31815, 12743, 39326, 37988, 9340, 24264, 36599, 18643, 26216, 27471, 9106, 56053, 37525, 10892, 36169],
  [28731, 18029, 31188, 27392, 17917, 39526, 49710, 11063, 71690, 25094, 14001, 17905, 24799, 13643, 43196, 33987, 13500, 33009, 58779, 12751, 28355, 22626, 10190, 71546, 55397, 8127, 100000],
  [36439, 26036, 23076, 26233, 13435, 36910, 67706, 8400, 61882, 24518, 13284, 21595, 26708, 10047, 69968, 37641, 8672, 36561, 40396, 19372, 20995, 27786, 8574, 60648, 53314, 9717, 98289],
  [34234, 25593, 34967, 26535, 14324, 38672, 73188, 9342, 51982, 26041, 14094, 15668, 35439, 13091, 38163, 38079, 9484, 28785, 40961, 23926, 20375, 31148, 8936, 56506, 38389, 9408, 44797],
  [27426, 19036, 24582, 26714, 16439, 36255, 51556, 9230, 74356, 25965, 17331, 17565, 33321, 13152, 50864, 40304, 11126, 41144, 51237, 13122, 23647, 23358, 8775, 75818, 42164, 7912, 70027],
  [37435, 23676, 20750, 31637, 14126, 46110, 63392, 9279, 54979, 25803, 13316, 19845, 27120, 9591, 55342, 40039, 11652, 31499, 35540, 14744, 20388, 26355, 9023, 52763, 68422, 9216, 52234],
  [39013, 21101, 27953, 23382, 17248, 38210, 60341, 8858, 49581, 25555, 12578, 17125, 38604, 15728, 38350, 42848, 8471, 27224, 49323, 18544, 22633, 26904, 11117, 50511, 36463, 9607, 46403],
  [31411, 17383, 22174, 25329, 20554, 34223, 54438, 9174, 99886, 29139, 13163, 17495, 28757, 11971, 54386, 35969, 12393, 31434, 47011, 13424, 23497, 23239, 9080, 90499, 49047, 8168, 77267],
  [44977, 22167, 22657, 26393, 12428, 35980, 74454, 8177, 78089, 27037, 14984, 18236, 24224, 10984, 55346, 49561, 10056, 30580, 38419, 17151, 19369, 24412, 9455, 75699, 53029, 8537, 73765]]

theorem cert6_check : checkCert 81 cert6 353553 805927 1355403 1000000 = true := by decide +kernel

theorem cert6_le : cert6.all (fun l => l.all (· ≤ 100000)) = true := by decide +kernel

/-- **Explicit Krasikov–Lagarias-type bound, `γ = 3/4`.** For every non-cyclic `a ≡ 2 (mod 3)` and
every `X ≥ a`: `c(a mod 729) · (X / (4a))^(3/4) ≤ 100000 · π*(a, X)`, where `c = cert6`
(values between `7912` and `100000`). -/
theorem piStar_lower_three_quarters (a X : ℕ) (ha : a % 3 = 2) (hcyc : ¬ Cyclic a) (haX : a ≤ X) :
    (cval cert6 (a % 729) : ℝ) * ((X : ℝ) / (4 * a)) ^ ((3 : ℝ) / 4) ≤ 100000 * piStar a X := by
  have := intCert_bound (s := 81) (by norm_num) (Q := 1000000) (C := 100000) (p := 3) (q := 4)
    (by norm_num) (by norm_num) cert6_check cert6_le (by norm_num) (by norm_num) (by norm_num)
    a X ha hcyc haX
  push_cast at this
  exact this

/-- The uniform form: `c ≥ 7912` on all residues `≡ 2 (mod 3)`. -/
theorem cert6_min : (List.range 243).all (fun i => decide (7912 ≤ cval cert6 (3 * i + 2))) = true := by
  decide +kernel

/-! ## The `k = 8`, `γ = 4/5` certificate -/

set_option maxRecDepth 20000 in
/-- Certificate values `c(3i+2)`, `i < 2187`, on residues mod `3^8 = 6561`, in blocks of 27. -/
def cert8 : List (List ℕ) := [
  [19580, 8771, 14022, 12427, 6434, 18874, 26679, 4539, 26746, 15367, 5740, 8141, 15663, 6620, 23448, 22152, 4682, 12494, 19570, 9780, 14226, 13841, 5115, 31390, 21023, 7579, 18079],
  [14710, 9954, 16029, 13807, 11684, 20340, 28642, 5552, 43214, 12308, 6152, 10984, 13589, 9016, 24369, 17458, 7235, 21286, 44994, 5778, 15852, 11430, 5050, 36566, 41770, 3717, 58380],
  [20135, 21819, 10771, 13752, 6658, 17731, 71597, 4429, 34391, 12398, 7834, 13099, 14239, 4924, 61825, 20153, 4114, 22448, 22336, 9058, 10679, 17094, 3925, 47912, 29748, 5012, 71285],
  [16396, 15441, 26502, 13069, 8633, 18918, 41158, 5751, 24956, 15556, 7671, 7827, 16884, 5983, 19468, 18818, 4573, 18060, 21825, 12108, 11005, 23051, 4349, 28643, 23919, 5068, 29965],
  [13385, 11684, 15038, 12359, 8232, 24099, 30276, 4036, 56214, 14622, 8606, 9978, 15769, 7055, 24677, 19964, 5262, 28300, 35537, 6062, 13859, 12322, 3991, 53889, 22219, 3976, 35740],
  [24607, 21750, 11422, 16887, 7262, 24698, 41262, 4539, 26890, 12307, 6745, 11190, 13210, 4343, 30080, 18710, 8294, 16940, 20328, 6523, 11497, 15012, 4027, 32361, 45357, 4081, 38193],
  [27422, 9560, 18097, 13320, 12850, 19828, 39521, 4147, 27104, 13222, 6076, 7505, 22006, 7212, 19896, 22354, 3902, 13370, 26719, 14268, 12813, 13076, 5206, 29794, 17573, 4814, 38340],
  [18511, 8946, 10252, 12344, 14029, 18621, 28247, 4460, 75598, 15360, 6024, 8968, 17516, 5559, 35671, 24163, 5581, 17237, 26417, 7272, 13722, 11305, 4309, 49933, 30500, 4731, 38462],
  [28254, 11678, 11459, 16772, 6551, 19402, 66364, 3866, 43167, 13630, 6877, 12964, 14649, 6391, 32512, 28485, 5679, 16892, 20250, 8173, 9275, 14912, 4446, 64630, 35067, 5077, 45661],
  [22556, 10366, 15193, 13470, 5900, 18088, 26642, 4965, 29506, 18553, 6279, 7747, 17272, 6360, 19060, 23827, 4341, 11594, 18476, 9398, 14409, 14475, 4392, 31531, 18551, 5345, 19567],
  [14975, 10228, 19463, 14199, 8498, 19095, 28800, 8018, 42404, 11735, 8497, 8658, 12512, 7204, 27047, 16768, 6377, 15766, 33995, 6189, 22522, 10533, 6266, 37648, 27551, 4271, 77110],
  [17475, 12337, 10439, 13691, 6222, 25526, 53135, 4806, 39693, 11939, 7088, 11064, 12654, 5082, 35497, 21257, 3993, 21351, 21907, 9306, 10372, 15243, 3886, 36016, 26087, 4060, 54969],
  [21560, 12153, 17819, 14445, 8363, 20259, 46964, 4398, 28490, 15442, 7713, 7427, 23810, 7479, 19883, 18718, 6023, 17511, 26256, 12315, 11872, 16009, 4493, 38701, 19182, 5383, 25014],
  [16305, 9770, 13423, 17492, 10275, 20470, 31532, 4974, 67999, 12549, 9779, 9258, 16769, 7114, 26872, 23333, 5643, 22527, 25536, 7814, 11320, 10510, 4271, 38654, 22764, 3576, 40597],
  [18196, 16897, 9972, 18011, 7045, 23406, 48132, 4481, 28110, 13140, 6725, 9514, 13909, 4366, 27914, 23618, 5944, 21810, 17723, 7146, 13928, 14448, 4221, 27076, 36827, 5897, 27861],
  [19610, 13257, 16498, 12464, 10245, 21304, 38550, 4360, 27902, 13227, 6470, 10778, 20804, 12367, 18432, 21814, 4212, 13143, 27949, 12187, 11267, 15415, 5341, 25086, 22373, 5238, 23542],
  [14690, 11207, 11010, 13954, 10157, 16366, 35538, 4579, 53426, 16913, 7624, 8928, 16147, 7355, 27451, 17881, 7140, 16163, 25037, 6491, 12400, 12566, 4627, 70039, 30783, 3604, 56109],
  [30473, 13044, 11584, 12276, 5679, 18908, 36712, 3900, 50476, 15076, 8249, 8243, 11878, 5247, 32637, 26177, 5694, 16495, 23615, 9260, 9410, 12465, 5788, 38115, 26303, 4101, 77266],
  [21459, 9711, 18579, 12477, 6064, 21345, 26519, 5295, 27151, 25254, 5574, 8015, 16004, 6182, 20948, 21215, 4401, 11216, 18734, 10381, 12706, 13527, 3847, 28780, 18438, 6027, 19706],
  [14802, 8977, 20723, 14128, 11465, 22816, 24029, 5201, 52416, 12137, 8100, 9223, 12144, 6536, 20987, 17275, 10798, 19843, 36893, 6259, 13299, 12093, 4935, 44996, 29719, 3706, 75540],
  [22590, 18207, 16612, 14759, 9054, 23695, 66155, 4086, 38665, 12537, 7283, 9954, 13900, 4837, 39169, 20600, 4468, 18040, 22087, 13733, 12772, 13400, 4077, 33110, 31313, 5620, 53340],
  [20267, 13532, 25899, 13806, 7176, 26346, 42451, 4064, 31464, 12612, 6564, 7640, 23459, 8090, 20566, 20514, 4343, 15889, 30304, 14912, 9184, 20265, 4347, 30176, 17772, 4299, 28348],
  [13208, 9287, 11866, 15539, 8685, 18992, 28846, 5515, 37779, 17212, 9365, 9515, 25228, 7416, 27450, 25103, 5679, 21479, 34415, 6099, 14337, 11455, 3859, 52648, 19840, 3463, 39813],
  [19047, 17469, 11281, 14970, 7203, 28109, 39088, 4749, 26945, 12249, 6154, 9876, 15927, 5361, 36762, 29132, 5514, 17442, 19563, 7484, 12944, 12412, 4320, 27157, 49823, 4750, 34507],
  [24176, 12674, 15217, 11597, 9189, 19908, 29077, 4588, 24146, 13181, 5879, 8361, 28279, 10019, 25127, 25227, 3905, 13219, 39084, 8648, 12665, 14603, 8303, 26770, 19421, 4448, 24342],
  [16518, 7900, 11104, 12612, 12130, 19006, 35089, 4853, 98223, 13461, 6773, 9296, 14474, 6664, 35138, 18480, 7713, 17289, 23276, 5843, 10910, 10879, 5659, 53224, 28954, 3767, 70958],
  [21935, 12851, 11945, 15439, 6432, 17462, 41868, 3813, 45603, 13610, 8294, 10059, 11869, 5431, 30167, 41113, 4759, 15554, 24185, 9520, 11082, 12226, 4475, 37851, 43399, 4020, 97775],
  [18867, 9285, 13930, 13805, 5946, 18954, 28242, 4511, 27492, 15833, 5681, 8054, 14815, 6613, 27749, 21270, 5099, 11916, 18085, 11482, 15389, 14642, 5149, 30504, 20239, 6645, 17484],
  [15066, 9648, 17101, 13721, 10843, 20035, 27209, 6024, 41080, 12444, 6170, 9581, 11833, 7698, 23680, 17280, 9485, 26624, 42672, 6093, 18368, 11139, 4788, 35017, 33428, 4505, 57923],
  [20115, 17353, 13381, 13565, 6537, 16857, 59190, 3801, 29919, 14219, 6689, 16036, 15509, 5141, 47792, 18321, 3754, 20415, 20627, 11629, 10236, 16320, 3860, 40987, 34923, 5389, 74405],
  [16907, 20949, 22239, 12415, 9053, 19851, 50067, 4880, 34149, 15661, 6525, 7925, 16974, 5883, 18767, 20269, 4545, 15475, 22740, 10967, 10895, 20211, 4610, 30137, 22118, 5983, 26521],
  [13973, 12375, 17502, 13518, 8904, 18439, 29346, 4059, 41499, 13106, 8695, 10750, 17683, 7702, 27102, 20668, 5882, 35587, 32978, 5944, 12069, 14390, 4017, 53750, 21870, 3849, 44699],
  [23632, 20223, 11380, 18320, 7293, 32984, 35521, 4219, 28076, 12973, 7662, 12489, 12912, 4202, 37674, 18765, 6877, 14902, 19925, 6786, 10877, 15301, 4681, 26022, 61209, 4091, 31949],
  [23414, 10578, 13910, 11759, 9743, 20020, 47518, 4736, 27364, 12231, 6652, 8414, 28850, 7682, 21061, 20915, 4184, 13499, 24128, 11596, 11148, 12841, 5178, 34657, 18533, 4522, 29895],
  [19437, 8256, 10536, 12705, 17286, 17493, 25529, 4145, 59928, 14561, 5841, 7934, 17273, 5402, 28942, 24090, 5610, 16003, 22969, 8864, 14184, 13701, 4226, 54292, 24858, 4094, 38496],
  [30072, 11265, 10575, 15256, 6376, 22898, 52781, 3902, 51276, 13521, 7183, 11105, 12985, 5742, 31880, 25959, 6846, 19732, 19881, 9237, 10437, 15443, 4100, 53816, 29081, 4460, 47330],
  [20972, 8626, 18344, 11560, 6891, 17713, 31528, 4746, 28347, 20712, 5985, 8386, 20328, 6311, 20787, 20345, 4193, 12114, 17946, 9681, 15365, 12713, 5535, 36958, 19224, 5091, 19160],
  [15637, 12079, 16302, 15100, 8508, 21548, 28778, 6312, 38373, 12277, 6608, 8517, 11419, 6063, 24795, 19099, 6831, 16209, 33568, 6113, 17904, 10589, 5528, 40179, 35370, 4540, 98812],
  [19345, 12510, 11317, 14289, 6506, 19917, 49158, 4718, 46286, 11740, 6790, 13770, 13203, 5569, 36775, 19644, 3686, 18148, 24336, 10048, 11409, 16390, 4168, 41086, 28583, 4553, 79705],
  [20826, 13534, 19363, 14810, 8626, 22271, 63717, 4231, 25637, 13357, 9719, 7479, 19853, 7895, 19294, 18578, 5119, 13897, 27535, 13139, 11762, 16257, 4954, 43709, 18557, 5184, 22846],
  [13285, 9014, 15262, 14843, 8149, 18394, 31110, 5879, 53620, 12593, 10404, 9056, 19877, 6438, 28216, 19846, 5150, 20810, 25846, 6912, 11499, 11195, 4047, 39873, 25604, 3758, 37369],
  [17892, 23539, 10435, 24386, 7344, 21786, 37317, 4297, 34329, 13461, 6187, 10328, 13823, 4401, 27726, 25843, 5185, 20638, 18268, 7305, 14227, 12704, 4046, 29426, 33357, 4936, 25529],
  [21911, 12994, 15285, 11396, 8785, 20694, 36346, 4059, 27766, 14021, 7944, 10072, 19396, 9289, 19181, 22315, 4817, 14695, 26077, 11529, 13335, 18198, 6100, 25997, 18823, 4759, 31205],
  [18743, 9469, 10786, 13560, 11177, 17105, 37638, 4501, 50019, 19058, 6989, 8202, 15863, 7089, 30577, 21267, 7828, 16881, 27083, 6307, 11676, 12990, 4126, 73434, 26987, 3456, 42562],
  [25802, 15825, 11465, 12344, 5827, 20693, 37523, 4098, 64369, 16943, 7172, 9200, 11595, 4830, 31876, 26446, 5309, 16508, 18923, 10121, 9628, 11393, 4957, 41871, 26071, 4098, 99951],
  [23425, 8719, 23194, 14618, 6159, 18440, 27026, 4645, 27882, 20494, 5680, 8809, 17891, 7427, 24498, 21559, 4570, 12297, 18143, 10295, 12587, 15213, 4147, 28694, 18079, 6663, 22822],
  [15455, 9484, 18251, 13302, 11315, 28153, 24852, 4922, 41184, 12218, 9578, 9472, 12143, 7949, 21393, 16329, 9297, 22032, 45974, 6385, 13985, 11705, 4426, 42603, 28305, 3577, 58642],
  [18692, 13765, 13642, 13172, 7951, 23287, 61511, 4539, 35620, 11820, 6993, 11054, 13733, 4954, 42835, 19577, 3891, 19815, 22182, 10990, 11226, 12348, 4675, 31757, 31731, 5366, 51211],
  [18906, 16461, 30123, 12832, 7476, 24877, 36965, 4444, 35500, 12595, 6795, 7791, 22732, 7770, 19424, 23304, 4245, 17741, 25437, 20124, 9290, 16159, 4022, 28410, 20241, 4222, 22103],
  [12780, 8393, 10945, 13377, 7552, 22158, 27058, 5016, 37279, 15746, 8535, 8682, 20916, 6895, 32459, 23459, 6683, 20622, 42317, 6321, 17450, 13204, 4037, 56663, 20638, 3482, 37313],
  [22748, 16162, 10638, 15529, 8001, 31812, 44343, 4869, 28753, 14236, 6108, 9718, 18317, 4368, 36059, 24227, 6535, 17115, 19528, 8418, 14728, 12443, 4426, 25758, 37457, 4177, 42977],
  [19222, 11950, 14033, 11687, 8574, 19083, 32172, 4458, 23893, 13665, 6992, 7808, 28259, 8483, 22061, 30664, 3812, 12708, 29634, 8572, 10324, 16373, 6738, 29665, 19996, 5002, 22695],
  [16038, 8171, 13209, 14405, 15115, 17095, 29715, 4331, 70562, 15866, 6437, 9218, 13758, 6216, 41545, 20231, 7474, 16025, 31253, 6655, 11580, 12410, 5177, 75154, 28563, 4342, 56083],
  [23364, 14579, 11521, 15129, 6421, 19178, 47907, 3843, 40901, 12308, 10082, 10675, 12726, 5273, 30713, 29743, 4524, 15288, 22849, 9391, 10466, 13346, 4047, 41963, 35271, 4388, 52603],
  [21638, 8998, 14023, 12783, 5972, 18013, 27367, 4975, 26131, 15747, 6358, 8447, 17164, 6702, 24483, 21268, 4588, 11864, 18164, 9541, 13667, 13754, 6148, 30161, 23765, 6390, 17712],
  [14561, 9604, 14459, 15132, 9333, 19011, 25111, 7065, 45245, 12990, 6381, 9273, 11760, 7176, 23813, 19338, 7593, 23860, 52578, 6050, 14711, 10875, 5004, 41582, 35953, 4210, 50570],
  [20383, 17324, 11558, 12607, 6118, 17270, 51395, 4117, 34308, 12697, 7133, 11642, 13955, 4804, 45498, 17766, 3897, 26785, 21427, 9594, 11616, 19674, 3934, 39712, 29021, 5587, 98790],
  [16430, 17395, 19411, 13628, 7884, 20365, 37402, 5296, 29222, 18698, 6935, 7863, 17064, 6128, 18472, 20455, 4803, 17218, 19679, 11433, 11869, 19434, 4159, 30426, 26961, 5085, 26480],
  [13280, 14132, 14998, 12900, 9387, 22449, 29212, 4053, 51051, 12853, 7890, 8533, 18079, 7318, 30773, 21313, 5704, 26135, 28386, 6187, 14495, 12451, 4329, 67043, 21734, 3719, 36805],
  [28486, 23884, 12969, 21490, 6978, 28837, 34264, 4949, 28086, 12837, 6462, 12211, 15234, 4298, 35720, 19407, 6615, 16736, 19392, 6782, 11483, 17935, 4135, 27136, 47457, 4122, 33302],
  [21824, 9662, 14532, 11867, 10944, 22534, 40321, 4248, 25894, 12408, 7140, 9338, 23094, 7199, 19779, 21846, 3977, 12912, 31160, 11662, 11465, 13165, 5052, 29633, 18401, 4551, 31282],
  [17463, 9417, 11228, 13260, 14793, 16201, 28611, 4521, 54925, 15220, 6626, 7924, 20823, 5391, 27590, 19678, 5551, 14821, 23543, 7864, 13224, 12804, 4808, 53942, 28095, 4052, 39507],
  [37614, 13566, 10777, 13688, 6684, 20447, 52691, 4380, 39717, 12471, 7350, 11864, 12811, 6086, 28508, 34098, 5759, 18396, 18608, 10028, 9437, 13566, 4481, 48246, 37067, 4903, 36985],
  [18005, 8759, 20040, 12522, 6075, 17209, 26235, 4668, 30450, 16243, 5513, 7650, 15984, 5746, 19545, 21696, 4161, 14764, 20960, 8577, 16847, 15932, 5077, 32637, 20388, 5264, 19953],
  [14612, 10367, 16442, 14433, 8396, 22730, 34087, 5922, 35595, 12906, 7765, 8132, 11853, 6448, 23691, 18203, 6840, 16307, 30892, 7356, 17736, 10508, 5561, 51581, 29182, 4131, 70373],
  [19196, 12070, 11647, 13926, 7764, 23849, 50766, 4102, 39715, 11966, 6975, 12443, 12752, 4867, 38407, 23189, 3993, 19703, 20968, 9771, 11694, 16992, 4122, 38922, 29444, 4406, 60724],
  [22372, 13957, 19132, 17894, 9963, 18412, 52909, 5109, 27972, 16834, 8254, 7189, 21715, 6262, 23224, 19352, 5236, 13216, 23980, 16381, 10849, 15484, 4334, 36493, 19741, 4802, 24282],
  [13546, 11537, 14502, 16108, 7653, 17621, 36739, 5076, 53976, 14072, 13517, 8312, 15984, 6203, 31642, 21094, 4871, 27379, 25877, 6654, 11424, 10961, 4092, 39219, 23877, 3662, 39040],
  [18639, 19460, 9627, 19198, 6782, 23409, 39673, 4082, 27615, 13872, 6664, 9694, 14607, 4594, 28027, 20098, 5814, 19347, 17273, 7190, 11971, 15695, 4265, 26392, 34773, 5031, 28606],
  [18440, 15623, 14494, 11861, 7933, 20105, 41328, 4178, 32925, 12649, 7920, 9724, 20775, 9887, 18887, 25090, 4269, 14160, 24131, 9561, 11579, 15467, 6810, 24666, 18593, 4180, 24355],
  [15958, 9462, 10832, 13121, 11036, 17466, 42985, 4698, 56158, 16813, 6459, 8252, 17319, 6847, 28696, 19079, 6527, 20556, 28552, 6101, 13356, 13807, 4141, 87203, 28165, 3681, 50507],
  [23693, 12269, 11708, 12327, 6006, 19850, 38049, 3747, 55515, 17603, 7337, 9140, 11786, 6162, 33036, 23997, 5216, 17838, 19786, 8873, 10842, 12473, 5571, 44904, 26370, 3746, 69731],
  [22257, 8886, 18879, 14349, 5965, 19116, 29537, 4374, 32159, 18505, 5369, 7721, 17349, 6146, 18802, 20652, 4515, 11849, 18444, 10433, 16161, 15687, 4141, 29747, 18819, 5313, 22996],
  [16939, 8896, 23436, 16105, 13913, 23682, 25093, 5106, 40901, 13166, 7966, 8608, 11211, 6320, 20499, 16953, 9291, 16395, 32524, 6574, 13134, 11311, 5217, 39476, 30562, 4080, 52708],
  [18803, 15751, 15122, 14030, 7512, 29164, 72646, 4203, 39608, 12677, 6992, 10407, 13387, 4788, 50680, 21003, 3867, 22331, 21223, 11821, 11033, 13847, 4175, 29026, 31574, 6468, 49437],
  [18127, 12297, 24639, 15051, 6470, 22077, 41164, 4242, 40216, 11701, 7007, 8605, 29416, 9366, 19239, 19655, 5009, 15619, 26235, 15603, 9219, 18331, 4080, 35884, 22723, 4329, 23471],
  [13071, 9407, 12532, 12870, 7741, 18751, 27305, 4501, 37072, 13698, 11211, 9075, 20120, 5920, 28590, 29562, 5255, 20091, 34870, 6703, 14384, 12681, 4243, 42345, 20627, 3455, 34410],
  [24013, 16691, 10426, 15818, 6894, 40446, 37507, 5883, 30175, 12575, 6363, 10659, 15569, 4454, 43513, 24638, 5256, 15884, 22370, 7850, 14815, 12536, 4561, 27848, 39962, 5161, 33050],
  [19879, 13588, 13534, 11680, 7934, 19687, 29389, 4314, 24738, 15067, 6273, 7997, 32844, 7790, 20598, 28525, 3875, 14299, 33286, 8670, 11166, 15767, 6084, 27586, 19038, 5158, 23916],
  [18164, 8250, 10702, 12921, 10693, 16765, 27416, 4613, 75003, 15009, 6905, 9097, 13073, 5960, 32421, 21716, 9672, 17586, 24785, 7471, 11975, 11272, 4504, 59863, 32331, 4170, 57712],
  [21897, 12331, 13566, 17879, 7355, 17919, 55379, 3840, 43148, 14634, 9378, 8796, 12095, 5972, 35126, 31644, 4298, 16533, 27538, 10630, 9652, 13343, 4811, 50755, 35472, 4387, 74205]]

theorem cert8_check : checkCert 729 cert8 329876 794417 1383161 1000000 = true := by decide +kernel

theorem cert8_le : cert8.all (fun l => l.all (· ≤ 99951)) = true := by decide +kernel

theorem cert8_min : (List.range 2187).all (fun i => decide (3455 ≤ cval cert8 (3 * i + 2))) = true := by
  decide +kernel

theorem cert8_ge (m : ℕ) (hm : m % 3 = 2) : 3455 ≤ cval cert8 (m % 6561) := by
  have h := cert8_min
  rw [List.all_eq_true] at h
  have hlt : m % 6561 / 3 < 2187 := by omega
  have := of_decide_eq_true (h _ (List.mem_range.mpr hlt))
  rwa [show 3 * (m % 6561 / 3) + 2 = m % 6561 by omega] at this

/-- **Explicit Krasikov–Lagarias-type bound, `γ = 4/5`.** For every non-cyclic `a ≡ 2 (mod 3)`
and every `X ≥ a`: `3455 · (X / (4a))^(4/5) ≤ 99951 · π*(a, X)`. -/
theorem piStar_lower_four_fifths (a X : ℕ) (ha : a % 3 = 2) (hcyc : ¬ Cyclic a) (haX : a ≤ X) :
    (3455 : ℝ) * ((X : ℝ) / (4 * a)) ^ ((4 : ℝ) / 5) ≤ 99951 * piStar a X := by
  have := intCert_bound (s := 729) (by norm_num) (Q := 1000000) (C := 99951) (p := 4) (q := 5)
    (by norm_num) (by norm_num) cert8_check cert8_le (by norm_num) (by norm_num) (by norm_num)
    a X ha hcyc haX
  push_cast at this
  have hge : (3455 : ℝ) ≤ (cval cert8 (a % 6561) : ℝ) := by exact_mod_cast cert8_ge a ha
  have hx : (0 : ℝ) ≤ ((X : ℝ) / (4 * a)) ^ ((4 : ℝ) / 5) := by positivity
  calc (3455 : ℝ) * ((X : ℝ) / (4 * a)) ^ ((4 : ℝ) / 5)
      ≤ (cval cert8 (a % 6561) : ℝ) * ((X : ℝ) / (4 * a)) ^ ((4 : ℝ) / 5) :=
        mul_le_mul_of_nonneg_right hge hx
    _ ≤ 99951 * piStar a X := this

/-! ## Numbers reaching one -/

theorem iter_five_tail (p : ℕ) : T^[p + 4] 5 = 1 ∨ T^[p + 4] 5 = 2 := by
  induction p with
  | zero => left; decide
  | succ p ih =>
    rw [show p + 1 + 4 = 1 + (p + 4) by ring, Function.iterate_add_apply]
    simp only [Function.iterate_one]
    rcases ih with h | h <;> rw [h] <;> [right; left] <;> decide

/-- `5` is not on a cycle (`5 → 8 → 4 → 2 → 1 → 2`). -/
theorem five_not_cyclic : ¬ Cyclic 5 := by
  rintro ⟨p, hp, h⟩
  rcases (show p = 1 ∨ p = 2 ∨ p = 3 ∨ 4 ≤ p by omega) with rfl | rfl | rfl | h4
  · revert h; decide
  · revert h; decide
  · revert h; decide
  · obtain ⟨r, rfl⟩ : ∃ r, p = r + 4 := ⟨p - 4, by omega⟩
    rcases iter_five_tail r with h' | h' <;> omega

/-- Every number reaching `5` reaches `1`. -/
theorem reach_one_of_reach_five {X n : ℕ} (h : ReachWithin 5 X n) : ∃ j, T^[j] n = 1 := by
  obtain ⟨j, hj, -⟩ := h
  exact ⟨4 + j, by rw [Function.iterate_add_apply, hj]; decide⟩

/-- **Corollary.** For every `X ≥ 5`,
`#{n ≤ X : T^j n = 1 for some j} ≥ (3455 / 99951) · (X / 20)^(4/5)`. -/
theorem reachesOne_count_four_fifths (X : ℕ) (hX : 5 ≤ X) :
    (3455 : ℝ) * ((X : ℝ) / 20) ^ ((4 : ℝ) / 5) ≤
      99951 * (((range (X + 1)).filter (fun n => ∃ j, T^[j] n = 1)).card : ℝ) := by
  have h := piStar_lower_four_fifths 5 X (by norm_num) five_not_cyclic hX
  have hle : piStar 5 X ≤ ((range (X + 1)).filter (fun n => ∃ j, T^[j] n = 1)).card := by
    unfold piStar
    apply card_le_card
    intro n hn
    rw [mem_filter] at hn ⊢
    exact ⟨hn.1, reach_one_of_reach_five hn.2⟩
  have hle' : (piStar 5 X : ℝ) ≤ (((range (X + 1)).filter (fun n => ∃ j, T^[j] n = 1)).card : ℝ) := by
    exact_mod_cast hle
  norm_num at h
  calc (3455 : ℝ) * ((X : ℝ) / 20) ^ ((4 : ℝ) / 5) ≤ 99951 * piStar 5 X := by
        convert h using 3
    _ ≤ _ := mul_le_mul_of_nonneg_left hle' (by norm_num)

end KLEffective
