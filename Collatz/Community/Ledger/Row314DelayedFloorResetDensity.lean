import Collatz.Community.Ledger.Row314FloorUpperDensity
import Collatz.Community.Ledger.Row314ShortFloorReset
import Collatz.Community.Ledger.ThreeRowDenseMergers
import Collatz.Ledger.ShortcutOddCountMoment
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Delayed Floor-reset lower asymptotic density in positive progressions

For any positive arithmetic progression `B(q) = b + 2^d * A * q` with `A` odd,
and any fixed shrink exponent `g : ℕ` and positive block count `N : ℕ`, we count
finite dyadic parity cylinders after `d` forced shortcut steps:
- in the next `n = 25 * (d + g + W * N + 1)` fresh steps, at most `3n / 5` are odd;
- in the following `N` disjoint `W`-bit blocks, at least one block hits a certified
  `W`-bit Floor reset residue `r0` (taking `steps ≤ W` shortcut steps into the
  positive Floor Ball 1 ticket `c = 7892904754 + 14693280768 * w`).

We prove the general marker-width lower asymptotic density bound
`(1 - 25 / n) * (1 - (1 - 2^(-W))^N)` over `ℝ`, specialize it to both the
48-bit `W0` marker (`Row314FloorTowerTransfer.word_W0`, `steps = 38`,
`r0 = 151202118626993`) and the 39-bit short marker
(`Row314ShortFloorReset.floor_reset`, `steps = 29`, `r0 = 295316637947`),
deduce natural density one (and `ZeroDensity` of the complement) at every fixed
gain `g`, and deduce the conditional two-arm natural density one corollary by
applying `Row314FloorUpperDensity.fixed_clock_failures_zeroDensity` over the
finite list of clocks `m ≤ d + n + J` before passing to the `N → ∞` limit.
-/

namespace CollatzConjecture.Row314DelayedFloorResetDensity

open Function Finset Filter
open scoped Topology
open ThreeRow224Price (Live)
open TriplingDensity (below countBelow ZeroDensity)
open private floor_ball_of_mods from Collatz.Community.Ledger.Row314FloorTowerTransfer

/-- The literal cheap Floor Ball 1 receiver ticket `7892904754 + 14693280768 * w`. -/
def FloorTicket (c : ℕ) : Prop :=
  ∃ w : ℕ, c = 7892904754 + 14693280768 * w

/-- Finite-prefix density ratio `countBelow S L / L` over `ℝ`. -/
noncomputable def densityRatio (S : Set ℕ) (L : ℕ) : ℝ :=
  (countBelow S L : ℝ) / (L : ℝ)

/-- Lower asymptotic density over `ℝ`. -/
noncomputable def lowerDensity (S : Set ℕ) : ℝ :=
  Filter.liminf (densityRatio S) Filter.atTop

/-- Cofactors `q` admitting a clock `m ≤ M` with `2^g * T^[m](B(q)) < B(q)` on `FloorTicket`. -/
def WindowHit (b d A g M : ℕ) : Set ℕ :=
  {q | ∃ m ≤ M, let B := b + 2 ^ d * A * q
    2 ^ g * shortcutStep^[m] B < B ∧ FloorTicket (shortcutStep^[m] B)}

/-- Cofactors `q` admitting some clock `m` with `2^g * T^[m](B(q)) < B(q)` on `FloorTicket`. -/
def DelayedHit (b d A g : ℕ) : Set ℕ :=
  {q | ∃ m : ℕ, let B := b + 2 ^ d * A * q
    2 ^ g * shortcutStep^[m] B < B ∧ FloorTicket (shortcutStep^[m] B)}

/-- Cofactors `q` admitting a strictly smaller `FloorTicket` donor with an upper contact. -/
def TwoArmDelayedHit (b d A g : ℕ) : Set ℕ :=
  {q | ∃ m : ℕ, let B := b + 2 ^ d * A * q; let c := shortcutStep^[m] B
    2 ^ g * c < B ∧ FloorTicket c ∧
      ∃ j : ℕ, shortcutStep^[j + m] (9 * B - 1) = shortcutStep^[j] (9 * c - 1)}

/-- Every member of `FloorTicket` is a live Floor Ball 1 ternary unit. -/
theorem floorTicket_props {c : ℕ} (hc : FloorTicket c) :
    0 < c ∧ c % 9 = 1 ∧ c % 2304 = 2098 ∧ c % 1024 = 818 ∧
      (∃ s : ℕ, c = 82 + 288 * (127 + 288 * s) ∧ s % 3 ^ 11 = 95159) ∧ Live c := by
  obtain ⟨w, rfl⟩ := hc
  have hpos : 0 < 7892904754 + 14693280768 * w := by omega
  have hmod2 : (7892904754 + 14693280768 * w) % 1024 = 818 := by
    rw [show 7892904754 + 14693280768 * w = 7892904754 + 1024 * (14348907 * w) by ring,
      Nat.add_mul_mod_self_left]
  have hmod3 : (7892904754 + 14693280768 * w) % 14348907 = 1005904 := by
    rw [show 7892904754 + 14693280768 * w = 1005904 + 14348907 * (550 + 1024 * w) by ring,
      Nat.add_mul_mod_self_left]
  obtain ⟨unit, row, ball, live⟩ := floor_ball_of_mods _ hmod2 hmod3
  exact ⟨hpos, unit, row, hmod2, ball, live⟩

/-! ### Section 1: Exact finite dyadic cylinder counting -/

private theorem card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

private theorem shortcutOddCount_add (i f n : ℕ) :
    shortcutOddCount (i + f) n = shortcutOddCount i n + shortcutOddCount f (shortcutStep^[i] n) := by
  apply Nat.pow_right_injective (by decide : 2 ≤ (3 : ℕ))
  dsimp only
  rw [pow_add, ← shortcutSlope_eq_three_pow, ← shortcutSlope_eq_three_pow,
    ← shortcutSlope_eq_three_pow, shortcutSlope_add]

private theorem shortcutIterate_mod_add_pow (t W x q : ℕ) :
    shortcutStep^[t] (x + 2 ^ (t + W) * q) % 2 ^ W = shortcutStep^[t] x % 2 ^ W := by
  rw [pow_add, Nat.mul_assoc, shortcutIterate_add_pow,
    show shortcutSlope t x * (2 ^ W * q) = 2 ^ W * (shortcutSlope t x * q) by ring,
    Nat.add_mul_mod_self_left]

private theorem shortcutIterate_mod_pow (t W x : ℕ) :
    shortcutStep^[t] (x % 2 ^ (t + W)) % 2 ^ W = shortcutStep^[t] x % 2 ^ W := by
  have h := shortcutIterate_mod_add_pow t W (x % 2 ^ (t + W)) (x / 2 ^ (t + W))
  rw [Nat.mod_add_div] at h
  exact h.symm

private theorem card_filter_range_eq_fin (M : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range M).filter P).card =
      (Finset.univ.filter (fun x : Fin M => P x.1)).card := by
  symm
  refine Finset.card_bij (fun (x : Fin M) _ => x.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr x.2, hx⟩
  · intro x _ y _ hxy
    exact Fin.ext hxy
  · intro y hy
    obtain ⟨hyM, hyP⟩ := Finset.mem_filter.mp hy
    refine ⟨⟨y, Finset.mem_range.mp hyM⟩, ?_, rfl⟩
    simp [hyP]

/-- Exact dyadic independence: `x ↦ (x mod 2^a, T^[a](x) mod 2^b)` is a bijection
from `Fin (2^(a + b))` to `Fin (2^a) × Fin (2^b)`. -/
private theorem dyadic_split_bij (a b : ℕ) :
    Function.Bijective
      (fun x : Fin (2 ^ (a + b)) =>
        ((⟨x.1 % 2 ^ a, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ a)),
         (⟨shortcutStep^[a] x.1 % 2 ^ b, Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ b)))) := by
  have hcard : Fintype.card (Fin (2 ^ (a + b))) = Fintype.card (Fin (2 ^ a) × Fin (2 ^ b)) := by
    simp [pow_add]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard⟩
  intro x y hxy
  have h1 : x.1 % 2 ^ a = y.1 % 2 ^ a := congrArg (fun p => p.1.1) hxy
  have h2 : shortcutStep^[a] x.1 % 2 ^ b = shortcutStep^[a] y.1 % 2 ^ b :=
    congrArg (fun p => p.2.1) hxy
  have hx_eq : shortcutStep^[a] x.1 =
      shortcutStep^[a] (x.1 % 2 ^ a) + 3 ^ shortcutOddCount a (x.1 % 2 ^ a) * (x.1 / 2 ^ a) := by
    conv_lhs => rw [← Nat.mod_add_div x.1 (2 ^ a)]
    rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
  have hy_eq : shortcutStep^[a] y.1 =
      shortcutStep^[a] (x.1 % 2 ^ a) + 3 ^ shortcutOddCount a (x.1 % 2 ^ a) * (y.1 / 2 ^ a) := by
    conv_lhs => rw [← Nat.mod_add_div y.1 (2 ^ a), ← h1]
    rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
  have hmod : Nat.ModEq (2 ^ b)
      (shortcutStep^[a] (x.1 % 2 ^ a) + 3 ^ shortcutOddCount a (x.1 % 2 ^ a) * (x.1 / 2 ^ a))
      (shortcutStep^[a] (x.1 % 2 ^ a) + 3 ^ shortcutOddCount a (x.1 % 2 ^ a) * (y.1 / 2 ^ a)) := by
    change _ % 2 ^ b = _ % 2 ^ b
    rw [← hx_eq, ← hy_eq]
    exact h2
  have hcop : Nat.Coprime (2 ^ b) (3 ^ shortcutOddCount a (x.1 % 2 ^ a)) :=
    ((by decide : Nat.Coprime 2 3).pow_left b).pow_right _
  have hqmod : Nat.ModEq (2 ^ b) (x.1 / 2 ^ a) (y.1 / 2 ^ a) :=
    (Nat.ModEq.add_left_cancel' _ hmod).cancel_left_of_coprime hcop
  have hxlt : x.1 / 2 ^ a < 2 ^ b := Nat.div_lt_of_lt_mul (by simpa [pow_add] using x.2)
  have hylt : y.1 / 2 ^ a < 2 ^ b := Nat.div_lt_of_lt_mul (by simpa [pow_add] using y.2)
  have hdiv : x.1 / 2 ^ a = y.1 / 2 ^ a := by
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hxlt, Nat.mod_eq_of_lt hylt] using hqmod
  apply Fin.ext
  calc
    x.1 = x.1 % 2 ^ a + 2 ^ a * (x.1 / 2 ^ a) := (Nat.mod_add_div x.1 (2 ^ a)).symm
    _ = y.1 % 2 ^ a + 2 ^ a * (y.1 / 2 ^ a) := by rw [h1, hdiv]
    _ = y.1 := Nat.mod_add_div y.1 (2 ^ a)

private theorem card_dyadic_split (a b : ℕ) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hP : ∀ x, P (x % 2 ^ a) ↔ P x)
    (hQ : ∀ x, Q (x % 2 ^ b) ↔ Q x) :
    ((Finset.range (2 ^ (a + b))).filter (fun x => P x ∧ Q (shortcutStep^[a] x))).card =
      ((Finset.range (2 ^ a)).filter P).card * ((Finset.range (2 ^ b)).filter Q).card := by
  rw [card_filter_range_eq_fin, card_filter_range_eq_fin, card_filter_range_eq_fin,
    ← Finset.card_product]
  let e := Equiv.ofBijective _ (dyadic_split_bij a b)
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hP x.1).mpr hx.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hQ (shortcutStep^[a] x.1)).mpr hx.2
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    have he := e.apply_symm_apply p
    have h1 : (e.symm p).1 % 2 ^ a = p.1.1 := congrArg (fun q => q.1.1) he
    have h2 : shortcutStep^[a] (e.symm p).1 % 2 ^ b = p.2.1 := congrArg (fun q => q.2.1) he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨(hP _).mp (h1.symm ▸ hp1), (hQ _).mp (h2.symm ▸ hp2)⟩

/-- Shifting by an odd-slope affine map permutes residues modulo `2^S`. -/
private theorem card_filter_affine_odd (S X H : ℕ) (hH : Odd H) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ x, P (x % 2 ^ S) ↔ P x) :
    ((Finset.range (2 ^ S)).filter (fun r => P (X + H * r))).card =
      ((Finset.range (2 ^ S)).filter P).card := by
  rw [card_filter_range_eq_fin, card_filter_range_eq_fin]
  let f : Fin (2 ^ S) → Fin (2 ^ S) :=
    fun r => ⟨(X + H * r.1) % 2 ^ S, Nat.mod_lt _ (by positivity)⟩
  have hf_inj : Function.Injective f := by
    intro r₁ r₂ hr
    have hmod : Nat.ModEq (2 ^ S) (X + H * r₁.1) (X + H * r₂.1) := congrArg Fin.val hr
    have hcop : Nat.Coprime (2 ^ S) H := hH.coprime_two_left.pow_left S
    have hrmod := (Nat.ModEq.add_left_cancel' X hmod).cancel_left_of_coprime hcop
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt r₁.2, Nat.mod_eq_of_lt r₂.2] using hrmod)
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
  refine Finset.card_bij (fun r _ => e r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact (hP _).mpr hr
  · intro r₁ _ r₂ _ h
    exact e.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    have he : (X + H * (e.symm y).1) % 2 ^ S = y.1 := congrArg Fin.val (e.apply_symm_apply y)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hP _).mp (he.symm ▸ hy)

/-! ### Section 2: Exact second moment and Chebyshev bound on odd steps -/

private theorem sum_sq_oddCount_range (n : ℕ) :
    ∑ x ∈ Finset.range (2 ^ n), ((2 * (shortcutOddCount n x : ℤ) - (n : ℤ)) ^ 2) =
      (n : ℤ) * (2 : ℤ) ^ n := by
  induction n with
  | zero => simp [shortcutOddCount]
  | succ n ih =>
    let e := Equiv.ofBijective _ (dyadic_split_bij 1 n)
    have hfin : (∑ x ∈ Finset.range (2 ^ (n + 1)),
        ((2 * (shortcutOddCount (n + 1) x : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2)) =
        ∑ x : Fin (2 ^ (1 + n)),
          ((2 * (shortcutOddCount (n + 1) x.1 : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2) := by
      rw [show 2 ^ (n + 1) = 2 ^ (1 + n) by rw [Nat.add_comm]]
      exact (Fin.sum_univ_eq_sum_range
        (fun k : ℕ => (2 * (shortcutOddCount (n + 1) k : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2)
        (2 ^ (1 + n))).symm
    let g : Fin 2 × Fin (2 ^ n) → ℤ := fun p =>
      (2 * ((shortcutOddCount n p.2.1 + if p.1.1 = 0 then 0 else 1 : ℕ) : ℤ) -
        ((n + 1 : ℕ) : ℤ)) ^ 2
    have hcomp : ∀ x : Fin (2 ^ (1 + n)),
        (2 * (shortcutOddCount (n + 1) x.1 : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2 = g (e x) := by
      intro x
      have hodd : shortcutOddCount (n + 1) x.1 =
          shortcutOddCount n (shortcutStep x.1 % 2 ^ n) + if x.1 % 2 = 0 then 0 else 1 := by
        simp only [shortcutOddCount, shortcutOddCount_mod_pow, Nat.even_iff]
      have h1 : (e x).1.1 = x.1 % 2 := by simp [e]
      have h2 : (e x).2.1 = shortcutStep x.1 % 2 ^ n := by simp [e]
      dsimp only [g]
      rw [h1, h2, ← hodd]
    have hsum_y : (∑ y : Fin (2 ^ n), (2 * (shortcutOddCount n y.1 : ℤ) - (n : ℤ)) ^ 2) =
        (n : ℤ) * (2 : ℤ) ^ n := by
      rw [Fin.sum_univ_eq_sum_range
        (fun k : ℕ => (2 * (shortcutOddCount n k : ℤ) - (n : ℤ)) ^ 2) (2 ^ n), ih]
    rw [hfin]
    calc
      ∑ x : Fin (2 ^ (1 + n)),
          ((2 * (shortcutOddCount (n + 1) x.1 : ℤ) - ((n + 1 : ℕ) : ℤ)) ^ 2)
        = ∑ x : Fin (2 ^ (1 + n)), g (e x) := by
            refine Finset.sum_congr rfl fun x _ => hcomp x
      _ = ∑ p : Fin 2 × Fin (2 ^ n), g p := Equiv.sum_comp e g
      _ = ∑ y : Fin (2 ^ n), (g (0, y) + g (1, y)) := by
            rw [Fintype.sum_prod_type_right]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Fin.sum_univ_two]
      _ = ∑ y : Fin (2 ^ n),
            (2 * (2 * (shortcutOddCount n y.1 : ℤ) - (n : ℤ)) ^ 2 + 2) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            dsimp [g]
            ring
      _ = 2 * (∑ y : Fin (2 ^ n), (2 * (shortcutOddCount n y.1 : ℤ) - (n : ℤ)) ^ 2) +
            ∑ _y : Fin (2 ^ n), (2 : ℤ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 2 * ((n : ℤ) * (2 : ℤ) ^ n) + (2 ^ n : ℕ) * (2 : ℤ) := by
            rw [hsum_y, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ((n + 1 : ℕ) : ℤ) * (2 : ℤ) ^ (n + 1) := by
            push_cast
            ring

private theorem card_good_oddCount_ge (n : ℕ) (hn : 0 < n) :
    (1 - 25 / (n : ℝ)) * (2 : ℝ) ^ n ≤
      (((Finset.range (2 ^ n)).filter (fun x => 5 * shortcutOddCount n x ≤ 3 * n)).card : ℝ) := by
  let U := Finset.range (2 ^ n)
  let good := U.filter (fun x => 5 * shortcutOddCount n x ≤ 3 * n)
  let bad := U.filter (fun x => ¬ (5 * shortcutOddCount n x ≤ 3 * n))
  have hpart : good.card + bad.card = 2 ^ n := by
    rw [card_filter_add_not, Finset.card_range]
  have hbad_z : (bad.card : ℤ) * (n : ℤ) ^ 2 ≤ 25 * ((n : ℤ) * (2 : ℤ) ^ n) := by
    calc
      (bad.card : ℤ) * (n : ℤ) ^ 2
        = ∑ _x ∈ bad, (n : ℤ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ bad, 25 * (2 * (shortcutOddCount n x : ℤ) - (n : ℤ)) ^ 2 := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hlt : 3 * n < 5 * shortcutOddCount n x := by
              have hmem := (Finset.mem_filter.mp hx).2
              omega
            have hdiff : (n : ℤ) ≤ 5 * (2 * (shortcutOddCount n x : ℤ) - (n : ℤ)) := by omega
            have hnn : (0 : ℤ) ≤ (n : ℤ) := by omega
            have hsq := mul_self_le_mul_self hnn hdiff
            linarith
      _ ≤ ∑ x ∈ U, 25 * (2 * (shortcutOddCount n x : ℤ) - (n : ℤ)) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro x _ _
            positivity
      _ = 25 * ∑ x ∈ U, (2 * (shortcutOddCount n x : ℤ) - (n : ℤ)) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = 25 * ((n : ℤ) * (2 : ℤ) ^ n) := by rw [sum_sq_oddCount_range]
  have hbad_z' : (bad.card : ℤ) * (n : ℤ) ≤ 25 * (2 : ℤ) ^ n := by
    have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
    nlinarith
  have hbad_r : (bad.card : ℝ) * (n : ℝ) ≤ 25 * (2 : ℝ) ^ n := by
    exact_mod_cast hbad_z'
  have hpart_r : (good.card : ℝ) + (bad.card : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hpart
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hbad_div : (bad.card : ℝ) ≤ 25 / (n : ℝ) * (2 : ℝ) ^ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hn_pos_r]
    linarith
  linarith

/-! ### Section 3: Exact disjoint-block hit count -/

private def HitsBlock (W r0 N x : ℕ) : Prop :=
  ∃ k < N, shortcutStep^[k * W] x % 2 ^ W = r0

private instance (W r0 N : ℕ) : DecidablePred (HitsBlock W r0 N) := by
  intro x
  unfold HitsBlock
  infer_instance

private theorem hitsBlock_mod (W r0 N x : ℕ) :
    HitsBlock W r0 N (x % 2 ^ (W * N)) ↔ HitsBlock W r0 N x := by
  constructor <;> rintro ⟨k, hk, hhit⟩ <;> refine ⟨k, hk, ?_⟩
  · have hle : k * W + W ≤ W * N := by
      rw [Nat.mul_comm k W, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left W hk
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
    have hsplit : x = x % 2 ^ (W * N) + 2 ^ (k * W + W) * (2 ^ t * (x / 2 ^ (W * N))) := by
      rw [← Nat.mul_assoc, ← pow_add, ← ht, Nat.mod_add_div]
    conv_lhs => rw [hsplit]
    rw [shortcutIterate_mod_add_pow]
    exact hhit
  · have hle : k * W + W ≤ W * N := by
      rw [Nat.mul_comm k W, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left W hk
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
    have hsplit : x = x % 2 ^ (W * N) + 2 ^ (k * W + W) * (2 ^ t * (x / 2 ^ (W * N))) := by
      rw [← Nat.mul_assoc, ← pow_add, ← ht, Nat.mod_add_div]
    rw [hsplit, shortcutIterate_mod_add_pow] at hhit
    exact hhit

private theorem card_miss_blocks (W r0 N : ℕ) (hr0 : r0 < 2 ^ W) :
    ((Finset.range (2 ^ (W * N))).filter (fun x => ¬ HitsBlock W r0 N x)).card =
      (2 ^ W - 1) ^ N := by
  induction N with
  | zero =>
    simp [HitsBlock]
  | succ N ih =>
    have heq : ∀ x : ℕ, (¬ HitsBlock W r0 (N + 1) x) ↔
        (x % 2 ^ W ≠ r0 ∧ ¬ HitsBlock W r0 N (shortcutStep^[W] x)) := by
      intro x
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · intro hx
          exact h ⟨0, Nat.succ_pos N, by simpa using hx⟩
        · rintro ⟨k, hk, hhit⟩
          refine h ⟨k + 1, Nat.succ_lt_succ hk, ?_⟩
          rw [show (k + 1) * W = k * W + W by ring, Function.iterate_add_apply]
          exact hhit
      · rintro ⟨h0, htail⟩ ⟨k, hk, hhit⟩
        cases k with
        | zero => exact h0 (by simpa using hhit)
        | succ k =>
          apply htail
          refine ⟨k, Nat.lt_of_succ_lt_succ hk, ?_⟩
          rw [show (k + 1) * W = k * W + W by ring, Function.iterate_add_apply] at hhit
          exact hhit
    have hmul : W * (N + 1) = W + W * N := by ring
    rw [hmul]
    have hfilt : (Finset.range (2 ^ (W + W * N))).filter (fun x => ¬ HitsBlock W r0 (N + 1) x) =
        (Finset.range (2 ^ (W + W * N))).filter
          (fun x => x % 2 ^ W ≠ r0 ∧ ¬ HitsBlock W r0 N (shortcutStep^[W] x)) := by
      ext x
      simp only [Finset.mem_filter, heq]
    rw [hfilt, card_dyadic_split W (W * N) (fun x => x % 2 ^ W ≠ r0) (fun x => ¬ HitsBlock W r0 N x)
      (fun x => by simp) (fun x => by simp [hitsBlock_mod]), ih]
    have hbase : ((Finset.range (2 ^ W)).filter (fun x => x % 2 ^ W ≠ r0)).card = 2 ^ W - 1 := by
      have hsub : (Finset.range (2 ^ W)).filter (fun x => x % 2 ^ W ≠ r0) =
          (Finset.range (2 ^ W)).erase r0 := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
        constructor
        · rintro ⟨hx, hne⟩
          exact ⟨by simpa [Nat.mod_eq_of_lt hx] using hne, hx⟩
        · rintro ⟨hne, hx⟩
          exact ⟨hx, by simpa [Nat.mod_eq_of_lt hx] using hne⟩
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_range.mpr hr0), Finset.card_range]
    rw [hbase, pow_succ']

private theorem card_hits_blocks (W r0 N : ℕ) (hr0 : r0 < 2 ^ W) :
    ((Finset.range (2 ^ (W * N))).filter (fun x => HitsBlock W r0 N x)).card =
      (2 ^ W) ^ N - (2 ^ W - 1) ^ N := by
  have hpart := card_filter_add_not (Finset.range (2 ^ (W * N))) (fun x => HitsBlock W r0 N x)
  rw [Finset.card_range, card_miss_blocks W r0 N hr0] at hpart
  rw [← pow_mul]
  exact Nat.eq_sub_of_add_eq hpart

/-! ### Section 4: Slope shrink and periodic cylinder lower density -/

private theorem slope_shrink_bound {d g J O rem : ℕ}
    (hrem : rem ≤ J) (hO : 5 * O ≤ 3 * (25 * (d + g + J + 1))) :
    2 ^ g * 3 ^ (d + O + rem) < 2 ^ (d + 25 * (d + g + J + 1) + rem) := by
  let K := d + g + J + 1
  have hKpos : 1 ≤ K := by dsimp [K]; omega
  have hO_le : O ≤ 15 * K := by dsimp [K] at hO ⊢; omega
  have h3d : 3 ^ d ≤ 2 ^ d * 2 ^ d := by
    calc
      3 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide) d
      _ = (2 * 2) ^ d := by norm_num
      _ = 2 ^ d * 2 ^ d := Nat.mul_pow 2 2 d
  have h3r : 3 ^ rem ≤ 2 ^ rem * 2 ^ rem := by
    calc
      3 ^ rem ≤ 4 ^ rem := Nat.pow_le_pow_left (by decide) rem
      _ = (2 * 2) ^ rem := by norm_num
      _ = 2 ^ rem * 2 ^ rem := Nat.mul_pow 2 2 rem
  have h3O : 3 ^ O ≤ (27 ^ 5) ^ K := by
    calc
      3 ^ O ≤ 3 ^ (15 * K) := Nat.pow_le_pow_right (by decide) hO_le
      _ = (3 ^ 15) ^ K := by rw [pow_mul]
      _ = (27 ^ 5) ^ K := by norm_num
  have hcore : 2 ^ K * (27 ^ 5) ^ K < (32 ^ 5) ^ K := by
    rw [← Nat.mul_pow]
    exact Nat.pow_lt_pow_left (by norm_num : 2 * 27 ^ 5 < 32 ^ 5) (by omega)
  have hpow2 : 2 ^ (g + d + rem) ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega)
  have h32 : (32 ^ 5) ^ K = 2 ^ (25 * K) := by
    rw [← pow_mul]
    have : (32 : ℕ) = 2 ^ 5 := by norm_num
    rw [this, ← pow_mul]
    ring_nf
  calc
    2 ^ g * 3 ^ (d + O + rem)
      = 2 ^ g * 3 ^ d * 3 ^ rem * 3 ^ O := by rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ g * (2 ^ d * 2 ^ d) * (2 ^ rem * 2 ^ rem) * (27 ^ 5) ^ K := by
          gcongr
    _ = 2 ^ d * 2 ^ rem * (2 ^ (g + d + rem) * (27 ^ 5) ^ K) := by
          rw [pow_add, pow_add]; ring
    _ ≤ 2 ^ d * 2 ^ rem * (2 ^ K * (27 ^ 5) ^ K) := by
          gcongr
    _ < 2 ^ d * 2 ^ rem * (32 ^ 5) ^ K := by
          exact Nat.mul_lt_mul_of_pos_left hcore (by positivity)
    _ = 2 ^ (d + 25 * K + rem) := by
          rw [h32, pow_add, pow_add]; ring

private theorem densityRatio_le_one (S : Set ℕ) (L : ℕ) : densityRatio S L ≤ 1 := by
  unfold densityRatio
  by_cases hL : L = 0
  · simp [hL]
  · have hpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hL)
    rw [div_le_one hpos]
    have hcard : countBelow S L ≤ L := by
      classical
      unfold countBelow below
      exact (Finset.card_filter_le _ _).trans (by simp)
    exact_mod_cast hcard

private theorem densityRatio_isCoboundedUnder_ge (S : Set ℕ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (densityRatio S) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (densityRatio_le_one S)

private theorem le_lowerDensity_of_eventually_sub (S : Set ℕ) (α : ℝ)
    (h : ∀ ε > 0, ∀ᶠ L in Filter.atTop, α - ε ≤ densityRatio S L) :
    α ≤ lowerDensity S := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hle : α - ε ≤ lowerDensity S := by
    unfold lowerDensity
    exact Filter.le_liminf_of_le (densityRatio_isCoboundedUnder_ge S) (h ε hε)
  linarith

private theorem eventually_densityRatio_ge_of_cylinders {S : Set ℕ} {M : ℕ} (hM : 0 < M)
    (G : Finset ℕ) (hGsub : G ⊆ Finset.range M)
    (hGhit : ∀ r ∈ G, ∃ V : ℕ, ∀ v ≥ V, r + M * v ∈ S) :
    ∀ ε > 0, ∀ᶠ L in Filter.atTop, (G.card : ℝ) / (M : ℝ) - ε ≤ densityRatio S L := by
  choose V hV using hGhit
  let Vmax : ℕ := G.attach.sup (fun r => V r.1 r.2)
  have hVmax : ∀ r ∈ G, ∀ v ≥ Vmax, r + M * v ∈ S := by
    intro r hr v hv
    have hle : V r hr ≤ Vmax :=
      Finset.le_sup (f := fun r : {x // x ∈ G} => V r.1 r.2) (Finset.mem_attach G ⟨r, hr⟩)
    exact hV r hr v (hle.trans hv)
  have hcount : ∀ L : ℕ, G.card * (L / M - Vmax) ≤ countBelow S L := by
    intro L
    let blk := G ×ˢ Finset.Ico Vmax (L / M)
    have hcard_blk : blk.card = G.card * (L / M - Vmax) := by
      rw [Finset.card_product, Nat.card_Ico]
    rw [← hcard_blk]
    unfold countBelow
    refine Finset.card_le_card_of_injOn (fun p => p.1 + M * p.2) ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hrlt : p.1 < M := Finset.mem_range.mp (hGsub hp1)
      have hvge : Vmax ≤ p.2 := (Finset.mem_Ico.mp hp2).1
      have hvlt : p.2 < L / M := (Finset.mem_Ico.mp hp2).2
      have hltL : p.1 + M * p.2 < L := by
        have hmul : M * (p.2 + 1) ≤ M * (L / M) := Nat.mul_le_mul_left M hvlt
        have hdiv : M * (L / M) ≤ L := Nat.mul_div_le L M
        linarith
      exact TriplingDensity.mem_below.mpr ⟨hltL, hVmax p.1 hp1 p.2 hvge⟩
    · intro p hp q hq heq
      obtain ⟨hp1, _⟩ := Finset.mem_product.mp hp
      obtain ⟨hq1, _⟩ := Finset.mem_product.mp hq
      have hplt : p.1 < M := Finset.mem_range.mp (hGsub hp1)
      have hqlt : q.1 < M := Finset.mem_range.mp (hGsub hq1)
      have h1 : p.1 = q.1 := by
        have hm := congrArg (· % M) heq
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hplt, Nat.mod_eq_of_lt hqlt] at hm
        exact hm
      have h2 : p.2 = q.2 := by
        dsimp only at heq
        rw [h1] at heq
        exact Nat.eq_of_mul_eq_mul_left hM (Nat.add_left_cancel heq)
      exact Prod.ext h1 h2
  intro ε hε
  let C : ℝ := (G.card : ℝ) * ((Vmax + 1 : ℕ) : ℝ)
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (C / ε) + 1, fun L hL => ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiv_ge : (L : ℝ) / (M : ℝ) - ((Vmax + 1 : ℕ) : ℝ) ≤ ((L / M - Vmax : ℕ) : ℝ) := by
    have hlt_div : L < M * (L / M + 1) := by
      have := Nat.mod_add_div L M
      have := Nat.mod_lt L hM
      nlinarith
    have hlt_r : (L : ℝ) < (M : ℝ) * ((L / M : ℕ) : ℝ) + (M : ℝ) := by
      have : (L : ℝ) < (M : ℝ) * ((L / M + 1 : ℕ) : ℝ) := by exact_mod_cast hlt_div
      push_cast at this
      linarith
    have hdiv_r : (L : ℝ) / (M : ℝ) - 1 < ((L / M : ℕ) : ℝ) := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hMpos]
      linarith
    by_cases hsub : Vmax ≤ L / M
    · rw [Nat.cast_sub hsub]
      push_cast
      linarith
    · have hltV : (L / M : ℕ) < Vmax := Nat.lt_of_not_ge hsub
      have hltVr : ((L / M : ℕ) : ℝ) < (Vmax : ℝ) := by exact_mod_cast hltV
      have h0 : ((L / M - Vmax : ℕ) : ℝ) = 0 := by
        rw [Nat.sub_eq_zero_of_le (le_of_lt hltV)]
        simp
      rw [h0]
      push_cast
      linarith
  have hcnt_r : (G.card : ℝ) * ((L / M - Vmax : ℕ) : ℝ) ≤ (countBelow S L : ℝ) := by
    exact_mod_cast hcount L
  have hC_le : C ≤ ε * (L : ℝ) := by
    have h1 : C / ε ≤ (L : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (C / ε) ≤ L))
    linarith [(div_le_iff₀ hε).mp h1]
  have hmain : ((G.card : ℝ) / (M : ℝ) - ε) * (L : ℝ) ≤ (countBelow S L : ℝ) := by
    have hmul : (G.card : ℝ) * ((L : ℝ) / (M : ℝ) - ((Vmax + 1 : ℕ) : ℝ)) ≤
        (countBelow S L : ℝ) :=
      (mul_le_mul_of_nonneg_left hdiv_ge (Nat.cast_nonneg G.card)).trans hcnt_r
    have hrew : (G.card : ℝ) * ((L : ℝ) / (M : ℝ) - ((Vmax + 1 : ℕ) : ℝ)) =
        (G.card : ℝ) / (M : ℝ) * (L : ℝ) - C := by
      dsimp [C]
      ring
    linarith
  unfold densityRatio
  exact (le_div_iff₀ hLpos).mpr hmain

/-! ### Section 5: General marker-width finite-window lower asymptotic density -/

private theorem card_good_cylinders_ge (W r0 d g N X H : ℕ)
    (hr0 : r0 < 2 ^ W) (hH : Odd H) :
    let J := W * N
    let n := 25 * (d + g + J + 1)
    let M := 2 ^ (n + J)
    let G := (Finset.range M).filter
      (fun r => 5 * shortcutOddCount n (X + H * r) ≤ 3 * n ∧
        HitsBlock W r0 N (shortcutStep^[n] (X + H * r)))
    (1 - 25 / (n : ℝ)) * (1 - (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N) ≤ (G.card : ℝ) / (M : ℝ) := by
  dsimp only
  let J := W * N
  let n := 25 * (d + g + J + 1)
  let M := 2 ^ (n + J)
  let P : ℕ → Prop := fun x => 5 * shortcutOddCount n x ≤ 3 * n ∧ HitsBlock W r0 N (shortcutStep^[n] x)
  let G : Finset ℕ := (Finset.range M).filter (fun r => P (X + H * r))
  have hn_pos : 0 < n := by dsimp [n]; omega
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hPmod : ∀ x, P (x % M) ↔ P x := by
    intro x
    have h1 : shortcutOddCount n (x % M) = shortcutOddCount n x := by
      have hs : x = x % M + 2 ^ n * (2 ^ J * (x / M)) := by
        dsimp [M]
        rw [← Nat.mul_assoc, ← pow_add, Nat.mod_add_div]
      conv_rhs => rw [hs]
      rw [shortcutOddCount_add_pow]
    have h2 : HitsBlock W r0 N (shortcutStep^[n] (x % M)) ↔ HitsBlock W r0 N (shortcutStep^[n] x) := by
      rw [← hitsBlock_mod W r0 N (shortcutStep^[n] (x % M)),
        ← hitsBlock_mod W r0 N (shortcutStep^[n] x)]
      have hm : shortcutStep^[n] (x % 2 ^ (n + J)) % 2 ^ J = shortcutStep^[n] x % 2 ^ J :=
        shortcutIterate_mod_pow n J x
      dsimp [M, J] at hm ⊢
      rw [hm]
    simp only [P, h1, h2]
  have hGcard_eq : G.card =
      ((Finset.range (2 ^ n)).filter (fun x => 5 * shortcutOddCount n x ≤ 3 * n)).card *
        ((2 ^ W) ^ N - (2 ^ W - 1) ^ N) := by
    dsimp only [G, M]
    rw [card_filter_affine_odd (n + J) X H hH P hPmod]
    have hsplit := card_dyadic_split n J (fun x => 5 * shortcutOddCount n x ≤ 3 * n)
      (fun x => HitsBlock W r0 N x)
      (fun x => by simp [shortcutOddCount_mod_pow])
      (fun x => hitsBlock_mod W r0 N x)
    dsimp only [P]
    rw [hsplit]
    dsimp only [J]
    rw [card_hits_blocks W r0 N hr0]
  have hgood := card_good_oddCount_ge n hn_pos
  have hblocks_eq : (((2 ^ W) ^ N - (2 ^ W - 1) ^ N : ℕ) : ℝ) =
      (1 - (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N) * (2 : ℝ) ^ J := by
    have hle : (2 ^ W - 1) ^ N ≤ (2 ^ W) ^ N := Nat.pow_le_pow_left (Nat.sub_le _ _) N
    have h2W_ge : 1 ≤ 2 ^ W := Nat.one_le_two_pow
    have h2W_pos : (0 : ℝ) < (2 : ℝ) ^ W := by positivity
    have hsub_r : (((2 ^ W - 1 : ℕ) : ℝ) / (2 : ℝ) ^ W) = 1 - (2 : ℝ) ^ (-(W : ℤ)) := by
      rw [Nat.cast_sub h2W_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        sub_div, div_self (ne_of_gt h2W_pos), one_div, zpow_neg, zpow_natCast]
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← hsub_r, div_pow]
    dsimp only [J]
    rw [pow_mul]
    field_simp [ne_of_gt h2W_pos]
  have hblocks_nonneg : 0 ≤ (1 - (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N) * (2 : ℝ) ^ J := by
    rw [← hblocks_eq]
    positivity
  have hM_r : (M : ℝ) = (2 : ℝ) ^ n * (2 : ℝ) ^ J := by
    dsimp only [M]
    rw [pow_add]
    push_cast
    rfl
  have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hGcard_r : (G.card : ℝ) =
      (((Finset.range (2 ^ n)).filter (fun x => 5 * shortcutOddCount n x ≤ 3 * n)).card : ℝ) *
        (((2 ^ W) ^ N - (2 ^ W - 1) ^ N : ℕ) : ℝ) := by
    rw [hGcard_eq, Nat.cast_mul]
  change (1 - 25 / (n : ℝ)) * (1 - (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N) ≤ (G.card : ℝ) / (M : ℝ)
  rw [le_div_iff₀ hM_pos_r, hGcard_r, hblocks_eq, hM_r]
  calc
    (1 - 25 / (n : ℝ)) * (1 - (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N) * ((2 : ℝ) ^ n * (2 : ℝ) ^ J)
      = ((1 - 25 / (n : ℝ)) * (2 : ℝ) ^ n) *
          ((1 - (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N) * (2 : ℝ) ^ J) := by ring
    _ ≤ (((Finset.range (2 ^ n)).filter (fun x => 5 * shortcutOddCount n x ≤ 3 * n)).card : ℝ) *
          ((1 - (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N) * (2 : ℝ) ^ J) :=
        mul_le_mul_of_nonneg_right hgood hblocks_nonneg

private theorem good_cylinder_hits {W steps r0 b d A g N r : ℕ}
    (hsteps : steps ≤ W)
    (hreset : ∀ w : ℕ, FloorTicket (shortcutStep^[steps] (r0 + 2 ^ W * w)))
    (hb : 0 < b) (hApos : 0 < A)
    (hO : 5 * shortcutOddCount (25 * (d + g + W * N + 1))
      (shortcutStep^[d] b + 3 ^ shortcutOddCount d b * A * r) ≤
      3 * (25 * (d + g + W * N + 1)))
    (hHit : HitsBlock W r0 N
      (shortcutStep^[25 * (d + g + W * N + 1)]
        (shortcutStep^[d] b + 3 ^ shortcutOddCount d b * A * r))) :
    let J := W * N
    let n := 25 * (d + g + J + 1)
    ∃ V : ℕ, ∀ v ≥ V, r + 2 ^ (n + J) * v ∈ WindowHit b d A g (d + n + J) := by
  dsimp only
  let J := W * N
  let n := 25 * (d + g + J + 1)
  let B : ℕ → ℕ := fun q => b + 2 ^ d * A * q
  obtain ⟨k, hk, hhit_r⟩ := hHit
  have hkW_le : k * W + W ≤ J := by
    have h1 : k * W + W ≤ W * N := by
      rw [Nat.mul_comm k W, ← Nat.mul_succ]
      exact Nat.mul_le_mul_left W hk
    exact h1
  have hrem_le : k * W + steps ≤ J := by omega
  let m := d + n + (k * W + steps)
  have hm_le : m ≤ d + n + J := by dsimp only [m]; omega
  have hBd : shortcutStep^[d] (B r) = shortcutStep^[d] b + 3 ^ shortcutOddCount d b * A * r := by
    dsimp only [B]
    rw [Nat.mul_assoc, shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
    ring
  have hodd_m : shortcutOddCount m (B r) ≤
      d + shortcutOddCount n (shortcutStep^[d] b + 3 ^ shortcutOddCount d b * A * r) +
        (k * W + steps) := by
    have h1 := shortcutOddCount_add (d + n) (k * W + steps) (B r)
    have h2 := shortcutOddCount_add d n (B r)
    have hle1 := shortcutOddCount_le d (B r)
    have hle2 := shortcutOddCount_le (k * W + steps) (shortcutStep^[d + n] (B r))
    dsimp only [m]
    rw [h1, h2, hBd]
    omega
  have hslope_lt : 2 ^ g * 3 ^ shortcutOddCount m (B r) < 2 ^ m := by
    have hpow_le : 3 ^ shortcutOddCount m (B r) ≤
        3 ^ (d + shortcutOddCount n (shortcutStep^[d] b + 3 ^ shortcutOddCount d b * A * r) +
          (k * W + steps)) :=
      Nat.pow_le_pow_right (by decide) hodd_m
    have hlt := slope_shrink_bound hrem_le hO
    exact (Nat.mul_le_mul_left (2 ^ g) hpow_le).trans_lt hlt
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hm_le
  let t := d + n + k * W
  have htW : t + W ≤ d + n + J := by dsimp only [t]; omega
  obtain ⟨rem, hrem⟩ := Nat.exists_eq_add_of_le htW
  refine ⟨2 ^ g * shortcutStep^[m] (B r), fun v hv => ⟨m, hm_le, ?_, ?_⟩⟩
  · -- Strict shrink
    let q := r + 2 ^ (n + J) * v
    have hpow : 2 ^ d * 2 ^ (n + J) = 2 ^ m * 2 ^ e := by
      rw [← pow_add, ← pow_add, ← Nat.add_assoc, he]
    have hBq : B q = B r + 2 ^ m * (2 ^ e * A * v) := by
      dsimp only [B, q]
      calc
        b + 2 ^ d * A * (r + 2 ^ (n + J) * v)
          = b + 2 ^ d * A * r + (2 ^ d * 2 ^ (n + J)) * (A * v) := by ring
        _ = b + 2 ^ d * A * r + (2 ^ m * 2 ^ e) * (A * v) := by rw [hpow]
        _ = b + 2 ^ d * A * r + 2 ^ m * (2 ^ e * A * v) := by ring
    have hTm : shortcutStep^[m] (B q) =
        shortcutStep^[m] (B r) + 3 ^ shortcutOddCount m (B r) * (2 ^ e * A * v) := by
      rw [hBq, shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
    have hS_lt : 2 ^ g * 3 ^ shortcutOddCount m (B r) * (2 ^ e * A) < 2 ^ m * (2 ^ e * A) :=
      Nat.mul_lt_mul_of_pos_right hslope_lt (by positivity)
    have hBr_pos : 0 < B r := by dsimp only [B]; omega
    change 2 ^ g * shortcutStep^[m] (B q) < B q
    rw [hTm, hBq]
    have h1 : 2 ^ g * (shortcutStep^[m] (B r) + 3 ^ shortcutOddCount m (B r) * (2 ^ e * A * v)) =
        2 ^ g * shortcutStep^[m] (B r) + (2 ^ g * 3 ^ shortcutOddCount m (B r) * (2 ^ e * A)) * v := by
      ring
    have h2 : B r + 2 ^ m * (2 ^ e * A * v) = B r + (2 ^ m * (2 ^ e * A)) * v := by ring
    rw [h1, h2]
    have hmul_le : (2 ^ g * 3 ^ shortcutOddCount m (B r) * (2 ^ e * A) + 1) * v ≤
        (2 ^ m * (2 ^ e * A)) * v :=
      Nat.mul_le_mul_right v hS_lt
    rw [Nat.add_mul, Nat.one_mul] at hmul_le
    omega
  · -- Floor ticket membership
    let q := r + 2 ^ (n + J) * v
    have hpow : 2 ^ d * 2 ^ (n + J) = 2 ^ t * (2 ^ W * 2 ^ rem) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← Nat.add_assoc, hrem]
      ring_nf
    have hBq : B q = B r + 2 ^ t * (2 ^ W * (2 ^ rem * A * v)) := by
      dsimp only [B, q]
      calc
        b + 2 ^ d * A * (r + 2 ^ (n + J) * v)
          = b + 2 ^ d * A * r + (2 ^ d * 2 ^ (n + J)) * (A * v) := by ring
        _ = b + 2 ^ d * A * r + (2 ^ t * (2 ^ W * 2 ^ rem)) * (A * v) := by rw [hpow]
        _ = b + 2 ^ d * A * r + 2 ^ t * (2 ^ W * (2 ^ rem * A * v)) := by ring
    have hTt : shortcutStep^[t] (B q) =
        shortcutStep^[t] (B r) + 2 ^ W * (3 ^ shortcutOddCount t (B r) * (2 ^ rem * A * v)) := by
      rw [hBq, shortcutIterate_add_pow, shortcutSlope_eq_three_pow]
      ring
    have hTr_mod : shortcutStep^[t] (B r) % 2 ^ W = r0 := by
      have hcomp : shortcutStep^[t] (B r) =
          shortcutStep^[k * W] (shortcutStep^[n] (shortcutStep^[d] b + 3 ^ shortcutOddCount d b * A * r)) := by
        dsimp only [t]
        rw [show d + n + k * W = k * W + (n + d) by omega,
          Function.iterate_add_apply, Function.iterate_add_apply, hBd]
      rw [hcomp]
      exact hhit_r
    have hTt_form : shortcutStep^[t] (B q) =
        r0 + 2 ^ W * (shortcutStep^[t] (B r) / 2 ^ W +
          3 ^ shortcutOddCount t (B r) * (2 ^ rem * A * v)) := by
      conv_lhs => rw [hTt, ← Nat.mod_add_div (shortcutStep^[t] (B r)) (2 ^ W), hTr_mod]
      ring
    change FloorTicket (shortcutStep^[m] (B q))
    rw [show m = steps + t by dsimp only [m, t]; omega, Function.iterate_add_apply, hTt_form]
    exact hreset _

/-- General finite-window lower asymptotic density theorem for any certified `W`-bit
Floor reset marker `(W, steps, r0)` with `steps ≤ W` and `r0 < 2^W`. -/
theorem marker_window_eventually (W steps r0 : ℕ) (hsteps : steps ≤ W)
    (hr0 : r0 < 2 ^ W) (hreset : ∀ w : ℕ, FloorTicket (shortcutStep^[steps] (r0 + 2 ^ W * w)))
    (b d A g N : ℕ) (hb : 0 < b) (hA : Odd A) :
    let J := W * N
    let n := 25 * (d + g + J + 1)
    ∀ ε > 0, ∀ᶠ L in Filter.atTop,
      (1 - 25 / (n : ℝ)) * (1 - (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N) - ε ≤
        densityRatio (WindowHit b d A g (d + n + J)) L := by
  dsimp only
  let J := W * N
  let n := 25 * (d + g + J + 1)
  let M := 2 ^ (n + J)
  let X := shortcutStep^[d] b
  let H := 3 ^ shortcutOddCount d b * A
  have hH : Odd H := ((by decide : Odd (3 : ℕ)).pow).mul hA
  have hApos : 0 < A := by obtain ⟨k, rfl⟩ := hA; omega
  have hMpos : 0 < M := by dsimp [M]; positivity
  let G : Finset ℕ := (Finset.range M).filter
    (fun r => 5 * shortcutOddCount n (X + H * r) ≤ 3 * n ∧
      HitsBlock W r0 N (shortcutStep^[n] (X + H * r)))
  have hGcard_ge := card_good_cylinders_ge W r0 d g N X H hr0 hH
  have hGhit : ∀ r ∈ G, ∃ V : ℕ, ∀ v ≥ V, r + M * v ∈ WindowHit b d A g (d + n + J) := by
    intro r hr
    obtain ⟨_, hO_r, hHit_r⟩ := Finset.mem_filter.mp hr
    exact good_cylinder_hits hsteps hreset hb hApos hO_r hHit_r
  have hev := eventually_densityRatio_ge_of_cylinders hMpos G (Finset.filter_subset _ _) hGhit
  intro ε hε
  filter_upwards [hev ε hε] with L hL
  linarith

/-- General marker-width lower asymptotic density bound over `ℝ`. -/
theorem marker_window_lowerDensity (W steps r0 : ℕ) (hsteps : steps ≤ W)
    (hr0 : r0 < 2 ^ W) (hreset : ∀ w : ℕ, FloorTicket (shortcutStep^[steps] (r0 + 2 ^ W * w)))
    (b d A g N : ℕ) (hb : 0 < b) (hA : Odd A) :
    let J := W * N
    let n := 25 * (d + g + J + 1)
    (1 - 25 / (n : ℝ)) * (1 - (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N) ≤
      lowerDensity (WindowHit b d A g (d + n + J)) :=
  le_lowerDensity_of_eventually_sub _ _
    (marker_window_eventually W steps r0 hsteps hr0 hreset b d A g N hb hA)

/-! ### Section 6: 48-bit `W0` marker and 39-bit short marker specializations -/

private theorem word_W0_floorTicket (w : ℕ) :
    FloorTicket (shortcutStep^[38] (151202118626993 + 2 ^ 48 * w)) := by
  refine ⟨w, ?_⟩
  have hw := Row314FloorTowerTransfer.word_W0 (550 + 1024 * w)
  have h1 : 151202118626993 + 2 ^ 48 * w = 19269807793 + 2 ^ 38 * (550 + 1024 * w) := by
    norm_num; ring
  have h2 : 1005904 + 3 ^ 15 * (550 + 1024 * w) = 7892904754 + 14693280768 * w := by
    norm_num; ring
  rw [h1, hw, h2]

private theorem short_floor_reset_ticket (w : ℕ) :
    FloorTicket (shortcutStep^[29] (295316637947 + 2 ^ 39 * w)) := by
  refine ⟨w, ?_⟩
  have h1 : (2 ^ 39 : ℕ) = 549755813888 := by norm_num
  rw [h1]
  exact Row314ShortFloorReset.floor_reset w

/-- **48-bit finite-window lower asymptotic density bound.**
Using the certified `W0` word through its first 38 steps on residue `151202118626993 mod 2^48`,
for `J = 48 * N` and `n = 25 * (d + g + J + 1)`, the lower asymptotic density of `q` admitting
`m ≤ d + n + J` with `2^g * T^[m](B(q)) < B(q)` and `T^[m](B(q)) = 7892904754 + 14693280768 * w`
is at least `(1 - 25 / n) * (1 - (1 - 2^(-48))^N)`. -/
theorem window48_lowerDensity (b d A g N : ℕ) (hb : 0 < b) (hA : Odd A) :
    let J := 48 * N
    let n := 25 * (d + g + J + 1)
    (1 - 25 / (n : ℝ)) * (1 - (1 - (2 : ℝ) ^ (-48 : ℤ)) ^ N) ≤
      lowerDensity (WindowHit b d A g (d + n + J)) :=
  marker_window_lowerDensity 48 38 151202118626993 (by decide) (by norm_num)
    word_W0_floorTicket b d A g N hb hA

/-- **39-bit finite-window lower asymptotic density bound.**
The same bound holds with `W = 39` via the 29-step marker `Row314ShortFloorReset.floor_reset`. -/
theorem window39_lowerDensity (b d A g N : ℕ) (hb : 0 < b) (hA : Odd A) :
    let J := 39 * N
    let n := 25 * (d + g + J + 1)
    (1 - 25 / (n : ℝ)) * (1 - (1 - (2 : ℝ) ^ (-39 : ℤ)) ^ N) ≤
      lowerDensity (WindowHit b d A g (d + n + J)) :=
  marker_window_lowerDensity 39 29 295316637947 (by decide) (by norm_num)
    short_floor_reset_ticket b d A g N hb hA

/-! ### Section 7: Natural density one at every fixed gain `g` -/

private theorem tendsto_one_of_eventually_ge (S : Set ℕ)
    (h : ∀ ε > 0, ∀ᶠ L in Filter.atTop, 1 - ε ≤ densityRatio S L) :
    Filter.Tendsto (densityRatio S) Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L0, hL0⟩ := Filter.eventually_atTop.mp (h (ε / 2) (half_pos hε))
  refine ⟨L0, fun L hL => ?_⟩
  have hge := hL0 L hL
  have hle := densityRatio_le_one S L
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private theorem zeroDensity_compl_of_tendsto_one (S : Set ℕ)
    (h : Filter.Tendsto (densityRatio S) Filter.atTop (nhds 1)) :
    ZeroDensity Sᶜ := by
  intro d
  have heps : (0 : ℝ) < (1 : ℝ) / ((d + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨L0, hL0⟩ := (Metric.tendsto_atTop.mp h) _ heps
  refine ⟨max L0 1, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := (le_max_right L0 1).trans hL
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hdist := hL0 L ((le_max_left L0 1).trans hL)
  rw [Real.dist_eq, abs_lt] at hdist
  have hpart : countBelow S L + countBelow Sᶜ L = L := by
    unfold countBelow
    rw [← Finset.card_union_of_disjoint]
    · have hun : below S L ∪ below Sᶜ L = Finset.range L := by
        ext x
        simp only [Finset.mem_union, TriplingDensity.mem_below, Finset.mem_range,
          Set.mem_compl_iff]
        tauto
      rw [hun, Finset.card_range]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (TriplingDensity.mem_below.mp hx2).2 (TriplingDensity.mem_below.mp hx1).2
  have hpart_r : (countBelow S L : ℝ) + (countBelow Sᶜ L : ℝ) = (L : ℝ) := by
    exact_mod_cast hpart
  have hratio : 1 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ) < (countBelow S L : ℝ) / (L : ℝ) := by
    unfold densityRatio at hdist
    linarith
  have hmul : (1 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * (L : ℝ) < (countBelow S L : ℝ) :=
    (lt_div_iff₀ hLpos).mp hratio
  have hcompl_lt : (countBelow Sᶜ L : ℝ) < (L : ℝ) / ((d + 1 : ℕ) : ℝ) := by
    have : (1 - (1 : ℝ) / ((d + 1 : ℕ) : ℝ)) * (L : ℝ) =
        (L : ℝ) - (L : ℝ) / ((d + 1 : ℕ) : ℝ) := by ring
    linarith
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  have hmul_d : ((d + 1 : ℕ) : ℝ) * (countBelow Sᶜ L : ℝ) < (L : ℝ) := by
    have := (lt_div_iff₀ hd_pos).mp hcompl_lt
    linarith
  have hmul_d' : (d : ℝ) * (countBelow Sᶜ L : ℝ) ≤ (L : ℝ) := by
    push_cast at hmul_d
    have hnn : (0 : ℝ) ≤ (countBelow Sᶜ L : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hmul_d'

private theorem exists_good_N (W d g : ℕ) (hW : 0 < W) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧
      1 - ε ≤ (1 - 25 / ((25 * (d + g + W * N + 1) : ℕ) : ℝ)) *
        (1 - (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N) := by
  have h2W : (0 : ℝ) < (2 : ℝ) ^ (-(W : ℤ)) := by positivity
  have h2W_le : (2 : ℝ) ^ (-(W : ℤ)) ≤ 1 := by
    rw [zpow_neg, zpow_natCast, inv_le_one₀ (by positivity)]
    exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ W)
  have hq_nn : 0 ≤ 1 - (2 : ℝ) ^ (-(W : ℤ)) := by linarith
  have hq_lt : 1 - (2 : ℝ) ^ (-(W : ℤ)) < 1 := by linarith
  obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one (half_pos hε) hq_lt
  let N := max (max N1 1) (Nat.ceil (2 / ε) + 1)
  have hNpos : 0 < N := by
    have : 1 ≤ N := (le_max_right N1 1).trans (le_max_left _ _)
    omega
  refine ⟨N, hNpos, ?_⟩
  have hterm1 : 25 / ((25 * (d + g + W * N + 1) : ℕ) : ℝ) ≤ ε / 2 := by
    have hWN : N ≤ d + g + W * N + 1 := by
      have : 1 * N ≤ W * N := Nat.mul_le_mul_right N hW
      omega
    have hden_ge : (25 : ℝ) * (N : ℝ) ≤ ((25 * (d + g + W * N + 1) : ℕ) : ℝ) := by
      have : 25 * N ≤ 25 * (d + g + W * N + 1) := Nat.mul_le_mul_left 25 hWN
      exact_mod_cast this
    have hN_ge : 2 / ε ≤ (N : ℝ) := by
      have h1 : Nat.ceil (2 / ε) ≤ N := by
        have : Nat.ceil (2 / ε) + 1 ≤ N := le_max_right _ _
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hNpos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hinv : 1 / (N : ℝ) ≤ ε / 2 := by
      rw [div_le_div_iff₀ hNpos_r (by norm_num : (0 : ℝ) < 2)]
      have := (div_le_iff₀ hε).mp hN_ge
      linarith
    have hdiv_le : 25 / ((25 * (d + g + W * N + 1) : ℕ) : ℝ) ≤ 1 / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNpos_r]
      linarith
    linarith
  have hterm2 : (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N ≤ ε / 2 := by
    have hle : N1 ≤ N := (le_max_left N1 1).trans (le_max_left _ _)
    exact (pow_le_pow_of_le_one hq_nn hq_lt.le hle).trans hN1.le
  have ha_nn : 0 ≤ 25 / ((25 * (d + g + W * N + 1) : ℕ) : ℝ) := by positivity
  have h2_ge : 0 ≤ (1 - (2 : ℝ) ^ (-(W : ℤ))) ^ N := pow_nonneg hq_nn N
  nlinarith

/-- **Unconditional natural density one at every fixed gain `g`.** -/
theorem delayedHit_tendsto_one (b d A g : ℕ) (hb : 0 < b) (hA : Odd A) :
    Filter.Tendsto (densityRatio (DelayedHit b d A g)) Filter.atTop (nhds 1) := by
  refine tendsto_one_of_eventually_ge _ fun ε hε => ?_
  obtain ⟨N, _, hNbound⟩ := exists_good_N 48 d g (by decide) (half_pos hε)
  have hev := marker_window_eventually 48 38 151202118626993 (by decide)
    (by norm_num) word_W0_floorTicket b d A g N hb hA (ε / 2) (half_pos hε)
  filter_upwards [hev] with L hL
  have hsub : WindowHit b d A g (d + 25 * (d + g + 48 * N + 1) + 48 * N) ⊆
      DelayedHit b d A g := by
    intro q ⟨m, _, hhit⟩
    exact ⟨m, hhit⟩
  have hmono : densityRatio (WindowHit b d A g (d + 25 * (d + g + 48 * N + 1) + 48 * N)) L ≤
      densityRatio (DelayedHit b d A g) L := by
    unfold densityRatio
    exact div_le_div_of_nonneg_right (by exact_mod_cast TriplingDensity.count_mono hsub L)
      (Nat.cast_nonneg L)
  linarith

/-- The complement of `DelayedHit b d A g` has `ZeroDensity`. -/
theorem delayedHit_compl_zeroDensity (b d A g : ℕ) (hb : 0 < b) (hA : Odd A) :
    ZeroDensity (DelayedHit b d A g)ᶜ :=
  zeroDensity_compl_of_tendsto_one _ (delayedHit_tendsto_one b d A g hb hA)

/-! ### Section 8: Optional two-arm density-one corollary -/

private theorem zeroDensity_biUnion_le {F : ℕ → Set ℕ} (hF : ∀ m, ZeroDensity (F m)) (M : ℕ) :
    ZeroDensity (⋃ m ≤ M, F m) := by
  induction M with
  | zero =>
    apply (hF 0).subset
    intro q hq
    simp only [Set.mem_iUnion, exists_prop] at hq
    obtain ⟨m, hm, hmem⟩ := hq
    have : m = 0 := by omega
    rwa [← this]
  | succ M ih =>
    apply (ih.union (hF (M + 1))).subset
    intro q hq
    simp only [Set.mem_iUnion, exists_prop] at hq
    obtain ⟨m, hm, hmem⟩ := hq
    rcases Nat.lt_or_eq_of_le hm with hlt | rfl
    · exact Or.inl (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨Nat.lt_succ_iff.mp hlt, hmem⟩⟩)
    · exact Or.inr hmem

private theorem zeroDensity_eventually_ratio_lt {Z : Set ℕ} (hZ : ZeroDensity Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in Filter.atTop, densityRatio Z L ≤ ε := by
  let k := Nat.ceil (1 / ε) + 1
  obtain ⟨L0, hL0⟩ := hZ k
  refine Filter.eventually_atTop.mpr ⟨max L0 1, fun L hL => ?_⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by
    have : 1 ≤ L := (le_max_right L0 1).trans hL
    exact_mod_cast (by omega : 0 < L)
  have hk_r : (k : ℝ) * (countBelow Z L : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast hL0 L ((le_max_left L0 1).trans hL)
  have hk_ge : 1 / ε ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by dsimp [k]; omega : Nat.ceil (1 / ε) ≤ k))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by dsimp [k]; omega : 0 < k)
  have h1 : (countBelow Z L : ℝ) ≤ (L : ℝ) / (k : ℝ) := (le_div_iff₀' hk_pos).mpr hk_r
  have h2 : (L : ℝ) / (k : ℝ) ≤ ε * (L : ℝ) := by
    rw [div_le_iff₀ hk_pos]
    have h3 : 1 ≤ ε * (k : ℝ) := by
      have := (div_le_iff₀ hε).mp hk_ge
      linarith
    nlinarith
  unfold densityRatio
  exact (div_le_iff₀ hLpos).mpr (h1.trans h2)

private theorem countBelow_diff_ge (S Z : Set ℕ) (L : ℕ) :
    countBelow S L ≤ countBelow (S \ Z) L + countBelow Z L := by
  have hsub : S ⊆ (S \ Z) ∪ Z := fun x hx => by
    by_cases hxz : x ∈ Z
    · exact Or.inr hxz
    · exact Or.inl ⟨hx, hxz⟩
  exact (TriplingDensity.count_mono hsub L).trans (TriplingDensity.count_union (S \ Z) Z L)

/-- **Conditional two-arm natural density one at every fixed gain `g`.**
Applying `Row314FloorUpperDensity.fixed_clock_failures_zeroDensity` over the finite
clock window `m ≤ d + n + J` before passing `N → ∞` shows that under
`ZeroDensity Row314AdjacentDensity.badStarts`, natural-density one of all cofactors `q`
admit a strictly smaller `FloorTicket` donor with an equal-lag upper contact
`T^[j + m](9 * B(q) - 1) = T^[j](9 * c - 1)`. -/
theorem twoArmDelayedHit_tendsto_one
    (bad : ZeroDensity Row314AdjacentDensity.badStarts)
    (b d A g : ℕ) (hb : 0 < b) (hA : Odd A) :
    Filter.Tendsto (densityRatio (TwoArmDelayedHit b d A g)) Filter.atTop (nhds 1) := by
  have hApos : 0 < A := by obtain ⟨k, rfl⟩ := hA; omega
  have hstep_pos : 0 < 2 ^ d * A := by positivity
  refine tendsto_one_of_eventually_ge _ fun ε hε => ?_
  obtain ⟨N, _, hNbound⟩ := exists_good_N 48 d g (by decide) (by linarith : 0 < ε / 3)
  let M := d + 25 * (d + g + 48 * N + 1) + 48 * N
  let BadUpper : ℕ → Set ℕ := fun m =>
    {q | ¬ ∃ j : ℕ, shortcutStep^[j + m] (9 * (b + 2 ^ d * A * q) - 1) =
      shortcutStep^[j] (9 * shortcutStep^[m] (b + 2 ^ d * A * q) - 1)}
  have hBadZero : ZeroDensity (⋃ m ≤ M, BadUpper m) :=
    zeroDensity_biUnion_le
      (fun m => Row314FloorUpperDensity.fixed_clock_failures_zeroDensity bad hb hstep_pos m) M
  have hev_win := marker_window_eventually 48 38 151202118626993 (by decide)
    (by norm_num) word_W0_floorTicket b d A g N hb hA (ε / 3) (by linarith)
  have hev_bad := zeroDensity_eventually_ratio_lt hBadZero (by linarith : 0 < ε / 3)
  filter_upwards [hev_win, hev_bad] with L hwin hbad
  have hsub : WindowHit b d A g M \ (⋃ m ≤ M, BadUpper m) ⊆ TwoArmDelayedHit b d A g := by
    intro q ⟨⟨m, hm, hshrink, htick⟩, hnotbad⟩
    refine ⟨m, hshrink, htick, ?_⟩
    by_contra hno
    exact hnotbad (Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨hm, hno⟩⟩)
  have hdiff : densityRatio (WindowHit b d A g M) L -
      densityRatio (⋃ m ≤ M, BadUpper m) L ≤ densityRatio (TwoArmDelayedHit b d A g) L := by
    unfold densityRatio
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg L)
    have h1 := countBelow_diff_ge (WindowHit b d A g M) (⋃ m ≤ M, BadUpper m) L
    have h2 := TriplingDensity.count_mono hsub L
    have h1r : (countBelow (WindowHit b d A g M) L : ℝ) ≤
        (countBelow (WindowHit b d A g M \ (⋃ m ≤ M, BadUpper m)) L : ℝ) +
          (countBelow (⋃ m ≤ M, BadUpper m) L : ℝ) := by exact_mod_cast h1
    have h2r : (countBelow (WindowHit b d A g M \ (⋃ m ≤ M, BadUpper m)) L : ℝ) ≤
        (countBelow (TwoArmDelayedHit b d A g) L : ℝ) := by exact_mod_cast h2
    linarith
  linarith

/-- Under `ZeroDensity badStarts`, the two-arm failures at fixed gain `g` have `ZeroDensity`. -/
theorem twoArmDelayedHit_compl_zeroDensity
    (bad : ZeroDensity Row314AdjacentDensity.badStarts)
    (b d A g : ℕ) (hb : 0 < b) (hA : Odd A) :
    ZeroDensity (TwoArmDelayedHit b d A g)ᶜ :=
  zeroDensity_compl_of_tendsto_one _ (twoArmDelayedHit_tendsto_one bad b d A g hb hA)

#print axioms floorTicket_props
#print axioms marker_window_lowerDensity
#print axioms window48_lowerDensity
#print axioms window39_lowerDensity
#print axioms delayedHit_tendsto_one
#print axioms delayedHit_compl_zeroDensity
#print axioms twoArmDelayedHit_tendsto_one
#print axioms twoArmDelayedHit_compl_zeroDensity

end CollatzConjecture.Row314DelayedFloorResetDensity
