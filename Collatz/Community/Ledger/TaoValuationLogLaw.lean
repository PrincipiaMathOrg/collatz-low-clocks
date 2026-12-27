import Mathlib
import Collatz.Community.Ledger.TaoValuationClass
import Collatz.Community.Ledger.TaoLogEquidist

/-! # Valuation lists under the logarithmic law (pointwise form of Tao, Prop 1.9)

For `N` odd in `[M0, M1]` with weight `1/N`, the probability that the first `|as|` Syracuse
valuations are exactly `as` is `2^{-w}`, `w = Σ as`, up to `2 / (M0 · H)`, `H` the total mass.
`2^{-w}` is the probability of `as` for independent `Geom(2)` variables. This is a statement about
one list at a time; the total variation bound of Prop 1.9 needs a sum over lists and a tail bound. -/

namespace CollatzConjecture.TaoTransfer
open Erdos1135.Tao Classical

/-- Logarithmic mass of the odd `N ∈ [M0, M1]` with first valuations `as`. -/
noncomputable def valMass (as : List ℕ+) (M0 M1 : ℕ) : ℝ :=
  ∑ N ∈ (Finset.Icc M0 M1).filter
    (fun N => ∃ hN : Odd N, syracuseValuationPNatList as.length N hN = as), (1 : ℝ) / N

theorem valMass_eq (as : List ℕ+) : ∃ r : ℕ, Odd r ∧ ∀ M0 M1 : ℕ,
    valMass as M0 M1 = Hq (2 ^ (taoTupleWeight as + 1)) r M0 M1 := by
  obtain ⟨r, hr, hlt, h⟩ := valuationList_eq_iff_residue as
  refine ⟨r, hr, fun M0 M1 => ?_⟩
  unfold valMass Hq
  congr 1
  refine Finset.filter_congr fun N _ => ?_
  rw [Nat.mod_eq_of_lt hlt]
  constructor
  · rintro ⟨hN, e⟩; exact (h N hN).mp e
  · intro e
    have hN : Odd N := by
      have h2 : N % 2 = r % 2 := by
        rw [← e, Nat.mod_mod_of_dvd N (dvd_pow_self 2 (by omega))]
      rw [Nat.odd_iff] at hr ⊢; omega
    exact ⟨hN, (h N hN).mpr e⟩

theorem abs_valProb_sub_le (as : List ℕ+) (M0 M1 : ℕ) (hM0 : 0 < M0) (hM : M0 ≤ M1)
    (hH : 0 < Hq 2 1 M0 M1) :
    |valMass as M0 M1 / Hq 2 1 M0 M1 - (1 / 2 : ℝ) ^ taoTupleWeight as| ≤
      2 / (M0 * Hq 2 1 M0 M1) := by
  obtain ⟨r, -, h⟩ := valMass_eq as
  have := abs_logProb_sub_le (taoTupleWeight as + 1) r M0 M1 (by omega) hM0 hM hH
  rw [h, show (1 / 2 : ℝ) ^ taoTupleWeight as = 2 / 2 ^ (taoTupleWeight as + 1) by
    rw [pow_succ, one_div, inv_pow]; field_simp]
  exact this


/-! # Tao, Prop 1.9 for the logarithmic law, with explicit constants

`N` is odd in `[M0, M1]` with weight `1/N`. The law of its first `n` Syracuse valuations is compared
with `n` independent `Geom(2)` variables, for which a list `as` has mass `2^{-Σ as}`.

* `event_approx`: comparison through any finite set `S` of lists.
* `prop19_log`: with `S` the lists of weight `≤ W`, the error for every event is at most
  `2·2^W·2/(M0·H) + n·2^{-W} + 3^n·(2/3)^W`, `H` the total mass of the odd numbers. -/

/-- First `n` valuations (`[]` for even input). -/
noncomputable def vl (n N : ℕ) : List ℕ+ :=
  if h : Odd N then syracuseValuationPNatList n N h else []

/-- Logarithmic mass of the odd `N ∈ [M0, M1]` whose first `n` valuations satisfy `E`. -/
noncomputable def evMass (n : ℕ) (E : List ℕ+ → Prop) (M0 M1 : ℕ) : ℝ :=
  ∑ N ∈ (Finset.Icc M0 M1).filter (fun N => Odd N ∧ E (vl n N)), (1 : ℝ) / N

lemma sum_filter_iff {s : Finset ℕ} {P Q : ℕ → Prop} {_ : DecidablePred P} {_ : DecidablePred Q}
    (h : ∀ N, P N ↔ Q N) : ∑ N ∈ s.filter P, (1 : ℝ) / N = ∑ N ∈ s.filter Q, (1 : ℝ) / N :=
  Finset.sum_congr (Finset.filter_congr fun N _ => h N) fun _ _ => rfl

lemma evMass_true (n M0 M1 : ℕ) : evMass n (fun _ => True) M0 M1 = Hq 2 1 M0 M1 := by
  unfold evMass Hq
  exact sum_filter_iff fun N => ⟨fun h => Nat.odd_iff.mp h.1, fun h => ⟨Nat.odd_iff.mpr h, trivial⟩⟩

lemma evMass_split (n : ℕ) (E F : List ℕ+ → Prop) (M0 M1 : ℕ) :
    evMass n E M0 M1 = evMass n (fun l => F l ∧ E l) M0 M1 +
      evMass n (fun l => ¬ F l ∧ E l) M0 M1 := by
  unfold evMass
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun N => F (vl n N))]
  congr 1 <;> rw [Finset.filter_filter] <;>
    exact sum_filter_iff fun N => by tauto

lemma evMass_nonneg (n : ℕ) (E : List ℕ+ → Prop) (M0 M1 : ℕ) : 0 ≤ evMass n E M0 M1 :=
  Finset.sum_nonneg fun _ _ => by positivity

lemma evMass_mono (n : ℕ) {E F : List ℕ+ → Prop} (h : ∀ l, E l → F l) (M0 M1 : ℕ) :
    evMass n E M0 M1 ≤ evMass n F M0 M1 :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.monotone_filter_right _ fun _ _ hN => ⟨hN.1, h _ hN.2⟩) (fun _ _ _ => by positivity)

lemma evMass_finset (n : ℕ) (T : Finset (List ℕ+)) (hT : ∀ as ∈ T, as.length = n) (M0 M1 : ℕ) :
    evMass n (fun l => l ∈ T) M0 M1 = ∑ as ∈ T, valMass as M0 M1 := by
  unfold evMass
  rw [← Finset.sum_fiberwise_of_maps_to (t := T) (g := vl n)
    (fun N hN => by simp only [Finset.mem_filter] at hN; exact hN.2.2)]
  refine Finset.sum_congr rfl fun as has => ?_
  unfold valMass
  rw [Finset.filter_filter]
  refine sum_filter_iff fun N => ?_
  constructor
  · rintro ⟨⟨hN, -⟩, h⟩
    refine ⟨hN, ?_⟩
    rw [vl, dif_pos hN] at h; rw [hT as has]; exact h
  · rintro ⟨hN, h⟩
    rw [hT as has] at h
    have : vl n N = as := by rw [vl, dif_pos hN]; exact h
    exact ⟨⟨hN, this ▸ has⟩, this⟩

/-- `Geom(2)` mass of a list. -/
noncomputable def gm (as : List ℕ+) : ℝ := (1 / 2 : ℝ) ^ taoTupleWeight as

/-- Comparison of any event with its `Geom(2)` mass inside a finite set `S` of lists. -/
theorem event_approx {n : ℕ} (S : Finset (List ℕ+)) (hS : ∀ as ∈ S, as.length = n)
    (E : List ℕ+ → Prop) {M0 M1 : ℕ} (hM0 : 0 < M0) (hM : M0 ≤ M1) (hH : 0 < Hq 2 1 M0 M1) :
    |evMass n E M0 M1 / Hq 2 1 M0 M1 - ∑ as ∈ S.filter E, gm as| ≤
      2 * (S.card * (2 / (M0 * Hq 2 1 M0 M1))) + (1 - ∑ as ∈ S, gm as) := by
  set H := Hq 2 1 M0 M1
  set ε : ℝ := 2 / (M0 * H)
  have hε : 0 ≤ ε := by positivity
  have fin : ∀ T ⊆ S, |evMass n (fun l => l ∈ T) M0 M1 / H - ∑ as ∈ T, gm as| ≤ S.card * ε := by
    intro T hT
    rw [evMass_finset n T (fun as h => hS as (hT h)), Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul T _ ε fun as _ =>
      abs_valProb_sub_le as M0 M1 hM0 hM hH).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hT) hε
  have h1 := abs_le.mp (fin (S.filter E) (Finset.filter_subset _ _))
  have h2 := abs_le.mp (fin S subset_rfl)
  have e1 := evMass_split n E (fun l => l ∈ S) M0 M1
  have e2 := evMass_split n (fun _ => True) (fun l => l ∈ S) M0 M1
  rw [evMass_true] at e2
  simp only [and_true] at e2
  have e3 : evMass n (fun l => l ∈ S.filter E) M0 M1 = evMass n (fun l => l ∈ S ∧ E l) M0 M1 := by
    simp only [Finset.mem_filter]
  have m := evMass_mono n (E := fun l => ¬ l ∈ S ∧ E l) (F := fun l => ¬ l ∈ S)
    (fun _ h => h.1) M0 M1
  have p := evMass_nonneg n (fun l => ¬ l ∈ S ∧ E l) M0 M1
  rw [e3] at h1
  have e1' : evMass n E M0 M1 / H = evMass n (fun l => l ∈ S ∧ E l) M0 M1 / H +
    evMass n (fun l => ¬ l ∈ S ∧ E l) M0 M1 / H := by rw [e1, add_div]
  have e2' : 1 = evMass n (fun l => l ∈ S) M0 M1 / H + evMass n (fun l => ¬ l ∈ S) M0 M1 / H := by
    rw [← add_div, ← e2]; exact (div_self hH.ne').symm
  have m' := div_le_div_of_nonneg_right m hH.le
  have p' := div_nonneg p hH.le
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### The lists of bounded weight -/

/-- The list with entries `p i + 1`. -/
def ls {n b : ℕ} (p : Fin n → Fin b) : List ℕ+ := List.ofFn fun i => Nat.succPNat (p i)

lemma ls_inj {n b : ℕ} : Function.Injective (ls : (Fin n → Fin b) → List ℕ+) := fun p q h => by
  have := List.ofFn_injective h
  funext i
  exact Fin.ext (Nat.succPNat_injective (congrFun this i))

lemma weight_eq (as : List ℕ+) : taoTupleWeight as = (as.map PNat.val).sum := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [show taoTupleWeight (a :: as) = a + taoTupleWeight as by simp [taoTupleWeight], ih]; rfl

lemma pow_weight_ls {n b : ℕ} (x : ℝ) (p : Fin n → Fin b) :
    x ^ taoTupleWeight (ls p) = ∏ i, x ^ ((p i : ℕ) + 1) := by
  rw [Finset.prod_pow_eq_pow_sum]; congr 1
  unfold ls
  rw [weight_eq, List.map_ofFn, List.sum_ofFn]; rfl

lemma sum_ls {n b : ℕ} (x : ℝ) :
    ∑ p : Fin n → Fin b, x ^ taoTupleWeight (ls p) = (∑ j : Fin b, x ^ ((j : ℕ) + 1)) ^ n := by
  rw [Fintype.sum_pow]; exact Finset.sum_congr rfl fun p _ => pow_weight_ls x p

/-- Lists of length `n` and weight `≤ W`. -/
noncomputable def SW (n W : ℕ) : Finset (List ℕ+) :=
  ((Finset.univ : Finset (Fin n → Fin W)).filter fun p => taoTupleWeight (ls p) ≤ W).image ls

lemma SW_length {n W : ℕ} : ∀ as ∈ SW n W, as.length = n := by
  intro as h
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp h
  simp [ls]

lemma half_sum (b : ℕ) : ∑ j : Fin b, (1 / 2 : ℝ) ^ ((j : ℕ) + 1) = 1 - (1 / 2) ^ b := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ (j + 1))]
  induction b with
  | zero => simp
  | succ b ih => rw [Finset.sum_range_succ, ih]; ring

lemma three_quarter_sum (b : ℕ) : ∑ j : Fin b, (3 / 4 : ℝ) ^ ((j : ℕ) + 1) ≤ 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (3 / 4 : ℝ) ^ (j + 1))]
  have : ∑ j ∈ Finset.range b, (3 / 4 : ℝ) ^ (j + 1) = 3 - 3 * (3 / 4) ^ b := by
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ih]; ring
  rw [this]; have : (0 : ℝ) ≤ (3 / 4) ^ b := by positivity
  linarith

lemma SW_mass_eq (n W : ℕ) : ∑ as ∈ SW n W, gm as =
    ∑ p ∈ (Finset.univ : Finset (Fin n → Fin W)).filter (fun p => taoTupleWeight (ls p) ≤ W),
      (1 / 2 : ℝ) ^ taoTupleWeight (ls p) := by
  unfold SW; rw [Finset.sum_image fun p _ q _ h => ls_inj h]; rfl

/-- Tail bound: lists of weight `≤ W` carry all but `n 2^{-W} + 3^n (2/3)^W` of the mass. -/
lemma SW_mass_ge (n W : ℕ) :
    1 - ∑ as ∈ SW n W, gm as ≤ n * (1 / 2 : ℝ) ^ W + 3 ^ n * (2 / 3 : ℝ) ^ W := by
  rw [SW_mass_eq]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n → Fin W))
    (fun p => taoTupleWeight (ls p) ≤ W) (fun p => (1 / 2 : ℝ) ^ taoTupleWeight (ls p))
  rw [sum_ls, half_sum] at hsplit
  have hb : 1 + (n : ℝ) * (-(1 / 2) ^ W) ≤ (1 + -(1 / 2 : ℝ) ^ W) ^ n := by
    refine one_add_mul_le_pow ?_ n
    have : (1 / 2 : ℝ) ^ W ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have ht : ∑ p ∈ (Finset.univ : Finset (Fin n → Fin W)).filter
      (fun p => ¬ taoTupleWeight (ls p) ≤ W), (1 / 2 : ℝ) ^ taoTupleWeight (ls p) ≤
      3 ^ n * (2 / 3 : ℝ) ^ W := by
    calc _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin n → Fin W)).filter
          (fun p => ¬ taoTupleWeight (ls p) ≤ W),
          (2 / 3 : ℝ) ^ W * (3 / 4 : ℝ) ^ taoTupleWeight (ls p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hw : W ≤ taoTupleWeight (ls p) := (not_le.mp (Finset.mem_filter.mp hp).2).le
          have h1 : (2 / 3 : ℝ) ^ taoTupleWeight (ls p) ≤ (2 / 3) ^ W :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
          calc (1 / 2 : ℝ) ^ taoTupleWeight (ls p) =
              (2 / 3) ^ taoTupleWeight (ls p) * (3 / 4) ^ taoTupleWeight (ls p) := by
                rw [← mul_pow]; norm_num
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ ∑ p : Fin n → Fin W, (2 / 3 : ℝ) ^ W * (3 / 4 : ℝ) ^ taoTupleWeight (ls p) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = (2 / 3 : ℝ) ^ W * (∑ j : Fin W, (3 / 4 : ℝ) ^ ((j : ℕ) + 1)) ^ n := by
          rw [← Finset.mul_sum, sum_ls]
      _ ≤ (2 / 3 : ℝ) ^ W * 3 ^ n := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (three_quarter_sum W) n)
            (by positivity)
          exact Finset.sum_nonneg fun _ _ => by positivity
      _ = _ := mul_comm _ _
  rw [← sub_eq_add_neg] at hb
  linarith

/-- There are at most `2^W` lists of weight `≤ W`. -/
lemma SW_card (n W : ℕ) : ((SW n W).card : ℝ) ≤ 2 ^ W := by
  have h1 : ((SW n W).card : ℝ) * (1 / 2) ^ W ≤ ∑ as ∈ SW n W, gm as := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun as h => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.mem_filter.mp hp).2
  have h2 : ∑ as ∈ SW n W, gm as ≤ 1 := by
    rw [SW_mass_eq]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => by positivity)).trans ?_
    rw [sum_ls, half_sum]
    have h3 : (1 / 2 : ℝ) ^ W ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact pow_le_one₀ (by linarith) (by have : (0 : ℝ) ≤ (1 / 2) ^ W := by positivity
                                        linarith)
  have h3 := h1.trans h2
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)] at h3
  exact h3

/-- **Tao, Prop 1.9 for the logarithmic law, explicit.** For every event `E`, the probability that
the first `n` valuations satisfy `E` equals the `Geom(2)^n` mass of `E` on lists of weight `≤ W`, up
to `2·2^W·2/(M0·H) + (n·2^{-W} + 3^n (2/3)^W)`. -/
theorem prop19_log (n W : ℕ) (E : List ℕ+ → Prop) {M0 M1 : ℕ} (hM0 : 0 < M0) (hM : M0 ≤ M1)
    (hH : 0 < Hq 2 1 M0 M1) :
    |evMass n E M0 M1 / Hq 2 1 M0 M1 - ∑ as ∈ (SW n W).filter E, gm as| ≤
      2 * (2 ^ W * (2 / (M0 * Hq 2 1 M0 M1))) +
        (n * (1 / 2 : ℝ) ^ W + 3 ^ n * (2 / 3 : ℝ) ^ W) := by
  refine (event_approx (SW n W) SW_length E hM0 hM hH).trans (add_le_add ?_ (SW_mass_ge n W))
  have : (0 : ℝ) ≤ 2 / (M0 * Hq 2 1 M0 M1) := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (SW_card n W) this) (by norm_num)

/-- The total mass is at least `log(M1/M0)/2 - 1/M0`; in particular it is positive once
`log(M1/M0) > 2/M0`. -/
theorem odd_mass_ge {M0 M1 : ℕ} (hM0 : 0 < M0) (hM : M0 ≤ M1) :
    1 / 2 * Real.log ((M1 : ℝ) / M0) - 1 / M0 ≤ Hq 2 1 M0 M1 := by
  have h := (abs_le.mp (abs_Hq_sub_le 2 1 M0 M1 (by norm_num) hM0 hM)).1
  push_cast at h
  linarith

/-! # Most orbits pass below `x`: an explicit form of Tao's (1.19)

`N` is odd in `[M0, M1]` with weight `1/N`. If `3^n M1 + 2^V 3^n ≤ 2^V x`, then `Syr^n N ≤ x` whenever
the first `n` valuations have sum `≥ V`; the probability that they do not is at most
`(9/11)^n (10/9)^V` plus the error of `prop19_log`. The main term is `< 1` for `V ≤ 1.9 n`, while the
mean of the sum is `2n`. This concerns logarithmically most `N`; it says nothing about the rest. -/

lemma tail_sum (b : ℕ) : ∑ j : Fin b, (9 / 20 : ℝ) ^ ((j : ℕ) + 1) ≤ 9 / 11 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (9 / 20 : ℝ) ^ (j + 1))]
  have : ∑ j ∈ Finset.range b, (9 / 20 : ℝ) ^ (j + 1) = 9 / 11 - 9 / 11 * (9 / 20) ^ b := by
    induction b with
    | zero => simp
    | succ b ih => rw [Finset.sum_range_succ, ih]; ring
  rw [this]; have : (0 : ℝ) ≤ (9 / 20) ^ b := by positivity
  linarith

/-- Lower tail of the sum of `n` independent `Geom(2)` variables. -/
theorem lower_tail (n W V : ℕ) :
    ∑ as ∈ (SW n W).filter (fun l => taoTupleWeight l < V), gm as ≤
      (9 / 11 : ℝ) ^ n * (10 / 9 : ℝ) ^ V := by
  calc _ ≤ ∑ as ∈ (SW n W).filter (fun l => taoTupleWeight l < V),
        (10 / 9 : ℝ) ^ V * (9 / 20 : ℝ) ^ taoTupleWeight as := by
        refine Finset.sum_le_sum fun as h => ?_
        have hw := (Finset.mem_filter.mp h).2
        have h1 : (10 / 9 : ℝ) ^ taoTupleWeight as ≤ (10 / 9) ^ V :=
          pow_le_pow_right₀ (by norm_num) hw.le
        calc gm as = (10 / 9 : ℝ) ^ taoTupleWeight as * (9 / 20) ^ taoTupleWeight as := by
              unfold gm; rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ ∑ as ∈ SW n W, (10 / 9 : ℝ) ^ V * (9 / 20 : ℝ) ^ taoTupleWeight as :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ ≤ (10 / 9 : ℝ) ^ V * ∑ p : Fin n → Fin W, (9 / 20 : ℝ) ^ taoTupleWeight (ls p) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        unfold SW; rw [Finset.sum_image fun p _ q _ h => ls_inj h]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ ≤ (10 / 9 : ℝ) ^ V * (9 / 11) ^ n := by
        rw [sum_ls]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (tail_sum W) n) (by positivity)
        exact Finset.sum_nonneg fun _ _ => by positivity
    _ = _ := mul_comm _ _

lemma vl_length : ∀ (n N : ℕ) (hN : Odd N), (syracuseValuationPNatList n N hN).length = n := by
  intro n
  induction n with
  | zero => intro N hN; rfl
  | succ n ih => intro N hN; exact congrArg Nat.succ (ih (syracuse N) (syracuse_odd N))

/-- Deterministic step: a large valuation sum forces `Syr^n N ≤ x`. -/
lemma iterate_le {n V M1 x N : ℕ} (hN : Odd N) (hNM : N ≤ M1)
    (hx : 3 ^ n * M1 + 2 ^ V * 3 ^ n ≤ 2 ^ V * x) (hV : V ≤ taoTupleWeight (vl n N)) :
    (syracuse^[n]) N ≤ x := by
  rw [vl, dif_pos hN] at hV
  have h := syracuse_iterate_eq_taoAffList n N hN
  rw [taoAffList_closed, vl_length] at h
  have ho := taoOffsetList_le_three_pow_length (syracuseValuationPNatList n N hN)
  rw [vl_length] at ho
  have h2 : (2 : ℚ) ^ V ≤ 2 ^ taoTupleWeight (syracuseValuationPNatList n N hN) :=
    pow_le_pow_right₀ (by norm_num) hV
  have hx' : (3 : ℚ) ^ n * M1 + 2 ^ V * 3 ^ n ≤ 2 ^ V * x := by exact_mod_cast hx
  have hNM' : (N : ℚ) ≤ M1 := by exact_mod_cast hNM
  have hp : (0 : ℚ) < 2 ^ V := by positivity
  have h3 : (3 : ℚ) ^ n / 2 ^ taoTupleWeight (syracuseValuationPNatList n N hN) * N ≤
      3 ^ n / 2 ^ V * M1 := by gcongr
  have h4 : (3 : ℚ) ^ n / 2 ^ V * M1 + 3 ^ n ≤ x := by
    rw [div_mul_eq_mul_div, div_add' _ _ _ hp.ne', div_le_iff₀ hp]; linarith
  have : (((syracuse^[n]) N : ℕ) : ℚ) ≤ x := by rw [h]; linarith
  exact_mod_cast this

/-- **Explicit (1.19).** Logarithmic probability that `Syr^n N > x`. -/
theorem passage_fails_le (n W V x : ℕ) {M0 M1 : ℕ} (hM0 : 0 < M0) (hM : M0 ≤ M1)
    (hH : 0 < Hq 2 1 M0 M1) (hx : 3 ^ n * M1 + 2 ^ V * 3 ^ n ≤ 2 ^ V * x) :
    (∑ N ∈ (Finset.Icc M0 M1).filter (fun N => Odd N ∧ x < (syracuse^[n]) N), (1 : ℝ) / N) /
        Hq 2 1 M0 M1 ≤
      (9 / 11 : ℝ) ^ n * (10 / 9 : ℝ) ^ V + (2 * (2 ^ W * (2 / (M0 * Hq 2 1 M0 M1))) +
        (n * (1 / 2 : ℝ) ^ W + 3 ^ n * (2 / 3 : ℝ) ^ W)) := by
  have h1 : ∑ N ∈ (Finset.Icc M0 M1).filter (fun N => Odd N ∧ x < (syracuse^[n]) N), (1 : ℝ) / N ≤
      evMass n (fun l => taoTupleWeight l < V) M0 M1 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun N h => ?_) (fun _ _ _ => by positivity)
    simp only [Finset.mem_filter, Finset.mem_Icc] at h ⊢
    refine ⟨h.1, h.2.1, ?_⟩
    by_contra hc
    exact absurd (iterate_le h.2.1 h.1.2 hx (not_lt.mp hc)) (not_le.mpr h.2.2)
  have h2 := (abs_le.mp (prop19_log n W (fun l => taoTupleWeight l < V) hM0 hM hH)).2
  have h3 : ∑ as ∈ @Finset.filter _ (fun l => taoTupleWeight l < V)
      (fun _ => propDecidable _) (SW n W), gm as ≤ (9 / 11 : ℝ) ^ n * (10 / 9 : ℝ) ^ V := by
    convert lower_tail n W V
  have h4 := div_le_div_of_nonneg_right h1 hH.le
  linarith

end CollatzConjecture.TaoTransfer
