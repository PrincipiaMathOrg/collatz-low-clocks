import Mathlib

/-!
# SignatureFiberThresholdBundle

Signature fibers (core and sums), the S2 dependence trichotomy and the threshold-four step identity (bundled landing).
Sections: SignatureFiberCore, SignatureFiberSums, S2DependenceTrichotomy, ThresholdFourStepIdentity.
Each section keeps its own namespace `CollatzConjecture.<Section>`.
-/

/-! ## Part SignatureFiberCore -/
/-! Signature fibers of the native words (`lean-91b109492653`, `n-11b3af5e5c` §1, words of
`n-6b503fec5d`).

A word of length `n` (after the forced first letter, so `r = n + 1`) is `u : List Bool`. Step
`i = 1, …, n` sends `σ ↦ σ + 2^i` (letter `false`, grade unchanged) or `σ ↦ 3σ` (letter
`true`, grade `+1`), starting at `σ = 1`, grade `0`. `run i s u` is `(σ, grade)` after the
letters `u` starting at step index `i` and value `s`.
* `run_inj` (a): `(σ, grade)` determines the word among words of equal length. The proof uses
  the `2`-adic peel `σ = 3^g s + C` with `2^i ∣ C`.
* `sig_tog`, `grade_tog` (b): toggling the first letter (`1 + 2 = 3·1`) keeps `σ` and moves
  the grade by one. Hence `fiber_even`: every fiber of the `2^n` words of length `n+1` has even
  size; and `max_pred`: if `w` has the largest grade `G` in its fiber, a grade `G-1` word is in it. -/

namespace CollatzConjecture.SignatureFiberCore

/-- `(σ, grade)` after the letters `u`, starting at step `i` with value `s`. -/
def run : ℕ → ℕ → List Bool → ℕ × ℕ
  | _, s, [] => (s, 0)
  | i, s, false :: u => run (i + 1) (s + 2 ^ i) u
  | i, s, true :: u => ((run (i + 1) (3 * s) u).1, (run (i + 1) (3 * s) u).2 + 1)

lemma grade_indep (u : List Bool) : ∀ i s s', (run i s u).2 = (run i s' u).2 := by
  induction u with
  | nil => intros; rfl
  | cons a u ih => intro i s s'; cases a <;> simp only [run] <;> rw [ih]

lemma affine (u : List Bool) : ∀ i s, ∃ C, 2 ^ i ∣ C ∧ (run i s u).1 = 3 ^ (run i s u).2 * s + C := by
  induction u with
  | nil => intro i s; exact ⟨0, dvd_zero _, by simp [run]⟩
  | cons a u ih =>
    intro i s
    cases a with
    | false =>
      obtain ⟨C, hC, e⟩ := ih (i + 1) (s + 2 ^ i)
      refine ⟨3 ^ (run (i + 1) (s + 2 ^ i) u).2 * 2 ^ i + C,
        dvd_add (dvd_mul_left _ _) (dvd_trans (pow_dvd_pow 2 (Nat.le_succ i)) hC), ?_⟩
      simp only [run]; rw [e]; ring
    | true =>
      obtain ⟨C, hC, e⟩ := ih (i + 1) (3 * s)
      refine ⟨C, dvd_trans (pow_dvd_pow 2 (Nat.le_succ i)) hC, ?_⟩
      simp only [run]; rw [e, pow_succ]; ring

lemma cross (u u' : List Bool) (i s : ℕ) (h1 : (run (i + 1) (s + 2 ^ i) u).1 = (run (i + 1) (3 * s) u').1)
    (h2 : (run (i + 1) (s + 2 ^ i) u).2 = (run (i + 1) (3 * s) u').2 + 1) : False := by
  obtain ⟨C, hC, e⟩ := affine u (i + 1) (s + 2 ^ i)
  obtain ⟨C', hC', e'⟩ := affine u' (i + 1) (3 * s)
  rw [e, e', h2] at h1
  have key : 3 ^ ((run (i + 1) (3 * s) u').2 + 1) * 2 ^ i + C = C' := by
    rw [pow_succ] at h1 ⊢; linarith
  have h0 : 2 ^ (i + 1) ∣ C + 3 ^ ((run (i + 1) (3 * s) u').2 + 1) * 2 ^ i := by
    rw [add_comm C, key]; exact hC'
  have : 2 ^ (i + 1) ∣ 3 ^ ((run (i + 1) (3 * s) u').2 + 1) * 2 ^ i := (Nat.dvd_add_right hC).mp h0
  rw [pow_succ 2 i, mul_comm (3 ^ _) (2 ^ i)] at this
  have h2 := Nat.dvd_of_mul_dvd_mul_left (show 0 < 2 ^ i by positivity) this
  have hodd : 3 ^ ((run (i + 1) (3 * s) u').2 + 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  omega

/-- (a) `(σ, grade)` is injective on words of equal length. -/
theorem run_inj (u : List Bool) : ∀ u' i s, u.length = u'.length → run i s u = run i s u' → u = u' := by
  induction u with
  | nil => intro u' _ _ hl _; exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons a u ih =>
    intro u' i s hl h
    obtain ⟨a', u', rfl⟩ : ∃ a' v, u' = a' :: v := List.exists_cons_of_length_eq_add_one hl.symm
    have hl' : u.length = u'.length := by simpa using hl
    cases a <;> cases a' <;> simp only [run] at h
    · rw [ih u' _ _ hl' h]
    · have h1 : (run (i + 1) (s + 2 ^ i) u).1 = (run (i + 1) (3 * s) u').1 := by rw [h]
      have h2 : (run (i + 1) (s + 2 ^ i) u).2 = (run (i + 1) (3 * s) u').2 + 1 := by rw [h]
      exact (cross u u' i s h1 h2).elim
    · have h1 : (run (i + 1) (3 * s) u).1 = (run (i + 1) (s + 2 ^ i) u').1 := by rw [← h]
      have h2 : (run (i + 1) (3 * s) u).2 + 1 = (run (i + 1) (s + 2 ^ i) u').2 := by rw [← h]
      exact (cross u' u i s h1.symm h2.symm).elim
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      rw [ih u' _ _ hl' (Prod.ext h1 (by omega))]

/-- Signature and grade of a word `w` of length `n + 1`. -/
def sig {n : ℕ} (w : Fin (n + 1) → Bool) : ℕ := (run 1 1 (List.ofFn w)).1
def grade {n : ℕ} (w : Fin (n + 1) → Bool) : ℕ := (run 1 1 (List.ofFn w)).2

theorem sig_grade_inj {n : ℕ} {w w' : Fin (n + 1) → Bool} (h1 : sig w = sig w')
    (h2 : grade w = grade w') : w = w' :=
  List.ofFn_injective (run_inj _ _ _ _ (by simp) (Prod.ext h1 h2))

/-- Toggle the first letter. -/
def tog {n : ℕ} (w : Fin (n + 1) → Bool) : Fin (n + 1) → Bool := Function.update w 0 (!w 0)

lemma tog_tog {n : ℕ} (w : Fin (n + 1) → Bool) : tog (tog w) = w := by
  funext k; unfold tog; by_cases hk : k = 0
  · subst hk; simp
  · simp [Function.update_of_ne hk]

lemma ofFn_tog {n : ℕ} (w : Fin (n + 1) → Bool) :
    List.ofFn (tog w) = (!w 0) :: List.ofFn (fun k : Fin n => w k.succ) := by
  rw [List.ofFn_succ]; simp [tog, Fin.succ_ne_zero]

lemma run_head (a : Bool) (v : List Bool) :
    run 1 1 (a :: v) = ((run 2 3 v).1, (run 2 3 v).2 + if a then 1 else 0) := by
  cases a <;> simp [run]

theorem sig_tog {n : ℕ} (w : Fin (n + 1) → Bool) : sig (tog w) = sig w := by
  unfold sig; rw [ofFn_tog, List.ofFn_succ, run_head, run_head]

theorem grade_tog {n : ℕ} (w : Fin (n + 1) → Bool) :
    grade (tog w) + (if w 0 then 1 else 0) = grade w + (if w 0 then 0 else 1) := by
  unfold grade; rw [ofFn_tog, List.ofFn_succ, run_head, run_head]
  cases w 0 <;> simp

open Classical in
/-- (b) Every signature fiber has even size. -/
theorem fiber_even {n : ℕ} (σ : ℕ) :
    Even (Finset.univ.filter fun w : Fin (n + 1) → Bool => sig w = σ).card := by
  set S := Finset.univ.filter fun w : Fin (n + 1) → Bool => sig w = σ
  have hb : (S.filter fun w => w 0 = true).card = (S.filter fun w => ¬ w 0 = true).card := by
    refine Finset.card_bij' (fun w _ => tog w) (fun w _ => tog w) ?_ ?_ ?_ ?_
    · intro w hw; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨by rw [sig_tog]; exact hw.1, by simp [tog, hw.2]⟩
    · intro w hw; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ⟨by rw [sig_tog]; exact hw.1, by simp [tog]; simpa using hw.2⟩
    · intro w _; exact tog_tog w
    · intro w _; exact tog_tog w
  rw [← Finset.card_filter_add_card_filter_not (p := fun w => w 0 = true), hb]
  exact ⟨_, rfl⟩

/-- (b) The top grade `G` of a fiber is accompanied by grade `G - 1`. -/
theorem max_pred {n : ℕ} (w : Fin (n + 1) → Bool)
    (hmax : ∀ w' : Fin (n + 1) → Bool, sig w' = sig w → grade w' ≤ grade w) :
    ∃ w' : Fin (n + 1) → Bool, sig w' = sig w ∧ grade w' + 1 = grade w := by
  have g := grade_tog w
  by_cases h0 : w 0 = true
  · refine ⟨tog w, sig_tog w, ?_⟩; simp [h0] at g; omega
  · have := hmax (tog w) (sig_tog w); simp [h0] at g; omega

end CollatzConjecture.SignatureFiberCore

/-! ## Part SignatureFiberSums -/
/-! Fiber-sum identities for native signatures (`lean-91b109492653`, `n-11b3af5e5c` §1 (1), (3)).

Generic finite identities, then their instances on the `2^n` words of
`SignatureFiberCore` (`r = n + 1`):
* `sum_inv_fiber` / `native_inv`: `Σ_w 1/F(w) = N`, the number of distinct signatures, i.e.
  `N_r / 2^(r-1) = E[1/F_r]`;
* `sum_fiber_card` / `native_pairs`: when `(σ, g)` is injective and `g ≤ L`,
  `Σ_w F(w) = |W| + 2 Σ_{l=1}^{L} #{w : some w' has σ w' = σ w and g w' = g w + l}`, i.e.
  `E[F_r] = 1 + 2 Σ_{l ≥ 1} p_{r,l}` with `p_{r,l}` the probability of a donor at gap `l`. -/

namespace CollatzConjecture.SignatureFiberSums
open Finset CollatzConjecture.SignatureFiberCore

theorem sum_inv_fiber {α β : Type*} [DecidableEq β] (S : Finset α) (f : α → β) :
    ∑ x ∈ S, (1 : ℚ) / (S.filter fun y => f y = f x).card = (S.image f).card := by
  rw [← sum_fiberwise_of_maps_to (g := f) (t := S.image f) (fun x hx => mem_image_of_mem f hx)]
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_congr rfl fun b hb => ?_
  have hpos : 0 < (S.filter fun y => f y = b).card := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
    exact card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, rfl⟩⟩
  rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hpos.ne')]
  simp

theorem up_eq {α β : Type*} [DecidableEq β] (S : Finset α) (σ : α → β) (g : α → ℕ)
    (inj : ∀ x ∈ S, ∀ y ∈ S, σ x = σ y → g x = g y → x = y) (L : ℕ) (hg : ∀ x ∈ S, g x ≤ L)
    (x : α) :
    (S.filter fun y => σ y = σ x ∧ g x < g y).card =
      ∑ l ∈ Icc 1 L, if ∃ y ∈ S, σ y = σ x ∧ g y = g x + l then 1 else 0 := by
  rw [← card_filter]
  refine card_nbij (fun y => g y - g x) ?_ ?_ ?_
  · intro y hy
    obtain ⟨hyS, hσ, hlt⟩ := mem_filter.mp hy
    have := hg y hyS
    show g y - g x ∈ (Icc 1 L).filter _
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, y, hyS, hσ, by omega⟩
  · intro y1 h1 y2 h2 he
    obtain ⟨h1S, h1σ, h1l⟩ := mem_filter.mp h1
    obtain ⟨h2S, h2σ, h2l⟩ := mem_filter.mp h2
    exact inj y1 h1S y2 h2S (h1σ.trans h2σ.symm) (by simp only at he; omega)
  · intro l hl
    obtain ⟨hl1, y, hyS, hσ, hgy⟩ := mem_filter.mp hl
    have := (mem_Icc.mp hl1).1
    exact ⟨y, mem_filter.mpr ⟨hyS, hσ, by omega⟩, by simp only; omega⟩

theorem sum_fiber_card {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α) (σ : α → β)
    (g : α → ℕ) (inj : ∀ x ∈ S, ∀ y ∈ S, σ x = σ y → g x = g y → x = y) (L : ℕ)
    (hg : ∀ x ∈ S, g x ≤ L) :
    ∑ x ∈ S, (S.filter fun y => σ y = σ x).card =
      S.card + 2 * ∑ l ∈ Icc 1 L, (S.filter fun x => ∃ y ∈ S, σ y = σ x ∧ g y = g x + l).card := by
  have h1 : ∀ x ∈ S, (S.filter fun y => σ y = σ x).card =
      1 + (S.filter fun y => σ y = σ x ∧ g x < g y).card +
        (S.filter fun y => σ y = σ x ∧ g y < g x).card := by
    intro x hx
    simp only [card_filter]
    have hone : ∑ y ∈ S, (if y = x then 1 else 0) = 1 := by rw [sum_ite_eq']; simp [hx]
    calc ∑ y ∈ S, (if σ y = σ x then 1 else 0)
        = ∑ y ∈ S, ((if y = x then 1 else 0) + (if σ y = σ x ∧ g x < g y then 1 else 0) +
            (if σ y = σ x ∧ g y < g x then 1 else 0)) := by
          refine sum_congr rfl fun y hy => ?_
          by_cases hyx : y = x
          · subst hyx; simp
          · have := fun h1 h2 => hyx (inj y hy x hx h1 h2)
            split_ifs <;> simp_all <;> omega
      _ = _ := by rw [sum_add_distrib, sum_add_distrib, hone]
  have hD : ∑ x ∈ S, (S.filter fun y => σ y = σ x ∧ g y < g x).card =
      ∑ x ∈ S, (S.filter fun y => σ y = σ x ∧ g x < g y).card := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [eq_comm]
  rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, hD, card_eq_sum_ones S,
    sum_congr rfl fun x _ => up_eq S σ g inj L hg x, sum_comm]
  simp only [card_filter]
  ring

lemma grade_le (u : List Bool) : ∀ i s, (run i s u).2 ≤ u.length := by
  induction u with
  | nil => intros; simp [run]
  | cons a u ih => intro i s; cases a <;> simp only [run, List.length_cons] <;> have := ih <;> grind

/-- `N_r / 2^(r-1) = E[1/F_r]` on the native words of length `n + 1`. -/
theorem native_inv (n : ℕ) :
    ∑ w : Fin (n + 1) → Bool,
        (1 : ℚ) / (univ.filter fun w' : Fin (n + 1) → Bool => sig w' = sig w).card =
      (univ.image (sig (n := n))).card :=
  sum_inv_fiber univ sig

/-- `E[F_r] = 1 + 2 Σ_l p_{r,l}` on the native words of length `n + 1`, in counts. -/
theorem native_pairs (n : ℕ) :
    ∑ w : Fin (n + 1) → Bool, (univ.filter fun w' : Fin (n + 1) → Bool => sig w' = sig w).card =
      2 ^ (n + 1) + 2 * ∑ l ∈ Icc 1 (n + 1),
        (univ.filter fun w : Fin (n + 1) → Bool =>
          ∃ w' ∈ (univ : Finset (Fin (n + 1) → Bool)), sig w' = sig w ∧
            SignatureFiberCore.grade w' = SignatureFiberCore.grade w + l).card := by
  rw [sum_fiber_card univ sig SignatureFiberCore.grade (fun x _ y _ h1 h2 => sig_grade_inj h1 h2)
    (n + 1) (fun w _ => by
      show (run 1 1 (List.ofFn w)).2 ≤ n + 1
      have := grade_le (List.ofFn w) 1 1
      rwa [List.length_ofFn] at this)]
  simp

end CollatzConjecture.SignatureFiberSums

/-! ## Part S2DependenceTrichotomy -/
/-! S2 dependence trichotomy, parts (A) and (C) (`lean-26597f535716`, `n-fb8cf12bb6`).

Abstract `U ⊆ ℕ` (for the application, `U = {h | Row314ResidualBuyerRank.Source h}`), with
`N U H = #(U ∩ [0,H])` and `img Φ H = #Φ([0,H])`.
* (A) `count_le_img`: if `Φ` is injective on `U` then `N U H ≤ img Φ H`. `rank_injOn`,
  `rank_img`: the rank `Φ h = N U h` is injective on `U` with `img Φ H ≤ N U H + 1`. Hence
  `A_iff_fwd` / `A_iff_bwd`: an injective `Φ` with `img Φ H ≤ H^(1-δ')` eventually exists if
  `N U H ≤ H^(1-δ)` eventually (`δ' < δ ≤ 1`), and forces `N U H ≤ H^(1-δ')` eventually. So
  unrestricted S2 is the counting bound up to exponent slack. The witness is built from `U`
  itself.
* (C) `C_finite`, `C_card`: a finite-valued `Φ` injective on `U` forces `U` finite, with
  `|U| ≤ |range Φ|`. -/

namespace CollatzConjecture.S2DependenceTrichotomy
open Finset Filter

open Classical in
/-- `N(H) = #(U ∩ [0,H])`. -/
noncomputable def N (U : Set ℕ) (H : ℕ) : ℕ := ((range (H + 1)).filter (· ∈ U)).card

/-- `#Φ([0,H])`. -/
def img (Φ : ℕ → ℕ) (H : ℕ) : ℕ := ((range (H + 1)).image Φ).card

theorem count_le_img {U : Set ℕ} {Φ : ℕ → ℕ} (hΦ : Set.InjOn Φ U) (H : ℕ) : N U H ≤ img Φ H := by
  classical
  unfold N img
  rw [← card_image_of_injOn (f := Φ) (fun a ha b hb => hΦ (mem_filter.mp ha).2 (mem_filter.mp hb).2)]
  exact card_le_card (image_subset_image (filter_subset _ _))

lemma N_mono (U : Set ℕ) {a b : ℕ} (h : a ≤ b) : N U a ≤ N U b := by
  classical
  unfold N
  exact card_le_card (filter_subset_filter _ (range_subset_range.mpr (by omega)))

theorem rank_injOn (U : Set ℕ) : Set.InjOn (N U) U := by
  classical
  have lt : ∀ u ∈ U, ∀ v ∈ U, u < v → N U u < N U v := by
    intro u _ v hv huv
    unfold N
    apply card_lt_card
    refine ⟨filter_subset_filter _ (range_subset_range.mpr (by omega)), fun hsub => ?_⟩
    have : v ∈ (range (v + 1)).filter (· ∈ U) := mem_filter.mpr ⟨mem_range.mpr (by omega), hv⟩
    have := mem_range.mp (mem_filter.mp (hsub this)).1
    omega
  intro u hu v hv he
  rcases lt_trichotomy u v with h | h | h
  · exact absurd he (ne_of_lt (lt u hu v hv h))
  · exact h
  · exact absurd he.symm (ne_of_lt (lt v hv u hu h))

theorem rank_img (U : Set ℕ) (H : ℕ) : img (N U) H ≤ N U H + 1 := by
  unfold img
  calc ((range (H + 1)).image (N U)).card ≤ (range (N U H + 1)).card := by
        apply card_le_card
        intro y hy
        obtain ⟨h, hh, rfl⟩ := mem_image.mp hy
        exact mem_range.mpr (Nat.lt_succ_of_le (N_mono U (by have := mem_range.mp hh; omega)))
    _ = N U H + 1 := card_range _

lemma eventually_slack {δ δ' : ℝ} (h : δ' < δ) (hδ : δ ≤ 1) :
    ∀ᶠ H : ℕ in atTop, (H : ℝ) ^ (1 - δ) + 1 ≤ (H : ℝ) ^ (1 - δ') := by
  have t := (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually (eventually_ge_atTop 2), eventually_ge_atTop 1] with H h2 h1
  simp only [Function.comp] at h2
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast h1
  have hp : (1 : ℝ) ≤ (H : ℝ) ^ (1 - δ) := Real.one_le_rpow hH (by linarith)
  have e : (H : ℝ) ^ (1 - δ') = (H : ℝ) ^ (1 - δ) * (H : ℝ) ^ (δ - δ') := by
    rw [← Real.rpow_add (by linarith)]; ring_nf
  rw [e]; nlinarith

/-- (A, ⇐) A counting bound gives an injective `Φ` (the rank) with the slackened image bound. -/
theorem A_iff_fwd {U : Set ℕ} {δ δ' : ℝ} (h : δ' < δ) (hδ : δ ≤ 1)
    (hN : ∀ᶠ H : ℕ in atTop, (N U H : ℝ) ≤ (H : ℝ) ^ (1 - δ)) :
    ∃ Φ : ℕ → ℕ, Set.InjOn Φ U ∧ ∀ᶠ H : ℕ in atTop, (img Φ H : ℝ) ≤ (H : ℝ) ^ (1 - δ') := by
  refine ⟨N U, rank_injOn U, ?_⟩
  filter_upwards [hN, eventually_slack h hδ] with H hH hs
  have := rank_img U H
  have : (img (N U) H : ℝ) ≤ N U H + 1 := by exact_mod_cast this
  linarith

/-- (A, ⇒) An injective `Φ` with an image bound gives the same counting bound. -/
theorem A_iff_bwd {U : Set ℕ} {Φ : ℕ → ℕ} {b : ℕ → ℝ} (hΦ : Set.InjOn Φ U)
    (hb : ∀ᶠ H : ℕ in atTop, (img Φ H : ℝ) ≤ b H) : ∀ᶠ H : ℕ in atTop, (N U H : ℝ) ≤ b H := by
  filter_upwards [hb] with H hH
  have : (N U H : ℝ) ≤ img Φ H := by exact_mod_cast count_le_img hΦ H
  linarith

/-- (C) A finite-valued `Φ` injective on `U` forces `U` finite. -/
theorem C_finite {U : Set ℕ} {Φ : ℕ → ℕ} (hΦ : Set.InjOn Φ U) (hfin : (Set.range Φ).Finite) :
    U.Finite :=
  Set.Finite.of_finite_image (hfin.subset (Set.image_subset_range Φ U)) hΦ

theorem C_card {U : Set ℕ} {Φ : ℕ → ℕ} (hΦ : Set.InjOn Φ U) (hfin : (Set.range Φ).Finite) :
    U.ncard ≤ (Set.range Φ).ncard := by
  rw [← hΦ.ncard_image]
  exact Set.ncard_le_ncard (Set.image_subset_range Φ U) hfin

end CollatzConjecture.S2DependenceTrichotomy

/-! ## Part ThresholdFourStepIdentity -/
/-! Exact step-count identity for the `(k,c)` controls (`lean-3adf86dd71ee`, `n-06e8961ac4` §1,
setup `n-ec82060109`).

Moves on `β > 0`: lower `β ↦ (3β+1)/2`, halve `β ↦ β/2`, raise `β ↦ (3β+1-ε)/2`. For any run
of `N` letters with positive states (any control: threshold-4, greedy, ...), with `G` lowers,
`R` raises, halve deficit `D = Σ_halves log₂((β+2)/(β+1))` and
`Rho = Σ_raises -log₂(1 - ε/(3(β+1)))`:
`N = log₂3·(G+R) + D - Rho - log₂((β_N+1)/(β_0+1))` (`step_count`). Each halve term lies in
`(0,1)` and `Rho ≥ 0` when `ε ≥ 0` (`dTerm_pos`, `dTerm_lt_one`, `rTerm_nonneg`). Hence
`N ≤ 2G + 62 ↔ log₂3·R + D - Rho ≤ (2 - log₂3) G + 62 + log₂((β_N+1)/(β_0+1))`
(`budget_iff`), and `0.415 < 2 - log₂3 < 0.41504` (`gap_bounds`). So the note's "0.41504 G"
is a rounding up, and `budget_of_le` uses `0.415 G`. No frequency bound is claimed. -/

namespace CollatzConjecture.ThresholdFourStepIdentity
open Real Finset

inductive Move | lower | halve | raise
  deriving DecidableEq

/-- One letter. -/
noncomputable def step : Move → ℝ → ℝ → ℝ
  | .lower, b, _ => (3 * b + 1) / 2
  | .halve, b, _ => b / 2
  | .raise, b, e => (3 * b + 1 - e) / 2

def isL : Move → ℝ | .lower => 1 | _ => 0
def isR : Move → ℝ | .raise => 1 | _ => 0

noncomputable def dTerm : Move → ℝ → ℝ
  | .halve, b => logb 2 ((b + 2) / (b + 1)) | _, _ => 0

noncomputable def rTerm : Move → ℝ → ℝ → ℝ
  | .raise, b, e => -logb 2 (1 - e / (3 * (b + 1))) | _, _, _ => 0

lemma l2 : logb 2 (2 : ℝ) = 1 := logb_self_eq_one (by norm_num)

theorem step_identity (mv : Move) {b e : ℝ} (hb : 0 < b) (hs : 0 < step mv b e) :
    (1 : ℝ) = logb 2 3 * (isL mv + isR mv) + dTerm mv b - rTerm mv b e -
      (logb 2 (step mv b e + 1) - logb 2 (b + 1)) := by
  have h1 : b + 1 ≠ 0 := by positivity
  cases mv with
  | lower =>
    simp only [step, isL, isR, dTerm, rTerm]
    rw [show (3 * b + 1) / 2 + 1 = 3 * (b + 1) / 2 by ring,
      logb_div (by positivity) (by norm_num), logb_mul (by norm_num) h1, l2]
    ring
  | halve =>
    simp only [step, isL, isR, dTerm, rTerm]
    rw [show b / 2 + 1 = (b + 2) / 2 by ring,
      logb_div (show b + 2 ≠ 0 by positivity) (show (2 : ℝ) ≠ 0 by norm_num),
      logb_div (show b + 2 ≠ 0 by positivity) h1, l2]
    ring
  | raise =>
    simp only [step] at hs
    simp only [step, isL, isR, dTerm, rTerm]
    have h3 : 3 * b + 3 - e ≠ 0 := by intro h; linarith
    rw [show (3 * b + 1 - e) / 2 + 1 = (3 * b + 3 - e) / 2 by ring,
      show 1 - e / (3 * (b + 1)) = (3 * b + 3 - e) / (3 * (b + 1)) by field_simp,
      logb_div h3 (by positivity), logb_mul (by norm_num) h1, logb_div h3 (by norm_num), l2]
    ring

theorem dTerm_pos (mv : Move) {b : ℝ} (hb : 0 < b) : 0 ≤ dTerm mv b ∧ dTerm mv b < 1 := by
  cases mv with
  | halve =>
    simp only [dTerm]
    constructor
    · exact logb_nonneg (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith)
    · have h := logb_lt_logb (b := 2) (x := (b + 2) / (b + 1)) (y := 2) (by norm_num)
        (by positivity) (by rw [div_lt_iff₀ (by positivity)]; linarith)
      rwa [l2] at h
  | _ => simp [dTerm]

theorem rTerm_nonneg (mv : Move) {b e : ℝ} (hb : 0 < b) (he : 0 ≤ e) (hs : 0 < step mv b e) :
    0 ≤ rTerm mv b e := by
  cases mv with
  | raise =>
    simp only [step] at hs
    simp only [rTerm, neg_nonneg]
    apply logb_nonpos (by norm_num)
    · rw [sub_nonneg, div_le_one (by positivity)]; linarith
    · have : 0 ≤ e / (3 * (b + 1)) := by positivity
      linarith
  | _ => simp [rTerm]

/-- The exact identity along a run `β, ε, m` of `N` letters. -/
theorem step_count (β ε : ℕ → ℝ) (m : ℕ → Move) (N : ℕ)
    (hstep : ∀ i < N, β (i + 1) = step (m i) (β i) (ε i)) (hpos : ∀ i ≤ N, 0 < β i) :
    (N : ℝ) = logb 2 3 * (∑ i ∈ range N, isL (m i) + ∑ i ∈ range N, isR (m i)) +
      ∑ i ∈ range N, dTerm (m i) (β i) - ∑ i ∈ range N, rTerm (m i) (β i) (ε i) -
      (logb 2 (β N + 1) - logb 2 (β 0 + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have ih' := ih (fun i hi => hstep i (by omega)) (fun i hi => hpos i (by omega))
    have hs := hstep N (by omega)
    have key := step_identity (m N) (hpos N (by omega)) (hs ▸ hpos (N + 1) le_rfl)
    rw [← hs] at key
    simp only [sum_range_succ]
    push_cast
    linarith

/-- `N ≤ 2G + 62` iff the frequency inequality holds (exact constant `2 - log₂3`). -/
theorem budget_iff {N G R D Rho L : ℝ} (h : N = logb 2 3 * (G + R) + D - Rho - L) :
    N ≤ 2 * G + 62 ↔ logb 2 3 * R + D - Rho ≤ (2 - logb 2 3) * G + 62 + L := by
  subst h; constructor <;> intro h <;> linarith

theorem gap_bounds : (0.415 : ℝ) < 2 - logb 2 3 ∧ 2 - logb 2 3 < (0.41504 : ℝ) := by
  have hl : ∀ n : ℕ, logb 2 ((2 : ℝ) ^ n) = n := fun n => by rw [logb_pow, l2, mul_one]
  have h3 : ∀ n : ℕ, logb 2 ((3 : ℝ) ^ n) = n * logb 2 3 := fun n => logb_pow _ _ _
  have n1 : (3 : ℕ) ^ 200 < 2 ^ 317 := by decide +kernel
  have n2 : (2 : ℕ) ^ 4953 < 3 ^ 3125 := by decide +kernel
  have a : logb 2 ((3 : ℝ) ^ 200) < logb 2 ((2 : ℝ) ^ 317) :=
    logb_lt_logb (by norm_num) (by positivity) (by have h := (Nat.cast_lt (α := ℝ)).mpr n1; rwa [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h)
  have b : logb 2 ((2 : ℝ) ^ 4953) < logb 2 ((3 : ℝ) ^ 3125) :=
    logb_lt_logb (by norm_num) (by positivity) (by have h := (Nat.cast_lt (α := ℝ)).mpr n2; rwa [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h)
  rw [hl, h3] at a b
  push_cast at a b
  constructor <;> linarith

theorem budget_of_le {N G R D Rho L : ℝ} (hG : 0 ≤ G) (h : N = logb 2 3 * (G + R) + D - Rho - L)
    (hf : logb 2 3 * R + D - Rho ≤ 0.415 * G + 62 + L) : N ≤ 2 * G + 62 := by
  rw [budget_iff h]
  have := gap_bounds.1
  nlinarith

end CollatzConjecture.ThresholdFourStepIdentity
