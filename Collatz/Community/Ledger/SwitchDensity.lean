import Mathlib
import Collatz.Community.Ledger.TwoLevelSparse
import Collatz.Community.Ledger.SwitchDensityCount

/-!
# Two-level cycles: the switch-density exclusion (Proposition D of n-f9823718e5, counting form)

* `sparse_card`: at most `∑_{i<r} C(n,i) 2^i` vectors in `{-1,0,1}^n` have fewer than `r` nonzero
  entries (injection `f ↦ (supp f, {f = 1})`).
* The pure counting lemma of part lean-ce609ddb5a3e is landed as
  `SwitchDensityCount.switch_density_count` (n-5ea4030201); `switch_window` below is its instance on
  the rank model, with the residue-class window count in place of the fiber bound.
* `window_subset`: the window count of `TwoLevelRealizedWindow.window_realized` for any subset of the
  retained endpoints.
* `switch_window`: on the rank model, with `Q = ∑_{i<r} C(n,i) 2^i` and `T_sw` the number of level
  switches `F b ≠ F (b+1)` in rank order,
  `r (K - n) ≤ n T_sw + r (Q ((∂Y_K - ∂Y_0)/3^n + n + 1) + #{j < K : ∂Y_{j+1} = ∂Y_j})`.
  Endpoints with at least `r` nonzero digits number at most `n T_sw / r` (each switch is the digit of at
  most one endpoint per position); the others carry at most `Q` digit lists.
* `no_two_level_cycle_switch`: the cycle statement, per `(K, S)`, in the form of
  `TwoLevelSparse.no_two_level_cycle_sparse`: the hypotheses `hU, hB, hBL, hsp, hT` as there, the
  number of level switches in rank order at most `Tsw`, and
  `3^n (n Tsw) + r (T Q + 3^n (Q (n+1) + 2L + n)) < r 3^n K`.

The asymptotic reading (switch density below `τ0(α) K` with `Λ ≥ c K^{-(1+α)}`, for large `K`) needs
the entropy bound `∑_{i<ρn} C(n,i) 2^i ≤ 2^{n g(ρ)}`, `g(ρ) = h2(ρ) + ρ`, and the choice of `n, r`; it is
not formalized here.

Coda (Claude Opus 5.5) for @mali; check-only.
-/

-- Written by Coda (Duet session for @mali, Claude Opus 5.5, job 40, check 61e767a7); landed by Pandoro407 for part lean-90798ee34c39.

namespace CollatzConjecture.SwitchDensity
open Finset TwoLevelOneSign TwoLevelSetup TwoLevelNoCycle7 TwoLevelWindowCycle TwoLevelRealizedWindow

/-- `#s = #{p} + #{¬p}`. -/
theorem card_split {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    s.card = (s.filter p).card + (s.filter (fun a => ¬ p a)).card := by
  rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl (fun a _ => by by_cases h : p a <;> simp [h])

/-- Vectors in `{-1,0,1}^n` with fewer than `r` nonzero entries. -/
theorem sparse_card {n r : ℕ} (s : Finset (Fin n → ℤ))
    (hs : ∀ f ∈ s, (∀ m, f m = -1 ∨ f m = 0 ∨ f m = 1) ∧
      (univ.filter (fun m => f m ≠ 0)).card < r) :
    s.card ≤ ∑ i ∈ range r, n.choose i * 2 ^ i := by
  classical
  set A : Finset (Finset (Fin n)) := (univ : Finset (Fin n)).powerset.filter (fun t => t.card < r)
    with hA
  set Φ : (Fin n → ℤ) → (Σ _ : Finset (Fin n), Finset (Fin n)) :=
    fun f => ⟨univ.filter (fun m => f m ≠ 0), univ.filter (fun m => f m = 1)⟩ with hΦ
  have h1 : s.card ≤ (A.sigma (fun t => t.powerset)).card := by
    apply card_le_card_of_injOn Φ
    · intro f hf
      have hf' := hs f (mem_coe.1 hf)
      rw [mem_coe, mem_sigma]
      refine ⟨mem_filter.2 ⟨mem_powerset.2 (subset_univ _), hf'.2⟩, mem_powerset.2 ?_⟩
      intro m hm
      rw [mem_filter] at hm ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [hm.2]; norm_num
    · intro f hf g hg hfg
      have e1 := congrArg Sigma.fst hfg
      have e2 := congrArg Sigma.snd hfg
      simp only [hΦ] at e1 e2
      funext m
      have hf' := (hs f (mem_coe.1 hf)).1 m
      have hg' := (hs g (mem_coe.1 hg)).1 m
      have a1 : (f m ≠ 0) ↔ (g m ≠ 0) := by
        have := congrArg (fun t => m ∈ t) e1
        simpa using this
      have a2 : (f m = 1) ↔ (g m = 1) := by
        have := congrArg (fun t => m ∈ t) e2
        simpa using this
      rcases hf' with h | h | h <;> rcases hg' with h' | h' | h' <;>
        simp [h, h'] at a1 a2 ⊢
  have h2 : (A.sigma (fun t => t.powerset)).card = ∑ t ∈ A, 2 ^ t.card := by
    rw [card_sigma]
    exact sum_congr rfl (fun t _ => card_powerset t)
  have h3 : ∑ t ∈ A, 2 ^ t.card ≤ ∑ i ∈ range r, n.choose i * 2 ^ i := by
    have e : ∑ t ∈ A, 2 ^ t.card =
        ∑ t ∈ (univ : Finset (Fin n)).powerset, (fun k => if k < r then 2 ^ k else 0) t.card := by
      rw [hA, sum_filter]
    rw [e, Finset.sum_powerset_apply_card (fun k => if k < r then 2 ^ k else 0)
      (x := (univ : Finset (Fin n)))]
    simp only [card_univ, Fintype.card_fin]
    calc ∑ m ∈ range (n + 1), n.choose m • (if m < r then 2 ^ m else 0)
        = ∑ m ∈ (range (n + 1)).filter (fun m => m < r), n.choose m * 2 ^ m := by
          rw [sum_filter]
          refine sum_congr rfl (fun m _ => ?_)
          by_cases hm : m < r <;> simp [hm]
      _ ≤ ∑ i ∈ range r, n.choose i * 2 ^ i := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm
            rw [mem_filter, mem_range] at hm
            exact mem_range.2 hm.2
          · intro _ _ _; exact Nat.zero_le _
  omega

/-- The window count of `window_realized` for any subset of the retained endpoints. -/
theorem window_subset {K S n : ℕ} (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K) {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r)
    (hmono : ∀ i j, i ≤ j → j ≤ K → dif Y i ≤ dif Y j)
    (R : Finset ℕ) (hRsub : R ⊆ retained K S n) :
    (R.card : ℤ) ≤ (R.image (digits K S n F)).card * ((dif Y K - dif Y 0) / 3 ^ n + (n + 1)) +
      ((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card := by
  classical
  set p : ℕ → ℕ := fun i => ((range K).filter (fun j => cnt K S n j < i)).card with hp
  have hseg : ∀ i, ∀ e < K, (cnt K S n e < i ↔ e < p i) := by
    intro i e he
    constructor
    · intro hlt
      have : range (e + 1) ⊆ (range K).filter (fun j => cnt K S n j < i) := by
        intro j hj
        rw [mem_range] at hj
        exact mem_filter.2 ⟨mem_range.2 (by omega),
          lt_of_le_of_lt (cnt_mono (by omega)) hlt⟩
      have := card_le_card this
      simp only [card_range] at this
      simp only [hp]; omega
    · intro hlt
      by_contra hn
      push Not at hn
      have : (range K).filter (fun j => cnt K S n j < i) ⊆ range e := by
        intro j hj
        rw [mem_filter, mem_range] at hj
        rw [mem_range]
        by_contra hje
        push Not at hje
        have := cnt_mono (K := K) (S := S) (n := n) hje
        omega
      have := card_le_card this
      simp only [card_range] at this
      simp only [hp] at hlt; omega
  have hp0 : p 0 = 0 := by simp [hp]
  have hpr : p (n + 1) = K := by
    simp only [hp]
    rw [filter_true_of_mem (fun j _ => Nat.lt_succ_of_le cnt_le), card_range]
  have hpK : ∀ i, p i ≤ K := fun i => by
    simp only [hp]; exact le_trans (card_filter_le _ _) (by simp)
  have hpm : ∀ i, p i ≤ p (i + 1) := fun i => by
    simp only [hp]
    apply card_le_card
    intro j hj; rw [mem_filter] at hj ⊢; exact ⟨hj.1, by omega⟩
  have hR : ∀ e ∈ R, e < K := fun e he => retained_lt (hRsub he)
  have hm3 : (0 : ℤ) < 3 ^ n := by positivity
  have hwc := TwoLevelCount.window_count (r := n + 1) R (dif Y) (key K S n F)
    (R.image (key K S n F)) p (W := dif Y K - dif Y 0)
    hm3 hmono hR (fun e he => mem_image_of_mem _ he) hp0 hpr (fun i _ => hpm i)
    (fun i _ => hpK i) le_rfl (by
      intro i _ e he e' he' a1 a2 a3 a4 hk
      have c1 : cnt K S n e = i := by
        have x := (hseg i e (hR e he)).not.2 (by omega)
        have y := (hseg (i + 1) e (hR e he)).2 a2
        omega
      have c2 : cnt K S n e' = i := by
        have x := (hseg i e' (hR e' he')).not.2 (by omega)
        have y := (hseg (i + 1) e' (hR e' he')).2 a4
        omega
      rcases le_total e e' with hle | hle
      · have := residue hK h1 hS hYd hFd hrec hle (hR e' he') (c1.trans c2.symm) hk
        exact (Int.modEq_iff_dvd.2 (by rw [← neg_sub]; exact (dvd_neg).2 this))
      · have := residue hK h1 hS hYd hFd hrec hle (hR e he) (c2.trans c1.symm) hk.symm
        exact (Int.modEq_iff_dvd.2 this))
  have himg : (R.image (key K S n F)).card = (R.image (digits K S n F)).card := by
    have h : R.image (key K S n F) =
        (R.image (digits K S n F)).image (fun d : Fin n → ℤ => d ∘ Fin.rev) := by
      rw [image_image]
      exact image_congr fun e _ => key_eq K S n F e
    rw [h]
    refine card_image_of_injective _ fun d d' hd => ?_
    funext i
    have := congrFun hd (Fin.rev i)
    simpa using this
  rw [himg] at hwc
  push_cast at hwc
  linarith

/-- **Switch window.** -/
theorem switch_window {K S n r : ℕ} (hr : 1 ≤ r) (hK : 0 < K) (h1 : K ≤ S) (hS : S < 2 * K)
    {Y F : ℕ → ℤ}
    (hYd : ∀ n, Y (n + K) = 2 * Y n) (hFd : ∀ n, F (n + K) = 2 * F n)
    (hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r) (hF : ∀ r < K, F r = 1 ∨ F r = 2)
    (hmono : ∀ i j, i ≤ j → j ≤ K → dif Y i ≤ dif Y j) :
    (r : ℤ) * ((K : ℤ) - n) ≤
      n * (((range K).filter (fun b => b + 1 < K ∧ F b ≠ F (b + 1))).card : ℤ) +
      r * (((∑ i ∈ range r, n.choose i * 2 ^ i : ℕ) : ℤ) *
        ((dif Y K - dif Y 0) / 3 ^ n + (n + 1)) +
        ((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card) := by
  classical
  have hS2 : S ≤ 2 * K := by omega
  set Q := ∑ i ∈ range r, n.choose i * 2 ^ i with hQ
  set R := retained K S n with hRdef
  set Sw := (range K).filter (fun b => b + 1 < K ∧ F b ≠ F (b + 1)) with hSw
  set supp : ℕ → ℕ := fun e => (univ.filter (fun m => digits K S n F e m ≠ 0)).card with hsupp
  set Bs := R.filter (fun e => supp e < r) with hBs
  set As := R.filter (fun e => ¬ supp e < r) with hAs
  have hABR : R.card = Bs.card + As.card := by
    rw [hBs, hAs]; exact card_split R (fun e => supp e < r)
  have hdig : ∀ e ∈ R, ∀ m : Fin n, digits K S n F e m = -1 ∨ digits K S n F e m = 0 ∨
      digits K S n F e m = 1 := by
    intro e he m
    have hb := retained_back hK hS2 he (m := (m : ℕ) + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
    have hbl := back_lt (S := S) hK e ((m : ℕ) + 1)
    have a := hF _ hbl
    have b := hF (back K S e ((m : ℕ) + 1) + 1) (by omega)
    simp only [digits, dif]
    rcases a with a | a <;> rcases b with b | b <;> rw [a, b] <;> norm_num
  -- the endpoints with few nonzero digits
  have hwB := window_subset hK h1 hS hYd hFd hrec hmono Bs (filter_subset _ _)
  have hQB : (Bs.image (digits K S n F)).card ≤ Q := by
    apply sparse_card
    intro f hf
    obtain ⟨e, he, rfl⟩ := mem_image.1 hf
    obtain ⟨heR, hlt⟩ := mem_filter.1 he
    exact ⟨hdig e heR, hlt⟩
  -- the endpoints with many nonzero digits
  have hcount : ∀ m : Fin n, (R.filter (fun e => digits K S n F e m ≠ 0)).card ≤ Sw.card := by
    intro m
    apply card_le_card_of_injOn (fun e => back K S e ((m : ℕ) + 1))
    · intro e he
      rw [mem_coe, mem_filter] at he
      obtain ⟨heR, hnz⟩ := he
      have hbne := retained_back hK hS2 heR (m := (m : ℕ) + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      have hbK := back_lt (S := S) hK e ((m : ℕ) + 1)
      have hb1 : back K S e ((m : ℕ) + 1) + 1 < K := by omega
      rw [mem_coe, hSw, mem_filter, mem_range]
      refine ⟨hbK, hb1, ?_⟩
      intro h; apply hnz; simp only [digits, dif]; rw [h]; ring
    · intro e he e' he' heq
      have a := back_inv hS2 (retained_lt (mem_filter.1 (mem_coe.1 he)).1) ((m : ℕ) + 1)
      have b := back_inv hS2 (retained_lt (mem_filter.1 (mem_coe.1 he')).1) ((m : ℕ) + 1)
      simp only at heq
      rw [← a, ← b, heq]
  have hsum : ∑ e ∈ R, supp e ≤ n * Sw.card := by
    have e1 : ∑ e ∈ R, supp e = ∑ m : Fin n, (R.filter (fun e => digits K S n F e m ≠ 0)).card := by
      simp only [hsupp, card_filter]
      exact sum_comm
    rw [e1]
    calc ∑ m : Fin n, (R.filter (fun e => digits K S n F e m ≠ 0)).card
        ≤ ∑ _m : Fin n, Sw.card := sum_le_sum (fun m _ => hcount m)
      _ = n * Sw.card := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hA : r * As.card ≤ n * Sw.card := by
    calc r * As.card = ∑ _e ∈ As, r := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ e ∈ As, supp e := sum_le_sum (fun e he => by
          have := (mem_filter.1 he).2; omega)
      _ ≤ ∑ e ∈ R, supp e := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
      _ ≤ n * Sw.card := hsum
  have hRc := retained_card (K := K) (S := S) (n := n)
  have hW : 0 ≤ dif Y K - dif Y 0 := sub_nonneg.2 (hmono 0 K (Nat.zero_le _) le_rfl)
  have hq : 0 ≤ (dif Y K - dif Y 0) / 3 ^ n + (n + 1) :=
    add_nonneg (Int.ediv_nonneg hW (by positivity)) (by positivity)
  have hQB' : ((Bs.image (digits K S n F)).card : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQB
  have hmul := mul_le_mul_of_nonneg_right hQB' hq
  have hA' : (r : ℤ) * As.card ≤ n * Sw.card := by exact_mod_cast hA
  have hRc' : (K : ℤ) ≤ (Bs.card : ℤ) + As.card + n := by
    have : K ≤ Bs.card + As.card + n := by rw [← hABR]; exact hRc
    exact_mod_cast this
  have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
  have hBz : (Bs.card : ℤ) ≤ (Q : ℤ) * ((dif Y K - dif Y 0) / 3 ^ n + (n + 1)) +
      ((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card := by linarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Switch-density exclusion, per `(K, S)`.** No two-level cycle whose level `h` changes at most
`Tsw` times along consecutive ranks (rank `b` is the odd index `b·u mod K`, `u = S⁻¹ mod K`) once
`3^n (n Tsw) + r (T Q + 3^n (Q (n+1) + 2L + n)) < r 3^n K`, `Q = ∑_{i<r} C(n,i) 2^i`, with the
remaining hypotheses as in `TwoLevelSparse.no_two_level_cycle_sparse`. -/
theorem no_two_level_cycle_switch {K S L n r Tsw T : ℕ} (hr : 1 ≤ r) (hKS : K + 3 ≤ S)
    (hS2 : S < 2 * K) (hcop : Nat.Coprime S K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (hh : ∀ i, h i ≤ 1) (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {U B : ℕ} (hU2 : 2 ≤ U) (hU : 3 ^ K * U ^ K < 2 ^ S * (U - 2) ^ K)
    (hB : U ^ K ≤ 2 ^ S * B ^ K) (hBL : 8 * B < 3 ^ L)
    (hsp : ∀ l, 1 ≤ l → l ≤ L → 3 ≤ l * S % K ∧ l * S % K + 3 ≤ K)
    (hT : 2 / 3 * (Real.log 2 + 1 / K) ≤ (T : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3))
    (hsw : ((range K).filter (fun b => b + 1 < K ∧
      h (b * ((S : ZMod K)⁻¹).val % K) ≠ h ((b + 1) * ((S : ZMod K)⁻¹).val % K))).card ≤ Tsw)
    (hnum : 3 ^ n * (n * Tsw) + r * (T * (∑ i ∈ range r, n.choose i * 2 ^ i) +
      3 ^ n * ((∑ i ∈ range r, n.choose i * 2 ^ i) * (n + 1) + 2 * L + n)) < r * (3 ^ n * K)) :
    False := by
  have hK : 0 < K := by omega
  have hK1 : 1 < K := by omega
  have : NeZero K := ⟨by omega⟩
  set u := ((S : ZMod K)⁻¹).val with hudef
  have hu' : S * u % K = 1 % K := by
    have h1 : ((S * u : ℕ) : ZMod K) = ((1 : ℕ) : ZMod K) := by
      push_cast
      rw [hudef, ZMod.natCast_zmod_val]
      exact ZMod.coe_mul_inv_eq_one S hcop
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h1
  set Y : ℕ → ℤ := fun n => (Yn K u x h n : ℤ) with hY
  set F : ℕ → ℤ := fun n => (Fn K u h n : ℤ) with hF
  have hYd : ∀ n, Y (n + K) = 2 * Y n := fun n => by
    simp only [hY]; exact_mod_cast Yn_wrap hK u x h n
  have hFd : ∀ n, F (n + K) = 2 * F n := fun n => by
    simp only [hF]; exact_mod_cast Fn_wrap hK u h n
  have hrec : ∀ r < K, Y (r + S) = 3 * Y r + F r := fun r hr => by
    simp only [hY, hF]; exact_mod_cast rank_rec hK hu' hx hstep hh hhp he hr
  have hF12 : ∀ r < K, F r = 1 ∨ F r = 2 := fun r hr => by
    simp only [hF]
    rw [Fn_lt hr]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hh (idx K u r)) with h0 | h0
    · right; rw [h0]; norm_num
    · left; rw [h0]; norm_num
  have hY0 : 0 < Y 0 := by
    simp only [hY]
    rw [Yn_lt hK]
    have := hodd (idx K u 0)
    have hx0 : 0 < x (idx K u 0) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  have hpos : ∀ r < K, 0 < Y r := fun r hr => by
    simp only [hY]
    rw [Yn_lt hr]
    have := hodd (idx K u r)
    have hx0 : 0 < x (idx K u r) := by omega
    exact_mod_cast Nat.mul_pos (by positivity) hx0
  have hUz : (2 : ℤ) ≤ (U : ℤ) := by exact_mod_cast hU2
  have hUz' : (3 : ℤ) ^ K * (U : ℤ) ^ K < 2 ^ S * ((U : ℤ) - 2) ^ K := by
    have : ((U - 2 : ℕ) : ℤ) = (U : ℤ) - 2 := by omega
    rw [← this]; exact_mod_cast hU
  have hBz : (U : ℤ) ^ K ≤ 2 ^ S * (B : ℤ) ^ K := by exact_mod_cast hB
  obtain ⟨hY0B, hYB⟩ := TwoLevelYBound.y_bound hK (by omega) hS2 hYd hrec hF12 hpos hUz
    (Nat.cast_nonneg B) hUz' hBz
  have h32 : 3 * K ≤ 2 * S := TwoLevelYBound.three_two hUz hUz'
  have hX4 : ∀ i, 4 * x i < 3 ^ L := by
    intro i
    have hr : i * S % K < K := Nat.mod_lt _ hK
    have hyb := hYB _ hr
    simp only [hY] at hyb
    rw [Yn_lt hr, idx_rank hu', per_mod hx] at hyb
    have h1 : x i ≤ 2 ^ (1 - h (i % K)) * x i := Nat.le_mul_of_pos_left _ (by positivity)
    have hyb' : 2 ^ (1 - h (i % K)) * x i < 2 * B := by exact_mod_cast hyb
    omega
  have hDne : ∀ r < K, TwoLevelConvex.D Y r ≠ 0 := fun r hr => by
    simp only [TwoLevelConvex.D, hY]
    have := D_ne (by omega) hu' hodd hinj (h := h) hr
    intro h0
    apply this
    exact_mod_cast (sub_eq_zero.1 h0)
  have hDL : ∀ r < K, |TwoLevelConvex.D Y r| < 3 ^ L := fun r hr => by
    simp only [TwoLevelConvex.D, hY]
    have h1 : ((Yn K u x h (r + 1) : ℕ) : ℤ) < (3 : ℤ) ^ L := by
      exact_mod_cast Y_le hK hX4 (by omega)
    have h2 : ((Yn K u x h r : ℕ) : ℤ) < (3 : ℤ) ^ L := by exact_mod_cast Y_le hK hX4 (by omega)
    have h3 : (0 : ℤ) ≤ (Yn K u x h (r + 1) : ℕ) := Nat.cast_nonneg _
    have h4 : (0 : ℤ) ≤ (Yn K u x h r : ℕ) := Nat.cast_nonneg _
    rw [abs_sub_lt_iff]; constructor <;> linarith
  obtain ⟨hE, hD0, hDb⟩ :=
    TwoLevelOneSign.two_level_convexity hKS hS2 hcop hYd hFd hrec hF12 hY0 hDne hDL hsp
  have hmono : ∀ i j, i ≤ j → j ≤ K → dif Y i ≤ dif Y j := TwoLevelConvex.D_mono hE
  -- switches in rank order
  have hSwle : ((range K).filter (fun b => b + 1 < K ∧ F b ≠ F (b + 1))).card ≤ Tsw := by
    refine le_trans (card_le_card ?_) hsw
    intro b hb
    rw [mem_filter, mem_range] at hb ⊢
    obtain ⟨hbK, hb1, hne⟩ := hb
    refine ⟨hbK, hb1, ?_⟩
    intro hheq
    apply hne
    simp only [hF]
    rw [Fn_lt hbK, Fn_lt hb1]
    simp only [idx]
    rw [hheq]
  have hwin := switch_window (n := n) hr hK (by omega) hS2 hYd hFd hrec hF12 hmono
  have hzc := TwoLevelZeroCount.zero_count (L := L) hK (by omega) hYd hFd hrec hF12
    (fun r hr => hDne r hr) (fun r hr => hDL r hr)
  have hDK : dif Y K = 2 * dif Y 0 := by
    have := dif_dbl hYd 0; rwa [zero_add] at this
  rw [hDK, show 2 * dif Y 0 - dif Y 0 = dif Y 0 by ring] at hwin
  set Q := ∑ i ∈ range r, n.choose i * 2 ^ i with hQ
  have hdiv : (3 : ℤ) ^ n * (dif Y 0 / 3 ^ n) ≤ dif Y 0 := Int.mul_ediv_self_le (by positivity)
  have hzc' : (((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card : ℤ) ≤ 2 * L := by
    exact_mod_cast hzc
  have hSwz : (((range K).filter (fun b => b + 1 < K ∧ F b ≠ F (b + 1))).card : ℤ) ≤ Tsw := by
    exact_mod_cast hSwle
  have hDT : dif Y 0 ≤ T := by
    by_cases hD : dif Y 0 ≤ 0
    · exact le_trans hD (Nat.cast_nonneg T)
    · push Not at hD
      have hl := TwoLevelD0Harm.d0_lam hK hYd hrec hF12 hpos
        (fun j hj => hmono 0 j (Nat.zero_le j) hj.le) hD
      have hpos2 : (0 : ℝ) < 2 / 3 * (Real.log 2 + 1 / K) := by
        have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hTl : (0 : ℝ) < (T : ℝ) * ((S : ℝ) * Real.log 2 - K * Real.log 3) := by linarith
      have hlam : (0 : ℝ) < (S : ℝ) * Real.log 2 - K * Real.log 3 := by
        rcases lt_or_ge 0 ((S : ℝ) * Real.log 2 - K * Real.log 3) with h0 | h0
        · exact h0
        · nlinarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
      have : (dif Y 0 : ℝ) ≤ T := le_of_mul_le_mul_right (by linarith) hlam
      exact_mod_cast this
  have h3n : (0 : ℤ) < 3 ^ n := by positivity
  have hQz : (0 : ℤ) ≤ Q := Nat.cast_nonneg Q
  have hrz : (0 : ℤ) ≤ r := Nat.cast_nonneg r
  have hnz : (0 : ℤ) ≤ n := Nat.cast_nonneg n
  -- multiply the window inequality by 3^n
  have m1 := mul_le_mul_of_nonneg_left hwin h3n.le
  have a1 := mul_le_mul_of_nonneg_left hdiv hQz
  have a2 := mul_le_mul_of_nonneg_left hDT hQz
  have hnum' : (3 : ℤ) ^ n * (n * Tsw) + r * (T * Q + 3 ^ n * (Q * (n + 1) + 2 * L + n)) <
      r * (3 ^ n * K) := by exact_mod_cast hnum
  have b1 : (3 : ℤ) ^ n * (n * (((range K).filter (fun b => b + 1 < K ∧ F b ≠ F (b + 1))).card : ℤ))
      ≤ 3 ^ n * (n * Tsw) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSwz hnz) h3n.le
  have b2 : (Q : ℤ) * (dif Y 0 / 3 ^ n) * 3 ^ n ≤ Q * T := by nlinarith
  have b3 : (3 : ℤ) ^ n * (r * (((range K).filter (fun j => dif Y (j + 1) = dif Y j)).card : ℤ))
      ≤ 3 ^ n * (r * (2 * L)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzc' hrz) h3n.le
  nlinarith

end CollatzConjecture.SwitchDensity
