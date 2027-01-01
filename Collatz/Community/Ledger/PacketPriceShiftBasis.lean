import Collatz.Community.Ledger.PacketPriceLevel
import Collatz.Community.Ledger.PacketPriceGreedy

/-!
# The basis for anton's shifted form (4): germs, limits, weights, counts

Mathematics: anton (n-0cc5c6763d, §3 "A basis with the starting coordinates"), checked by
joshuaalsalihi (n-e761b10615). Lean: lean-184 (plan of lean-183).

Along an ultrafilter `F`, the generators `Y_i U^t` (`gf`) and units `U^t` (`Uf`) are viewed
as germs in `Germ F ℚ` (a `ℚ`-vector space). This file proves the pieces used by the final
Subspace step (`PacketPriceShifted`):
* `exists_lams`: the real sizes `λ(i,t) = λY_i + ∑ t_j λu_j` exist as ultrafilter limits;
* `wt`, `wt_eq`: a weight function on germs, well defined by uniqueness of limits;
* `greedy_hyp`: the hypothesis of `greedy` for the starting coordinates `Y_{i₀} U^t`,
  `t ∈ T₀` (via `level_indep`, hence relative to `SubspaceHyp`);
* `count_le`: an independent family of generators contains at most `N(R)` generators with a
  given `i`, where `N(R) = dim span {U^t : t ∈ [-R,R]^k}`;
* `exists_T0`: an independent set of units with `N(R)` elements;
* `pair_indep`: `1` and `Y_{i₀}` are independent when `Y_{i₀} → ∞`.

No sorry, no axiom, no native_decide.
-/

noncomputable section
open Filter Topology Submodule
open scoped BigOperators

namespace PacketWindow
namespace Price

open Setup

/-- The germ of a generator `Y_i U^t`. -/
def gG (F : Ultrafilter ℕ) {k m : ℕ} (Y : Fin m → ℕ → ℤ) (a b : Fin k → ℕ → ℤ)
    (p : Fin m × (Fin k → ℤ)) : Germ (F : Filter ℕ) ℚ :=
  ((gf Y a b p : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ)

/-- The germ of a unit `U^t`. -/
def uG (F : Ultrafilter ℕ) {k : ℕ} (a b : Fin k → ℕ → ℤ) (t : Fin k → ℤ) :
    Germ (F : Filter ℕ) ℚ :=
  ((Uf a b t : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ)

/-- `N(R) = dim span {U^t : t ∈ [-R,R]^k}`. -/
def Nbox (F : Ultrafilter ℕ) {k : ℕ} (a b : Fin k → ℕ → ℤ) (R : ℕ) : ℕ :=
  Module.finrank ℚ (span ℚ (((box k R).image (uG F a b) : Finset _) : Set (Germ (F : Filter ℕ) ℚ)))

open Classical in
/-- A weight on vectors: the value of `lam` at a chosen preimage in `S`. -/
def wt {P W : Type*} (S : Finset P) (g : P → W) (lam : P → ℝ) (v : W) : ℝ :=
  if h : ∃ p ∈ S, g p = v then lam h.choose else 0

theorem wt_eq {P W : Type*} (S : Finset P) (g : P → W) (lam : P → ℝ)
    (hinj : ∀ p ∈ S, ∀ q ∈ S, g p = g q → lam p = lam q) {p : P} (hp : p ∈ S) :
    wt S g lam (g p) = lam p := by
  have h : ∃ q ∈ S, g q = g p := ⟨p, hp, rfl⟩
  unfold wt; rw [dif_pos h]
  exact hinj _ h.choose_spec.1 _ hp h.choose_spec.2

theorem lam_unique (F : Ultrafilter ℕ) {L : ℕ → ℝ} (f g : ℕ → ℚ)
    (hfg : ((f : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ) = g) {l1 l2 : ℝ}
    (h1 : Tendsto (fun n => Real.log |((f n : ℚ) : ℝ)| / L n) (F : Filter ℕ) (𝓝 l1))
    (h2 : Tendsto (fun n => Real.log |((g n : ℚ) : ℝ)| / L n) (F : Filter ℕ) (𝓝 l2)) :
    l1 = l2 := by
  have : (fun n => Real.log |((f n : ℚ) : ℝ)| / L n) =ᶠ[(F : Filter ℕ)]
      (fun n => Real.log |((g n : ℚ) : ℝ)| / L n) := by
    filter_upwards [Germ.coe_eq.mp hfg] with n hn
    rw [hn]
  exact tendsto_nhds_unique (h1.congr' this) h2

theorem gf_ne {k m : ℕ} (Y : Fin m → ℕ → ℤ) (hY1 : ∀ i n, 1 ≤ Y i n) (a b : Fin k → ℕ → ℤ)
    (p : Fin m × (Fin k → ℤ)) (n : ℕ) : gf Y a b p n ≠ 0 := by
  unfold gf
  refine mul_ne_zero ?_ (Uf_ne _ _ _ _)
  have := hY1 p.1 n
  exact_mod_cast (show Y p.1 n ≠ 0 by omega)

theorem germ_sum' (F : Ultrafilter ℕ) {ι : Type} (s : Finset ι) (c : ι → ℚ) (f : ι → ℕ → ℚ) :
    (∑ i ∈ s, c i • ((f i : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ)) =
      ((fun n => ∑ i ∈ s, c i * f i n : ℕ → ℚ) : Germ (F : Filter ℕ) ℚ) :=
  germ_sum F s c f

/-- **Real sizes.** -/
theorem exists_lams (F : Ultrafilter ℕ) {L : ℕ → ℝ} (hL : Tendsto L (F : Filter ℕ) atTop)
    {k m : ℕ} (a b : Fin k → ℕ → ℤ) (A : ℝ)
    (hab : ∀ᶠ n in (F : Filter ℕ), ∀ j, |(a j n : ℝ)| ≤ A * L n ∧ |(b j n : ℝ)| ≤ A * L n)
    (Y : Fin m → ℕ → ℤ) (hY1 : ∀ i n, 1 ≤ Y i n)
    (hYA : ∀ᶠ n in (F : Filter ℕ), ∀ i, (Y i n : ℝ) ≤ Real.exp (A * L n)) :
    ∃ lY : Fin m → ℝ, ∃ lu : Fin k → ℝ, ∀ p : Fin m × (Fin k → ℤ),
      Tendsto (fun n => Real.log |((gf Y a b p n : ℚ) : ℝ)| / L n) (F : Filter ℕ)
        (𝓝 (lY p.1 + ∑ j, (p.2 j : ℝ) * lu j)) := by
  have hLpos : ∀ᶠ n in (F : Filter ℕ), 0 < L n := hL.eventually (eventually_gt_atTop 0)
  have hY : ∀ i, ∃ l, Tendsto (fun n => Real.log (Y i n : ℝ) / L n) (F : Filter ℕ) (𝓝 l) := by
    intro i
    apply exists_tendsto_of_bdd F _ |A|
    filter_upwards [hYA, hLpos] with n hn hl
    have h1 : (1 : ℝ) ≤ (Y i n : ℝ) := by exact_mod_cast hY1 i n
    have h0 : 0 ≤ Real.log (Y i n : ℝ) := Real.log_nonneg h1
    have h2 : Real.log (Y i n : ℝ) ≤ A * L n := by
      calc Real.log (Y i n : ℝ) ≤ Real.log (Real.exp (A * L n)) :=
            Real.log_le_log (by linarith) (hn i)
        _ = A * L n := Real.log_exp _
    rw [abs_div, abs_of_nonneg h0, abs_of_pos hl, div_le_iff₀ hl]
    nlinarith [le_abs_self A]
  have hu : ∀ j, ∃ l, Tendsto (fun n => ((a j n : ℝ) * Real.log 2 + (b j n : ℝ) * Real.log 3)
      / L n) (F : Filter ℕ) (𝓝 l) := by
    intro j
    apply exists_tendsto_of_bdd F _ (3 * |A|)
    filter_upwards [hab, hLpos] with n hn hl
    obtain ⟨ha, hb⟩ := hn j
    have l2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have l3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have l2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have l3' : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hA : A * L n ≤ |A| * L n := mul_le_mul_of_nonneg_right (le_abs_self A) hl.le
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
    calc |(a j n : ℝ) * Real.log 2 + (b j n : ℝ) * Real.log 3|
        ≤ |(a j n : ℝ)| * Real.log 2 + |(b j n : ℝ)| * Real.log 3 := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg l2', abs_of_nonneg l3']
      _ ≤ (|A| * L n) * 1 + (|A| * L n) * 2 := by
          have h0 : 0 ≤ |A| * L n := by positivity
          apply add_le_add
          · exact mul_le_mul (ha.trans hA) l2 l2' h0
          · exact mul_le_mul (hb.trans hA) l3 l3' h0
      _ = 3 * |A| * L n := by ring
  choose lY hlY using hY
  choose lu hlu using hu
  refine ⟨lY, lu, fun p => ?_⟩
  have hsum := (hlY p.1).add (tendsto_finsetSum (Finset.univ : Finset (Fin k))
    fun j _ => (hlu j).const_mul (p.2 j : ℝ))
  refine hsum.congr' ?_
  filter_upwards with n
  have hY0 : (0 : ℝ) < (Y p.1 n : ℝ) := by
    have := hY1 p.1 n; exact_mod_cast (show 0 < Y p.1 n by omega)
  have : Real.log |((gf Y a b p n : ℚ) : ℝ)| =
      Real.log (Y p.1 n : ℝ) + Real.log |((Uf a b p.2 n : ℚ) : ℝ)| := by
    unfold gf
    rw [Rat.cast_mul, abs_mul, Rat.cast_intCast, abs_of_pos hY0,
      Real.log_mul hY0.ne' (abs_pos.mpr (show ((Uf a b p.2 n : ℚ) : ℝ) ≠ 0 by exact_mod_cast Uf_ne a b p.2 n)).ne']
  rw [this, log_abs_Uf, add_div, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_div_assoc]

theorem finrank_image_eq {V ι : Type*} [AddCommGroup V] [Module ℚ V] (g : ι → V)
    (s : Finset ι) (hs : LinearIndepOn ℚ g (s : Set ι)) :
    Module.finrank ℚ (span ℚ (g '' (s : Set ι))) = s.card := by
  have h := finrank_span_eq_card (R := ℚ) (b := fun x : (s : Set ι) => g x) hs
  rw [← Set.image_eq_range] at h
  rw [h]
  simp

/-- **Greedy hypothesis** for the starting coordinates (via `level_indep`). -/
theorem greedy_hyp (hsub : SubspaceHyp) (F : Ultrafilter ℕ) {L : ℕ → ℝ}
    (hL : Tendsto L (F : Filter ℕ) atTop) {k m : ℕ} (a b : Fin k → ℕ → ℤ) (A : ℝ)
    (hab : ∀ᶠ n in (F : Filter ℕ), ∀ j, |(a j n : ℝ)| ≤ A * L n ∧ |(b j n : ℝ)| ≤ A * L n)
    (Y : Fin m → ℕ → ℤ) (hY1 : ∀ i n, 1 ≤ Y i n) (i0 : Fin m)
    (S : Finset (Fin m × (Fin k → ℤ))) (lam : Fin m × (Fin k → ℤ) → ℝ)
    (hlam : ∀ p, Tendsto (fun n => Real.log |((gf Y a b p n : ℚ) : ℝ)| / L n) (F : Filter ℕ)
      (𝓝 (lam p)))
    (T0 : Finset (Fin k → ℤ)) (hT0S : ∀ t ∈ T0, (i0, t) ∈ S)
    (hT0 : LinearIndepOn ℚ (uG F a b) (T0 : Set (Fin k → ℤ))) (c : ℝ) :
    LinearIndepOn ℚ id (level (wt S (gG F Y a b) lam)
        ((fun t => gG F Y a b (i0, t)) '' (T0 : Set (Fin k → ℤ))) c) ∧
      Disjoint (span ℚ (level (wt S (gG F Y a b) lam)
        ((fun t => gG F Y a b (i0, t)) '' (T0 : Set (Fin k → ℤ))) c))
        (span ℚ (below (wt S (gG F Y a b) lam) ((S.image (gG F Y a b) : Finset _) : Set _) c)) := by
  classical
  set w := wt S (gG F Y a b) lam with hw
  have hinj : ∀ p ∈ S, ∀ q ∈ S, gG F Y a b p = gG F Y a b q → lam p = lam q :=
    fun p _ q _ hpq => lam_unique F _ _ hpq (hlam p) (hlam q)
  have hwe : ∀ p ∈ S, w (gG F Y a b p) = lam p := fun p hp => wt_eq S _ lam hinj hp
  set T := T0.filter (fun t => lam (i0, t) = c) with hT
  have hlev : level w ((fun t => gG F Y a b (i0, t)) '' (T0 : Set (Fin k → ℤ))) c =
      (fun t => gG F Y a b (i0, t)) '' (T : Set (Fin k → ℤ)) := by
    ext v
    simp only [level, Set.mem_image, Set.mem_setOf_eq, hT, Finset.coe_filter]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hwv⟩
      refine ⟨t, ⟨ht, ?_⟩, rfl⟩
      rw [← hwe _ (hT0S t ht)]; exact hwv
    · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, by rw [hwe _ (hT0S t ht)]; exact hc⟩
  set P := S.filter (fun p => lam p < c) with hP
  have hbel : below w ((S.image (gG F Y a b) : Finset _) : Set _) c ⊆
      gG F Y a b '' (P : Set _) := by
    rintro v ⟨hv, hwv⟩
    rw [Finset.coe_image] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    refine ⟨p, ?_, rfl⟩
    simp only [hP, Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨hp, by rw [← hwe p hp]; exact hwv⟩
  have key : ∀ f1 : (Fin k → ℤ) → ℚ, ∀ v ∈ span ℚ (gG F Y a b '' (P : Set _)),
      ∑ t ∈ T, f1 t • gG F Y a b (i0, t) = v → ∀ t ∈ T, f1 t = 0 := by
    intro f1 v hv hsum
    obtain ⟨f2, hf2⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℚ).mp hv
    obtain ⟨gap, hgap, hgapP⟩ : ∃ gap : ℝ, 0 < gap ∧ ∀ p ∈ P, gap ≤ c - lam p := by
      rcases P.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      · obtain ⟨p0, hp0, hmin⟩ := P.exists_min_image (fun p => c - lam p) hne
        refine ⟨c - lam p0, ?_, hmin⟩
        have := (Finset.mem_filter.mp hp0).2; linarith
    have hTind : ∀ cc : (Fin k → ℤ) → ℚ,
        (∀ᶠ n in (F : Filter ℕ), ∑ t ∈ T, cc t * Uf a b t n = 0) → ∀ t ∈ T, cc t = 0 := by
      intro cc hcc
      have hT' : LinearIndepOn ℚ (uG F a b) (T : Set (Fin k → ℤ)) :=
        hT0.mono (by rw [hT, Finset.coe_filter]; exact fun t ht => ht.1)
      refine linearIndepOn_finset_iff.mp hT' cc ?_
      simp only [uG]
      rw [germ_sum, germ_eq_zero_iff]
      exact hcc
    have hlamT : ∀ t ∈ T, ∀ δ > 0, ∀ᶠ n in (F : Filter ℕ),
        Real.exp ((c - δ) * L n) ≤ |(((Y i0 n : ℚ) * Uf a b t n : ℚ) : ℝ)| := by
      intro t ht δ hδ
      have hc : lam (i0, t) = c := (Finset.mem_filter.mp ht).2
      have := bounds_of_tendsto F hL (fun n => ((gf Y a b (i0, t) n : ℚ) : ℝ))
        (fun n => by exact_mod_cast gf_ne Y hY1 a b _ n) c (hc ▸ hlam (i0, t)) δ hδ
      filter_upwards [this] with n hn
      exact hn.1
    have hPb : ∀ p ∈ P, ∀ δ > 0, ∀ᶠ n in (F : Filter ℕ),
        |((gf Y a b p n : ℚ) : ℝ)| ≤ Real.exp ((c - gap + δ) * L n) := by
      intro p hp δ hδ
      have := bounds_of_tendsto F hL (fun n => ((gf Y a b p n : ℚ) : ℝ))
        (fun n => by exact_mod_cast gf_ne Y hY1 a b _ n) (lam p) (hlam p) δ hδ
      filter_upwards [this, hL.eventually (eventually_ge_atTop 0)] with n hn hl
      refine hn.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hl))
      have := hgapP p hp; linarith
    have heq : ∀ᶠ n in (F : Filter ℕ),
        ∑ t ∈ T, f1 t * ((Y i0 n : ℚ) * Uf a b t n) = ∑ p ∈ P, f2 p * gf Y a b p n := by
      rw [← hf2] at hsum
      simp only [gG] at hsum
      rw [germ_sum, germ_sum] at hsum
      filter_upwards [Germ.coe_eq.mp hsum] with n hn
      exact hn
    exact level_indep hsub F hL a b A hab (Y i0) (hY1 i0) T hTind c hlamT P (gf Y a b) gap
      hgap hPb f1 f2 heq
  constructor
  · rw [hlev]
    apply LinearIndepOn.id_image
    rw [linearIndepOn_finset_iff]
    intro f hf
    exact key f 0 (zero_mem _) hf
  · rw [Submodule.disjoint_def]
    intro x hx1 hx2
    rw [hlev] at hx1
    obtain ⟨f1, hf1⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℚ).mp hx1
    have h0 := key f1 x (span_mono hbel hx2) hf1
    rw [← hf1]
    exact Finset.sum_eq_zero fun t ht => by rw [h0 t ht, zero_smul]

/-- **Count**: in an independent family of generators, at most `N(R)` have index `i`. -/
theorem count_le (F : Ultrafilter ℕ) {k m : ℕ} (a b : Fin k → ℕ → ℤ) (Y : Fin m → ℕ → ℤ)
    {ι : Type} [Fintype ι] (v : ι → Germ (F : Filter ℕ) ℚ) (hv : LinearIndependent ℚ v)
    (pre : ι → Fin m × (Fin k → ℤ)) (hpre : ∀ κ, gG F Y a b (pre κ) = v κ) (R : ℕ)
    (hpreR : ∀ κ, (pre κ).2 ∈ box k R) (i : Fin m) :
    (Finset.univ.filter (fun κ => (pre κ).1 = i)).card ≤ Nbox F a b R := by
  classical
  set Bi := Finset.univ.filter (fun κ => (pre κ).1 = i) with hBi
  have hind : LinearIndepOn ℚ (fun κ => uG F a b (pre κ).2) (Bi : Set ι) := by
    rw [linearIndepOn_finset_iff]
    intro f hf
    simp only [uG] at hf
    rw [germ_sum, germ_eq_zero_iff] at hf
    have h2 : ∑ κ ∈ Bi, f κ • v κ = 0 := by
      simp only [← hpre, gG]
      rw [germ_sum, germ_eq_zero_iff]
      filter_upwards [hf] with n hn
      have : ∑ κ ∈ Bi, f κ * gf Y a b (pre κ) n =
          (Y i n : ℚ) * ∑ κ ∈ Bi, f κ * Uf a b (pre κ).2 n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun κ hκ => ?_
        have : (pre κ).1 = i := (Finset.mem_filter.mp hκ).2
        simp only [gf, this]; ring
      rw [this, hn, mul_zero]
    have := linearIndepOn_finset_iff.mp (hv.linearIndepOn (s := (Bi : Set ι))) f h2
    exact this
  rw [← finrank_image_eq _ Bi hind, Nbox]
  apply Submodule.finrank_mono
  apply span_mono
  rintro _ ⟨κ, -, rfl⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  exact ⟨(pre κ).2, hpreR κ, rfl⟩

theorem Nbox_le (F : Ultrafilter ℕ) {k : ℕ} (a b : Fin k → ℕ → ℤ) (R : ℕ) :
    Nbox F a b R ≤ (2 * R + 1) ^ k := by
  unfold Nbox
  refine (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans ?_)
  rw [card_box]

theorem Nbox_mono (F : Ultrafilter ℕ) {k : ℕ} (a b : Fin k → ℕ → ℤ) {R R' : ℕ} (h : R ≤ R') :
    Nbox F a b R ≤ Nbox F a b R' := by
  unfold Nbox
  apply Submodule.finrank_mono
  apply span_mono
  intro x
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  rintro ⟨t, ht, rfl⟩
  exact ⟨t, box_mono h ht, rfl⟩

theorem Nbox_pos (F : Ultrafilter ℕ) {k : ℕ} (a b : Fin k → ℕ → ℤ) (R : ℕ) :
    1 ≤ Nbox F a b R := by
  unfold Nbox
  have h1 : uG F a b 0 = 1 := by
    simp only [uG]
    have : (Uf a b 0 : ℕ → ℚ) = fun _ => 1 := funext fun n => Uf_zero a b n
    rw [this]; rfl
  have hmem : (1 : Germ (F : Filter ℕ) ℚ) ∈ span ℚ
      (((box k R).image (uG F a b) : Finset _) : Set (Germ (F : Filter ℕ) ℚ)) := by
    apply subset_span
    rw [Finset.coe_image]
    exact ⟨0, zero_mem_box k R, h1⟩
  have hne : span ℚ (((box k R).image (uG F a b) : Finset _) : Set (Germ (F : Filter ℕ) ℚ))
      ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hmem
    exact one_ne_zero hmem
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  exact hne (Submodule.finrank_eq_zero.mp h0)

/-- An independent set of units of size `N(R)`. -/
theorem exists_T0 (F : Ultrafilter ℕ) {k : ℕ} (a b : Fin k → ℕ → ℤ) (R : ℕ) :
    ∃ T0 : Finset (Fin k → ℤ), T0 ⊆ box k R ∧
      LinearIndepOn ℚ (uG F a b) (T0 : Set (Fin k → ℤ)) ∧ T0.card = Nbox F a b R := by
  classical
  obtain ⟨b0, hb0, -, hspan, hind⟩ := exists_linearIndepOn_extension (K := ℚ)
    (v := uG F a b) (linearIndepOn_empty ℚ _) (Set.empty_subset ((box k R : Finset _) : Set _))
  have hfin : b0.Finite := (box k R).finite_toSet.subset hb0
  refine ⟨hfin.toFinset, fun t ht => ?_, by simpa using hind, ?_⟩
  · exact hb0 ((Set.Finite.mem_toFinset hfin).mp ht)
  · have hind' : LinearIndepOn ℚ (uG F a b) ((hfin.toFinset : Finset _) : Set (Fin k → ℤ)) := by
      simpa using hind
    rw [← finrank_image_eq _ _ hind', Nbox]
    have : span ℚ (uG F a b '' ((hfin.toFinset : Finset _) : Set (Fin k → ℤ))) =
        span ℚ (((box k R).image (uG F a b) : Finset _) : Set (Germ (F : Filter ℕ) ℚ)) := by
      rw [Set.Finite.coe_toFinset, Finset.coe_image]
      apply le_antisymm
      · exact span_mono (Set.image_mono hb0)
      · exact span_le.mpr hspan
    rw [this]

/-- `1` and `Y_{i₀}` are independent germs when `Y_{i₀} → ∞`. -/
theorem pair_indep (F : Ultrafilter ℕ) {k m : ℕ} (a b : Fin k → ℕ → ℤ) (Y : Fin m → ℕ → ℤ)
    (i0 i1 : Fin m) (hi1 : ∀ n, Y i1 n = 1)
    (hi0 : Tendsto (fun n => Y i0 n) (F : Filter ℕ) atTop) :
    LinearIndependent ℚ ![gG F Y a b (i1, 0), gG F Y a b (i0, 0)] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  simp only [gG] at hst
  rw [← Germ.coe_smul, ← Germ.coe_smul, ← Germ.coe_add, germ_eq_zero_iff] at hst
  have hst' : ∀ᶠ n in (F : Filter ℕ), s + t * (Y i0 n : ℚ) = 0 := by
    filter_upwards [hst] with n hn
    simpa [gf, hi1, Uf_zero] using hn
  have ht : t = 0 := by
    by_contra ht
    have hbig := hi0.eventually (eventually_gt_atTop (⌈|s / t|⌉ + 1))
    obtain ⟨n, h1, h2⟩ := (hst'.and hbig).exists
    have hy : (Y i0 n : ℚ) = -s / t := by field_simp; linarith
    have hc : (|s / t| : ℚ) ≤ ⌈|s / t|⌉ := Int.le_ceil _
    have : ((⌈|s / t|⌉ + 1 : ℤ) : ℚ) < (Y i0 n : ℚ) := by exact_mod_cast h2
    push_cast at this
    rw [hy] at this
    have : -s / t ≤ |s / t| := by rw [neg_div]; exact neg_le_abs _
    linarith
  refine ⟨?_, ht⟩
  subst ht
  obtain ⟨n, hn⟩ := hst'.exists
  simpa using hn

end Price
end PacketWindow

end
