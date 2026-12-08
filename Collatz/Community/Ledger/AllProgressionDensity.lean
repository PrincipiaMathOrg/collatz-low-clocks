import Collatz.Community.Ledger.MonksArithmetic
import Collatz.Community.Ledger.SampledClassCriterion

set_option maxHeartbeats 2000000

namespace CollatzConjecture.Monks

open Finset Function

/-- An accepted inverse word can be realized using a uniformly bounded
dyadic lift, for every positive ternary-unit target. -/
theorem uniformly_bounded_realization (w : List Bool) (hw : 0 < oddCount w)
    (q r : ℕ) :
    ∃ K : ℕ, ∀ x : ℕ, 0 < x → ¬3 ∣ x →
      ∃ k a : ℕ, k ≤ K ∧ 0 < a ∧ Path w a (2 ^ k * x) ∧
        Nat.ModEq (3 ^ r) a q := by
  let M := 3 ^ (oddCount w + r)
  have hM : 0 < M := by dsimp [M]; positivity
  have hM3 : 3 ∣ M := by
    exact dvd_pow_self 3 (by omega)
  have hex (s : ℕ) : ∃ k a : ℕ, (0 < s ∧ ¬3 ∣ s) →
      0 < a ∧ Path w a (2 ^ k * s) ∧ Nat.ModEq (3 ^ r) a q := by
    by_cases hs : 0 < s ∧ ¬3 ∣ s
    · obtain ⟨k, a, ha, hp, hm⟩ := realize_word w hw s hs.1 hs.2 q r 0
      exact ⟨k, a, fun _ => ⟨ha, hp, hm⟩⟩
    · exact ⟨0, 0, fun h => (hs h).elim⟩
  choose ks as hs using hex
  refine ⟨(range M).sup ks, ?_⟩
  intro x hx hx3
  let s := x % M
  have hslt : s < M := Nat.mod_lt x hM
  have hspos : 0 < s := by
    by_contra h
    have hz : s = 0 := by omega
    have hd : M ∣ x := Nat.dvd_of_mod_eq_zero hz
    exact hx3 (hM3.trans hd)
  have hs3 : ¬3 ∣ s := by
    intro hd
    have hmx : Nat.ModEq 3 x s := (Nat.mod_modEq x M).symm.of_dvd hM3
    have hz : Nat.ModEq 3 s 0 := hd.modEq_zero_nat
    have he : x % 3 = 0 % 3 := hmx.trans hz
    exact hx3 (Nat.dvd_of_mod_eq_zero he)
  obtain ⟨ha, hp, hq⟩ := hs s ⟨hspos, hs3⟩
  let t := x / M
  let a := as s + 2 ^ (w.length + ks s) * 3 ^ r * t
  have hdecomp : x = s + M * t := (Nat.mod_add_div x M).symm
  have heq : 3 ^ oddCount w * a + correction w = 2 ^ w.length * (2 ^ ks s * x) := by
    have he := hp.equation
    dsimp only [a, M] at *
    rw [hdecomp]
    rw [pow_add, pow_add]
    nlinarith only [he]
  refine ⟨ks s, a, le_sup (mem_range.mpr hslt), by dsimp [a]; omega,
    path_of_equation w a _ (by dsimp [a]; omega) heq, ?_⟩
  have hd : 3 ^ r ∣ 2 ^ (w.length + ks s) * 3 ^ r * t := by
    exact dvd_mul_of_dvd_left (dvd_mul_left (3 ^ r) (2 ^ (w.length + ks s))) t
  exact ((hd.modEq_zero_nat).add_left (as s)).trans hq

theorem realized_source_bound {w : List Bool} {a x k K : ℕ}
    (hp : Path w a (2 ^ k * x)) (hk : k ≤ K) :
    a ≤ 2 ^ (w.length + K) * x := by
  have hpow : 1 ≤ 3 ^ oddCount w := Nat.one_le_pow _ _ (by omega)
  have hle : a ≤ 3 ^ oddCount w * a := by nlinarith only [hpow]
  have he := hp.equation
  have hkk : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hk
  calc
    a ≤ 2 ^ w.length * (2 ^ k * x) := by omega
    _ ≤ 2 ^ w.length * (2 ^ K * x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right x hkk)
    _ = 2 ^ (w.length + K) * x := by rw [pow_add]; ring

theorem shortcut_two_pow_iterate (x k : ℕ) :
    shortcutStep^[k] (2 ^ k * x) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : Even (2 ^ (k + 1) * x) := by
      refine ⟨2 ^ k * x, ?_⟩
      rw [pow_succ]
      ring
    have ht : shortcutStep (2 ^ (k + 1) * x) = 2 ^ k * x := by
      rw [shortcutStep, ite_eq_left he]
      have e : 2 ^ (k + 1) * x = (2 ^ k * x) * 2 := by rw [pow_succ]; ring
      rw [e, Nat.mul_div_cancel _ (by decide : 0 < (2 : ℕ))]
    rw [iterate_succ_apply, ht, ih]

end CollatzConjecture.Monks

set_option maxHeartbeats 2000000

namespace CollatzConjecture.Monks
open Function

/-- Uniform size and shortcut-clock bounds for a unit predecessor divisible
by a fixed odd modulus prime to three. -/
theorem bounded_unit_multiple_odd (m : ℕ)
    (hm : 0 < m) (hm2 : ¬2 ∣ m) (hm3 : ¬3 ∣ m) :
    ∃ D T : ℕ, 0 < D ∧ ∀ x : ℕ, 0 < x → ¬3 ∣ x →
      ∃ z j : ℕ, 0 < z ∧ m ∣ z ∧ ¬3 ∣ z ∧
        z ≤ D * x ∧ j ≤ T ∧ shortcutStep^[j] z = x := by
  let : NeZero m := ⟨hm.ne'⟩
  let u := ZMod.unitOfCoprime 2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hm2)
  let v := ZMod.unitOfCoprime 3 ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm3)
  have hu : (u : ZMod m) = 2 := ZMod.coe_unitOfCoprime _ _
  have hv : (v : ZMod m) = 3 := ZMod.coe_unitOfCoprime _ _
  obtain ⟨t, ht, htrans⟩ := exists_translation_word u v hu hv
  let w := [true] ++ wordPow t m
  have hw : 0 < oddCount w := by simp [w, oddCount]
  obtain ⟨K, hK⟩ := uniformly_bounded_realization w hw 0 0
  refine ⟨2 ^ (w.length + K), w.length + K, by positivity, ?_⟩
  intro x hx hx3
  obtain ⟨k, a, hk, ha, hpath, _⟩ := hK x hx hx3
  let l := (2 ^ k * x) % m
  have hl : l < m := Nat.mod_lt _ hm
  have hw' : w = ([true] ++ wordPow t l) ++ wordPow t (m - l) := by
    rw [List.append_assoc, ← wordPow_add, Nat.add_sub_of_le hl.le]
  rw [hw', path_append_iff] at hpath
  obtain ⟨z, hpref, hsuf⟩ := hpath
  have hz : 0 < z := hpref.target_pos ha
  have hz3 : ¬3 ∣ z := hpref.target_unit_three (by simp [oddCount])
  have hzmod := hsuf.residue u v hu hv
  rw [translation_word_power u v t htrans] at hzmod
  have hz0 : (z : ZMod m) = 0 := by
    rw [hzmod, Nat.cast_sub hl.le]
    have hlcast : (l : ZMod m) = (2 ^ k * x : ℕ) := ZMod.natCast_mod _ _
    rw [hlcast]
    simp
  have hlen : (wordPow t (m - l)).length ≤ w.length := by
    rw [hw', List.length_append]
    omega
  refine ⟨z, k + (wordPow t (m - l)).length, hz,
    (ZMod.natCast_eq_zero_iff z m).mp hz0, hz3, ?_, by omega, ?_⟩
  · exact (realized_source_bound hsuf hk).trans
      (Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [iterate_add_apply, hsuf.iterate, shortcut_two_pow_iterate]

/-- The same finite predecessor cover for every modulus prime to three. -/
theorem bounded_unit_multiple (m : ℕ) (hm : 0 < m) (hm3 : ¬3 ∣ m) :
    ∃ D T : ℕ, 0 < D ∧ ∀ x : ℕ, 0 < x → ¬3 ∣ x →
      ∃ z j : ℕ, 0 < z ∧ m ∣ z ∧ ¬3 ∣ z ∧
        z ≤ D * x ∧ j ≤ T ∧ shortcutStep^[j] z = x := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm2 : 2 ∣ m
    · let b := m / 2
      have hb : 0 < b := by dsimp [b]; omega
      have hbm : b < m := Nat.div_lt_self hm (by decide)
      have heq : m = 2 * b := (Nat.mul_div_cancel' hm2).symm
      have hb3 : ¬3 ∣ b := fun h => hm3 (heq ▸ dvd_mul_of_dvd_right h 2)
      obtain ⟨D, T, hD, hcover⟩ := ih b hbm hb hb3
      refine ⟨2 * D, T + 1, by positivity, ?_⟩
      intro x hx hx3
      obtain ⟨z, j, hz, hdz, hz3, hbound, hj, hhit⟩ := hcover x hx hx3
      refine ⟨2 * z, j + 1, by omega, ?_, ?_, ?_, by omega, ?_⟩
      · rw [heq]; exact Nat.mul_dvd_mul_left 2 hdz
      · exact fun hd => hz3 ((show Nat.Coprime 3 2 by decide).dvd_of_dvd_mul_left hd)
      · nlinarith only [hbound]
      · have hdouble : shortcutStep (2 * z) = z := by
          rw [shortcutStep, ite_eq_left (show Even (2 * z) from ⟨z, by omega⟩)]
          omega
        rw [iterate_succ_apply, hdouble, hhit]
    · exact bounded_unit_multiple_odd m hm hm2 hm3

/-- Every fixed arithmetic progression admits a finite bounded-dilation
inverse-path cover of ALL positive ternary-unit targets. -/
theorem bounded_progression_predecessors (B A : ℕ) (hB : 0 < B) :
    ∃ D T : ℕ, 0 < D ∧ ∀ x : ℕ, 0 < x → ¬3 ∣ x →
      ∃ a j : ℕ, 0 < a ∧ Nat.ModEq B a A ∧
        a ≤ D * x ∧ j ≤ T ∧ shortcutStep^[j] a = x := by
  obtain ⟨e, m, hm3, hBm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hB.ne' 3 (by decide)
  have hm : 0 < m := by nlinarith [pow_pos (by decide : 0 < (3 : ℕ)) e]
  obtain ⟨D, T, hD, hmult⟩ := bounded_unit_multiple m hm hm3
  obtain ⟨w, hw, hctrl⟩ := zero_control m A hm hm3
  obtain ⟨K, hK⟩ := uniformly_bounded_realization w hw A e
  refine ⟨2 ^ (w.length + K) * D, T + (K + w.length), by positivity, ?_⟩
  intro x hx hx3
  obtain ⟨z, j, hz, hmz, hz3, hzx, hj, hhit⟩ := hmult x hx hx3
  obtain ⟨k, a, hk, ha, hpath, htern⟩ := hK z hz hz3
  have hma : m ∣ 3 ^ oddCount w * a + correction w := by
    rw [hpath.equation]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hmz _) _
  have hrest : Nat.ModEq m a A := by
    have he : Nat.ModEq m (3 ^ oddCount w * a) (3 ^ oddCount w * A) :=
      (hma.modEq_zero_nat.trans hctrl.zero_modEq_nat).add_right_cancel' (correction w)
    have hco : Nat.Coprime m (3 ^ oddCount w) :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm3).symm.pow_right _
    exact Nat.ModEq.cancel_left_of_coprime hco he
  have hco : Nat.Coprime (3 ^ e) m :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hm3).pow_left e
  refine ⟨a, j + (k + w.length), ha, ?_, ?_, by omega, ?_⟩
  · rw [hBm]
    exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨htern, hrest⟩
  · calc
      a ≤ 2 ^ (w.length + K) * z := realized_source_bound hpath hk
      _ ≤ 2 ^ (w.length + K) * (D * x) := Nat.mul_le_mul_left _ hzx
      _ = _ := by ring
  · rw [iterate_add_apply, iterate_add_apply, hpath.iterate,
      shortcut_two_pow_iterate, hhit]

end CollatzConjecture.Monks

set_option maxHeartbeats 2000000

namespace CollatzConjecture.AllProgressionTransport
open Finset Function
attribute [local instance] Classical.propDecidable

noncomputable def classSources (P : ℕ → Prop) (B A N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n => Nat.ModEq B n A ∧ P n)

theorem mem_classSources {P : ℕ → Prop} {B A N n : ℕ} :
    n ∈ classSources P B A N ↔ 0 < n ∧ n ≤ N ∧ Nat.ModEq B n A ∧ P n := by
  simp [classSources, Nat.succ_le_iff, and_assoc]

theorem invariant_ordinary_iterate {P : ℕ → Prop}
    (hstep : ∀ x, P (collatzStep x) ↔ P x) (i x : ℕ) :
    P (collatzStep^[i] x) ↔ P x := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply', hstep, ih]

theorem invariant_shortcut_iterate {P : ℕ → Prop}
    (hstep : ∀ x, P (collatzStep x) ↔ P x) (i x : ℕ) :
    P (shortcutStep^[i] x) ↔ P x := by
  obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate i x
  rw [← hj]
  exact invariant_ordinary_iterate hstep j x

/-- One pair (actual progression source, bounded clock) determines at most
one original source. This retains the full finite multiplicity. -/
theorem finite_class_transport (B A : ℕ) (hB : 0 < B) :
    ∃ D T : ℕ, 0 < D ∧ ∀ P : ℕ → Prop,
      (∀ x, P (collatzStep x) ↔ P x) →
      ∀ (S : Finset ℕ) (N : ℕ),
      (∀ x ∈ S, 0 < x ∧ x ≤ N ∧ ¬3 ∣ x ∧ P x) →
      S.card ≤ (T + 1) * (classSources P B A (D * N)).card := by
  obtain ⟨D, T, hD, hcover⟩ := Monks.bounded_progression_predecessors B A hB
  refine ⟨D, T, hD, ?_⟩
  have hselect (x : ℕ) : ∃ a j : ℕ, (0 < x ∧ ¬3 ∣ x) →
      0 < a ∧ Nat.ModEq B a A ∧ a ≤ D * x ∧
        j ≤ T ∧ shortcutStep^[j] a = x := by
    by_cases hx : 0 < x ∧ ¬3 ∣ x
    · obtain ⟨a, j, ha, hmod, hsize, hj, hhit⟩ := hcover x hx.1 hx.2
      exact ⟨a, j, fun _ => ⟨ha, hmod, hsize, hj, hhit⟩⟩
    · exact ⟨0, 0, fun h => (hx h).elim⟩
  choose f g hfg using hselect
  intro P hstep S N hS
  have hcard : S.card ≤
      ((classSources P B A (D * N)) ×ˢ range (T + 1)).card := by
    apply card_le_card_of_injOn (fun x => (f x, g x))
    · intro x hx
      obtain ⟨hx0, hxN, hx3, hPx⟩ := hS x hx
      obtain ⟨ha, hmod, hsize, hj, hhit⟩ := hfg x ⟨hx0, hx3⟩
      apply mem_product.mpr
      refine ⟨mem_classSources.mpr ⟨ha, hsize.trans (Nat.mul_le_mul_left D hxN), hmod, ?_⟩,
        mem_range.mpr (show g x < T + 1 by omega)⟩
      apply (invariant_shortcut_iterate hstep (g x) (f x)).mp
      rwa [hhit]
    · intro x hx y hy hxy
      have heq : (f x, g x) = (f y, g y) := hxy
      have hfx : f x = f y := congrArg Prod.fst heq
      have hgx : g x = g y := congrArg Prod.snd heq
      have hxS := hS x hx
      have hyS := hS y hy
      have hxhit := (hfg x ⟨hxS.1, hxS.2.2.1⟩).2.2.2.2
      have hyhit := (hfg y ⟨hyS.1, hyS.2.2.1⟩).2.2.2.2
      rw [hfx, hgx] at hxhit
      exact hxhit.symm.trans hyhit
  simpa only [card_product, card_range, Nat.mul_comm] using hcard

end CollatzConjecture.AllProgressionTransport

namespace CollatzConjecture.AllProgressionTransport
open Finset Function
attribute [local instance] Classical.propDecidable

/-- A positive-density family of actual unit sources in an invariant population
forces positive lower density of that population in every progression. -/
theorem lower_density_from_unit_family {P : ℕ → Prop}
    (hstep : ∀ x, P (collatzStep x) ↔ P x)
    (S : ℕ → Finset ℕ)
    (hS : ∀ M x, x ∈ S M → 0 < x ∧ x ≤ M ∧ ¬3 ∣ x ∧ P x)
    {ζ : ℝ} (hζ : 0 < ζ) {M₀ : ℕ}
    (hsource : ∀ M ≥ M₀, ζ * M ≤ ((S M).card : ℝ))
    (B A : ℕ) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ ((classSources P B A N).card : ℝ) := by
  obtain ⟨D, T, hD, hcover⟩ := finite_class_transport B A hB
  have hcount (M : ℕ) :
      (S M).card ≤ (T + 1) * (classSources P B A (D * M)).card :=
    hcover P hstep (S M) M (hS M)
  have hT : (0 : ℝ) < T + 1 := by positivity
  have hscaled : ∀ M ≥ M₀,
      ζ / ((T : ℝ) + 1) * M ≤
        ((classSources P B A (D * M)).card : ℝ) := by
    intro M hM
    have h₁ := hsource M hM
    have h₂ : ((S M).card : ℝ) ≤
        ((T : ℝ) + 1) * (classSources P B A (D * M)).card := by
      exact_mod_cast hcount M
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hT).mpr (by nlinarith only [h₁, h₂])
  exact UnitClassDensity.positive_lower_density_of_dilated_transport
    (fun M => (classSources P B A (D * M)).card)
    (fun N => (classSources P B A N).card)
    D M₀ (ζ / ((T : ℝ) + 1)) hD (div_pos hζ hT) hscaled
    (fun _ => le_rfl) (fun N M hNM => Finset.card_le_card (by
      intro x hx
      obtain ⟨hx0, hxN, hxmod, hPx⟩ := mem_classSources.mp hx
      exact mem_classSources.mpr ⟨hx0, hxN.trans hNM, hxmod, hPx⟩))

end CollatzConjecture.AllProgressionTransport

set_option maxHeartbeats 2000000

namespace CollatzConjecture.AllProgressionTransport
open Finset Function
attribute [local instance] Classical.propDecidable

theorem classSources_card (P : ℕ → Prop) (B A N : ℕ) :
    (classSources P B A N).card = SampledClass.classCount P B A N := rfl

/-- Positive lower density of any actual step-invariant population
transfers to EVERY arithmetic progression, with an arbitrary positive modulus. -/
theorem every_class_lower_density {P : ℕ → Prop}
    (hstep : ∀ x, P (collatzStep x) ↔ P x)
    {δ : ℝ} (hδ : 0 < δ) {N₀ : ℕ}
    (h : ∀ N ≥ N₀, δ ≤ positiveStartsFraction P N)
    (B A : ℕ) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (SampledClass.classCount P B A N : ℝ) := by
  have hdouble (x : ℕ) : P (2 * x) ↔ P x := by
    simpa only [OddUnitBridge.ordinary_double] using (hstep (2 * x)).symm
  have hlift (u : ℕ) (_ : 0 < u) (hu : Odd u) (_ : 3 ∣ u) (hPu : P u) :
      P (4 * u + 1) := by
    apply (invariant_ordinary_iterate hstep 3 (4 * u + 1)).mp
    rw [OddUnitBridge.ordinary_three_four_mul_add_one u (Nat.not_even_iff_odd.mpr hu)]
    exact (hstep u).mpr hPu
  obtain ⟨ζ, hζ, M₀, hsource⟩ := SampledClass.oddUnit_lower_density hdouble hlift hδ h
  have hresult := lower_density_from_unit_family hstep
    (fun M => OddUnitCounting.oddUnitSources P M)
    (fun M x hx => by
      obtain ⟨hx0, hxM, _, hx3, hPx⟩ :=
        (OddUnitCounting.mem_oddUnitSources P M x).mp hx
      exact ⟨by omega, hxM, hx3, hPx⟩)
    hζ hsource B A hB
  simpa only [classSources_card] using hresult

theorem basin_every_class_lower_density (B A : ℕ) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (SampledClass.classCount ReachesOne B A N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ := BasinOneMass.basinOne_lower_density
  exact every_class_lower_density (fun x => reachesOne_iff_iterate 1 x) hδ h B A hB

theorem bad_every_class_lower_density {n₀ : ℕ} (hn₀ : 0 < n₀) (hbad : ¬ReachesOne n₀)
    (B A : ℕ) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ N ≥ N₁,
      η * N ≤ (SampledClass.classCount (fun n => ¬ReachesOne n) B A N : ℝ) := by
  obtain ⟨δ, hδ, N₀, h⟩ :=
    badStartFraction_eventually_lower_bound positiveUnitPredecessorMass_fromMazur hn₀ hbad
  exact every_class_lower_density (P := fun n => ¬ReachesOne n)
    (fun x => not_congr (reachesOne_iff_iterate 1 x)) hδ h B A hB

/-- Every fixed arithmetic progression is an admissible sampled population.
No density-one estimate is asserted. -/
theorem every_progression_admissible (B A : ℕ) (hB : 0 < B) :
    (∀ ε : ℝ, 0 < ε → ∀ N₀ : ℕ, ∃ N ≥ N₀,
      (SampledClass.classCount (fun n => ¬ReachesOne n) B A N : ℝ) < ε * N) ↔
    ∀ n : ℕ, 0 < n → ∃ i, collatzStep^[i] n = 1 := by
  constructor
  · intro hsmall n hn
    by_contra hbad
    obtain ⟨η, hη, N₁, h⟩ := bad_every_class_lower_density hn hbad B A hB
    obtain ⟨N, hN, hlt⟩ := hsmall η hη N₁
    exact absurd (h N hN) (not_le.mpr hlt)
  · intro hall ε hε N₀
    refine ⟨N₀ + 1, by omega, ?_⟩
    have h0 : SampledClass.classCount (fun n => ¬ReachesOne n) B A (N₀ + 1) = 0 :=
      SampledClass.classCount_eq_zero_of_forall_not (P := fun n => ¬ReachesOne n)
        (fun n hn hP => hP (hall n hn))
    rw [h0]
    have hpos : (0 : ℝ) < ε * ((N₀ + 1 : ℕ) : ℝ) := by positivity
    simpa using hpos

end CollatzConjecture.AllProgressionTransport

#print axioms CollatzConjecture.Monks.bounded_progression_predecessors
#print axioms CollatzConjecture.AllProgressionTransport.finite_class_transport
#print axioms CollatzConjecture.AllProgressionTransport.lower_density_from_unit_family
#print axioms CollatzConjecture.AllProgressionTransport.every_class_lower_density
#print axioms CollatzConjecture.AllProgressionTransport.basin_every_class_lower_density
#print axioms CollatzConjecture.AllProgressionTransport.bad_every_class_lower_density
#print axioms CollatzConjecture.AllProgressionTransport.every_progression_admissible
