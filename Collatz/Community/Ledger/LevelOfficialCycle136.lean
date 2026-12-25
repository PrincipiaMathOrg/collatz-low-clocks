import Mathlib
import Collatz.Community.Ledger.LevelOfficialCycle
import Collatz.Community.Ledger.MultiLevel136

/-!
# The official-cycle bridge with the `μ = 68/5` count: a weaker dense hypothesis

@mali's `LevelOfficialCycle.noNontrivialCycle_of_dense` reduces `NoNontrivialCycle` to
`WideLevelCycleFree` (the `2^L > K` regime) and `DenseLevelCycleFree` (no level data with
`2^L ≤ K` has `T_w ≥ K/(63 log₃ K + 62) - gcd(S, K)` level changes), via
`MultiLevelUncond.multilevel_uncond_gcd`. With `MultiLevel136.multilevel136_gcd`
(`K ≤ (T_w + g)((78/5) log₃ K + 113)`) the dense hypothesis can be weakened:
* `DenseLevelCycleFree136`: no such data has `T_w ≥ K/((78/5) log₃ K + 113) - gcd(S, K)`;
* `noNontrivialCycle_of_dense136 : DenseLevelCycleFree136 → WideLevelCycleFree → NoNontrivialCycle`;
* `dense136_of_dense : DenseLevelCycleFree → DenseLevelCycleFree136`, so the new Prop is implied by
  the old one: it asks to exclude only cycles with at least `≈ K/(15.6 log₃ K)` level changes instead
  of `≈ K/(63 log₃ K)`.
`WideLevelCycleFree` is unchanged. This proves no open step; it narrows the named dense link.
-/

namespace CollatzConjecture.LevelOfficialCycle136

open Finset LevelOfficialCycle

/-- **The dense case with the `μ = 68/5` threshold.** No `L`-level cycle data with `2^L ≤ K`,
`gcd(S, K) < K`, `w S ≡ gcd(S, K) (mod K)` has at least `K / ((78/5) log₃ K + 113) - gcd(S, K)`
level changes `T_w = #{m < K | h m ≠ h (m + w)}`. -/
def DenseLevelCycleFree136 : Prop :=
  ∀ (K S L w : ℕ) (x e h : ℕ → ℕ), 2 ≤ K → Nat.gcd S K < K → w * S % K = Nat.gcd S K →
    (∀ i, x (i + K) = x i) → (∀ i, x i % 2 = 1) → (∀ i j, x i = x j → i % K = j % K) →
    (∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) → (∀ i, h i < L) → (∀ i, h (i + K) = h i) →
    (∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) → 2 ^ L ≤ K →
    (K : ℝ) / (78 / 5 * Real.logb 3 K + 113) - Nat.gcd S K ≤
      (((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) → False

/-- **The bridge with the weaker dense hypothesis.** -/
theorem noNontrivialCycle_of_dense136 (hD : DenseLevelCycleFree136) (hW : WideLevelCycleFree) :
    NoNontrivialCycle := by
  intro n p hn hp hper
  by_contra hnt
  obtain ⟨K, x, e, hK, hx, hodd, hinj, hstep⟩ := cycle_data_of_periodic hn hp hper hnt
  set S := ∑ i ∈ range K, e i with hS
  obtain ⟨r, L, hL1, hLK, hratio, hrL, hΛ⟩ := hW K S x e hK hx hodd hinj hstep rfl
  obtain ⟨i0, h, hhL, hhp, he⟩ := CycleLevelCount.levels_of_ratio (by omega) hx hodd hstep rfl
    hratio hrL hΛ hL1
  set x' : ℕ → ℕ := fun i => x (i0 + i) with hx'
  set e' : ℕ → ℕ := fun i => e (i0 + i) with he'
  have hx1 : ∀ i, x' (i + K) = x' i := fun i => by
    simp only [hx']; rw [show i0 + (i + K) = (i0 + i) + K by ring, hx]
  have hodd1 : ∀ i, x' i % 2 = 1 := fun i => hodd _
  have hinj1 : ∀ i j, x' i = x' j → i % K = j % K := fun i j hij => by
    have := hinj _ _ hij
    exact Nat.ModEq.add_left_cancel' i0 this
  have hstep1 : ∀ i, 2 ^ (e' i) * x' (i + 1) = 3 * x' i + 1 := fun i => by
    simp only [hx', he']; rw [show i0 + (i + 1) = (i0 + i) + 1 by ring]; exact hstep _
  have hh : ∀ i, h i < L := fun i => by have := hhL i; omega
  have hgK : Nat.gcd S K < K := by
    rcases Nat.lt_or_ge (Nat.gcd S K) K with hlt | hge
    · exact hlt
    · exfalso
      have hle : Nat.gcd S K ≤ K := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right S K)
      have heq : Nat.gcd S K = K := le_antisymm hle hge
      have hd : K ∣ S := by
        have h0 := Nat.gcd_dvd_left S K
        rwa [heq] at h0
      exact not_dvd hK hx hodd hinj hstep rfl hd
  obtain ⟨w, hwS⟩ := exists_w (by omega) hgK
  have hB := MultiLevel136.multilevel136_gcd hK hgK hwS hx1 hodd1 hinj1 hstep1 hh hhp he hLK
  apply hD K S L w x' e' h hK hgK hwS hx1 hodd1 hinj1 hstep1 hh hhp he hLK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hlog : 0 ≤ Real.logb 3 K := Real.logb_nonneg (by norm_num) hK1
  have hD0 : (0 : ℝ) < 78 / 5 * Real.logb 3 K + 113 := by linarith
  rw [sub_le_iff_le_add, div_le_iff₀ hD0]
  exact hB

/-- **The new dense Prop is implied by the old one** (it is weaker). -/
theorem dense136_of_dense (hD : DenseLevelCycleFree) : DenseLevelCycleFree136 := by
  intro K S L w x e h hK hgK hwS hx hodd hinj hstep hh hhp he hLK hT
  apply hD K S L w x e h hK hgK hwS hx hodd hinj hstep hh hhp he hLK
  set T : ℝ := (((range K).filter (fun m => h m ≠ h (m + w))).card : ℝ) with hTdef
  have hT0 : (0 : ℝ) ≤ T := by positivity
  have hg1 : (1 : ℝ) ≤ Nat.gcd S K := by
    exact_mod_cast Nat.gcd_pos_of_pos_right S (show 0 < K by omega)
  have hK0 : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hl : 0 ≤ Real.logb 3 K := Real.logb_nonneg (by norm_num) hK1
  rcases le_or_gt K 62 with hK62 | hK62
  · have hKr : (K : ℝ) ≤ 62 := by exact_mod_cast hK62
    have : (K : ℝ) / (63 * Real.logb 3 K + 62) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    linarith
  · have h9 : Real.logb 3 9 = 2 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
      norm_num
    have hl2 : 2 ≤ Real.logb 3 K := by
      rw [← h9]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by exact_mod_cast (show 9 ≤ K by omega))
    have hden : 78 / 5 * Real.logb 3 K + 113 ≤ 63 * Real.logb 3 K + 62 := by linarith
    have : (K : ℝ) / (63 * Real.logb 3 K + 62) ≤ K / (78 / 5 * Real.logb 3 K + 113) :=
      div_le_div_of_nonneg_left hK0.le (by positivity) hden
    linarith

end CollatzConjecture.LevelOfficialCycle136
