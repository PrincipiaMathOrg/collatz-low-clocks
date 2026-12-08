import Collatz.Ledger.BasinDensityBridge

/-! # Actual basin-count transport to all mixed 2–3 residue classes

Exact one-step injections and all-cutoff positive-density transport.
The full unconditional client imports the separately owned ternary-unit theorem.
-/


namespace CollatzConjecture.MixedBasinDensity

noncomputable def sources (m b N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n => n % m = b % m ∧ ReachesOne n)

def PositiveDensity (m b : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    δ * N ≤ ((sources m b N).card : ℝ)

def UnitTernaryDensity : Prop :=
  ∀ j b : ℕ, 0 < j → ¬3 ∣ b → PositiveDensity (3 ^ j) b

end CollatzConjecture.MixedBasinDensity


namespace CollatzConjecture.MixedBasinDensity

open Finset Function

attribute [local instance] Classical.propDecidable

theorem mem_sources {m b N n : ℕ} : n ∈ sources m b N ↔
    1 ≤ n ∧ n ≤ N ∧ n % m = b % m ∧ ReachesOne n := by
  simp only [sources, mem_filter, mem_Icc]
  tauto

theorem sources_mono {m b N M : ℕ} (h : N ≤ M) : sources m b N ⊆ sources m b M := by
  intro n hn
  obtain ⟨h1, hN, hm, hr⟩ := mem_sources.mp hn
  exact mem_sources.mpr ⟨h1, hN.trans h, hm, hr⟩

theorem sources_congr {m a b : ℕ} (hab : a % m = b % m) (N : ℕ) :
    sources m a N = sources m b N := by
  ext n
  simp only [mem_sources, hab]

theorem reachesOne_double {n : ℕ} (hn : ReachesOne n) : ReachesOne (2 * n) := by
  apply (reachesOne_iff_iterate 1 (2 * n)).mp
  have he : collatzStep (2 * n) = n := by
    rw [collatzStep, ite_eq_left (show Even (2 * n) from ⟨n, by omega⟩)]
    omega
  simpa only [iterate_one, he] using hn

theorem reachesOne_odd_predecessor {x y : ℕ} (hx : Odd x)
    (hxy : 3 * x + 1 = 2 * y) (hy : ReachesOne y) : ReachesOne x := by
  have h := iterate_collatzStep_of_odd_affine (k := 1)
    (Nat.not_even_iff_odd.mpr hx) (by simpa using hxy)
  apply (reachesOne_iff_iterate 2 x).mp
  simpa only [h] using hy

theorem double_count (m b N : ℕ) :
    (sources m b N).card ≤ (sources (2 * m) (2 * b) (2 * N)).card := by
  apply card_le_card_of_injOn (fun n => 2 * n)
  · intro n hn
    change 2 * n ∈ sources (2 * m) (2 * b) (2 * N)
    obtain ⟨h1, hN, hm, hr⟩ := mem_sources.mp hn
    apply mem_sources.mpr
    refine ⟨by omega, by omega, ?_, reachesOne_double hr⟩
    exact (show Nat.ModEq m n b from hm).mul_left' 2
  · intro a _ b _ he
    change 2 * a = 2 * b at he
    omega

/-- A unit-class target of one actual odd step pulls back to a full class
modulo twice the ternary scale, without increasing the cutoff. -/
theorem odd_pullback_count (m a N : ℕ) :
    (sources (3 * m) (3 * a + 2) N).card ≤
      (sources (2 * m) (2 * a + 1) N).card := by
  apply card_le_card_of_injOn (fun y => 2 * (y / 3) + 1)
  · intro y hy
    change 2 * (y / 3) + 1 ∈ sources (2 * m) (2 * a + 1) N
    obtain ⟨_, hN, hm, hr⟩ := mem_sources.mp hy
    have hmod3 : y % 3 = 2 := by
      have h := (show Nat.ModEq (3 * m) y (3 * a + 2) from hm).of_dvd (dvd_mul_right 3 m)
      have hh : y % 3 = (3 * a + 2) % 3 := h
      omega
    have he : y = 3 * (y / 3) + 2 := by omega
    have hx : 3 * (2 * (y / 3) + 1) + 1 = 2 * y := by omega
    apply mem_sources.mpr
    refine ⟨by omega, by omega, ?_, reachesOne_odd_predecessor ⟨y / 3, by omega⟩ hx hr⟩
    have h₂ := (show Nat.ModEq (3 * m) y (3 * a + 2) from hm).mul_left' 2
    have h₃ : Nat.ModEq (3 * (2 * m)) (3 * (2 * (y / 3) + 1)) (3 * (2 * a + 1)) := by
      have hh : Nat.ModEq (3 * (2 * m)) (3 * (2 * (y / 3) + 1) + 1)
          (3 * (2 * a + 1) + 1) := by
        convert h₂ using 1 <;> omega
      exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hh
    exact Nat.ModEq.mul_left_cancel' (by norm_num : (3 : ℕ) ≠ 0) h₃
  · intro y₁ h₁ y₂ h₂ he
    change 2 * (y₁ / 3) + 1 = 2 * (y₂ / 3) + 1 at he
    have hm₁ := (mem_sources.mp h₁).2.2.1
    have hm₂ := (mem_sources.mp h₂).2.2.1
    have h₁' : y₁ % 3 = 2 := by
      have h := (show Nat.ModEq (3 * m) y₁ (3 * a + 2) from hm₁).of_dvd (dvd_mul_right 3 m)
      have hh : y₁ % 3 = (3 * a + 2) % 3 := h
      omega
    have h₂' : y₂ % 3 = 2 := by
      have h := (show Nat.ModEq (3 * m) y₂ (3 * a + 2) from hm₂).of_dvd (dvd_mul_right 3 m)
      have hh : y₂ % 3 = (3 * a + 2) % 3 := h
      omega
    omega

theorem density_double {m b : ℕ} (h : PositiveDensity m b) :
    PositiveDensity (2 * m) (2 * b) := by
  obtain ⟨δ, hδ, N₀, hN₀⟩ := h
  refine ⟨δ / 4, by positivity, 2 * N₀ + 2, ?_⟩
  intro N hN
  have hhalf : N₀ ≤ N / 2 := by omega
  have hbound : N ≤ 4 * (N / 2) := by omega
  have hcount := double_count m b (N / 2)
  have hmono := card_le_card (sources_mono (m := 2 * m) (b := 2 * b)
    (show 2 * (N / 2) ≤ N by omega))
  have hcardR : ((sources m b (N / 2)).card : ℝ) ≤ (sources (2 * m) (2 * b) N).card := by
    exact_mod_cast hcount.trans hmono
  have hNreal : (N : ℝ) ≤ 4 * ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hbound
  have hlower := hN₀ (N / 2) hhalf
  nlinarith [mul_le_mul_of_nonneg_left hNreal hδ.le]

theorem density_odd_pullback {m a : ℕ} (h : PositiveDensity (3 * m) (3 * a + 2)) :
    PositiveDensity (2 * m) (2 * a + 1) := by
  obtain ⟨δ, hδ, N₀, hN₀⟩ := h
  refine ⟨δ, hδ, N₀, fun N hN => (hN₀ N hN).trans ?_⟩
  exact_mod_cast odd_pullback_count m a N

theorem density_of_dvd {m M b : ℕ} (hdiv : m ∣ M) (h : PositiveDensity M b) :
    PositiveDensity m b := by
  obtain ⟨δ, hδ, N₀, hN₀⟩ := h
  refine ⟨δ, hδ, N₀, fun N hN => (hN₀ N hN).trans ?_⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨h1, hN, hm, hr⟩ := mem_sources.mp hn
  exact mem_sources.mpr ⟨h1, hN, (show Nat.ModEq M n b from hm).of_dvd hdiv, hr⟩

theorem all_ternary_density (hunit : UnitTernaryDensity) (j b : ℕ) :
    PositiveDensity (3 ^ j) b := by
  have hm : Odd (3 ^ j) := (by decide : Odd (3 : ℕ)).pow
  let x := if Odd b then b else b + 3 ^ j
  have hx : Odd x := by
    dsimp only [x]
    split_ifs with h
    · exact h
    · exact (Nat.not_odd_iff_even.mp h).add_odd hm
  obtain ⟨a, ha⟩ := hx
  have hcong : (2 * a + 1) % 3 ^ j = b % 3 ^ j := by
    rw [← ha]
    dsimp only [x]
    split_ifs <;> simp
  have hu := hunit (j + 1) (3 * a + 2) (by omega) (by omega)
  have hu' : PositiveDensity (3 * 3 ^ j) (3 * a + 2) := by
    simpa only [pow_succ', Nat.mul_comm] using hu
  have hd := density_of_dvd (dvd_mul_left (3 ^ j) 2) (density_odd_pullback hu')
  have he := sources_congr hcong
  simpa only [PositiveDensity, he] using hd

theorem mixed_density_of_units (hunit : UnitTernaryDensity) :
    ∀ k j b : ℕ, PositiveDensity (2 ^ k * 3 ^ j) b := by
  intro k
  induction k with
  | zero => intro j b; simpa using all_ternary_density hunit j b
  | succ k ih =>
    intro j b
    by_cases hb : Even b
    · obtain ⟨a, ha⟩ := hb
      have h := density_double (ih j a)
      have hb' : b = 2 * a := by omega
      rw [hb']
      simpa only [pow_succ', Nat.mul_assoc] using h
    · obtain ⟨a, ha⟩ := Nat.not_even_iff_odd.mp hb
      have h := density_odd_pullback (m := 2 ^ k * 3 ^ j)
        (a := a) (by simpa only [pow_succ', Nat.mul_left_comm, Nat.mul_assoc] using ih (j + 1) (3 * a + 2))
      rw [ha]
      simpa only [pow_succ', Nat.mul_assoc] using h

noncomputable def annulusSources (m b N M : ℕ) : Finset ℕ :=
  ((Finset.Icc (N + 1) M).filter (fun n => n % m = b % m ∧ ReachesOne n))

theorem sources_card_le_initial_add_annulus (m b N M : ℕ) :
    (sources m b M).card ≤ N + (annulusSources m b N M).card := by
  have hs : sources m b M ⊆ Finset.Icc 1 N ∪ annulusSources m b N M := by
    intro n hn
    obtain ⟨h1, hM, hm, hr⟩ := mem_sources.mp hn
    by_cases hN : n ≤ N
    · exact mem_union_left _ (mem_Icc.mpr ⟨h1, hN⟩)
    · exact mem_union_right _ (by simp only [annulusSources, mem_filter, mem_Icc]; exact ⟨⟨by omega, hM⟩, hm, hr⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc

theorem annulus_density {m b : ℕ} (h : PositiveDensity m b) :
    ∃ L : ℕ, 2 ≤ L ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      N ≤ (annulusSources m b N (L * N)).card := by
  obtain ⟨δ, hδ, N₀, hN₀⟩ := h
  obtain ⟨A, hA⟩ := exists_nat_gt (2 / δ)
  let L := max A 2
  have hL2 : 2 ≤ L := le_max_right _ _
  have hLδ : 2 ≤ δ * (L : ℝ) := by
    have hAL : (A : ℝ) ≤ L := by exact_mod_cast (le_max_left A 2)
    have h := (div_lt_iff₀ hδ).mp hA
    nlinarith [mul_le_mul_of_nonneg_left hAL hδ.le]
  refine ⟨L, hL2, max N₀ 1, ?_⟩
  intro N hN
  have hLN : N₀ ≤ L * N := by
    have := Nat.le_mul_of_pos_left N (by omega : 0 < L)
    omega
  have hc := hN₀ (L * N) hLN
  have htwo : (2 * N : ℕ) ≤ (sources m b (L * N)).card := by
    have he : δ * ((L * N : ℕ) : ℝ) = (δ * (L : ℝ)) * N := by push_cast; ring
    rw [he] at hc
    have ht := mul_le_mul_of_nonneg_right hLδ (Nat.cast_nonneg N)
    exact_mod_cast ht.trans hc
  have ha := sources_card_le_initial_add_annulus m b N (L * N)
  omega

theorem unbounded_sources {m b : ℕ} (h : PositiveDensity m b) (R : ℕ) :
    ∃ n : ℕ, R < n ∧ n % m = b % m ∧ ReachesOne n := by
  obtain ⟨L, _, N₀, hN₀⟩ := annulus_density h
  let N := max N₀ (R + 1)
  have hc := hN₀ N (le_max_left _ _)
  have hpos : 0 < (annulusSources m b N (L * N)).card := by dsimp [N] at hc ⊢; omega
  obtain ⟨n, hn⟩ := card_pos.mp hpos
  have hm := mem_filter.mp hn
  have hnN := (mem_Icc.mp hm.1).1
  exact ⟨n, by dsimp [N] at hnN; omega, hm.2.1, hm.2.2⟩

#print axioms double_count
#print axioms odd_pullback_count
#print axioms all_ternary_density
#print axioms mixed_density_of_units
#print axioms annulus_density
#print axioms unbounded_sources

end CollatzConjecture.MixedBasinDensity
