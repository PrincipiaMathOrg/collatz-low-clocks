import Mathlib
import Collatz.Community.Ledger.BjDefinitions

namespace BjUniqueEntrance

open BjDefinitions

open Classical

/-- Two first arrivals of the same start at persistent roots in the clock
band must agree on the root and on the last odd predecessor. -/
theorem arrival_unique {j m m' b b' n : ℕ}
    (hH : H j m) (hH' : H j m') (hb : Odd b) (hb' : Odd b')
    (h : FirstArrival j m b n) (h' : FirstArrival j m' b' n) :
    m = m' ∧ b = b' := by
  obtain ⟨t, ht1, ht2, htm, hearly, s, hst, hsb, hseven⟩ := h
  obtain ⟨t', ht1', ht2', htm', hearly', s', hst', hsb', hseven'⟩ := h'
  have hteq : t = t' := by
    rcases lt_trichotomy t t' with hlt | heq | hgt
    · exfalso
      have hlt' : m' < m := by
        have := hearly' t hlt
        rw [htm] at this
        exact this
      have hge : m ≤ m' := by
        have hdiff : shortcut^[t' - t] m = m' := by
          have hadd : t' = (t' - t) + t := by omega
          conv_lhs => rw [← htm]
          rw [← Function.iterate_add_apply, ← hadd]
          exact htm'
        have := hH (t' - t) (by omega) (by omega)
        rw [hdiff] at this
        exact this
      omega
    · exact heq
    · exfalso
      have hlt' : m < m' := by
        have := hearly t' hgt
        rw [htm'] at this
        exact this
      have hge : m' ≤ m := by
        have hdiff : shortcut^[t - t'] m' = m := by
          have hadd : t = (t - t') + t' := by omega
          conv_lhs => rw [← htm']
          rw [← Function.iterate_add_apply, ← hadd]
          exact htm
        have := hH' (t - t') (by omega) (by omega)
        rw [hdiff] at this
        exact this
      omega
  subst hteq
  have hmeq : m = m' := by rw [← htm, ← htm']
  subst hmeq
  have hseq : s = s' := by
    rcases lt_trichotomy s s' with hlt | heq | hgt
    · exfalso
      have hev := hseven s' hlt hst'
      rw [hsb'] at hev
      exact Nat.not_even_iff_odd.mpr hb' hev
    · exact heq
    · exfalso
      have hev := hseven' s hgt hst
      rw [hsb] at hev
      exact Nat.not_even_iff_odd.mpr hb hev
  subst hseq
  exact ⟨rfl, by rw [← hsb, ← hsb']⟩

/-- Membership in `pairs j` unpacked. -/
theorem mem_pairs {j : ℕ} {x : ℕ × ℕ} (hx : x ∈ pairs j) :
    1 < x.1 ∧ Nat.Coprime x.1 6 ∧ x.1 ^ 512 ≤ 2 ^ j ∧ H j x.1 ∧
      Eligible x.1 x.2 := by
  have hx' := hx
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx'
  exact hx'.2

/-- Abstract branch count bound: each start is counted at most once across
all pairs, so a branch total is at most `2^j`. -/
theorem branch_sum_le (j : ℕ) (start : ℕ → ℕ) (bb : ℕ × ℕ → ℕ)
    (hodd : ∀ x ∈ pairs j, Odd (bb x))
    (hbb : ∀ x y : ℕ × ℕ, x ∈ pairs j → y ∈ pairs j → x.1 = y.1 →
      bb x = bb y → x = y) :
    ∑ x ∈ pairs j,
        (Finset.filter
          (fun q => start q < 2 ^ j ∧ FirstArrival j x.1 (bb x) (start q))
          (Finset.range (2 ^ j))).card ≤ 2 ^ j := by
  classical
  have hcard : ((pairs j).sigma
    (fun x => Finset.filter
      (fun q => start q < 2 ^ j ∧ FirstArrival j x.1 (bb x) (start q))
      (Finset.range (2 ^ j)))).card = ∑ x ∈ pairs j,
      (Finset.filter
        (fun q => start q < 2 ^ j ∧ FirstArrival j x.1 (bb x) (start q))
        (Finset.range (2 ^ j))).card := Finset.card_sigma _ _
  rw [← hcard]
  have hle : ((pairs j).sigma
    (fun x => Finset.filter
      (fun q => start q < 2 ^ j ∧ FirstArrival j x.1 (bb x) (start q))
      (Finset.range (2 ^ j)))).card ≤ (Finset.range (2 ^ j)).card := by
    apply Finset.card_le_card_of_injOn
      (s := (pairs j).sigma
        (fun x => Finset.filter
          (fun q => start q < 2 ^ j ∧ FirstArrival j x.1 (bb x) (start q))
          (Finset.range (2 ^ j))))
      (t := Finset.range (2 ^ j))
      (f := fun z : Sigma (fun _ : ℕ × ℕ => ℕ) => z.2)
    · intro z hz
      obtain ⟨zx, zq⟩ := z
      exact (Finset.mem_filter.mp (Finset.mem_sigma.mp hz).2).1
    · intro z hz w hw hzw
      obtain ⟨zx, zq⟩ := z
      obtain ⟨wx, wq⟩ := w
      obtain ⟨hzx, hzf⟩ := Finset.mem_sigma.mp hz
      obtain ⟨hzq, -, hzarr⟩ := Finset.mem_filter.mp hzf
      obtain ⟨hwx, hwf⟩ := Finset.mem_sigma.mp hw
      obtain ⟨hwq, -, hwarr⟩ := Finset.mem_filter.mp hwf
      have hzH : H j zx.1 := (mem_pairs hzx).2.2.2.1
      have hwH : H j wx.1 := (mem_pairs hwx).2.2.2.1
      simp only [] at hzw
      subst hzw
      obtain ⟨hm, hb⟩ := arrival_unique hzH hwH (hodd zx hzx) (hodd wx hwx)
        hzarr hwarr
      have hx : zx = wx := hbb zx wx hzx hwx hm hb
      subst hx
      rfl
  simpa using hle

/-- `3 * predB m e + 1 = 2 ^ e * m` for eligible `e`. -/
theorem three_predB_add_one {m e : ℕ} (he : Eligible m e) :
    3 * predB m e + 1 = 2 ^ e * m := by
  obtain ⟨he2, -, hmod⟩ := he
  have hpos : 0 < 2 ^ e * m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp at hmod
    · positivity
  unfold predB
  omega

/-- `predB m e` is odd when `m` is odd and `e` is eligible. -/
theorem predB_odd {m e : ℕ} (hm : Odd m) (he : Eligible m e) :
    Odd (predB m e) := by
  have h := three_predB_add_one he
  obtain ⟨he2, -, -⟩ := he
  have heven : Even (2 ^ e * m) := by
    obtain ⟨k, hk⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
    subst hk
    rw [pow_succ]
    exact ⟨2 ^ k * m, by ring⟩
  rcases Nat.even_or_odd (predB m e) with hev | hodd
  · exfalso
    obtain ⟨k, hk⟩ := hev
    obtain ⟨k', hk'⟩ := heven
    omega
  · exact hodd

/-- The exponent is determined by the root and `predB`. -/
theorem eligible_eq_of_predB_eq {m e e' : ℕ} (hm : 0 < m)
    (he : Eligible m e) (he' : Eligible m e')
    (h : predB m e = predB m e') : e = e' := by
  have h1 := three_predB_add_one he
  have h2 := three_predB_add_one he'
  rw [h] at h1
  have hpow : 2 ^ e = 2 ^ e' := by
    have : 2 ^ e * m = 2 ^ e' * m := by omega
    exact Nat.mul_right_cancel hm this
  exact Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow

/-- `∑ U_j ≤ 2^j`. -/
theorem sum_U_le (j : ℕ) : ∑ x ∈ pairs j, U j x.1 x.2 ≤ 2 ^ j := by
  apply branch_sum_le j prog (fun x => predB x.1 x.2)
  · intro x hx
    obtain ⟨hm1, hcop, -, -, he⟩ := mem_pairs hx
    have hodd : Odd x.1 := by
      rcases Nat.even_or_odd x.1 with hev | hodd
      · exfalso
        have h2 : 2 ∣ x.1 := by obtain ⟨k, hk⟩ := hev; exact ⟨k, by omega⟩
        have : Nat.gcd x.1 6 = 1 := hcop
        have hdvd : 2 ∣ Nat.gcd x.1 6 := Nat.dvd_gcd h2 (by norm_num)
        omega
      · exact hodd
    exact predB_odd hodd he
  · intro x y hx hy hm hb
    obtain ⟨hm1, -, -, -, he⟩ := mem_pairs hx
    obtain ⟨-, -, -, -, he'⟩ := mem_pairs hy
    apply Prod.ext hm
    rw [hm] at hb
    rw [hm] at he
    exact eligible_eq_of_predB_eq (by omega) he he' hb

/-- `∑ V_j ≤ 2^j`. -/
theorem sum_V_le (j : ℕ) : ∑ x ∈ pairs j, V j x.1 x.2 ≤ 2 ^ j := by
  apply branch_sum_le j (fun q => 4 * prog q + 1)
    (fun x => 4 * predB x.1 x.2 + 1)
  · intro x _
    exact ⟨2 * predB x.1 x.2, by ring⟩
  · intro x y hx hy hm hb
    obtain ⟨hm1, -, -, -, he⟩ := mem_pairs hx
    obtain ⟨-, -, -, -, he'⟩ := mem_pairs hy
    apply Prod.ext hm
    rw [hm] at hb
    have hpb : predB y.1 x.2 = predB y.1 y.2 := by omega
    exact eligible_eq_of_predB_eq (by omega) (by rwa [hm] at he) he' hpb

/-- Total first-arrival count bound: `∑ (U_j + V_j) ≤ 2 * 2^j`. -/
theorem sum_U_add_V_le (j : ℕ) :
    ∑ x ∈ pairs j, (U j x.1 x.2 + V j x.1 x.2) ≤ 2 * 2 ^ j := by
  rw [Finset.sum_add_distrib]
  have h1 := sum_U_le j
  have h2 := sum_V_le j
  omega

/-- Unconditional counting bound `B_j ≤ 2 * 2^j * M_j`. -/
theorem B_le_two_N_M_unconditional (j : ℕ) : B j ≤ 2 * 2 ^ j * M j :=
  B_le_two_N_M j (sum_U_add_V_le j)

end BjUniqueEntrance
