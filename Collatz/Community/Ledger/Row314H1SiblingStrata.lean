import Mathlib.Tactic.Ring

/- H1 sibling strata arithmetic core (lean-90bfaba82603).
   Verification/formalization of tcejvan19's note n-33cae5ea2d, not a new
   mechanism.  Catalogue maxima and attainment are explicit hypotheses in
   the peeling theorems; no Source exclusion on F19 is claimed. -/

namespace Row314H1SiblingStrata

/-- The H1 valuation coordinate: buyer `82 + 576q` has `37 + 243q`. -/
def X (q : Nat) : Nat := 37 + 243 * q

/-- Exact 2-adic valuation `s` of `X q`, stated without factorization APIs. -/
def Exact (q s : Nat) : Prop := 2 ^ s ∣ X q ∧ ¬ 2 ^ (s + 1) ∣ X q

/-- Depth-20 cylinder. -/
def C0 (q : Nat) : Prop := 2 ^ 20 ∣ X q

/-- Depth-19 cylinder. -/
def C19 (q : Nat) : Prop := 2 ^ 19 ∣ X q

/-- Flip sibling class `q = 884601 + 2^j (mod 2^20)`. -/
def Flip (j q : Nat) : Prop := q % 1048576 = (884601 + 2 ^ j) % 1048576

theorem X_center : X 884601 = 205 * 1048576 := by
  unfold X
  norm_num

theorem C0_iff_residue (q : Nat) : C0 q ↔ q % 1048576 = 884601 := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := h
    unfold X at ht
    have h1 : (202811 * (37 + 243 * q)) % 1048576 = 0 := by
      rw [ht]
      have : 202811 * (2 ^ 20 * t) = 1048576 * (202811 * t) := by ring
      rw [this]
      exact Nat.mul_mod_right _ _
    have h2 : 202811 * (37 + 243 * q) = 7504007 + q + 1048576 * (47 * q) := by
      ring
    rw [h2] at h1
    omega
  · intro h
    have hx : X q % 1048576 = X 884601 % 1048576 := by
      unfold X
      omega
    rw [X_center] at hx
    refine Nat.dvd_of_mod_eq_zero ?_
    omega

private theorem mod_pow20_down {a b n : Nat} (hn : n ≤ 20)
    (h : a % 1048576 = b % 1048576) : a % 2 ^ n = b % 2 ^ n := by
  have h20 : (1048576 : Nat) = 2 ^ 20 := by norm_num
  rw [h20] at h
  have hdvd : 2 ^ n ∣ 2 ^ 20 := pow_dvd_pow 2 hn
  rw [← Nat.mod_mod_of_dvd a hdvd, ← Nat.mod_mod_of_dvd b hdvd, h]

theorem flip_exact {j q : Nat} (hj : j < 20) (hq : Flip j q) : Exact q j := by
  have hx : X q % 1048576 = X (884601 + 2 ^ j) % 1048576 := by
    unfold X Flip at *
    omega
  have hmod : X q % 2 ^ (j + 1) = 2 ^ j := by
    have hdown := mod_pow20_down (n := j + 1) (by omega) hx
    have hcenter : X (884601 + 2 ^ j) = 2 ^ (j + 1) * (121 + 205 * 2 ^ (19 - j)) + 2 ^ j := by
      unfold X
      have hsplit : (20 : Nat) = (19 - j) + (j + 1) := by omega
      have hpow : (1048576 : Nat) = 2 ^ (j + 1) * 2 ^ (19 - j) := by
        rw [← pow_add]
        have e : j + 1 + (19 - j) = 20 := by omega
        rw [e]
        norm_num
      have h1 : 37 + 243 * (884601 + 2 ^ j) = 205 * 1048576 + 243 * 2 ^ j := by ring
      rw [h1, hpow]
      have h2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      rw [h2]
      ring
    rw [hcenter] at hdown
    have hlt : 2 ^ j < 2 ^ (j + 1) := by
      rw [pow_succ]
      have : 0 < 2 ^ j := pow_pos (by norm_num) _
      omega
    have hcomm : 2 ^ (j + 1) * (121 + 205 * 2 ^ (19 - j)) + 2 ^ j
        = 2 ^ j + 2 ^ (j + 1) * (121 + 205 * 2 ^ (19 - j)) := by ring
    rw [hcomm, Nat.add_mul_mod_self_left] at hdown
    rw [Nat.mod_eq_of_lt hlt] at hdown
    exact hdown
  constructor
  · apply Nat.dvd_of_mod_eq_zero
    have hsucc : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    rw [hsucc] at hmod
    have hdown := Nat.mod_mod_of_dvd (X q) (dvd_mul_left (2 ^ j) 2)
    rw [hmod] at hdown
    simpa using hdown.symm
  · intro hdvd
    have : X q % 2 ^ (j + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
    rw [hmod] at this
    have : 0 < 2 ^ j := pow_pos (by norm_num) _
    omega

theorem flip19_iff_exact19 (q : Nat) : Flip 19 q ↔ Exact q 19 := by
  constructor
  · intro h
    exact flip_exact (by norm_num) h
  · intro h
    obtain ⟨hdvd, hnot⟩ := h
    obtain ⟨t, ht⟩ := hdvd
    have ht19 : X q = 524288 * t := by
      rw [ht]
      norm_num
    have htodd : t % 2 = 1 := by
      by_contra hcon
      apply hnot
      refine ⟨t / 2, ?_⟩
      have e : (19 : Nat) + 1 = 20 := by norm_num
      rw [e]
      show X q = 1048576 * (t / 2)
      omega
    have hxmod : X q % 1048576 = 524288 := by
      obtain ⟨s, hs⟩ : ∃ s, t = 2 * s + 1 := ⟨t / 2, by omega⟩
      rw [ht19, hs]
      omega
    have h2 : 202811 * X q = 7504007 + q + 1048576 * (47 * q) := by
      unfold X
      ring
    unfold Flip
    have hres : (884601 + 2 ^ 19) % 1048576 = 360313 := by decide
    rw [hres]
    omega

theorem c19_partition (q : Nat) :
    C19 q ↔ (C0 q ∧ ¬ Flip 19 q) ∨ (Flip 19 q ∧ ¬ C0 q) := by
  constructor
  · intro h
    by_cases h20 : C0 q
    · left
      refine ⟨h20, ?_⟩
      intro hflip
      have hexact := flip_exact (j := 19) (by norm_num) hflip
      exact hexact.2 h20
    · right
      refine ⟨?_, h20⟩
      rw [flip19_iff_exact19]
      exact ⟨h, h20⟩
  · intro h
    rcases h with ⟨h20, -⟩ | ⟨hflip, -⟩
    · obtain ⟨t, ht⟩ := h20
      exact ⟨2 * t, by unfold X at ht ⊢; omega⟩
    · exact (flip_exact (j := 19) (by norm_num) hflip).1

/-- Shifted cylinder `D(k,δ) = {q | 2^k ∣ X q + δ}`. -/
def Shifted (k delta q : Nat) : Prop := 2 ^ k ∣ X q + delta

private theorem exists_inv243_eq_pow (n : Nat) :
    ∃ inv u, 243 * inv = 1 + 2 ^ (n + 1) * u := by
  induction n with
  | zero => exact ⟨1, 121, by norm_num⟩
  | succ n ih =>
      obtain ⟨inv, u, h⟩ := ih
      have hpow : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by
        rw [pow_succ]
        ring
      by_cases hu : u % 2 = 0
      · obtain ⟨v, hv⟩ : ∃ v, u = 2 * v := ⟨u / 2, by omega⟩
        subst hv
        refine ⟨inv, v, ?_⟩
        rw [hpow]
        ring_nf at h ⊢
        omega
      · obtain ⟨v, hv⟩ : ∃ v, u = 2 * v + 1 := ⟨u / 2, by omega⟩
        subst hv
        refine ⟨inv + 2 ^ (n + 1), v + 122, ?_⟩
        rw [hpow]
        ring_nf at h ⊢
        omega

private theorem exists_inv243_eq (n : Nat) :
    ∃ inv u, 243 * inv = 1 + 2 ^ (n + 20) * u := by
  obtain ⟨inv, u, h⟩ := exists_inv243_eq_pow (n + 19)
  refine ⟨inv, u, ?_⟩
  have : n + 19 + 1 = n + 20 := by omega
  rwa [this] at h

/-- Solve `X q + δ = c (mod 2^(k+20))` with an explicit multiple. -/
private theorem exists_shifted_eq (k delta c : Nat) :
    ∃ q T, X q + delta = c + 2 ^ (k + 20) * T := by
  obtain ⟨inv, u, hinv⟩ := exists_inv243_eq k
  set M := 2 ^ (k + 20) with hM
  obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by
    have : 0 < M := pow_pos (by norm_num) _
    omega⟩
  refine ⟨inv * c + inv * (37 + delta) * m,
    (37 + delta) + u * c + u * (37 + delta) * m, ?_⟩
  have hmul := congrArg (· * (c + (37 + delta) * m)) hinv
  unfold X
  rw [hm] at hmul ⊢
  ring_nf at hmul ⊢
  omega

theorem shifted_subset_c0_iff (k delta : Nat) :
    (∀ q, Shifted k delta q → C0 q) ↔ 20 ≤ k ∧ 2 ^ 20 ∣ delta := by
  constructor
  · intro hsub
    obtain ⟨q0, T0, hq0⟩ := exists_shifted_eq k delta 0
    have hshift0 : Shifted k delta q0 := by
      unfold Shifted
      rw [hq0]
      simp only [zero_add]
      exact dvd_trans (pow_dvd_pow 2 (by omega : k ≤ k + 20)) (dvd_mul_right _ _)
    have hc0 := hsub q0 hshift0
    have hdelta : 2 ^ 20 ∣ delta := by
      have h1 : 2 ^ 20 ∣ 2 ^ (k + 20) * T0 :=
        dvd_trans (pow_dvd_pow 2 (by omega : 20 ≤ k + 20)) (dvd_mul_right _ _)
      obtain ⟨v, hv⟩ := h1
      obtain ⟨x, hx⟩ := hc0
      exact ⟨v - x, by omega⟩
    refine ⟨?_, hdelta⟩
    by_contra hk
    push Not at hk
    obtain ⟨q1, T1, hq1⟩ := exists_shifted_eq k delta (2 ^ k)
    have hshift1 : Shifted k delta q1 := by
      unfold Shifted
      rw [hq1]
      exact Nat.dvd_add (dvd_refl _) (dvd_trans (pow_dvd_pow 2 (by omega : k ≤ k + 20)) (dvd_mul_right _ _))
    have hc1 := hsub q1 hshift1
    obtain ⟨x, hx⟩ := hc1
    obtain ⟨d, hd⟩ := hdelta
    have hM : 2 ^ (k + 20) * T1 = 1048576 * (2 ^ k * T1) := by
      rw [pow_add]
      ring
    have hlt : 2 ^ k < 1048576 := by
      have := pow_lt_pow_right₀ (by norm_num : 1 < 2) hk
      simpa using this
    have hpos : 0 < 2 ^ k := pow_pos (by norm_num) _
    clear hsub hq0 hc0 hshift0 hshift1
    omega
  · rintro ⟨hk, hdelta⟩ q hq
    obtain ⟨t, ht⟩ := hq
    obtain ⟨u, hu⟩ := hdelta
    unfold X at ht
    unfold C0 X
    have hdvd : 2 ^ 20 ∣ 2 ^ k * t :=
      dvd_trans (pow_dvd_pow 2 hk) (dvd_mul_right _ _)
    obtain ⟨v, hv⟩ := hdvd
    use v - u
    omega

theorem pure_power_iff (a : Nat) : (∃ q, X q = 2 ^ a) ↔ a % 162 = 96 := by
  have hmod : 2 ^ a % 243 = 2 ^ (a % 162) % 243 := by
    conv_lhs => rw [← Nat.mod_add_div a 162]
    have h162 : (2 ^ 162) % 243 = 1 := by decide
    have h1 : ((2 ^ 162) ^ (a / 162)) % 243 = 1 := by
      rw [Nat.pow_mod, h162]
      simp
    rw [pow_add, pow_mul, Nat.mul_mod, h1]
    simp
  constructor
  · rintro ⟨q, hq⟩
    have h37 : 2 ^ a % 243 = 37 := by
      rw [← hq]
      unfold X
      omega
    rw [hmod] at h37
    have hlt : a % 162 < 162 := Nat.mod_lt _ (by norm_num)
    have hfin : ∀ r < 162, 2 ^ r % 243 = 37 → r = 96 := by
      set_option maxRecDepth 10000 in decide
    exact hfin _ hlt h37
  · intro ha
    have h37 : 2 ^ a % 243 = 37 := by
      rw [hmod, ha]
      have h96 : (2 : Nat) ^ 96 = (2 ^ 48) ^ 2 := by ring
      rw [h96, Nat.pow_mod]
      decide
    have hge : 37 ≤ 2 ^ a := by
      have ha96 : 96 ≤ a := by omega
      calc 37 ≤ 2 ^ 6 := by norm_num
        _ ≤ 2 ^ 96 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha96
    have hdvd : 243 ∣ 2 ^ a - 37 :=
      ⟨(2 ^ a - 37) / 243, by omega⟩
    obtain ⟨q, hq⟩ := hdvd
    exact ⟨q, by unfold X; omega⟩

/-- Catalogue peeling, with maxima as explicit hypotheses (n-b4044a737c). -/
theorem no_direct_of_exact_ge6 {Direct : Nat → Prop}
    (hD : ∀ q, Direct q → ¬ 2 ^ 6 ∣ X q)
    {q s : Nat} (hs : 6 ≤ s) (hex : Exact q s) : ¬ Direct q :=
  fun hd => hD q hd (dvd_trans (pow_dvd_pow 2 hs) hex.1)

theorem edge_of_exact_11_19 {Direct Raw Edge : Nat → Prop}
    (hD : ∀ q, Direct q → ¬ 2 ^ 6 ∣ X q)
    (hR : ∀ q, Raw q → ¬ 2 ^ 11 ∣ X q)
    {q s : Nat} (hs : 11 ≤ s) (hex : Exact q s)
    (h : Direct q ∨ Raw q ∨ Edge q) : Edge q := by
  rcases h with hd | hr | he
  · exact absurd (dvd_trans (pow_dvd_pow 2 (by omega : 6 ≤ s)) hex.1) (hD q hd)
  · exact absurd (dvd_trans (pow_dvd_pow 2 hs) hex.1) (hR q hr)
  · exact he

theorem attaining_in_flip19 {Edge : Nat → Prop}
    (h : ∃ q, Edge q ∧ Exact q 19) :
    ∃ q, Edge q ∧ Flip 19 q ∧ ¬ C0 q := by
  obtain ⟨q, he, hex⟩ := h
  exact ⟨q, he, (flip19_iff_exact19 q).mpr hex, hex.2⟩

theorem c19_not_subset_c0 : ¬ ∀ q, C19 q → C0 q := by
  intro h
  have hex := flip_exact (j := 19) (q := 360313) (by norm_num) (by
    unfold Flip
    norm_num)
  exact hex.2 (h 360313 hex.1)

end Row314H1SiblingStrata
