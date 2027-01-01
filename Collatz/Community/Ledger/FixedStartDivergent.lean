import Mathlib

namespace FixedStartDivergent

/-- Shortcut Collatz map: T(2a)=a, T(2a+1)=3a+2. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Number of odd inputs among T^0 y, ..., T^(t-1) y. -/
def J (t y : ℕ) : ℕ :=
  ((Finset.range t).filter (fun i => Odd (T^[i] y))).card

/-- Rational gain 3^(J t y) / 2^t. -/
def gain (t y : ℕ) : ℚ := (3 : ℚ) ^ (J t y) / (2 : ℚ) ^ t

/-- Fixed-start winner at time t: every rival reaching T^t y has smaller
gain, or equal gain and no smaller start. Tie-break and v=0 rival included. -/
def Win (t y : ℕ) : Prop :=
  ∀ y' : ℕ, 0 < y' → ∀ v : ℕ, T^[v] y' = T^[t] y →
    gain v y' < gain t y ∨ (gain v y' = gain t y ∧ y ≤ y')

theorem T_pos {x : ℕ} (hx : 0 < x) : 0 < T x := by
  unfold T
  by_cases h : x % 2 = 0
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem iterate_pos {y : ℕ} (hy : 0 < y) (t : ℕ) : 0 < T^[t] y := by
  induction t with
  | zero => simpa using hy
  | succ t ih => rw [Function.iterate_succ_apply']; exact T_pos ih

theorem J_zero (y : ℕ) : J 0 y = 0 := by simp [J]

theorem J_succ (t y : ℕ) :
    J (t + 1) y = J t y + (if Odd (T^[t] y) then 1 else 0) := by
  unfold J
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : Odd (T^[t] y)
  · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg h, if_neg h]; simp

theorem J_add (a b y : ℕ) : J (a + b) y = J a y + J b (T^[a] y) := by
  induction b with
  | zero => simp [J_zero]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by ring
    rw [h1, J_succ, ih, J_succ]
    have h2 : T^[a + b] y = T^[b] (T^[a] y) := by
      rw [Function.iterate_add_apply, ← Function.iterate_add_apply,
        add_comm a b, Function.iterate_add_apply]
    rw [h2]; ring

/-- (1) Win at time t (y > 0) forces 2^t ≤ 3^(J t y), via the empty
rival v = 0, y' = T^t y. -/
theorem two_pow_le_three_pow_J {t y : ℕ} (hy : 0 < y) (hwin : Win t y) :
    2 ^ t ≤ 3 ^ (J t y) := by
  have hrival := hwin (T^[t] y) (iterate_pos hy t) 0 (by simp)
  have hg0 : gain 0 (T^[t] y) = 1 := by simp [gain, J_zero]
  have h1 : (1 : ℚ) ≤ gain t y := by
    rcases hrival with h | ⟨h, -⟩
    · rw [hg0] at h; exact le_of_lt h
    · rw [hg0] at h; exact le_of_eq h
  unfold gain at h1
  have h2 : (2 : ℚ) ^ t ≤ (3 : ℚ) ^ (J t y) := by
    have hpos : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
    rw [le_div_iff₀ hpos] at h1
    simpa using h1
  exact_mod_cast h2

/-- Affine identity: 2^t * T^t y = 3^(J t y) * y + c, with c > 0 as soon
as some step input is odd. -/
theorem affine (t y : ℕ) :
    ∃ c : ℕ, 2 ^ t * T^[t] y = 3 ^ (J t y) * y + c ∧
      ((∃ i, i < t ∧ Odd (T^[i] y)) → 0 < c) := by
  induction t with
  | zero => exact ⟨0, by simp [J_zero], by simp⟩
  | succ t ih =>
    obtain ⟨c, hc, hcpos⟩ := ih
    set x := T^[t] y with hx
    have hstep : T^[t + 1] y = T x := by
      rw [Function.iterate_succ_apply']
    by_cases hodd : Odd x
    · have hTx : 2 * T x = 3 * x + 1 := by
        unfold T
        have hmod : x % 2 ≠ 0 := by
          rcases hodd with ⟨k, hk⟩; omega
        rw [if_neg hmod]; omega
      refine ⟨3 * c + 2 ^ t, ?_, fun _ => by positivity⟩
      have hJ : J (t + 1) y = J t y + 1 := by
        rw [J_succ, if_pos hodd]
      rw [hstep, hJ]
      calc 2 ^ (t + 1) * T x = 2 ^ t * (2 * T x) := by ring
        _ = 2 ^ t * (3 * x + 1) := by rw [hTx]
        _ = 3 * (2 ^ t * x) + 2 ^ t := by ring
        _ = 3 * (3 ^ (J t y) * y + c) + 2 ^ t := by rw [← hc]
        _ = 3 ^ (J t y + 1) * y + (3 * c + 2 ^ t) := by ring
    · have heven : x % 2 = 0 := by
        by_contra h
        exact hodd (Nat.odd_iff.mpr (by omega))
      have hTx : 2 * T x = x := by
        unfold T; rw [if_pos heven]; omega
      refine ⟨c, ?_, ?_⟩
      · have hJ : J (t + 1) y = J t y := by
          rw [J_succ, if_neg hodd]; simp
        rw [hstep, hJ]
        calc 2 ^ (t + 1) * T x = 2 ^ t * (2 * T x) := by ring
          _ = 2 ^ t * x := by rw [hTx]
          _ = 3 ^ (J t y) * y + c := hc
      · intro h
        obtain ⟨i, hi, hio⟩ := h
        apply hcpos
        have hit : i < t := by
          rcases (by omega : i < t ∨ i = t) with hlt | heq
          · exact hlt
          · exfalso; apply hodd; rw [hx, ← heq]; exact hio
        exact ⟨i, hit, hio⟩

/-- A cycle point e > 0 with period p ≥ 1 has gain < 1: 3^(J p e) < 2^p. -/
theorem cycle_gain_lt {p e : ℕ} (hp : 0 < p) (he : 0 < e)
    (hcyc : T^[p] e = e) : 3 ^ (J p e) < 2 ^ p := by
  obtain ⟨c, hc, hcpos⟩ := affine p e
  rw [hcyc] at hc
  by_cases hodd : ∃ i, i < p ∧ Odd (T^[i] e)
  · have hc0 : 0 < c := hcpos hodd
    have hmul : 3 ^ (J p e) * e < 2 ^ p * e := by omega
    exact (Nat.mul_lt_mul_right he).mp hmul
  · push_neg at hodd
    have hJ : J p e = 0 := by
      unfold J
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi
      simp only [Finset.mem_range] at hi
      rcases hodd i hi with ⟨m, hm⟩
      rintro ⟨k, hk⟩
      omega
    rw [hJ]
    exact Nat.one_lt_two_pow hp.ne'

theorem J_mul_cycle {p e : ℕ} (hcyc : T^[p] e = e) (k : ℕ) :
    J (k * p) e = k * J p e ∧ T^[k * p] e = e := by
  induction k with
  | zero => simp [J_zero]
  | succ k ih =>
    obtain ⟨ihJ, ihT⟩ := ih
    have h1 : (k + 1) * p = k * p + p := by ring
    rw [h1, J_add, ihT, ihJ]
    constructor
    · ring
    · rw [Function.iterate_add_apply, hcyc, ihT]

/-- Win at all times excludes eventual periodicity of the orbit. -/
theorem not_eventually_periodic {y : ℕ} (hy : 0 < y)
    (hwin : ∀ t, 1 ≤ t → Win t y) :
    ¬ ∃ s p : ℕ, 0 < p ∧ T^[p] (T^[s] y) = T^[s] y := by
  rintro ⟨s, p, hp, hcyc⟩
  set e := T^[s] y with he_def
  have he : 0 < e := iterate_pos hy s
  have hgain : 3 ^ (J p e) < 2 ^ p := cycle_gain_lt hp he hcyc
  -- Along t = s + k*p, (1) gives 2^(s+kp) ≤ 3^(J s y + k * J p e) for all k,
  -- impossible since 3^(J p e) < 2^p.
  have key : ∀ k : ℕ, 2 ^ (s + k * p) ≤ 3 ^ (J s y + k * J p e) := by
    intro k
    have ht : 1 ≤ s + k * p ∨ s + k * p = 0 := by omega
    have hle : 2 ^ (s + k * p) ≤ 3 ^ (J (s + k * p) y) := by
      rcases ht with h | h
      · exact two_pow_le_three_pow_J hy (hwin _ h)
      · rw [h]; simp [J_zero]
    have hJ : J (s + k * p) y = J s y + k * J p e := by
      rw [J_add, ← he_def, (J_mul_cycle hcyc k).1]
    rwa [hJ] at hle
  -- Rational ratio argument.
  have hratio : (1 : ℚ) < (2 : ℚ) ^ p / (3 : ℚ) ^ (J p e) := by
    rw [one_lt_div (by positivity)]
    exact_mod_cast hgain
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((3 : ℚ) ^ (J s y) / (2 : ℚ) ^ s) hratio
  have hkey := key k
  have hkeyq : (2 : ℚ) ^ (s + k * p) ≤ (3 : ℚ) ^ (J s y + k * J p e) := by
    exact_mod_cast hkey
  rw [pow_add, pow_add] at hkeyq
  have e1 : (2 : ℚ) ^ (k * p) = ((2 : ℚ) ^ p) ^ k := by
    rw [mul_comm k p, pow_mul]
  have e2 : (3 : ℚ) ^ (k * J p e) = ((3 : ℚ) ^ (J p e)) ^ k := by
    rw [mul_comm k (J p e), pow_mul]
  rw [e1, e2] at hkeyq
  -- hk : 3^(J s y)/2^s < (2^p/3^(J p e))^k ; multiply out.
  rw [div_pow] at hk
  have hpos1 : (0 : ℚ) < (2 : ℚ) ^ s := by positivity
  have hpos2 : (0 : ℚ) < ((3 : ℚ) ^ (J p e)) ^ k := by positivity
  rw [div_lt_div_iff₀ hpos1 hpos2] at hk
  nlinarith [hk, hkeyq, hpos1, hpos2,
    mul_pos hpos1 hpos2,
    show (0 : ℚ) < ((2 : ℚ) ^ p) ^ k by positivity,
    show (0 : ℚ) < (3 : ℚ) ^ (J s y) by positivity]

/-- (2) Win at all t ≥ 1 forces the orbit to tend to infinity. -/
theorem tendsto_atTop_of_win {y : ℕ} (hy : 0 < y)
    (hwin : ∀ t, 1 ≤ t → Win t y) :
    Filter.Tendsto (fun t => T^[t] y) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  by_contra hcon
  push_neg at hcon
  -- hcon : ∀ N, ∃ t ≥ N, T^[t] y < B
  have hchoose : ∀ N : ℕ, ∃ t : ℕ, N < t ∧ T^[t] y < B := by
    intro N
    obtain ⟨t, ht, hlt⟩ := Filter.frequently_atTop.mp hcon (N + 1)
    exact ⟨t, by omega, hlt⟩
  choose f hf1 hf2 using hchoose
  -- Strictly increasing sequence of return times g n = f^[n+1] 0.
  set g : ℕ → ℕ := fun n => f^[n + 1] 0 with hg
  have hg_succ : ∀ n, g (n + 1) = f (g n) := by
    intro n
    simp only [hg]
    rw [Function.iterate_succ_apply']
  have hg_mono : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [hg_succ]
    exact hf1 (g n)
  have hg_val : ∀ n, T^[g n] y < B := by
    intro n
    have : g n = f (f^[n] 0) := by
      simp only [hg]
      rw [Function.iterate_succ_apply']
    rw [this]
    exact hf2 _
  -- Pigeonhole: B+1 times, values in range B.
  have hcard : (Finset.range B).card < (Finset.range (B + 1)).card := by
    simp
  obtain ⟨a, ha, b, hb, hab, hval⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (B + 1)) (t := Finset.range B)
      (f := fun n => T^[g n] y) hcard (by
        intro n _
        simp only [Finset.mem_coe, Finset.mem_range]
        exact hg_val n)
  simp only [Finset.mem_range] at ha hb
  -- Earlier of a,b to later gives eventual periodicity, contradiction.
  have claim : ∀ a b : ℕ, a < b → T^[g a] y = T^[g b] y → False := by
    intro a b hlt hval
    apply not_eventually_periodic hy hwin
    refine ⟨g a, g b - g a, by have := hg_mono hlt; omega, ?_⟩
    have hsplit : g b = g a + (g b - g a) := by
      have := hg_mono hlt; omega
    have hstep : T^[g b] y = T^[g b - g a] (T^[g a] y) := by
      conv_lhs => rw [hsplit, add_comm (g a) (g b - g a)]
      rw [Function.iterate_add_apply]
    rw [← hstep]
    exact hval.symm
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact claim a b hlt hval
  · exact claim b a hlt hval.symm

end FixedStartDivergent
