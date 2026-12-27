import Mathlib
import Collatz.Ledger.HLScopeLagScore

/-!
# Lagged score certificates need no date or tail hypothesis

A certificate compares the first orbit at index `i` with the second one at a
later index `i+s`. Its value at the multiplier is `q^s * lam`, and its norm is
measured relative to `q^s`. With a free lag, tame certificates exist cofinally
if and only if the score identity `A * Ky = lam * Kx` holds. The multiplier `q`
is arbitrary, and no sign is assumed on the two starts.
No companion orbit is constructed here. Answers the audit of n-8467a5ad93.
-/

namespace CollatzConjecture.LaggedCertificate

open Filter Finset
open scoped Topology

/-- Scaled odd orbit of a `q x + 1` map: `S i = 2^(t i) * x i`. -/
structure Rec (q : ℕ) (S : ℕ → ℤ) (t : ℕ → ℕ) : Prop where
  inc : StrictMono t
  step : ∀ i, S (i+1) = q * S i + 2^(t i)
  dvd : ∀ i, (2:ℤ)^(t i) ∣ S i

variable {q : ℕ} {S N : ℕ → ℤ} {t w : ℕ → ℕ} {Kx Ky : ℝ}

theorem Rec.strictMono (h : Rec q S t) (hq : 1 < q) :
    StrictMono fun i => (S i : ℝ) / (q:ℝ)^i := by
  have q0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  apply strictMono_nat_of_lt_succ
  intro i
  have e : (S (i+1) : ℝ) / (q:ℝ)^(i+1) = (S i : ℝ) / (q:ℝ)^i + 2^(t i) / (q:ℝ)^(i+1) := by
    rw [h.step]
    push_cast
    rw [pow_succ]
    field_simp
  have p : (0:ℝ) < 2^(t i) / (q:ℝ)^(i+1) := by positivity
  show (S i : ℝ) / (q:ℝ)^i < (S (i+1) : ℝ) / (q:ℝ)^(i+1)
  rw [e]
  linarith

theorem Rec.lt_limit (h : Rec q S t) (hq : 1 < q)
    (lim : Tendsto (fun i => (S i : ℝ) / (q:ℝ)^i) atTop (𝓝 Kx)) (i : ℕ) :
    (S i : ℝ) / (q:ℝ)^i < Kx :=
  lt_of_lt_of_le (h.strictMono hq (Nat.lt_succ_self i))
    ((h.strictMono hq).monotone.ge_of_tendsto lim (i+1))

theorem Rec.gain_dvd (h : Rec q S t) (i d : ℕ) :
    (2:ℤ)^(t i) ∣ S (i+d) - (q:ℤ)^d * S i :=
  dvd_sub ((pow_dvd_pow 2 (h.inc.monotone (Nat.le_add_right i d))).trans (h.dvd (i+d)))
    ((h.dvd i).mul_left _)

/-- Certificates of relative norm at most `1+ε` exist at every index `i`
and at arbitrarily large lags. -/
theorem exists_certificate (hq : 1 < q) (hS : Rec q S t) (hN : Rec q N w)
    (lx : Tendsto (fun i => (S i : ℝ) / (q:ℝ)^i) atTop (𝓝 Kx))
    (ly : Tendsto (fun i => (N i : ℝ) / (q:ℝ)^i) atTop (𝓝 Ky))
    {A lam : ℕ} (hl : 0 < lam) (id : (A:ℝ) * Ky = lam * Kx)
    (i : ℕ) {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ s ≥ M, ∃ d : ℕ, ∃ g h : ℤ, 0 ≤ g ∧ 0 ≤ h ∧
      (A:ℤ) * N (i+s) = (q:ℤ)^s * lam * S i + g * (S (i+d) - (q:ℤ)^d * S i)
        + h * (S (i+1) - (q:ℤ) * S i) ∧
      |(q:ℝ)^s * lam - g * (q:ℝ)^d - h * q| + g * (q:ℝ)^d + h * q
        ≤ (1+ε) * lam * (q:ℝ)^s := by
  have q0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have q1 : (1:ℝ) < q := by exact_mod_cast hq
  have l0 : (0:ℝ) < lam := by exact_mod_cast hl
  set σ : ℕ → ℝ := fun i => (S i : ℝ) / (q:ℝ)^i with hσ
  set ν : ℕ → ℝ := fun i => (N i : ℝ) / (q:ℝ)^i with hν
  have Sval (j : ℕ) : (S j : ℝ) = (q:ℝ)^j * σ j := by
    simp only [hσ]; field_simp
  have Nval (j : ℕ) : (N j : ℝ) = (q:ℝ)^j * ν j := by
    simp only [hν]; field_simp
  have hD : 0 < Kx - σ i := sub_pos.mpr (hS.lt_limit hq lx i)
  -- the far index
  have shift : Tendsto (fun d => σ (i+d)) atTop (𝓝 Kx) := by
    have := lx.comp (tendsto_add_atTop_nat i)
    refine this.congr fun d => ?_
    simp only [Function.comp_apply, hσ, Nat.add_comm]
  have near : Kx - ε/4 * (Kx - σ i) / (1+ε/4) < Kx := by
    have : 0 < ε/4 * (Kx - σ i) / (1+ε/4) := by positivity
    linarith
  obtain ⟨d, hd, hd1⟩ := ((shift.eventually (lt_mem_nhds near)).and (eventually_ge_atTop 1)).exists
  set c := σ (i+d) - σ i with hc
  have cbig : Kx - σ i ≤ (1+ε/4) * c := by
    have e4 : 0 < 1+ε/4 := by positivity
    have : (1+ε/4) * (ε/4 * (Kx - σ i) / (1+ε/4)) = ε/4 * (Kx - σ i) := by field_simp
    have := mul_lt_mul_of_pos_left hd e4
    simp only [hc]
    nlinarith
  have cpos : 0 < c := sub_pos.mpr (hS.strictMono hq (by omega : i < i+d))
  have Qval : ((S (i+d) - (q:ℤ)^d * S i : ℤ) : ℝ) = (q:ℝ)^(i+d) * c := by
    push_cast
    rw [Sval, Sval, hc, pow_add]
    ring
  -- the lag
  have shiftN : Tendsto (fun s => (A:ℝ) * ν (i+s)) atTop (𝓝 (lam * Kx)) := by
    have := (ly.comp (tendsto_add_atTop_nat i)).const_mul (A:ℝ)
    rw [id] at this
    refine this.congr fun s => ?_
    simp only [Function.comp_apply, hν, Nat.add_comm]
  have below : (lam:ℝ) * σ i < lam * Kx := mul_lt_mul_of_pos_left (by linarith) l0
  have grow : Tendsto (fun s : ℕ => (q:ℝ)^s) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt q1
  obtain ⟨s, ⟨hs1, hs2⟩, hs3⟩ := (((shiftN.eventually (lt_mem_nhds below)).and
    (grow.eventually_ge_atTop (q * ((q:ℝ)^(i+d) * c) / (lam * (ε/4))))).and
    (eventually_ge_atTop (max M (t i)))).exists
  have hQs : q * ((q:ℝ)^(i+d) * c) ≤ (q:ℝ)^s * (lam * (ε/4)) :=
    (div_le_iff₀ (by positivity)).mp hs2
  have hsM : M ≤ s := (le_max_left _ _).trans hs3
  have hst : t i ≤ s := (le_max_right _ _).trans hs3
  -- divide out the clock
  obtain ⟨a, ha⟩ := hS.dvd i
  obtain ⟨r, hr⟩ := hS.gain_dvd i d
  obtain ⟨n, hn⟩ : (2:ℤ)^(t i) ∣ N (i+s) :=
    (pow_dvd_pow 2 (by have := hN.inc.id_le (i+s); simp only [id_eq] at this; omega)).trans
      (hN.dvd (i+s))
  have T0 : (0:ℤ) < 2^(t i) := by positivity
  have rpos : 0 < r := by
    have : (0:ℝ) < ((S (i+d) - (q:ℤ)^d * S i : ℤ) : ℝ) := by rw [Qval]; positivity
    have z : 0 < S (i+d) - (q:ℤ)^d * S i := by exact_mod_cast this
    rw [hr] at z
    exact (mul_pos_iff_of_pos_left T0).mp z
  set b := (A:ℤ) * n - (q:ℤ)^s * lam * a with hb
  have Bval : (2:ℤ)^(t i) * b = (A:ℤ) * N (i+s) - (q:ℤ)^s * lam * S i := by
    rw [hb, hn, ha]; ring
  have BvalR : ((2:ℝ)^(t i)) * b = (q:ℝ)^(i+s) * (A * ν (i+s) - lam * σ i) := by
    have := congrArg (fun z : ℤ => (z:ℝ)) Bval
    push_cast at this
    rw [this, Nval, Sval, pow_add]
    ring
  have bpos : 0 < b := by
    have : (0:ℝ) < (2:ℝ)^(t i) * b := by
      rw [BvalR]
      exact mul_pos (by positivity) (by linarith)
    have := (mul_pos_iff_of_pos_left (by positivity : (0:ℝ) < 2^(t i))).mp this
    exact_mod_cast this
  have g0 : 0 ≤ b / r := Int.ediv_nonneg bpos.le rpos.le
  have h0 : 0 ≤ b % r := Int.emod_nonneg _ rpos.ne'
  have split : r * (b / r) + b % r = b := Int.mul_ediv_add_emod b r
  refine ⟨s, hsM, d, b / r, b % r, g0, h0, ?_, ?_⟩
  · have one : S (i+1) - (q:ℤ) * S i = 2^(t i) := by rw [hS.step]; ring
    rw [one, hr]
    linear_combination (-1:ℤ) * Bval + (2:ℤ)^(t i) * (-1) * split
  · have nle : (A:ℝ) * ν (i+s) ≤ lam * Kx := by
      rw [← id]
      exact mul_le_mul_of_nonneg_left (hN.lt_limit hq ly (i+s)).le (Nat.cast_nonneg A)
    have rR : (2:ℝ)^(t i) * r = (q:ℝ)^(i+d) * c := by
      rw [← Qval, hr]; push_cast; ring
    have g0R : (0:ℝ) ≤ ((b / r : ℤ) : ℝ) := by exact_mod_cast g0
    have h0R : (0:ℝ) ≤ ((b % r : ℤ) : ℝ) := by exact_mod_cast h0
    have grb : ((b / r : ℤ) : ℝ) * r ≤ b := by
      have : b / r * r ≤ b := Int.ediv_mul_le b rpos.ne'
      exact_mod_cast this
    have T1 : (1:ℝ) ≤ 2^(t i) := one_le_pow₀ (by norm_num)
    have G : ((b / r : ℤ) : ℝ) * (q:ℝ)^d ≤ (q:ℝ)^s * lam * (1+ε/4) := by
      have k1 : ((b / r : ℤ) : ℝ) * ((q:ℝ)^(i+d) * c) ≤
          (q:ℝ)^(i+s) * (lam * ((1+ε/4) * c)) := by
        rw [← rR]
        calc ((b / r : ℤ) : ℝ) * (2^(t i) * r) = 2^(t i) * (((b / r : ℤ) : ℝ) * r) := by ring
          _ ≤ 2^(t i) * b := mul_le_mul_of_nonneg_left grb (by positivity)
          _ = (q:ℝ)^(i+s) * (A * ν (i+s) - lam * σ i) := BvalR
          _ ≤ (q:ℝ)^(i+s) * (lam * ((1+ε/4) * c)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have := mul_le_mul_of_nonneg_left cbig l0.le
            linarith
      have k2 : 0 < (q:ℝ)^i * c := by positivity
      refine le_of_mul_le_mul_right ?_ k2
      calc ((b / r : ℤ) : ℝ) * (q:ℝ)^d * ((q:ℝ)^i * c)
          = ((b / r : ℤ) : ℝ) * ((q:ℝ)^(i+d) * c) := by rw [pow_add]; ring
        _ ≤ _ := k1
        _ = _ := by rw [pow_add]; ring
    have H : ((b % r : ℤ) : ℝ) * q ≤ (q:ℝ)^s * lam * (ε/4) := by
      have lt : ((b % r : ℤ) : ℝ) ≤ r := by
        exact_mod_cast (Int.emod_lt_of_pos b rpos).le
      have rp : (0:ℝ) < r := by exact_mod_cast rpos
      have : (r:ℝ) ≤ (q:ℝ)^(i+d) * c := by rw [← rR]; nlinarith
      calc ((b % r : ℤ) : ℝ) * q ≤ ((q:ℝ)^(i+d) * c) * q :=
            mul_le_mul_of_nonneg_right (lt.trans this) q0.le
        _ = q * ((q:ℝ)^(i+d) * c) := by ring
        _ ≤ _ := hQs
        _ = _ := by ring
    have X0 : 0 < (q:ℝ)^s * lam := by positivity
    have gq : 0 ≤ ((b / r : ℤ) : ℝ) * (q:ℝ)^d := by positivity
    have hq' : 0 ≤ ((b % r : ℤ) : ℝ) * q := by positivity
    have Xe : 0 < (q:ℝ)^s * lam * ε := by positivity
    rcases abs_cases ((q:ℝ)^s * lam - ((b / r : ℤ) : ℝ) * (q:ℝ)^d - ((b % r : ℤ) : ℝ) * q) with z|z
    · rw [z.1]; nlinarith
    · rw [z.1]; nlinarith

/-- Tame lagged certificates occur arbitrarily late. `n` bounds the degree. -/
def Cofinal (q : ℕ) (S N : ℕ → ℤ) (Kx : ℝ) (A lam : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ i ≥ M, ∃ s n : ℕ, ∃ c : ℕ → ℤ,
    ∑ j ∈ range n, c j * (q:ℤ)^j = (q:ℤ)^s * lam ∧
    (A:ℤ) * N (i+s) = ∑ j ∈ range n, c j * S (i+j) ∧
    (∑ j ∈ range n, |(c j : ℝ)| * (q:ℝ)^j) * (Kx - (S i : ℝ) / (q:ℝ)^i) ≤ δ * (q:ℝ)^s

theorem Cofinal.identity (hq : 1 < q) (hS : Rec q S t)
    (lx : Tendsto (fun i => (S i : ℝ) / (q:ℝ)^i) atTop (𝓝 Kx))
    (ly : Tendsto (fun i => (N i : ℝ) / (q:ℝ)^i) atTop (𝓝 Ky))
    {A lam : ℕ} (h : Cofinal q S N Kx A lam) : (A:ℝ) * Ky = lam * Kx := by
  have q0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  apply eq_of_abs_sub_le_all
  intro η hη
  have ev := (ly.const_mul (A:ℝ)).eventually (Metric.ball_mem_nhds _ (half_pos hη))
  obtain ⟨M, hM⟩ := eventually_atTop.mp ev
  obtain ⟨i, hi, s, n, c, val, rep, bud⟩ := h (η/2) (half_pos hη) M
  have a1 := hM (i+s) (by omega)
  rw [Real.dist_eq] at a1
  have repR : (A:ℝ) * N (i+s) = ∑ j ∈ range n, (c j : ℝ) * S (i+j) := by exact_mod_cast rep
  have valR : ∑ j ∈ range n, (c j : ℝ) * (q:ℝ)^j = (q:ℝ)^s * lam := by exact_mod_cast val
  have key : (q:ℝ)^s * (lam * Kx - A * ((N (i+s) : ℝ) / (q:ℝ)^(i+s))) =
      ∑ j ∈ range n, (c j : ℝ) * (q:ℝ)^j * (Kx - (S (i+j) : ℝ) / (q:ℝ)^(i+j)) := by
    have e1 : (q:ℝ)^s * (A * ((N (i+s) : ℝ) / (q:ℝ)^(i+s))) =
        ∑ j ∈ range n, (c j : ℝ) * (q:ℝ)^j * ((S (i+j) : ℝ) / (q:ℝ)^(i+j)) := by
      calc (q:ℝ)^s * (A * ((N (i+s) : ℝ) / (q:ℝ)^(i+s)))
          = (A * (N (i+s) : ℝ)) / (q:ℝ)^i := by rw [pow_add]; field_simp
        _ = _ := by
          rw [repR, sum_div]
          refine sum_congr rfl fun j _ => ?_
          rw [pow_add]; field_simp
    simp only [mul_sub, sum_sub_distrib]
    rw [← e1, ← sum_mul, valR]
    ring
  have bound : |(q:ℝ)^s * (lam * Kx - A * ((N (i+s) : ℝ) / (q:ℝ)^(i+s)))| ≤ η/2 * (q:ℝ)^s := by
    rw [key]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ bud)
    rw [sum_mul]
    refine sum_le_sum fun j _ => ?_
    have lo := (hS.lt_limit hq lx (i+j)).le
    have mo := (hS.strictMono hq).monotone (Nat.le_add_right i j)
    rw [abs_mul, abs_mul, abs_of_pos (pow_pos q0 j), abs_of_nonneg (sub_nonneg.mpr lo)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [abs_mul, abs_of_pos (pow_pos q0 s), mul_comm] at bound
  have a2 := le_of_mul_le_mul_right bound (pow_pos q0 s)
  rw [abs_sub_comm] at a1
  calc |(A:ℝ) * Ky - lam * Kx|
      ≤ |(A:ℝ) * Ky - A * ((N (i+s) : ℝ) / (q:ℝ)^(i+s))| +
        |A * ((N (i+s) : ℝ) / (q:ℝ)^(i+s)) - lam * Kx| := abs_sub_le _ _ _
    _ ≤ η/2 + η/2 := add_le_add a1.le (by rw [abs_sub_comm]; exact a2)
    _ = η := by ring

/-- With a free lag, tame certificates are equivalent to the score identity.
There is no date hypothesis, no tail hypothesis and no sign hypothesis. -/
theorem cofinal_iff (hq : 1 < q) (hS : Rec q S t) (hN : Rec q N w)
    (lx : Tendsto (fun i => (S i : ℝ) / (q:ℝ)^i) atTop (𝓝 Kx))
    (ly : Tendsto (fun i => (N i : ℝ) / (q:ℝ)^i) atTop (𝓝 Ky))
    {A lam : ℕ} (hl : 0 < lam) :
    Cofinal q S N Kx A lam ↔ (A:ℝ) * Ky = lam * Kx := by
  refine ⟨fun h => h.identity hq hS lx ly, fun id δ hδ M => ?_⟩
  have q0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have l0 : (0:ℝ) < lam := by exact_mod_cast hl
  have small : Tendsto (fun i => 2 * (lam:ℝ) * (Kx - (S i : ℝ) / (q:ℝ)^i)) atTop (𝓝 0) := by
    have := (lx.const_sub Kx).const_mul (2*(lam:ℝ))
    simpa using this
  obtain ⟨i, hi, hiM⟩ := ((small.eventually (gt_mem_nhds hδ)).and (eventually_ge_atTop M)).exists
  obtain ⟨s, _, d, g, h, g0, h0, rep, nor⟩ :=
    exists_certificate hq hS hN lx ly hl id i one_pos 0
  let c : ℕ → ℤ := fun j => (if j = 0 then (q:ℤ)^s * lam - g * (q:ℤ)^d - h * q else 0)
    + (if j = d then g else 0) + (if j = 1 then h else 0)
  have pick (f : ℕ → ℤ) : ∑ j ∈ range (d+2), c j * f j =
      ((q:ℤ)^s * lam - g * (q:ℤ)^d - h * q) * f 0 + g * f d + h * f 1 := by
    simp only [c, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_range]
    simp
  refine ⟨i, hiM, s, d+2, c, ?_, ?_, ?_⟩
  · rw [pick]; ring
  · rw [pick fun j => S (i+j), rep]
    simp only [Nat.add_zero]
    ring
  · have g0R : (0:ℝ) ≤ g := by exact_mod_cast g0
    have h0R : (0:ℝ) ≤ h := by exact_mod_cast h0
    have le : ∑ j ∈ range (d+2), |(c j : ℝ)| * (q:ℝ)^j ≤
        |(q:ℝ)^s * lam - g * (q:ℝ)^d - h * q| + g * (q:ℝ)^d + h * q := by
      calc ∑ j ∈ range (d+2), |(c j : ℝ)| * (q:ℝ)^j
          ≤ ∑ j ∈ range (d+2),
            ((if j = 0 then |(q:ℝ)^s * lam - g * (q:ℝ)^d - h * q| else 0) * (q:ℝ)^j
              + (if j = d then (g:ℝ) else 0) * (q:ℝ)^j + (if j = 1 then (h:ℝ) else 0) * (q:ℝ)^j) := by
            refine sum_le_sum fun j _ => ?_
            rw [← add_mul, ← add_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simp only [c]
            push_cast
            refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
            · split_ifs <;> simp
            · split_ifs <;> simp [abs_of_nonneg g0R]
            · split_ifs <;> simp [abs_of_nonneg h0R]
        _ = _ := by
            simp only [ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_range]
            simp
    have gap := (sub_pos.mpr (hS.lt_limit hq lx i)).le
    calc _ ≤ ((1+1) * lam * (q:ℝ)^s) * (Kx - (S i : ℝ) / (q:ℝ)^i) :=
          mul_le_mul_of_nonneg_right (le.trans nor) gap
      _ = (2 * (lam:ℝ) * (Kx - (S i : ℝ) / (q:ℝ)^i)) * (q:ℝ)^s := by ring
      _ ≤ δ * (q:ℝ)^s := mul_le_mul_of_nonneg_right hi.le (by positivity)

section Collatz

open HLScopeFilter HLScopeScore HLScopeLagScore

variable {x e y f : ℕ → ℕ}

theorem rec_of_marks (h : Marks x e) : Rec 3 (fun i => (scaled x e i : ℤ)) (date e) where
  inc := h.inc
  step i := by
    have := h.update i
    simp only [power] at this
    exact_mod_cast this
  dvd i := by
    have : 2^(date e i) ∣ scaled x e i := by
      unfold scaled power
      exact dvd_mul_right _ _
    exact_mod_cast this

theorem limit_of_marks (h : Marks x e) (hp : 0 < x 0) (hu : HasUnboundedOrbit (x 0)) :
    Tendsto (fun i => (((scaled x e i : ℕ) : ℤ) : ℝ) / ((3:ℕ):ℝ)^i) atTop
      (𝓝 (shortcutLimitScore (x 0))) := by
  simpa using endpoint_limit h hp hu

/-- For two positive escaping starts the only content of a tame lagged
certificate family is the rational score identity. -/
theorem marks_cofinal_iff (hx : Marks x e) (hy : Marks y f)
    (px : 0 < x 0) (ux : HasUnboundedOrbit (x 0))
    (py : 0 < y 0) (uy : HasUnboundedOrbit (y 0)) {A lam : ℕ} (hl : 0 < lam) :
    Cofinal 3 (fun i => (scaled x e i : ℤ)) (fun i => (scaled y f i : ℤ))
        (shortcutLimitScore (x 0)) A lam ↔
      (A:ℝ) * shortcutLimitScore (y 0) = lam * shortcutLimitScore (x 0) :=
  cofinal_iff (by norm_num) (rec_of_marks hx) (rec_of_marks hy)
    (limit_of_marks hx px ux) (limit_of_marks hy py uy) hl

/-- At a least score, a tame lagged family can only have a ratio at least one. -/
theorem least_no_cheaper (hm : Least (x 0)) (hx : Marks x e) (hy : Marks y f)
    (py : 0 < y 0) (uy : HasUnboundedOrbit (y 0)) {A lam : ℕ} (hl : 0 < lam)
    (h : Cofinal 3 (fun i => (scaled x e i : ℤ)) (fun i => (scaled y f i : ℤ))
        (shortcutLimitScore (x 0)) A lam) : A ≤ lam := by
  have id := (marks_cofinal_iff hx hy hm.pos hm.escapes py uy hl).mp h
  have le := hm.minimal _ py uy
  have : (A:ℝ) * shortcutLimitScore (x 0) ≤ lam * shortcutLimitScore (x 0) := by
    rw [← id]
    exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg A)
  exact_mod_cast le_of_mul_le_mul_right this hm.score_pos

end Collatz

#print axioms cofinal_iff
#print axioms marks_cofinal_iff
#print axioms least_no_cheaper

end CollatzConjecture.LaggedCertificate
