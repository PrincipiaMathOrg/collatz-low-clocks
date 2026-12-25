import Mathlib

/- Resonant block isolation: abstract energy-decay core.
Staged slice of lean-8a9297b0cc86. The concrete arc/epsilon geometry,
the G=12 block definition, NR-SG and the UF-mix identification are NOT
established here. This file proves the implication once those
interfaces supply: (i) no two consecutive resonant blocks, (ii) energy
does not increase on a resonant block, (iii) energy contracts by a
factor `ρ ∈ [0,1)` on a non-resonant block. Then energy contracts by
`ρ` over every two consecutive blocks, `E (2k) ≤ ρ^k * E 0`, and
`E n → 0`. Collatz is not proved; neither open step is discharged. -/

namespace CollatzConjecture.ResonantBlockCore

open Filter Topology

variable {E : ℕ → ℝ} {res : ℕ → Prop} {ρ : ℝ}

/-- Two-step contraction from resonant isolation. -/
theorem two_step_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hiso : ∀ n, res n → ¬ res (n + 1))
    (hres : ∀ n, res n → E (n + 1) ≤ E n)
    (hnon : ∀ n, ¬ res n → E (n + 1) ≤ ρ * E n)
    (hE : ∀ n, 0 ≤ E n) (n : ℕ) :
    E (n + 2) ≤ ρ * E n := by
  by_cases hn : res n
  · have h1 : E (n + 1) ≤ E n := hres n hn
    have h2 : E (n + 2) ≤ ρ * E (n + 1) := by
      have h := hnon (n + 1) (hiso n hn)
      rwa [show n + 1 + 1 = n + 2 from rfl] at h
    exact le_trans h2 (mul_le_mul_of_nonneg_left h1 hρ0)
  · have h1 : E (n + 1) ≤ ρ * E n := hnon n hn
    by_cases hn1 : res (n + 1)
    · have h2 : E (n + 2) ≤ E (n + 1) := by
        have h := hres (n + 1) hn1
        rwa [show n + 1 + 1 = n + 2 from rfl] at h
      exact le_trans h2 h1
    · have h2 : E (n + 2) ≤ ρ * E (n + 1) := by
        have h := hnon (n + 1) hn1
        rwa [show n + 1 + 1 = n + 2 from rfl] at h
      calc E (n + 2) ≤ ρ * E (n + 1) := h2
        _ ≤ ρ * (ρ * E n) := mul_le_mul_of_nonneg_left h1 hρ0
        _ ≤ ρ * E n := by
            have hρρ : ρ * ρ ≤ ρ := by
              have := mul_le_mul_of_nonneg_left hρ1 hρ0
              simpa using this
            calc ρ * (ρ * E n) = (ρ * ρ) * E n := by ring
              _ ≤ ρ * E n :=
                  mul_le_mul_of_nonneg_right hρρ (hE n)

/-- Even-time geometric decay. -/
theorem even_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hiso : ∀ n, res n → ¬ res (n + 1))
    (hres : ∀ n, res n → E (n + 1) ≤ E n)
    (hnon : ∀ n, ¬ res n → E (n + 1) ≤ ρ * E n)
    (hE : ∀ n, 0 ≤ E n) (k : ℕ) :
    E (2 * k) ≤ ρ ^ k * E 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep := two_step_le hρ0 hρ1 hiso hres hnon hE (2 * k)
      have he : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [he]
      calc E (2 * k + 2) ≤ ρ * E (2 * k) := hstep
        _ ≤ ρ * (ρ ^ k * E 0) :=
            mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * E 0 := by ring

/-- Odd-time geometric decay from the even bound and one step. -/
theorem odd_le (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hiso : ∀ n, res n → ¬ res (n + 1))
    (hres : ∀ n, res n → E (n + 1) ≤ E n)
    (hnon : ∀ n, ¬ res n → E (n + 1) ≤ ρ * E n)
    (hE : ∀ n, 0 ≤ E n) (k : ℕ) :
    E (2 * k + 1) ≤ ρ ^ k * E 0 := by
  have heven := even_le hρ0 hρ1 hiso hres hnon hE k
  by_cases hk : res (2 * k)
  · exact le_trans (hres (2 * k) hk) heven
  · have h1 := hnon (2 * k) hk
    calc E (2 * k + 1) ≤ ρ * E (2 * k) := h1
      _ ≤ ρ * (ρ ^ k * E 0) := mul_le_mul_of_nonneg_left heven hρ0
      _ ≤ ρ ^ k * E 0 := by
          have hρk : ρ * ρ ^ k ≤ ρ ^ k := by
            calc ρ * ρ ^ k = ρ ^ (k + 1) := by ring
              _ ≤ ρ ^ k := by
                  apply pow_le_pow_of_le_one hρ0 hρ1
                  omega
          calc ρ * (ρ ^ k * E 0) = (ρ * ρ ^ k) * E 0 := by ring
            _ ≤ ρ ^ k * E 0 :=
                mul_le_mul_of_nonneg_right hρk (hE 0)

/-- Energy tends to zero: the UF-mix-facing decay conclusion, given the
interface hypotheses above. -/
theorem tendsto_zero (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hiso : ∀ n, res n → ¬ res (n + 1))
    (hres : ∀ n, res n → E (n + 1) ≤ E n)
    (hnon : ∀ n, ¬ res n → E (n + 1) ≤ ρ * E n)
    (hE : ∀ n, 0 ≤ E n) :
    Tendsto E atTop (𝓝 0) := by
  have hbound : ∀ n, E n ≤ ρ ^ (n / 2) * E 0 := by
    intro n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hd : (k + k) / 2 = k := by omega
      rw [hd]
      have he : k + k = 2 * k := by ring
      rw [he]
      exact even_le hρ0 hρ1.le hiso hres hnon hE k
    · have hd : (2 * k + 1) / 2 = k := by omega
      rw [hd]
      exact odd_le hρ0 hρ1.le hiso hres hnon hE k
  apply squeeze_zero hE hbound
  have hpow : Tendsto (fun n : ℕ => ρ ^ (n / 2)) atTop (𝓝 0) := by
    apply Tendsto.comp (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1)
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨2 * b, fun n hn => by omega⟩
  simpa using hpow.mul_const (E 0)

end CollatzConjecture.ResonantBlockCore
