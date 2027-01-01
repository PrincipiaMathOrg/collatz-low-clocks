import Mathlib
import Collatz.Community.Ledger.TwoThetaEpsTsumShiftStrict

/- Companion to TwoThetaEpsTsumShiftStrict: factor
strict shifted tsum succ/pos-lt and strict decay
packaging for both thetas, a068 Below consumer.
Arithmetic only; cylinder/delta/Below/cap NOT claimed.
Draft lean-e 2026-12-19, submit only after
TsumShiftStrict lands. -/

theorem factor_eps_43_prod_geom_tsum_shift_succ_lt
    (k : ℕ) :
    ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5)
          ^ (n + (k + 1))
      < ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5)
          ^ (n + k) :=
  factor_eps_43_prod_geom_tsum_shift_strictAnti
    (Nat.lt_succ_self k)

theorem factor_eps_116_prod_geom_tsum_shift_succ_lt
    (k : ℕ) :
    ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + (k + 1))
      < ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k) :=
  factor_eps_116_prod_geom_tsum_shift_strictAnti
    (Nat.lt_succ_self k)

theorem factor_eps_43_prod_geom_tsum_shift_pos_lt
    {k : ℕ} (hk : 0 < k) :
    0 < ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
      ∧ ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k)
        < 1 / (1 - fAEps (4 / 3) 5 * fDEps (4 / 3) 5) :=
  ⟨factor_eps_43_prod_geom_tsum_shift_pos k,
    factor_eps_43_prod_geom_tsum_shift_lt hk⟩

theorem factor_eps_116_prod_geom_tsum_shift_pos_lt
    {k : ℕ} (hk : 0 < k) :
    0 < ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
      ∧ ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k)
        < 1 / (1 - fAEps (11 / 6) (35 / 4)
            * fDEps (11 / 6) (35 / 4)) :=
  ⟨factor_eps_116_prod_geom_tsum_shift_pos k,
    factor_eps_116_prod_geom_tsum_shift_lt hk⟩

theorem factor_eps_43_prod_geom_tsum_shift_strictDecay :
    (∀ k : ℕ, ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5)
          ^ (n + (k + 1))
      < ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
    ∧ Filter.Tendsto
      (fun k : ℕ => ∑' n : ℕ,
        (fAEps (4 / 3) 5 * fDEps (4 / 3) 5) ^ (n + k))
      Filter.atTop (nhds 0) :=
  ⟨factor_eps_43_prod_geom_tsum_shift_succ_lt,
    factor_eps_43_prod_geom_tsum_shift_tendsto_zero⟩

theorem factor_eps_116_prod_geom_tsum_shift_strictDecay :
    (∀ k : ℕ, ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + (k + 1))
      < ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k))
    ∧ Filter.Tendsto
      (fun k : ℕ => ∑' n : ℕ,
        (fAEps (11 / 6) (35 / 4)
          * fDEps (11 / 6) (35 / 4)) ^ (n + k))
      Filter.atTop (nhds 0) :=
  ⟨factor_eps_116_prod_geom_tsum_shift_succ_lt,
    factor_eps_116_prod_geom_tsum_shift_tendsto_zero⟩
