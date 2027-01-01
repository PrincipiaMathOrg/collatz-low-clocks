import Collatz.Community.Ledger.TriplingFullHorizonProgression

/-!
# Shared odd-extension length for a finite pool of affine sources

Fix a common parameter `t` and finitely many sources `n_j = N_j + q_j t`
(`q_j > 0`), indexed by `Fin (m+1)` with pivot `0`. Put `h_j = v₂(q_j)`,
`u_j = T^[h_j] N_j + 1` and `d_j = shortcutSlope h_j N_j * (q_j / 2^h_j)`
(odd). Then `T^[h_j] n_j + 1 = u_j + d_j t` (`shift`). For every `k`:

* `common_iff`: some `t ∈ [2^k, 2^(k+1))` makes all `2^k ∣ T^[h_j] n_j + 1`
  exactly when `2^k ∣ d₀ u_j - d_j u₀` for every `j`. The necessity half
  (`det_dvd_of_common`) holds for every `t`, inside or outside the window.
* `all_lengths_iff`: every length is achievable exactly when all
  determinants vanish.
* `shared_live`: if the determinants vanish and every forced prefix is
  noncontracting, then arbitrarily large common `t` make every `n_j` `Live`
  through its own binary horizon. This is the joint form of
  `FullHorizonOccupancy.progression_iff`.

The statement concerns support only: it decides when the sources of a finite
pool can be live at the same parent parameter, and says nothing about the
comparisons themselves. The mathematics was proposed by @edwinhou
(part lean-4c8d5cd10799).
-/

namespace CollatzConjecture.FullHorizonSharedLength

open Function FullHorizonOccupancy

/-- The exact power of two in a stride. -/
abbrev height (q : ℕ) : ℕ := q.factorization 2

/-- The odd part of a stride. -/
abbrev oddPart (q : ℕ) : ℕ := q / 2 ^ height q

theorem stride_eq (q : ℕ) : q = 2 ^ height q * oddPart q :=
  (Nat.ordProj_mul_ordCompl_eq_self q 2).symm

theorem oddPart_odd {q : ℕ} (hq : 0 < q) : Odd (oddPart q) := by
  obtain ⟨v, hv, ho⟩ := odd_factor q hq
  have : oddPart q = v :=
    Nat.div_eq_of_eq_mul_right (by positivity) hv
  rw [this]; exact ho

/-- `u = T^[h] N + 1`, the terminal value of the forced prefix plus one. -/
def u (N q : ℕ) : ℕ := shortcutStep^[height q] N + 1

/-- `d = shortcutSlope h N * (q / 2^h)`, the slope in `t` of the forced prefix. -/
def d (N q : ℕ) : ℕ := shortcutSlope (height q) N * oddPart q

theorem d_odd {N q : ℕ} (hq : 0 < q) : Odd (d N q) := by
  unfold d
  rw [shortcutSlope_eq_three_pow]
  exact ((show Odd (3:ℕ) by decide).pow).mul (oddPart_odd hq)

/-- The forced prefix is affine in the parameter: `T^[h](N+q t) + 1 = u + d t`. -/
theorem shift (N q t : ℕ) :
    shortcutStep^[height q] (N + q * t) + 1 = u N q + d N q * t := by
  have hqv := stride_eq q
  unfold u d
  generalize height q = h at hqv ⊢
  generalize oddPart q = v at hqv ⊢
  subst hqv
  have hmod : N + 2 ^ h * v * t ≡ N [MOD 2 ^ h] := by
    simp [Nat.ModEq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  have h1 := affine_identity_of_modEq hmod
  have h2 := affine_identity h N
  have e : 2 ^ h * shortcutStep^[h] (N + 2 ^ h * v * t) =
      2 ^ h * (shortcutStep^[h] N + shortcutSlope h N * v * t) := by
    rw [h1, Nat.mul_add, Nat.mul_add, h2]; ring
  have e' := Nat.eq_of_mul_eq_mul_left (by positivity) e
  rw [e']; ring

/-- An odd coefficient hits any class modulo `2^k` with a residue below `2^k`. -/
theorem small_dyadic_solution (a b k : ℕ) (ha : Odd a) :
    ∃ r < 2 ^ k, 2 ^ k ∣ b + a * r := by
  induction k with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨r, hr, w, hw⟩ := ih
    rcases Nat.even_or_odd w with he | ho
    · obtain ⟨j, hj⟩ := he
      refine ⟨r, by rw [pow_succ]; omega, j, ?_⟩
      rw [hw, hj, pow_succ]
      ring
    · obtain ⟨j, hj⟩ := ho.add_odd ha
      refine ⟨r + 2^k, by rw [pow_succ]; omega, j, ?_⟩
      calc
        b + a * (r + 2^k) = (b + a*r) + 2^k*a := by ring
        _ = 2^k * (w+a) := by rw [hw]; ring
        _ = 2^(k+1) * j := by rw [hj, pow_succ]; ring

variable {m : ℕ} (N q : Fin (m+1) → ℕ)

/-- The pivot determinant `d₀ u_j - d_j u₀`. -/
def det (j : Fin (m+1)) : ℤ :=
  (d (N 0) (q 0) : ℤ) * u (N j) (q j) - (d (N j) (q j) : ℤ) * u (N 0) (q 0)

/-- The common odd-run condition at length `k` and parameter `t`. -/
def Common (k t : ℕ) : Prop :=
  ∀ j, 2 ^ k ∣ shortcutStep^[height (q j)] (N j + q j * t) + 1

/-- Necessity, for every parameter `t`: a common length `k` forces `2^k` to
divide every pivot determinant. -/
theorem det_dvd_of_common {k t : ℕ} (h : Common N q k t) (j : Fin (m+1)) :
    (2:ℤ) ^ k ∣ det N q j := by
  have h0 := h 0
  have hj := h j
  rw [shift] at h0 hj
  have h0' : (2:ℤ) ^ k ∣ (u (N 0) (q 0) : ℤ) + d (N 0) (q 0) * t := by exact_mod_cast h0
  have hj' : (2:ℤ) ^ k ∣ (u (N j) (q j) : ℤ) + d (N j) (q j) * t := by exact_mod_cast hj
  have e : det N q j = (d (N 0) (q 0) : ℤ) * ((u (N j) (q j) : ℤ) + d (N j) (q j) * t)
      - (d (N j) (q j) : ℤ) * ((u (N 0) (q 0) : ℤ) + d (N 0) (q 0) * t) := by
    unfold det; ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right hj' _) (dvd_mul_of_dvd_right h0' _)

/-- Sufficiency, with a parameter in the window `[2^k, 2^(k+1))`. -/
theorem common_of_det {k : ℕ} (hq : ∀ j, 0 < q j)
    (hD : ∀ j, (2:ℤ) ^ k ∣ det N q j) :
    ∃ t, 2 ^ k ≤ t ∧ t < 2 * 2 ^ k ∧ Common N q k t := by
  obtain ⟨r, hr, hdiv⟩ :=
    small_dyadic_solution (d (N 0) (q 0)) (u (N 0) (q 0)) k (d_odd (hq 0))
  refine ⟨r + 2 ^ k, by omega, by omega, fun j => ?_⟩
  rw [shift]
  have hcop : Nat.Coprime (2 ^ k) (d (N 0) (q 0)) :=
    Nat.Coprime.pow_left k (Nat.coprime_two_left.mpr (d_odd (hq 0)))
  apply hcop.dvd_of_dvd_mul_right
  have hdz : (2:ℤ) ^ k ∣ (u (N 0) (q 0) : ℤ) + d (N 0) (q 0) * r := by exact_mod_cast hdiv
  have h1 : (2:ℤ) ^ k ∣
      ((u (N j) (q j) : ℤ) + d (N j) (q j) * (r + 2 ^ k)) * d (N 0) (q 0) := by
    have e : ((u (N j) (q j) : ℤ) + d (N j) (q j) * (r + 2 ^ k)) * d (N 0) (q 0) =
        det N q j + d (N j) (q j) * ((u (N 0) (q 0) : ℤ) + d (N 0) (q 0) * r)
          + 2 ^ k * (d (N 0) (q 0) * d (N j) (q j)) := by
      unfold det; ring
    rw [e]
    exact dvd_add (dvd_add (hD j) (dvd_mul_of_dvd_right hdz _)) (dvd_mul_right _ _)
  exact_mod_cast h1

/-- **Exact shared length.** For every `k`, a common odd extension of length
`k` exists with parameter in `[2^k, 2^(k+1))` iff `2^k` divides every pivot
determinant `d₀ u_j - d_j u₀`. -/
theorem common_iff (k : ℕ) (hq : ∀ j, 0 < q j) :
    (∃ t, 2 ^ k ≤ t ∧ t < 2 * 2 ^ k ∧ Common N q k t) ↔
      ∀ j, (2:ℤ) ^ k ∣ det N q j :=
  ⟨fun ⟨_, _, _, h⟩ => det_dvd_of_common N q h, common_of_det N q hq⟩

private theorem eq_zero_of_forall_two_pow_dvd {z : ℤ} (h : ∀ k : ℕ, (2:ℤ) ^ k ∣ z) :
    z = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h z.natAbs)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

/-- **Arbitrary common lengths.** Every length `k` is achievable by a common
parameter exactly when all pivot determinants vanish. -/
theorem all_lengths_iff (hq : ∀ j, 0 < q j) :
    (∀ k, ∃ t, 2 ^ k ≤ t ∧ t < 2 * 2 ^ k ∧ Common N q k t) ↔ ∀ j, det N q j = 0 := by
  constructor
  · intro h j
    exact eq_zero_of_forall_two_pow_dvd fun k => (common_iff N q k hq).mp (h k) j
  · intro h k
    exact (common_iff N q k hq).mpr fun j => by rw [h j]; exact dvd_zero _

/-- **Nonzero determinants bound only this synchronized extension.** If `2^k`
does not divide some determinant, then no parameter at all gives the common
length `k`. -/
theorem no_common_of_not_dvd {k : ℕ} (j : Fin (m+1)) (hj : ¬ (2:ℤ) ^ k ∣ det N q j)
    (t : ℕ) : ¬ Common N q k t :=
  fun h => hj (det_dvd_of_common N q h j)

private theorem witness_length {N q t k : ℕ} (hq : 0 < q)
    (ht : 2^k ≤ t) (ht' : t < 2*2^k) :
    Nat.log2 (N+q*t) + 1 ≤ k + (Nat.log2 (N+2*q)+1) := by
  have hp : 0 < 2^k := pow_pos (by decide) _
  have htpos : 0 < t := by omega
  have hn : 0 < N + q*t := by positivity
  have hN : N ≤ N*2^k := by simpa using Nat.mul_le_mul_left N (show 1 ≤ 2^k by omega)
  have hqt := Nat.mul_lt_mul_of_pos_left ht' hq
  have hlt : N+q*t < (N+2*q)*2^k := by nlinarith
  have hbits := Nat.mul_lt_mul_of_pos_right (Nat.lt_log2_self (n := N+2*q)) hp
  have hpow : N+q*t < 2^(k+(Nat.log2 (N+2*q)+1)) := by
    rw [pow_add]
    simpa only [mul_comm (2^(Nat.log2 (N+2*q)+1)) (2^k)] using hlt.trans hbits
  exact (Nat.log2_lt (by omega : N+q*t ≠ 0)).2 hpow

/-- **Simultaneous full-horizon survival.** If all pivot determinants vanish
and every forced prefix is noncontracting, arbitrarily large common
parameters make every source live through its own binary horizon. The growth
budget is the maximum of the individual source budgets. -/
theorem shared_live (hq : ∀ j, 0 < q j) (hdet : ∀ j, det N q j = 0)
    (hpre : ∀ j, ∀ i ≤ height (q j), 2 ^ i ≤ shortcutSlope i (N j)) :
    ∀ K, ∃ t, K < t ∧ ∀ j, Live (N j + q j * t) := by
  intro K
  let C : ℕ := Finset.univ.sup fun j => Nat.log2 (N j + 2 * q j) + 1
  obtain ⟨k, hk, hg⟩ := exists_odd_tail_length C K
  obtain ⟨t, ht, ht', hdiv⟩ :=
    common_of_det N q (k := k) hq fun j => by rw [hdet j]; exact dvd_zero _
  have hkt : k < t := lt_of_lt_of_le Nat.lt_two_pow_self ht
  refine ⟨t, by omega, fun j => ?_⟩
  have htpos : 0 < t := by omega
  have hn : 0 < N j + q j * t := Nat.add_pos_right _ (Nat.mul_pos (hq j) htpos)
  have hforced : ∀ i ≤ height (q j), N j + q j * t ≤ shortcutStep^[i] (N j + q j * t) := by
    intro i hi
    obtain ⟨c, hc⟩ := (pow_dvd_pow 2 hi).trans (Nat.ordProj_dvd (q j) 2)
    have hmod : N j + q j * t ≡ N j [MOD 2 ^ i] := by
      rw [hc]; simp [Nat.ModEq, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    exact prefix_no_drop hmod (hpre j i hi)
  have hCj : Nat.log2 (N j + 2 * q j) + 1 ≤ C :=
    Finset.le_sup (f := fun j => Nat.log2 (N j + 2 * q j) + 1) (Finset.mem_univ j)
  have hlen := witness_length (N := N j) (hq j) ht ht'
  have hgj : 2 ^ (k + (Nat.log2 (N j + 2 * q j) + 1)) ≤ 3 ^ k :=
    (Nat.pow_le_pow_right (by decide) (by omega)).trans hg
  exact ⟨hn, full_horizon_of_odd_tail hn hforced (hdiv j) (by omega) hgj⟩

end CollatzConjecture.FullHorizonSharedLength
