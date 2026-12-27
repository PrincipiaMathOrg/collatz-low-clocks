import Mathlib

/-!
# Total balanced comparison mass on finite Fits blocks

Standalone formalization of the thinness count for balanced links
`3^(q+2) * w = 2^p * (89 + 1296 * k) + 1`, `2^q * w = 17 + 243 * v`
with `q ≥ 77` and balance `2^(p+q) ≤ 3^q ≤ (3/2) * 2^(p+q)`.
On a block `k = k₀ + 2^(4N+100) * i`, `i < 3^N`, whose members satisfy
the Fits upper bound `17 + 243 * k < 2^(4N+100) * 3^(N+5)`, the share of
indices admitting a link is at most
`3^(-137) / (1 - 3^(-90)) + (6N+110) / 3^N`.
-/

namespace CollatzConjecture.SparseBalancedMass

open Finset

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- A balanced link at address `k`, as in the delegating note. -/
def Link (k p q w v : ℕ) : Prop :=
  77 ≤ q ∧ 2 ^ (p + q) ≤ 3 ^ q ∧ 2 * 3 ^ q ≤ 3 * 2 ^ (p + q) ∧
    3 ^ (q + 2) * w = 2 ^ p * (89 + 1296 * k) + 1 ∧ 2 ^ q * w = 17 + 243 * v

/-- An address admits a balanced link for some parameters. -/
def Bad (k : ℕ) : Prop := ∃ p q w v, Link k p q w v

private theorem fin54_check :
    ∀ r : Fin 54, 81 ∣ 89 * 2 ^ (r : ℕ) + 1 → (r : ℕ) = 24 := by decide

/-- The divisibility forced by a link pins `p` modulo `54`. -/
theorem p_mod54 {p : ℕ} (h : 81 ∣ 89 * 2 ^ p + 1) : p % 54 = 24 := by
  have h54 : (2 : ℕ) ^ 54 ≡ 1 [MOD 81] := by decide
  have hpow : (2 : ℕ) ^ p ≡ 2 ^ (p % 54) [MOD 81] := by
    conv_lhs => rw [← Nat.div_add_mod p 54]
    rw [pow_add, pow_mul]
    calc ((2 : ℕ) ^ 54) ^ (p / 54) * 2 ^ (p % 54)
        ≡ 1 ^ (p / 54) * 2 ^ (p % 54) [MOD 81] :=
          Nat.ModEq.mul (Nat.ModEq.pow _ h54) (Nat.ModEq.refl _)
      _ ≡ 2 ^ (p % 54) [MOD 81] := by rw [one_pow, one_mul]
  have hdvd : 81 ∣ 89 * 2 ^ (p % 54) + 1 := by
    have hmod : 89 * 2 ^ p + 1 ≡ 89 * 2 ^ (p % 54) + 1 [MOD 81] :=
      Nat.ModEq.add (Nat.ModEq.mul (Nat.ModEq.refl 89) hpow) (Nat.ModEq.refl 1)
    exact (Nat.modEq_zero_iff_dvd).mp (hmod.symm.trans ((Nat.modEq_zero_iff_dvd).mpr h))
  exact fin54_check ⟨p % 54, Nat.mod_lt _ (by norm_num)⟩ hdvd

/-- A link forces `81 ∣ 89 * 2^p + 1`, hence `p % 54 = 24`. -/
theorem link_p_mod54 {k p q w v : ℕ} (h : Link k p q w v) : p % 54 = 24 := by
  obtain ⟨hq, -, -, heq, -⟩ := h
  apply p_mod54
  have h81 : (81 : ℕ) ∣ 3 ^ (q + 2) * w := by
    refine ⟨3 ^ (q - 2) * w, ?_⟩
    have he : 3 ^ (q + 2) = 81 * 3 ^ (q - 2) := by
      rw [show (81 : ℕ) = 3 ^ 4 by norm_num, ← pow_add]
      congr 1
      omega
    rw [he]; ring
  rw [heq] at h81
  have h1296 : (81 : ℕ) ∣ 2 ^ p * (1296 * k) := by
    use 2 ^ p * 16 * k
    ring
  have hsplit : 2 ^ p * (89 + 1296 * k) + 1 = (89 * 2 ^ p + 1) + 2 ^ p * (1296 * k) := by ring
  rw [hsplit] at h81
  obtain ⟨a, ha⟩ := h81
  obtain ⟨b, hb⟩ := h1296
  exact ⟨a - b, by omega⟩

/-- Balance and `q ≥ 77` force `p ≥ 78`. -/
theorem p_ge78 {p q : ℕ} (hq : 77 ≤ q) (hmod : p % 54 = 24)
    (hhi : 2 * 3 ^ q ≤ 3 * 2 ^ (p + q)) : 78 ≤ p := by
  by_contra hp
  push_neg at hp
  have hp24 : p ≤ 24 := by omega
  obtain ⟨d, rfl⟩ : ∃ d, q = 77 + d := ⟨q - 77, by omega⟩
  have h1 : 6 * 3 ^ (76 + d) ≤ 6 * 2 ^ (100 + d) := by
    have e1 : 2 * 3 ^ (77 + d) = 6 * 3 ^ (76 + d) := by
      rw [show 77 + d = (76 + d) + 1 by omega, pow_succ]; ring
    have e2 : 3 * 2 ^ (p + (77 + d)) ≤ 6 * 2 ^ (100 + d) := by
      have hle : 2 ^ (p + (77 + d)) ≤ 2 ^ (101 + d) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      calc 3 * 2 ^ (p + (77 + d)) ≤ 3 * 2 ^ (101 + d) := by
            exact Nat.mul_le_mul_left 3 hle
        _ = 6 * 2 ^ (100 + d) := by
            rw [show 101 + d = (100 + d) + 1 by omega, pow_succ]; ring
    omega
  have h2 : 3 ^ (76 + d) ≤ 2 ^ (100 + d) :=
    Nat.le_of_mul_le_mul_left h1 (by norm_num)
  have h3 : (2 : ℕ) ^ (100 + d) < 3 ^ (76 + d) := by
    rw [pow_add, pow_add]
    have ha : (2 : ℕ) ^ 100 < 3 ^ 76 := by norm_num
    have hb : (2 : ℕ) ^ d ≤ 3 ^ d := Nat.pow_le_pow_left (by norm_num) d
    calc 2 ^ 100 * 2 ^ d < 3 ^ 76 * 2 ^ d := by
          exact mul_lt_mul_of_pos_right ha (by positivity)
      _ ≤ 3 ^ 76 * 3 ^ d := Nat.mul_le_mul_left _ hb
  omega

/-- Balance and `p ≥ 78` force `q ≥ 134`. -/
theorem q_ge134 {p q : ℕ} (hp : 78 ≤ p) (hlo : 2 ^ (p + q) ≤ 3 ^ q) :
    134 ≤ q := by
  by_contra hq
  push_neg at hq
  have h1 : (2 : ℕ) ^ 211 ≤ 3 ^ 133 := by
    calc (2 : ℕ) ^ 211 = 2 ^ (78 + q) * 2 ^ (133 - q) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ 3 ^ q * 2 ^ (133 - q) := by
          apply Nat.mul_le_mul_right
          exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlo
      _ ≤ 3 ^ q * 3 ^ (133 - q) := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by norm_num) _
      _ = 3 ^ 133 := by rw [← pow_add]; congr 1; omega
  have h2 : (3 : ℕ) ^ 133 < 2 ^ 211 := by norm_num
  omega

/-- For fixed `q`, balance determines `p` uniquely. -/
theorem p_unique {p p' q : ℕ}
    (hlo : 2 ^ (p + q) ≤ 3 ^ q) (hhi : 2 * 3 ^ q ≤ 3 * 2 ^ (p + q))
    (hlo' : 2 ^ (p' + q) ≤ 3 ^ q) (hhi' : 2 * 3 ^ q ≤ 3 * 2 ^ (p' + q)) :
    p = p' := by
  by_contra hne
  wlog hlt : p < p' generalizing p p' with H
  · exact H hlo' hhi' hlo hhi (Ne.symm hne) (by omega)
  have h1 : 2 ^ (p + q + 1) ≤ 3 ^ q :=
    le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hlo'
  have h2 : 4 * 2 ^ (p + q) ≤ 3 * 2 ^ (p + q) := by
    have e : 2 ^ (p + q + 1) = 2 * 2 ^ (p + q) := by rw [pow_succ]; ring
    omega
  have hpos : 0 < 2 ^ (p + q) := by positivity
  omega


/-- Distinct feasible `q` values differ by at least `90`. -/
theorem q_gap {p p' q q' : ℕ} (hq : 77 ≤ q) (hq' : 77 ≤ q')
    (hmod : p % 54 = 24) (hmod' : p' % 54 = 24)
    (hlo : 2 ^ (p + q) ≤ 3 ^ q) (hhi : 2 * 3 ^ q ≤ 3 * 2 ^ (p + q))
    (hlo' : 2 ^ (p' + q') ≤ 3 ^ q') (hhi' : 2 * 3 ^ q' ≤ 3 * 2 ^ (p' + q'))
    (hlt : q < q') : q + 90 ≤ q' := by
  obtain ⟨d, hd⟩ : ∃ d, q' = q + d ∧ 1 ≤ d := ⟨q' - q, by omega, by omega⟩
  obtain ⟨rfl, hd1⟩ := hd
  have hpp : p < p' := by
    by_contra hle
    push_neg at hle
    have key : 2 * 3 ^ d ≤ 3 * 2 ^ d := by
      have h1 : 2 * 3 ^ (q + d) ≤ 3 * 2 ^ (p + q + d) := by
        refine le_trans hhi' (Nat.mul_le_mul_left 3 ?_)
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 : (2 * 3 ^ d) * 3 ^ q ≤ (3 * 2 ^ d) * 3 ^ q := by
        calc (2 * 3 ^ d) * 3 ^ q = 2 * 3 ^ (q + d) := by rw [pow_add]; ring
          _ ≤ 3 * 2 ^ (p + q + d) := h1
          _ = 3 * 2 ^ d * 2 ^ (p + q) := by
              rw [show p + q + d = (p + q) + d by omega, pow_add]; ring
          _ ≤ 3 * 2 ^ d * 3 ^ q := Nat.mul_le_mul_left _ hlo
          _ = (3 * 2 ^ d) * 3 ^ q := by ring
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    rcases (show d = 1 ∨ 2 ≤ d by omega) with rfl | hd2
    · -- equality case: 3^q = 2^(p+q), impossible by parity
      have h3 : 3 ^ q ≤ 2 ^ (p + q) := by
        have h1 : 2 * 3 ^ (q + 1) ≤ 3 * 2 ^ (p + q + 1) := by
          refine le_trans hhi' (Nat.mul_le_mul_left 3 ?_)
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ, pow_succ] at h1
        nlinarith [h1]
      have heq : 3 ^ q = 2 ^ (p + q) := le_antisymm h3 hlo
      have hodd : Odd (3 ^ q) := Odd.pow (by decide)
      have heven : Even (2 ^ (p + q)) := by
        apply Even.pow_of_ne_zero
        · exact even_two
        · omega
      rw [heq] at hodd
      obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := heven
      omega
    · obtain ⟨e, rfl⟩ : ∃ e, d = 2 + e := ⟨d - 2, by omega⟩
      rw [pow_add, pow_add] at key
      have hb : (2 : ℕ) ^ e ≤ 3 ^ e := Nat.pow_le_pow_left (by norm_num) e
      have hpos : 0 < 2 ^ e := by positivity
      nlinarith [key, hb, hpos]
  have hp54 : p + 54 ≤ p' := by omega
  by_contra hgap
  push_neg at hgap
  have hd89 : d ≤ 89 := by omega
  have key2 : 2 ^ (d + 55) ≤ 3 ^ (d + 1) := by
    have h1 : 2 ^ (p' + (q + d) + 1) ≤ 3 ^ (d + 1) * 2 ^ (p + q) := by
      calc 2 ^ (p' + (q + d) + 1) = 2 * 2 ^ (p' + (q + d)) := by
            rw [pow_succ]; ring
        _ ≤ 2 * 3 ^ (q + d) := Nat.mul_le_mul_left 2 hlo'
        _ = 3 ^ d * (2 * 3 ^ q) := by rw [pow_add]; ring
        _ ≤ 3 ^ d * (3 * 2 ^ (p + q)) := Nat.mul_le_mul_left _ hhi
        _ = 3 ^ (d + 1) * 2 ^ (p + q) := by rw [pow_succ]; ring
    have h2 : 2 ^ (p + q) * 2 ^ (d + 55) ≤ 2 ^ (p + q) * 3 ^ (d + 1) := by
      calc 2 ^ (p + q) * 2 ^ (d + 55) = 2 ^ (p + q + d + 55) := by
            rw [← pow_add, show p + q + (d + 55) = p + q + d + 55 by omega]
        _ ≤ 2 ^ (p' + (q + d) + 1) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ 3 ^ (d + 1) * 2 ^ (p + q) := h1
        _ = 2 ^ (p + q) * 3 ^ (d + 1) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  have h3 : (2 : ℕ) ^ 144 ≤ 3 ^ 90 := by
    calc (2 : ℕ) ^ 144 = 2 ^ (d + 55) * 2 ^ (89 - d) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ 3 ^ (d + 1) * 2 ^ (89 - d) := Nat.mul_le_mul_right _ key2
      _ ≤ 3 ^ (d + 1) * 3 ^ (89 - d) := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by norm_num) _
      _ = 3 ^ 90 := by rw [← pow_add]; congr 1; omega
  have h4 : (3 : ℕ) ^ 90 < 2 ^ 144 := by norm_num
  omega

/-- A link's helper address is strictly below the buyer address. -/
theorem link_v_lt {k p q w v : ℕ} (h : Link k p q w v) : v < k := by
  have hmod : p % 54 = 24 := link_p_mod54 h
  obtain ⟨hq, hlo, hhi, heq, heq2⟩ := h
  have hp : 1 ≤ p := by omega
  have hA : 2 ≤ 2 ^ p := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
  have key : 2 ^ p * (9 * (17 + 243 * v)) ≤ 2 ^ p * (89 + 1296 * k) + 1 := by
    have e1 : 2 ^ p * (9 * (17 + 243 * v)) = 9 * 2 ^ (p + q) * w := by
      rw [← heq2, pow_add]; ring
    have e2 : 9 * 3 ^ q * w = 2 ^ p * (89 + 1296 * k) + 1 := by
      have : 3 ^ (q + 2) * w = 9 * 3 ^ q * w := by rw [pow_add]; ring
      omega
    rw [e1]
    calc 9 * 2 ^ (p + q) * w ≤ 9 * 3 ^ q * w := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul_left 9 hlo
      _ = 2 ^ p * (89 + 1296 * k) + 1 := e2
  have h9 : 9 * (17 + 243 * v) ≤ 89 + 1296 * k := by
    by_contra hc
    push_neg at hc
    have hmul : 2 ^ p * (89 + 1296 * k + 1) ≤ 2 ^ p * (9 * (17 + 243 * v)) :=
      Nat.mul_le_mul_left _ hc
    nlinarith [key, hmul, hA]
  omega

/-- On a Fits block, a link's `q` is below `6N + 110`. -/
theorem link_q_lt {N k p q w v : ℕ} (h : Link k p q w v)
    (hfit : 17 + 243 * k < 2 ^ (4 * N + 100) * 3 ^ (N + 5)) :
    q < 6 * N + 110 := by
  have hvk : v < k := link_v_lt h
  obtain ⟨hq, hlo, hhi, heq, heq2⟩ := h
  have hw : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hpos
    · simp only [mul_zero] at heq2
      omega
    · exact hpos
  have h1 : 2 ^ q < 2 ^ (6 * N + 110) := by
    calc 2 ^ q ≤ 2 ^ q * w := Nat.le_mul_of_pos_right _ hw
      _ = 17 + 243 * v := heq2
      _ < 17 + 243 * k := by omega
      _ < 2 ^ (4 * N + 100) * 3 ^ (N + 5) := hfit
      _ ≤ 2 ^ (4 * N + 100) * 4 ^ (N + 5) := by
          apply Nat.mul_le_mul_left
          exact Nat.pow_le_pow_left (by norm_num) _
      _ = 2 ^ (6 * N + 110) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]
          congr 1
          omega
  by_contra hc
  push_neg at hc
  have h2 : 2 ^ (6 * N + 110) ≤ 2 ^ q :=
    Nat.pow_le_pow_right (by norm_num) hc
  omega


/-- Eliminating `w` from a link. -/
theorem link_elim {k p q w v : ℕ} (h : Link k p q w v) :
    3 ^ (q + 2) * (17 + 243 * v) = 2 ^ q * (2 ^ p * (89 + 1296 * k) + 1) := by
  obtain ⟨hq, hlo, hhi, heq, heq2⟩ := h
  calc 3 ^ (q + 2) * (17 + 243 * v) = 3 ^ (q + 2) * (2 ^ q * w) := by rw [heq2]
    _ = 2 ^ q * (3 ^ (q + 2) * w) := by ring
    _ = 2 ^ q * (2 ^ p * (89 + 1296 * k) + 1) := by rw [heq]

/-- For fixed `p, q`, a link determines `k` modulo `3^(q+3)`. -/
theorem link_class {k k' p q w v w' v' : ℕ}
    (h : Link k p q w v) (h' : Link k' p q w' v') :
    k ≡ k' [MOD 3 ^ (q + 3)] := by
  have e1 := link_elim h
  have e2 := link_elim h'
  -- Both right sides are congruent to `17 * 3^(q+2)` modulo `3^(q+7)`.
  have m1 : 2 ^ q * (2 ^ p * (89 + 1296 * k) + 1) ≡ 17 * 3 ^ (q + 2)
      [MOD 3 ^ (q + 7)] := by
    rw [← e1]
    have : 3 ^ (q + 2) * (17 + 243 * v) = 17 * 3 ^ (q + 2) + v * 3 ^ (q + 7) := by
      rw [pow_add, pow_add]; norm_num; ring
    rw [this]
    have hz : v * 3 ^ (q + 7) ≡ 0 [MOD 3 ^ (q + 7)] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨v, by ring⟩
    simpa using (Nat.ModEq.refl (17 * 3 ^ (q + 2))).add hz
  have m2 : 2 ^ q * (2 ^ p * (89 + 1296 * k') + 1) ≡ 17 * 3 ^ (q + 2)
      [MOD 3 ^ (q + 7)] := by
    rw [← e2]
    have : 3 ^ (q + 2) * (17 + 243 * v') = 17 * 3 ^ (q + 2) + v' * 3 ^ (q + 7) := by
      rw [pow_add, pow_add]; norm_num; ring
    rw [this]
    have hz : v' * 3 ^ (q + 7) ≡ 0 [MOD 3 ^ (q + 7)] :=
      Nat.modEq_zero_iff_dvd.mpr ⟨v', by ring⟩
    simpa using (Nat.ModEq.refl (17 * 3 ^ (q + 2))).add hz
  have m3 : 2 ^ q * (2 ^ p * (89 + 1296 * k) + 1) ≡
      2 ^ q * (2 ^ p * (89 + 1296 * k') + 1) [MOD 3 ^ (q + 7)] :=
    m1.trans m2.symm
  -- Pass to an integer divisibility and cancel `81 * 2^(p+q+4)`.
  have hdvd : (3 : ℤ) ^ (q + 7) ∣
      (2 : ℤ) ^ q * (2 ^ p * (89 + 1296 * k') + 1) -
        2 ^ q * (2 ^ p * (89 + 1296 * k) + 1) := by
    have := m3.dvd
    push_cast at this ⊢
    convert this using 1 <;> ring
  have hdvd2 : (3 : ℤ) ^ (q + 3) ∣ 2 ^ (p + q + 4) * ((k' : ℤ) - k) := by
    have hfactor : (2 : ℤ) ^ q * (2 ^ p * (89 + 1296 * k') + 1) -
        2 ^ q * (2 ^ p * (89 + 1296 * k) + 1)
        = 3 ^ 4 * (2 ^ (p + q + 4) * ((k' : ℤ) - k)) := by
      have hpow : (2 : ℤ) ^ (p + q + 4) = 2 ^ p * 2 ^ q * 16 := by
        rw [pow_add, pow_add]; norm_num
      rw [hpow]; push_cast; ring
    rw [hfactor] at hdvd
    have h3 : (3 : ℤ) ^ (q + 7) = 3 ^ 4 * 3 ^ (q + 3) := by
      rw [← pow_add]; congr 1; omega
    rw [h3] at hdvd
    exact (mul_dvd_mul_iff_left (by norm_num : (3 : ℤ) ^ 4 ≠ 0)).mp hdvd
  -- Coprimality removes the power of two.
  have hcop : Nat.Coprime (3 ^ (q + 3)) (2 ^ (p + q + 4)) :=
    ((by decide : Nat.Coprime 3 2).pow_left (q + 3)).pow_right (p + q + 4)
  have hdvd3 : 3 ^ (q + 3) ∣ 2 ^ (p + q + 4) * (k' - k) := by
    by_cases hle : k ≤ k'
    · have hcast : ((2 ^ (p + q + 4) * (k' - k) : ℕ) : ℤ)
          = 2 ^ (p + q + 4) * ((k' : ℤ) - k) := by
        push_cast [Nat.cast_sub hle]; ring
      exact Int.natCast_dvd_natCast.mp (hcast ▸ hdvd2)
    · push_neg at hle
      rw [Nat.sub_eq_zero_of_le (le_of_lt hle)]
      simp
  have hdvd4 : 3 ^ (q + 3) ∣ k' - k := hcop.dvd_of_dvd_mul_left hdvd3
  by_cases hle : k ≤ k'
  · exact (Nat.modEq_iff_dvd' hle).mpr hdvd4
  · push_neg at hle
    rw [Nat.sub_eq_zero_of_le (le_of_lt hle)] at hdvd4
    -- Here `k' - k = 0` gives no information; use the symmetric argument.
    have hdvd2' : (3 : ℤ) ^ (q + 3) ∣ 2 ^ (p + q + 4) * ((k : ℤ) - k') := by
      have he : 2 ^ (p + q + 4) * ((k : ℤ) - k')
          = -(2 ^ (p + q + 4) * ((k' : ℤ) - k)) := by ring
      rw [he]
      exact dvd_neg.mpr hdvd2
    have hcast : ((2 ^ (p + q + 4) * (k - k') : ℕ) : ℤ)
        = 2 ^ (p + q + 4) * ((k : ℤ) - k') := by
      push_cast [Nat.cast_sub (le_of_lt hle)]; ring
    have hdvd5 : 3 ^ (q + 3) ∣ k - k' :=
      hcop.dvd_of_dvd_mul_left (Int.natCast_dvd_natCast.mp (hcast ▸ hdvd2'))
    exact ((Nat.modEq_iff_dvd' (le_of_lt hle)).mpr hdvd5).symm


/-- A residue class meets `range n` in at most `n / M + 1` points. -/
theorem card_residue_le {n M r : ℕ} (hM : 0 < M) :
    ((Finset.range n).filter (fun i => i % M = r)).card ≤ n / M + 1 := by
  have h := Finset.card_le_card_of_injOn (fun i => i / M)
    (s := (Finset.range n).filter (fun i => i % M = r))
    (t := Finset.range (n / M + 1)) ?_ ?_
  · simpa using h
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    rw [Finset.mem_range] at hi1
    change i / M ∈ Finset.range (n / M + 1)
    rw [Finset.mem_range]
    have hle : i / M ≤ n / M := Nat.div_le_div_right (le_of_lt hi1)
    omega
  · intro i hi j hj hij
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
    change i / M = j / M at hij
    have ei := Nat.div_add_mod i M
    have ej := Nat.div_add_mod j M
    rw [hij, hi2] at ei
    rw [hj2] at ej
    omega

/-- Geometric bound for the sum over a `90`-gapped set of `q ≥ 134`. -/
theorem geom_sum_le {Q : Finset ℕ} (h134 : ∀ q ∈ Q, 134 ≤ q)
    (hgap : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + 90 ≤ q') :
    ∑ q ∈ Q, (1 : ℚ) / 3 ^ (q + 3) ≤ (1 / 3 ^ 137) / (1 - 1 / 3 ^ 90) := by
  set r : ℚ := 1 / 3 ^ 90 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one (by positivity : (0 : ℚ) < 3 ^ 90)]
    exact one_lt_pow₀ (by norm_num) (by norm_num)
  have hterm : ∀ q ∈ Q, (1 : ℚ) / 3 ^ (q + 3)
      ≤ (1 / 3 ^ 137) * r ^ ((q - 134) / 90) := by
    intro q hq
    have hq134 := h134 q hq
    have hexp : 137 + 90 * ((q - 134) / 90) ≤ q + 3 := by
      have h := Nat.div_mul_le_self (q - 134) 90
      omega
    calc (1 : ℚ) / 3 ^ (q + 3) ≤ 1 / 3 ^ (137 + 90 * ((q - 134) / 90)) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact pow_le_pow_right₀ (by norm_num) hexp
      _ = (1 / 3 ^ 137) * r ^ ((q - 134) / 90) := by
          rw [hr, pow_add, pow_mul, div_pow, one_pow]
          field_simp
  have hinj : Set.InjOn (fun q => (q - 134) / 90) Q := by
    intro q hq q' hq' heq
    simp only [Finset.mem_coe] at hq hq'
    change (q - 134) / 90 = (q' - 134) / 90 at heq
    by_contra hne
    have hlt : q < q' ∨ q' < q := by omega
    -- WLOG via symmetry: swap names if needed by using gap in the right order.
    have hgap' : q + 90 ≤ q' ∨ q' + 90 ≤ q := by
      rcases hlt with h | h
      · exact Or.inl (hgap q hq q' hq' h)
      · exact Or.inr (hgap q' hq' q hq h)
    have e1 := Nat.div_add_mod (q - 134) 90
    have e2 := Nat.div_add_mod (q' - 134) 90
    have m1 : (q - 134) % 90 < 90 := Nat.mod_lt _ (by norm_num)
    have m2 : (q' - 134) % 90 < 90 := Nat.mod_lt _ (by norm_num)
    have hq134 := h134 q hq
    have hq'134 := h134 q' hq'
    omega
  calc ∑ q ∈ Q, (1 : ℚ) / 3 ^ (q + 3)
      ≤ ∑ q ∈ Q, (1 / 3 ^ 137) * r ^ ((q - 134) / 90) :=
        Finset.sum_le_sum hterm
    _ = (1 / 3 ^ 137) * ∑ q ∈ Q, r ^ ((q - 134) / 90) := by
        rw [Finset.mul_sum]
    _ = (1 / 3 ^ 137) * ∑ j ∈ Q.image (fun q => (q - 134) / 90), r ^ j := by
        rw [Finset.sum_image]
        intro x hx y hy hxy
        exact hinj hx hy hxy
    _ ≤ (1 / 3 ^ 137) * ∑ j ∈ Finset.range
          ((Q.image (fun q => (q - 134) / 90)).sum id + 1), r ^ j := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj
          rw [Finset.mem_range]
          have hle : j ≤ (Q.image (fun q => (q - 134) / 90)).sum id :=
            Finset.single_le_sum (fun x _ => Nat.zero_le x) hj
          omega
        · intro j _ _
          positivity
    _ ≤ (1 / 3 ^ 137) / (1 - 1 / 3 ^ 90) := by
        have hrne : r ≠ 1 := ne_of_lt hr1
        rw [geom_sum_eq hrne]
        have hB : (0 : ℚ) ≤ r ^ ((Q.image (fun q => (q - 134) / 90)).sum id + 1) := by
          positivity
        have hden : (0 : ℚ) < 1 - r := by linarith [hr1]
        have hdiv : (r ^ ((Q.image (fun q => (q - 134) / 90)).sum id + 1) - 1) / (r - 1)
            ≤ 1 / (1 - r) := by
          have he : (r ^ ((Q.image (fun q => (q - 134) / 90)).sum id + 1) - 1) / (r - 1)
                = (1 - r ^ ((Q.image (fun q => (q - 134) / 90)).sum id + 1)) / (1 - r) := by
              field_simp
              ring
          rw [he]
          exact (div_le_div_iff_of_pos_right hden).mpr (by linarith [hB])
        calc (1 / 3 ^ 137) * ((r ^ ((Q.image (fun q => (q - 134) / 90)).sum id + 1) - 1)
              / (r - 1))
            ≤ (1 / 3 ^ 137) * (1 / (1 - r)) :=
              mul_le_mul_of_nonneg_left hdiv (by positivity)
          _ = (1 / 3 ^ 137) / (1 - 1 / 3 ^ 90) := by rw [hr]; ring


attribute [local instance] Classical.propDecidable

/-- The total balanced comparison mass on a finite Fits block. -/
theorem mass_bound (N k₀ : ℕ)
    (hfit : ∀ i < 3 ^ N,
      17 + 243 * (k₀ + 2 ^ (4 * N + 100) * i) < 2 ^ (4 * N + 100) * 3 ^ (N + 5)) :
    (((Finset.range (3 ^ N)).filter
        (fun i => Bad (k₀ + 2 ^ (4 * N + 100) * i))).card : ℚ) / 3 ^ N
      ≤ (1 / 3 ^ 137) / (1 - 1 / 3 ^ 90) + (6 * N + 110) / 3 ^ N := by
  classical
  set W : ℕ := 2 ^ (4 * N + 100) with hW
  set Q : Finset ℕ := (Finset.Icc 134 (6 * N + 110)).filter
    (fun q => ∃ i, i < 3 ^ N ∧ ∃ p w v, Link (k₀ + W * i) p q w v) with hQ
  set S : ℕ → Finset ℕ := fun q => (Finset.range (3 ^ N)).filter
    (fun i => ∃ p w v, Link (k₀ + W * i) p q w v) with hS
  -- Every bad index lies in `S q` for some `q ∈ Q`.
  have hsub : (Finset.range (3 ^ N)).filter (fun i => Bad (k₀ + W * i))
      ⊆ Q.biUnion S := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨hiN, p, q, w, v, hl⟩ := hi
    have hq134 : 134 ≤ q :=
      q_ge134 (p_ge78 hl.1 (link_p_mod54 hl) hl.2.2.1) hl.2.1
    have hqlt : q < 6 * N + 110 := link_q_lt hl (hfit i hiN)
    have hqQ : q ∈ Q := by
      simp only [hQ, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hq134, by omega⟩, i, hiN, p, w, v, hl⟩
    have hiS : i ∈ S q := by
      simp only [hS, Finset.mem_filter, Finset.mem_range]
      exact ⟨hiN, p, w, v, hl⟩
    exact Finset.mem_biUnion.mpr ⟨q, hqQ, hiS⟩
  -- Per-`q` count: one residue class modulo `3^(q+3)`.
  have hSq : ∀ q ∈ Q, ((S q).card : ℚ) ≤ 3 ^ N / 3 ^ (q + 3) + 1 := by
    intro q hqQ
    by_cases hempty : S q = ∅
    · rw [hempty]
      simp
      positivity
    obtain ⟨i₀, hi₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hi₀' := hi₀
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hi₀'
    obtain ⟨hi₀N, p₀, w₀, v₀, hl₀⟩ := hi₀'
    have hsubS : S q ⊆ (Finset.range (3 ^ N)).filter
        (fun i => i % 3 ^ (q + 3) = i₀ % 3 ^ (q + 3)) := by
      intro i hi
      simp only [hS, Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨hiN, p, w, v, hl⟩ := hi
      have hpp : p = p₀ :=
        p_unique hl.2.1 hl.2.2.1 hl₀.2.1 hl₀.2.2.1
      subst hpp
      have hclass : k₀ + W * i ≡ k₀ + W * i₀ [MOD 3 ^ (q + 3)] :=
        link_class hl hl₀
      have hcop : Nat.Coprime (3 ^ (q + 3)) W := by
        rw [hW]
        exact ((by decide : Nat.Coprime 3 2).pow_left (q + 3)).pow_right (4 * N + 100)
      have hmodeq : i ≡ i₀ [MOD 3 ^ (q + 3)] := by
        by_cases hle : i ≤ i₀
        · have hdvd : 3 ^ (q + 3) ∣ W * (i₀ - i) := by
            have h := (Nat.modEq_iff_dvd' (by
              have : W * i ≤ W * i₀ := Nat.mul_le_mul_left W hle
              omega)).mp hclass
            have heq : k₀ + W * i₀ - (k₀ + W * i) = W * (i₀ - i) := by
              rw [Nat.mul_sub]
              omega
            rwa [heq] at h
          exact (Nat.modEq_iff_dvd' hle).mpr (hcop.dvd_of_dvd_mul_left hdvd)
        · push_neg at hle
          have hdvd : 3 ^ (q + 3) ∣ W * (i - i₀) := by
            have h := (Nat.modEq_iff_dvd' (by
              have : W * i₀ ≤ W * i := Nat.mul_le_mul_left W (le_of_lt hle)
              omega)).mp hclass.symm
            have heq : k₀ + W * i - (k₀ + W * i₀) = W * (i - i₀) := by
              rw [Nat.mul_sub]
              omega
            rwa [heq] at h
          exact ((Nat.modEq_iff_dvd' (le_of_lt hle)).mpr
            (hcop.dvd_of_dvd_mul_left hdvd)).symm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hiN, hmodeq⟩
    have hcard : (S q).card ≤ 3 ^ N / 3 ^ (q + 3) + 1 :=
      le_trans (Finset.card_le_card hsubS) (card_residue_le (by positivity))
    calc ((S q).card : ℚ) ≤ ((3 ^ N / 3 ^ (q + 3) + 1 : ℕ) : ℚ) := by
          exact_mod_cast hcard
      _ ≤ 3 ^ N / 3 ^ (q + 3) + 1 := by
          have h := Nat.cast_div_le (α := ℚ) (m := 3 ^ N) (n := 3 ^ (q + 3))
          push_cast at h ⊢
          linarith [h]
  -- Assemble the sum.
  have hQ134 : ∀ q ∈ Q, 134 ≤ q := by
    intro q hq
    simp only [hQ, Finset.mem_filter, Finset.mem_Icc] at hq
    exact hq.1.1
  have hQgap : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → q + 90 ≤ q' := by
    intro q hq q' hq' hlt
    simp only [hQ, Finset.mem_filter, Finset.mem_Icc] at hq hq'
    obtain ⟨-, i, -, p, w, v, hl⟩ := hq
    obtain ⟨-, i', -, p', w', v', hl'⟩ := hq'
    exact q_gap hl.1 hl'.1 (link_p_mod54 hl) (link_p_mod54 hl')
      hl.2.1 hl.2.2.1 hl'.2.1 hl'.2.2.1 hlt
  have hQcard : Q.card ≤ 6 * N + 110 := by
    calc Q.card ≤ (Finset.Icc 134 (6 * N + 110)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ 6 * N + 110 := by
          rw [Nat.card_Icc]
          omega
  have hcard : (((Finset.range (3 ^ N)).filter
        (fun i => Bad (k₀ + W * i))).card : ℚ)
      ≤ 3 ^ N * ((1 / 3 ^ 137) / (1 - 1 / 3 ^ 90)) + (6 * N + 110) := by
    calc (((Finset.range (3 ^ N)).filter
          (fun i => Bad (k₀ + W * i))).card : ℚ)
        ≤ ∑ q ∈ Q, ((S q).card : ℚ) := by
          have h1 : ((Finset.range (3 ^ N)).filter
              (fun i => Bad (k₀ + W * i))).card
              ≤ ∑ q ∈ Q, (S q).card :=
            le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
          exact_mod_cast h1
      _ ≤ ∑ q ∈ Q, (3 ^ N / 3 ^ (q + 3) + 1) := Finset.sum_le_sum hSq
      _ = 3 ^ N * (∑ q ∈ Q, (1 : ℚ) / 3 ^ (q + 3)) + Q.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.mul_sum]
          have hsum : (∑ q ∈ Q, (3 : ℚ) ^ N / 3 ^ (q + 3))
              = ∑ q ∈ Q, 3 ^ N * (1 / 3 ^ (q + 3)) := by
            apply Finset.sum_congr rfl
            intro q _
            rw [div_eq_mul_one_div]
          rw [hsum]
          simp
      _ ≤ 3 ^ N * ((1 / 3 ^ 137) / (1 - 1 / 3 ^ 90)) + (6 * N + 110) := by
          have hgeom := geom_sum_le hQ134 hQgap
          have hQcard' : (Q.card : ℚ) ≤ 6 * N + 110 := by exact_mod_cast hQcard
          have hpos : (0 : ℚ) ≤ 3 ^ N := by positivity
          have hmul := mul_le_mul_of_nonneg_left hgeom hpos
          linarith [hmul, hQcard']
  rw [div_le_iff₀ (by positivity : (0 : ℚ) < 3 ^ N)]
  calc (((Finset.range (3 ^ N)).filter
        (fun i => Bad (k₀ + 2 ^ (4 * N + 100) * i))).card : ℚ)
      = (((Finset.range (3 ^ N)).filter
          (fun i => Bad (k₀ + W * i))).card : ℚ) := rfl
    _ ≤ 3 ^ N * ((1 / 3 ^ 137) / (1 - 1 / 3 ^ 90)) + (6 * N + 110) := hcard
    _ = ((1 / 3 ^ 137) / (1 - 1 / 3 ^ 90) + (6 * N + 110) / 3 ^ N) * 3 ^ N := by
        rw [add_mul, div_mul_cancel₀ _ (pow_ne_zero N (by norm_num : (3 : ℚ) ≠ 0))]
        ring

end CollatzConjecture.SparseBalancedMass
