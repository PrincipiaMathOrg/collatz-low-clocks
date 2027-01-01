import Mathlib

/-!
# Principle P2 floor lemma: the {2,3,∞} certificate family (arithmetic form)

Note n-64609ed9a0 §2 (notes/swarm/cycle-invariant.md §2). For `D` prime to 6 (so `D ≠ 0`),
`N : Fin K → ℤ`, `g = gcd(|D|, N_0, …, N_{K-1})`, `d = |D|/g` and any `c` with
`S = Σ c_i N_i ≠ 0`: if `2^a ∣ S` and `3^b ∣ S` then `2^a·3^b·|D| ≤ d·|S|`,
i.e. `d ≥ 2^{v₂(S)}3^{v₃(S)}/|S/D|`.  Sharpness: Bézout gives `c` with `S = gcd_i N_i`,
and then (when `gcd_i N_i ∣ D`) `d·|S| = |D|`.
-/

namespace CollatzConjecture.Ceiling.CycleHeightFloor

open Finset

/-- **Core lemma.** `g` prime to 6, `g ∣ S`, `2^a ∣ S`, `3^b ∣ S`, `S ≠ 0` ⇒ `2^a·3^b·g ≤ |S|`. -/
theorem core_floor {g : ℕ} {S : ℤ} {a b : ℕ} (hg : Nat.Coprime g 6) (hgS : (g : ℤ) ∣ S)
    (h2 : (2 : ℤ) ^ a ∣ S) (h3 : (3 : ℤ) ^ b ∣ S) (hS : S ≠ 0) :
    2 ^ a * 3 ^ b * g ≤ S.natAbs := by
  have h2' : 2 ^ a ∣ S.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h2; simpa [Int.natAbs_pow] using this
  have h3' : 3 ^ b ∣ S.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h3; simpa [Int.natAbs_pow] using this
  have hg' : g ∣ S.natAbs := Int.ofNat_dvd_left.mp hgS
  have c23 : Nat.Coprime (2 ^ a) (3 ^ b) := Nat.Coprime.pow _ _ (by norm_num)
  have hg2 : Nat.Coprime 2 g := (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hg).symm
  have hg3 : Nat.Coprime 3 g := (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 6) hg).symm
  have c6g : Nat.Coprime (2 ^ a * 3 ^ b) g :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.Coprime.pow_left _ hg2, Nat.Coprime.pow_left _ hg3⟩
  have hdvd : 2 ^ a * 3 ^ b * g ∣ S.natAbs :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd c6g (Nat.Coprime.mul_dvd_of_dvd_of_dvd c23 h2' h3') hg'
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hS) hdvd

/-- **Floor with a general divisor `g` of `|D|`.** If `g ∣ |D|`, `g` divides every `N_i`,
and `D` is prime to 6, then for `S = Σ c_i N_i ≠ 0` with `2^a ∣ S`, `3^b ∣ S`:
`2^a·3^b·|D| ≤ (|D|/g)·|S|`. -/
theorem floor_of_dvd {K : ℕ} {D : ℤ} (hD6 : Nat.Coprime D.natAbs 6)
    (N c : Fin K → ℤ) {g : ℕ} (hgD : g ∣ D.natAbs) (hgN : ∀ i, (g : ℤ) ∣ N i) {a b : ℕ}
    (hS : ∑ i, c i * N i ≠ 0) (h2 : (2 : ℤ) ^ a ∣ ∑ i, c i * N i)
    (h3 : (3 : ℤ) ^ b ∣ ∑ i, c i * N i) :
    2 ^ a * 3 ^ b * D.natAbs ≤ (D.natAbs / g) * (∑ i, c i * N i).natAbs := by
  have hg6 : Nat.Coprime g 6 := Nat.Coprime.coprime_dvd_left hgD hD6
  have hgS : (g : ℤ) ∣ ∑ i, c i * N i :=
    Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (hgN i) _
  have core := core_floor hg6 hgS h2 h3 hS
  have hDg : D.natAbs = D.natAbs / g * g := (Nat.div_mul_cancel hgD).symm
  calc 2 ^ a * 3 ^ b * D.natAbs = D.natAbs / g * (2 ^ a * 3 ^ b * g) := by
        conv_lhs => rw [hDg]
        ring
    _ ≤ D.natAbs / g * (∑ i, c i * N i).natAbs := Nat.mul_le_mul_left _ core

/-- The P2 gcd: `g = gcd(|D|, N_0, …, N_{K-1})`. -/
def P2gcd {K : ℕ} (D : ℤ) (N : Fin K → ℤ) : ℕ :=
  Nat.gcd D.natAbs (univ.gcd N).natAbs

/-- The P2 world: `d = |D| / g`. -/
def P2world {K : ℕ} (D : ℤ) (N : Fin K → ℤ) : ℕ :=
  D.natAbs / P2gcd D N

theorem P2gcd_dvd_D {K : ℕ} (D : ℤ) (N : Fin K → ℤ) : P2gcd D N ∣ D.natAbs :=
  Nat.gcd_dvd_left _ _

theorem P2gcd_dvd_N {K : ℕ} (D : ℤ) (N : Fin K → ℤ) (i : Fin K) : (P2gcd D N : ℤ) ∣ N i := by
  have h1 : univ.gcd N ∣ N i := Finset.gcd_dvd (mem_univ i)
  have h2 : (P2gcd D N : ℤ) ∣ univ.gcd N :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  exact h2.trans h1

/-- **P2 floor, cycle form (no division).** `D` prime to 6 (so `D ≠ 0`), `g = gcd(|D|, N_0, …)`,
`d = |D|/g`. For any `c` with `S = Σ c_i N_i ≠ 0`, `2^a ∣ S`, `3^b ∣ S`:
`2^a·3^b·|D| ≤ d·|S|`; i.e. `d ≥ 2^{v₂(S)}3^{v₃(S)}/|c·x|` with `x = N/D`. -/
theorem p2_floor {K : ℕ} {D : ℤ} (hD6 : Nat.Coprime D.natAbs 6)
    (N c : Fin K → ℤ) {a b : ℕ}
    (hS : ∑ i, c i * N i ≠ 0) (h2 : (2 : ℤ) ^ a ∣ ∑ i, c i * N i)
    (h3 : (3 : ℤ) ^ b ∣ ∑ i, c i * N i) :
    2 ^ a * 3 ^ b * D.natAbs ≤ P2world D N * (∑ i, c i * N i).natAbs :=
  floor_of_dvd hD6 N c (P2gcd_dvd_D D N) (P2gcd_dvd_N D N) hS h2 h3

/-- **P2 floor, cycle form with `g = gcd(|D|, N_0)`** (the cycle case, where every `N_i`
shares the gcd of `N_0` with `D`; supplied as the hypothesis `g ∣ N_i`). -/
theorem p2_floor_N0 {K : ℕ} {D : ℤ} (hD6 : Nat.Coprime D.natAbs 6)
    (N c : Fin K → ℤ) (i0 : Fin K)
    (hN : ∀ i, (Nat.gcd D.natAbs (N i0).natAbs : ℤ) ∣ N i) {a b : ℕ}
    (hS : ∑ i, c i * N i ≠ 0) (h2 : (2 : ℤ) ^ a ∣ ∑ i, c i * N i)
    (h3 : (3 : ℤ) ^ b ∣ ∑ i, c i * N i) :
    2 ^ a * 3 ^ b * D.natAbs ≤
      (D.natAbs / Nat.gcd D.natAbs (N i0).natAbs) * (∑ i, c i * N i).natAbs :=
  floor_of_dvd hD6 N c (Nat.gcd_dvd_left _ _) hN hS h2 h3

/-- **Bézout (sharpness, part 1).** Some integer combination hits `gcd_i N_i` exactly. -/
theorem exists_comb_eq_gcd {K : ℕ} (N : Fin K → ℤ) :
    ∃ c : Fin K → ℤ, ∑ i, c i * N i = univ.gcd N := by
  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul (univ : Finset (Fin K)) N
  exact ⟨c, by rw [hc]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _⟩

/-- **Sharpness.** If `gcd_i N_i ∣ D` (so `g = gcd_i N_i`; this holds for cycle numerators,
where `X = N/g` is primitive), the Bézout combination makes the floor an equality at
`a = b = 0`: `d·|S| = |D|`. So the supremum over `c` of the certificate equals `d`. -/
theorem p2_floor_sharp {K : ℕ} {D : ℤ} (N : Fin K → ℤ) (hND : univ.gcd N ∣ D) :
    ∃ c : Fin K → ℤ, P2world D N * (∑ i, c i * N i).natAbs = D.natAbs := by
  obtain ⟨c, hc⟩ := exists_comb_eq_gcd N
  refine ⟨c, ?_⟩
  have hg : P2gcd D N = (univ.gcd N).natAbs :=
    Nat.gcd_eq_right (Int.natAbs_dvd_natAbs.mpr hND)
  rw [hc, P2world, hg]
  exact Nat.div_mul_cancel (Int.natAbs_dvd_natAbs.mpr hND)

end CollatzConjecture.Ceiling.CycleHeightFloor

#print axioms CollatzConjecture.Ceiling.CycleHeightFloor.p2_floor
#print axioms CollatzConjecture.Ceiling.CycleHeightFloor.p2_floor_N0
#print axioms CollatzConjecture.Ceiling.CycleHeightFloor.p2_floor_sharp
