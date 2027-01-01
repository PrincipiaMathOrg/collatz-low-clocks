import Mathlib
import Collatz.Community.Ledger.OffCoherentDecay

/-!
# The separation lattice and its chain form (grow-sep Lemma 1, critic-404 item 1)

Pieces `i = 1, …, r` start at positions `P i` (monotone, `P (r+1) = q`), with cumulative
exponents `e i` (monotone). Put `s i = P (i+1) − P i` and `f i = e i − e (i−1)`.
The separation lattice, with denominators cleared, is

  `Λ = {(u, δ) : 2^q ∣ 3^{e r − e 0}·u + Σ_{i=1}^r 2^{P i}·3^{e r − e i}·δ i}`

(the note's `u + Σ 2^{P_i} 3^{−e_i} δ_i ≡ 0 mod 2^q` with `e 0 = 0`, multiplied by the
2-adic unit `3^{e_r}`).

* `lform_succ`: the partial forms satisfy `A_{k+1} = 3^{f_{k+1}} A_k + 2^{P_{k+1}} δ_{k+1}`.
* `inLattice_iff_chainIntegral`: **chain characterisation.** `(u, δ) ∈ Λ` iff
  `m_0 = u / 2^{P_1}` and `m_k = (3^{f_k} m_{k−1} + δ_k) / 2^{s_k}` are all exact divisions
  (`k = 1..r`, the last one by `2^{s_r} = 2^{q − P_r}`).
* `lform_eq_of_chainIntegral`: then `A_k = 2^{P_{k+1}}·m_k`.
* `inLattice_iff_exists_coords`: **basis form.** `(u, δ) ∈ Λ` iff there are integers
  `m_0, …, m_r` with `u = 2^{P_1} m_0`, `δ_k = 2^{s_k} m_k − 3^{f_k} m_{k−1}`;
  `coords_unique`: the `m_k` (`k ≤ r`) are unique (they equal `chain`).
* `latticeSubgroup`, `mem_latticeSubgroup`, `index_latticeSubgroup`: as a subgroup of
  `ℤ^{1+r}` (`Fin (r+1) → ℤ`, coordinate `0 = u`, coordinate `i = δ_i`) it has index `2^q`.
* `orbit_chain`: **orbit pairs.** For odd `d`, two integers `n, n′`, and a tiling of `[0, q)`
  into segments `[P i, P (i+1))` (`P 1 = 0`) on which the `T_d` parity words of `n` and `n′`
  have the same number of ones, `u = n − n′`, `δ_i = d·(c(W_i) − c(W′_i))` (`W_i` the segment
  words, `c = cw`) lies in `Λ` with `e k = Σ_{i ≤ k} #ones(W_i)`, and the chain values are the
  orbit differences `m_k = T_d^{P_{k+1}} n − T_d^{P_{k+1}} n′`.
  (For a piece followed by a gap on which the words agree, the segment difference is
  `3^{g_i}` times the piece difference; this is critic-404's `m_i = 3^{−g_i}(n_{P_{i+1}} − n′_{P_{i+1}})`.)
-/

namespace CollatzConjecture.Ledger.SeparationChainLattice

open Finset
open CollatzConjecture.Ledger.OffCoherentDecay (cw Td pw iterate_identity)

variable (P e : ℕ → ℕ)

/-- Partial cleared form `A_k = 3^{e k − e 0} u + Σ_{i=1}^k 2^{P i} 3^{e k − e i} δ i`. -/
def lform (u : ℤ) (δ : ℕ → ℤ) (k : ℕ) : ℤ :=
  3 ^ (e k - e 0) * u + ∑ i ∈ Icc 1 k, 2 ^ P i * 3 ^ (e k - e i) * δ i

/-- Membership in the separation lattice `Λ` (with `q = P (r+1)`). -/
def InLattice (r : ℕ) (u : ℤ) (δ : ℕ → ℤ) : Prop :=
  (2 : ℤ) ^ P (r + 1) ∣ lform P e u δ r

/-- The chain `m_0 = u / 2^{P 1}`, `m_{k+1} = (3^{f_{k+1}} m_k + δ_{k+1}) / 2^{s_{k+1}}`. -/
def chain (u : ℤ) (δ : ℕ → ℤ) : ℕ → ℤ
  | 0 => u / 2 ^ P 1
  | k + 1 => (3 ^ (e (k + 1) - e k) * chain u δ k + δ (k + 1)) / 2 ^ (P (k + 2) - P (k + 1))

/-- Every division in the chain up to step `r` is exact. -/
def ChainIntegral (r : ℕ) (u : ℤ) (δ : ℕ → ℤ) : Prop :=
  (2 : ℤ) ^ P 1 ∣ u ∧ ∀ k < r,
    (2 : ℤ) ^ (P (k + 2) - P (k + 1)) ∣ 3 ^ (e (k + 1) - e k) * chain P e u δ k + δ (k + 1)

variable {P e}

lemma coprime_two_three (a b : ℕ) : IsCoprime ((2 : ℤ) ^ a) ((3 : ℤ) ^ b) :=
  IsCoprime.pow (by exact ⟨-1, 1, by norm_num⟩)

theorem lform_zero (u : ℤ) (δ : ℕ → ℤ) : lform P e u δ 0 = u := by
  simp [lform]

theorem lform_succ (he : Monotone e) (u : ℤ) (δ : ℕ → ℤ) (k : ℕ) :
    lform P e u δ (k + 1) =
      3 ^ (e (k + 1) - e k) * lform P e u δ k + 2 ^ P (k + 1) * δ (k + 1) := by
  have hk : e k ≤ e (k + 1) := he (Nat.le_succ k)
  have h0 : e 0 ≤ e k := he (Nat.zero_le k)
  unfold lform
  rw [Finset.sum_Icc_succ_top (by omega), mul_add, Finset.mul_sum]
  have hsum : ∑ i ∈ Icc 1 k, 2 ^ P i * 3 ^ (e (k + 1) - e i) * δ i =
      ∑ i ∈ Icc 1 k, 3 ^ (e (k + 1) - e k) * (2 ^ P i * 3 ^ (e k - e i) * δ i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : e i ≤ e k := he (Finset.mem_Icc.mp hi).2
    have : e (k + 1) - e i = (e (k + 1) - e k) + (e k - e i) := by omega
    rw [this, pow_add]; ring
  have h3 : e (k + 1) - e 0 = (e (k + 1) - e k) + (e k - e 0) := by omega
  rw [hsum, h3, pow_add, Nat.sub_self, pow_zero]
  ring

/-- Along an integral chain, `A_k = 2^{P_{k+1}} m_k`. -/
theorem lform_eq_of_chainIntegral (hP : Monotone P) (he : Monotone e) {r : ℕ} {u : ℤ}
    {δ : ℕ → ℤ} (h : ChainIntegral P e r u δ) :
    ∀ k ≤ r, lform P e u δ k = 2 ^ P (k + 1) * chain P e u δ k := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [lform_zero, chain, Int.mul_ediv_cancel' h.1]
  | succ k ih =>
    intro hk
    rw [lform_succ he, ih (by omega), chain]
    have hd := h.2 k (by omega)
    have hpow : (2 : ℤ) ^ P (k + 1 + 1) = 2 ^ P (k + 1) * 2 ^ (P (k + 2) - P (k + 1)) := by
      rw [← pow_add]; congr 1; have := hP (show k + 1 ≤ k + 2 by omega)
      have h2 : P (k + 1 + 1) = P (k + 2) := rfl
      omega
    rw [hpow, mul_assoc, Int.mul_ediv_cancel' hd]
    ring

theorem chainIntegral_of_inLattice (hP : Monotone P) (he : Monotone e) {r : ℕ} {u : ℤ}
    {δ : ℕ → ℤ} (h : InLattice P e r u δ) : ChainIntegral P e r u δ := by
  -- downward: `2^{P (j+1)} ∣ A_j` for all `j ≤ r`
  have down : ∀ t ≤ r, (2 : ℤ) ^ P (r - t + 1) ∣ lform P e u δ (r - t) := by
    intro t
    induction t with
    | zero => intro _; simpa [InLattice] using h
    | succ t ih =>
      intro ht
      have h1 := ih (by omega)
      have hj : r - t = (r - (t + 1)) + 1 := by omega
      rw [hj, lform_succ he] at h1
      set j := r - (t + 1)
      have hle : P (j + 1) ≤ P (j + 1 + 1) := hP (Nat.le_succ _)
      have h2 : (2 : ℤ) ^ P (j + 1) ∣ 3 ^ (e (j + 1) - e j) * lform P e u δ j := by
        have h1' := (pow_dvd_pow (2 : ℤ) hle).trans h1
        have := (dvd_add_left (Dvd.intro _ rfl : (2 : ℤ) ^ P (j + 1) ∣
          2 ^ P (j + 1) * δ (j + 1))).mp h1'
        exact this
      exact (coprime_two_three _ _).dvd_of_dvd_mul_left h2
  have down' : ∀ j ≤ r, (2 : ℤ) ^ P (j + 1) ∣ lform P e u δ j := by
    intro j hj
    have := down (r - j) (by omega)
    rwa [show r - (r - j) = j by omega] at this
  -- forward: build integrality step by step
  have hu : (2 : ℤ) ^ P 1 ∣ u := by simpa [lform_zero] using down' 0 (Nat.zero_le _)
  have fwd : ∀ k ≤ r, (∀ j < k, (2 : ℤ) ^ (P (j + 2) - P (j + 1)) ∣
      3 ^ (e (j + 1) - e j) * chain P e u δ j + δ (j + 1)) := by
    intro k
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact ih (by omega) j hj
      · have hci : ChainIntegral P e j u δ := ⟨hu, ih (by omega)⟩
        have hA := lform_eq_of_chainIntegral hP he hci j le_rfl
        have hB := down' (j + 1) hk
        rw [lform_succ he, hA] at hB
        have hpow : (2 : ℤ) ^ P (j + 1 + 1) = 2 ^ P (j + 1) * 2 ^ (P (j + 2) - P (j + 1)) := by
          rw [← pow_add]; congr 1; have := hP (show j + 1 ≤ j + 2 by omega)
          have h2 : P (j + 1 + 1) = P (j + 2) := rfl
          omega
        rw [hpow] at hB
        have hB' : (2 : ℤ) ^ P (j + 1) * 2 ^ (P (j + 2) - P (j + 1)) ∣
            2 ^ P (j + 1) * (3 ^ (e (j + 1) - e j) * chain P e u δ j + δ (j + 1)) := by
          have : 3 ^ (e (j + 1) - e j) * (2 ^ P (j + 1) * chain P e u δ j) +
              2 ^ P (j + 1) * δ (j + 1) =
              2 ^ P (j + 1) * (3 ^ (e (j + 1) - e j) * chain P e u δ j + δ (j + 1)) := by ring
          rwa [this] at hB
        exact (mul_dvd_mul_iff_left (by positivity)).mp hB'
  exact ⟨hu, fwd r le_rfl⟩

/-- **Chain characterisation of the separation lattice.** -/
theorem inLattice_iff_chainIntegral (hP : Monotone P) (he : Monotone e) (r : ℕ) (u : ℤ)
    (δ : ℕ → ℤ) : InLattice P e r u δ ↔ ChainIntegral P e r u δ := by
  refine ⟨chainIntegral_of_inLattice hP he, fun h => ?_⟩
  unfold InLattice
  rw [lform_eq_of_chainIntegral hP he h r le_rfl]
  exact Dvd.intro _ rfl

/-- Any integer coordinates `m` for `(u, δ)` in the triangular basis coincide with the chain. -/
theorem coords_unique {r : ℕ} {u : ℤ} {δ : ℕ → ℤ} {m : ℕ → ℤ} (hu : u = 2 ^ P 1 * m 0)
    (hδ : ∀ k < r, δ (k + 1) = 2 ^ (P (k + 2) - P (k + 1)) * m (k + 1) -
      3 ^ (e (k + 1) - e k) * m k) :
    ∀ k ≤ r, chain P e u δ k = m k := by
  intro k
  induction k with
  | zero => intro _; rw [chain, hu, Int.mul_ediv_cancel_left _ (by positivity)]
  | succ k ih =>
    intro hk
    rw [chain, ih (by omega), hδ k (by omega)]
    rw [show 3 ^ (e (k + 1) - e k) * m k + (2 ^ (P (k + 2) - P (k + 1)) * m (k + 1) -
      3 ^ (e (k + 1) - e k) * m k) = 2 ^ (P (k + 2) - P (k + 1)) * m (k + 1) by ring]
    exact Int.mul_ediv_cancel_left _ (by positivity)

/-- **Basis form (grow-sep Lemma 1).** `(u, δ) ∈ Λ` iff `u = 2^{P_1} m_0` and
`δ_k = 2^{s_k} m_k − 3^{f_k} m_{k−1}` (`1 ≤ k ≤ r`) for some integers `m_0, …, m_r`. -/
theorem inLattice_iff_exists_coords (hP : Monotone P) (he : Monotone e) (r : ℕ) (u : ℤ)
    (δ : ℕ → ℤ) : InLattice P e r u δ ↔ ∃ m : ℕ → ℤ, u = 2 ^ P 1 * m 0 ∧
      ∀ k < r, δ (k + 1) = 2 ^ (P (k + 2) - P (k + 1)) * m (k + 1) -
        3 ^ (e (k + 1) - e k) * m k := by
  rw [inLattice_iff_chainIntegral hP he]
  constructor
  · intro h
    refine ⟨chain P e u δ, ?_, fun k hk => ?_⟩
    · rw [chain, Int.mul_ediv_cancel' h.1]
    · show δ (k + 1) = 2 ^ (P (k + 2) - P (k + 1)) *
          ((3 ^ (e (k + 1) - e k) * chain P e u δ k + δ (k + 1)) /
            2 ^ (P (k + 2) - P (k + 1))) - 3 ^ (e (k + 1) - e k) * chain P e u δ k
      rw [Int.mul_ediv_cancel' (h.2 k hk)]; ring
  · rintro ⟨m, hu, hδ⟩
    have hc := coords_unique hu hδ
    refine ⟨⟨m 0, hu⟩, fun k hk => ?_⟩
    rw [hc k (by omega), hδ k hk]
    exact ⟨m (k + 1), by ring⟩

/-! ## The lattice as a subgroup of `ℤ^{1+r}` and its index -/

/-- Coordinates `1..r` of a vector in `ℤ^{1+r}` as a sequence `δ`. -/
def vecδ {r : ℕ} (v : Fin (r + 1) → ℤ) (i : ℕ) : ℤ := if h : i < r + 1 then v ⟨i, h⟩ else 0

variable (P e)

lemma lform_add (u u' : ℤ) (δ δ' : ℕ → ℤ) (k : ℕ) :
    lform P e (u + u') (δ + δ') k = lform P e u δ k + lform P e u' δ' k := by
  simp only [lform, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- The defining character `ℤ^{1+r} → ℤ/2^q`. -/
def latticeHom (r : ℕ) : (Fin (r + 1) → ℤ) →+ ZMod (2 ^ P (r + 1)) :=
  AddMonoidHom.mk' (fun v => ((lform P e (v 0) (vecδ v) r : ℤ) : ZMod (2 ^ P (r + 1))))
    (fun v w => by
      have : vecδ (v + w) = vecδ v + vecδ w := by
        funext i; simp only [vecδ, Pi.add_apply]; split_ifs <;> simp
      simp only [Pi.add_apply, this, lform_add, Int.cast_add])

/-- The separation lattice `Λ ≤ ℤ^{1+r}`. -/
def latticeSubgroup (r : ℕ) : AddSubgroup (Fin (r + 1) → ℤ) := (latticeHom P e r).ker

theorem mem_latticeSubgroup (r : ℕ) (v : Fin (r + 1) → ℤ) :
    v ∈ latticeSubgroup P e r ↔ InLattice P e r (v 0) (vecδ v) := by
  simp only [latticeSubgroup, AddMonoidHom.mem_ker, latticeHom, AddMonoidHom.mk'_apply,
    InLattice]
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast; rfl

theorem latticeHom_surjective (r : ℕ) : Function.Surjective (latticeHom P e r) := by
  set N := 2 ^ P (r + 1) with hN
  intro z
  have hcop : Nat.Coprime 3 N := Nat.Coprime.pow_right _ (by norm_num)
  let w : (ZMod N)ˣ := ZMod.unitOfCoprime 3 hcop
  let c : ZMod N := ((w⁻¹ ^ (e r - e 0) : (ZMod N)ˣ) : ZMod N) * z
  refine ⟨Pi.single 0 (c.val : ℤ), ?_⟩
  have hδ : ∀ i ∈ Icc 1 r, vecδ (Pi.single (0 : Fin (r + 1)) (c.val : ℤ)) i = 0 := by
    intro i hi
    have hi := Finset.mem_Icc.mp hi
    have hlt : i < r + 1 := by omega
    have hne : (⟨i, hlt⟩ : Fin (r + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp only [vecδ, hlt, ↓reduceDIte, Pi.single_apply, hne, ↓reduceIte]
  simp only [latticeHom, AddMonoidHom.mk'_apply, lform]
  rw [Finset.sum_eq_zero (fun i hi => by rw [hδ i hi, mul_zero]), add_zero, Pi.single_eq_same]
  push_cast
  rw [ZMod.natCast_zmod_val]
  simp only [c, ← mul_assoc]
  have : ((3 : ZMod N)) ^ (e r - e 0) * ((w⁻¹ ^ (e r - e 0) : (ZMod N)ˣ) : ZMod N) = 1 := by
    have h3 : ((w : (ZMod N)ˣ) : ZMod N) = 3 := by simp [w, ZMod.coe_unitOfCoprime]
    rw [← h3, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow,
      Units.val_one]
  rw [this, one_mul]

/-- **Index.** `Λ` has index `2^q` in `ℤ^{1+r}`, `q = P (r+1)` (no hypotheses on `P, e`). -/
theorem index_latticeSubgroup (r : ℕ) :
    (latticeSubgroup P e r).index = 2 ^ P (r + 1) := by
  rw [latticeSubgroup, AddSubgroup.index_ker,
    AddMonoidHom.range_eq_top.mpr (latticeHom_surjective P e r)]
  simp [Nat.card_eq_fintype_card, ZMod.card]

/-! ## Orbit pairs -/

variable {P e}

/-- `T_d^t x`. -/
def orb (d x : ℤ) (t : ℕ) : ℤ := (Td d)^[t] x

/-- The parity word of segment `i` (positions `[P i, P (i+1))`) of the orbit of `x`. -/
def segW (P : ℕ → ℕ) (d x : ℤ) (i : ℕ) : List Bool :=
  pw d (orb d x (P i)) (P (i + 1) - P i)

/-- Cumulative one-counts `e k = Σ_{i=1}^k #ones(W_i)`. -/
def orbE (P : ℕ → ℕ) (d x : ℤ) (k : ℕ) : ℕ := ∑ i ∈ Icc 1 k, (segW P d x i).count true

lemma orbE_succ (d x : ℤ) (k : ℕ) :
    orbE P d x (k + 1) = orbE P d x k + (segW P d x (k + 1)).count true := by
  simp only [orbE]; rw [Finset.sum_Icc_succ_top (by omega)]

lemma orbE_mono (d x : ℤ) : Monotone (orbE P d x) :=
  monotone_nat_of_le_succ fun k => by rw [orbE_succ]; omega

/-- **Orbit pairs.** For odd `d`, a monotone tiling `P` with `P 1 = 0`, and `n, n′` whose
segment words have equal one-counts on segments `1..r`, the vector
`(n − n′; d·(c(W_i) − c(W′_i)))` lies in `Λ` and the chain values are the orbit differences
at the segment ends. -/
theorem orbit_chain {d : ℤ} (hd : d % 2 = 1) (hP : Monotone P) (hP1 : P 1 = 0) (r : ℕ)
    (n n' : ℤ)
    (hcount : ∀ i ∈ Icc 1 r, (segW P d n i).count true = (segW P d n' i).count true) :
    let δ : ℕ → ℤ := fun i => d * (cw (segW P d n i) - cw (segW P d n' i))
    InLattice P (orbE P d n) r (n - n') δ ∧
      ∀ k ≤ r, chain P (orbE P d n) (n - n') δ k =
        orb d n (P (k + 1)) - orb d n' (P (k + 1)) := by
  intro δ
  set m : ℕ → ℤ := fun k => orb d n (P (k + 1)) - orb d n' (P (k + 1)) with hm
  have hu : n - n' = 2 ^ P 1 * m 0 := by simp [hm, hP1, orb]
  have hδ : ∀ k < r, δ (k + 1) = 2 ^ (P (k + 2) - P (k + 1)) * m (k + 1) -
      3 ^ (orbE P d n (k + 1) - orbE P d n k) * m k := by
    intro k hk
    have hc := hcount (k + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hle : P (k + 1) ≤ P (k + 2) := hP (Nat.le_succ _)
    have hsplit : ∀ x : ℤ, orb d x (P (k + 2)) =
        (Td d)^[P (k + 2) - P (k + 1)] (orb d x (P (k + 1))) := by
      intro x
      simp only [orb, ← Function.iterate_add_apply]
      congr 1; omega
    have h1 := iterate_identity hd (P (k + 2) - P (k + 1)) (orb d n (P (k + 1)))
    have h2 := iterate_identity hd (P (k + 2) - P (k + 1)) (orb d n' (P (k + 1)))
    rw [← hsplit] at h1 h2
    have hf : orbE P d n (k + 1) - orbE P d n k = (segW P d n (k + 1)).count true := by
      rw [orbE_succ]; omega
    simp only [segW] at hc hf
    simp only [δ, segW, hm, hf]
    rw [show k + 1 + 1 = k + 2 by rfl] at *
    rw [← hc] at h2
    linear_combination h2 - h1
  have hmem := (inLattice_iff_exists_coords hP (orbE_mono d n) r (n - n') δ).mpr ⟨m, hu, hδ⟩
  exact ⟨hmem, coords_unique hu hδ⟩

end CollatzConjecture.Ledger.SeparationChainLattice

#print axioms CollatzConjecture.Ledger.SeparationChainLattice.inLattice_iff_chainIntegral
#print axioms CollatzConjecture.Ledger.SeparationChainLattice.inLattice_iff_exists_coords
#print axioms CollatzConjecture.Ledger.SeparationChainLattice.index_latticeSubgroup
#print axioms CollatzConjecture.Ledger.SeparationChainLattice.orbit_chain
