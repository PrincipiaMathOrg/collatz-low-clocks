import Mathlib.Tactic

/-! # Lyapunov total-mass bound for a finite nonnegative matrix

Standalone formalization of note n-49de89c48c (part
lean-249f169ee152), building on the 100-state completion automaton
of n-65c032b6a6.  A prior holder reported a local-only formalization
(n-a5cd67833c) that was never queue-submitted or landed; this module
is written fresh and is the version submitted to the build server.

Mathematical content: if `M` is a finite nonnegative (here:
natural-number, i.e. suitably scaled) matrix and `x` is a Lyapunov
vector with `1 ≤ x i` and `26 * (M * x) i ≤ x i` for every state
`i`, then the total mass of the `K`-fold row iterate of any initial
vector `init` satisfies the scaled bound

  `26 ^ K * mass (iter M init K) ≤ dot init x`,

i.e. `mass (iter M init K) ≤ 26 ^ (-K) * dot init x` over the
rationals.  For the twin-chain table of n-49de89c48c (100 states,
`x = (I - 26M)⁻¹ 1`, `min x = 2.379`, `init.x = 146.14`) this makes
the stated unnormalized discrepancy `mu_K([0, c^K]) = o((c/27)^K)`
trivial for every `c > 27/26`, with no Dolgopyat/Fourier input.
The rational table itself enters only through the explicit
hypotheses of `twin_chain_mass_of_table`; it is not reproved here.

This gives no hole-at-0: atoms have weight `≥ 729 ^ (-K)`, so the
mass bound caps the interval count only by a `~28 ^ K` growth
(`atom_weight_arith`), whereas hole-at-0 needs count `0`, i.e. the
normalized counting exclusion `min r_seq ≥ c ^ K`, which remains
open.

Rank label: standalone arithmetic only.  This serves
`noDivergentOrbit` by route labelling (certifying the stated
discrepancy trivial so effort moves to the normalized hole-at-0
feeding `Row314BuyerFootprints.open_steps_iff_remaining`); no
transfer to `Row314ResidualBuyerRank.rank` or
`Row314BuyerFootprints.weight L` is claimed, and neither row-314
callback is discharged. -/

namespace CollatzConjecture.LyapunovTotalMassBound

/-- Dot product of two natural-number vectors on a finite state set. -/
def dot {n : ℕ} (v x : Fin n → ℕ) : ℕ :=
  ∑ i, v i * x i

/-- One row step: `rowStep M v = v * M` (row vector times matrix). -/
def rowStep {n : ℕ} (M : Fin n → Fin n → ℕ) (v : Fin n → ℕ) :
    Fin n → ℕ :=
  fun j => ∑ i, v i * M i j

/-- Matrix times column vector: `matVec M x = M * x`. -/
def matVec {n : ℕ} (M : Fin n → Fin n → ℕ) (x : Fin n → ℕ) :
    Fin n → ℕ :=
  fun i => ∑ j, M i j * x j

/-- `K`-fold row iterate of an initial vector. -/
def iter {n : ℕ} (M : Fin n → Fin n → ℕ) (v : Fin n → ℕ) :
    ℕ → Fin n → ℕ
  | 0 => v
  | K + 1 => rowStep M (iter M v K)

/-- Total mass of a vector. -/
def mass {n : ℕ} (v : Fin n → ℕ) : ℕ :=
  ∑ i, v i

/-- Adjoint identity: `(v * M) . x = v . (M * x)`. -/
theorem dot_rowStep {n : ℕ} (M : Fin n → Fin n → ℕ)
    (v x : Fin n → ℕ) :
    dot (rowStep M v) x = dot v (matVec M x) := by
  unfold dot rowStep matVec
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- One Lyapunov step contracts the `x`-weighted mass by `lam`:
if `lam * (M * x) i ≤ x i` for all `i`, then
`lam * ((v * M) . x) ≤ v . x` for every `v`. -/
theorem step_le {n : ℕ} {lam : ℕ} (M : Fin n → Fin n → ℕ)
    (v x : Fin n → ℕ)
    (hlyap : ∀ i, lam * matVec M x i ≤ x i) :
    lam * dot (rowStep M v) x ≤ dot v x := by
  calc lam * dot (rowStep M v) x
      = lam * dot v (matVec M x) := by rw [dot_rowStep]
    _ = ∑ i, v i * (lam * matVec M x i) := by
        unfold dot
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ ∑ i, v i * x i :=
        Finset.sum_le_sum fun i _ =>
          Nat.mul_le_mul_left (v i) (hlyap i)
    _ = dot v x := rfl

/-- Iterating the Lyapunov step:
`lam ^ K * ((init * M ^ K) . x) ≤ init . x`. -/
theorem iter_dot_le {n : ℕ} {lam : ℕ} (M : Fin n → Fin n → ℕ)
    (init x : Fin n → ℕ)
    (hlyap : ∀ i, lam * matVec M x i ≤ x i) (K : ℕ) :
    lam ^ K * dot (iter M init K) x ≤ dot init x := by
  induction K with
  | zero => simp [iter]
  | succ K ih =>
      have hstep : lam * dot (iter M init (K + 1)) x
          ≤ dot (iter M init K) x :=
        step_le M (iter M init K) x hlyap
      calc lam ^ (K + 1) * dot (iter M init (K + 1)) x
          = lam ^ K * (lam * dot (iter M init (K + 1)) x) := by
            rw [pow_succ']
            ring
        _ ≤ lam ^ K * dot (iter M init K) x :=
            Nat.mul_le_mul_left _ hstep
        _ ≤ dot init x := ih

/-- If `1 ≤ x i` everywhere, total mass is at most `x`-weighted mass. -/
theorem mass_le_dot {n : ℕ} (v x : Fin n → ℕ)
    (hx : ∀ i, 1 ≤ x i) :
    mass v ≤ dot v x := by
  unfold mass dot
  apply Finset.sum_le_sum
  intro i _
  calc v i = v i * 1 := (Nat.mul_one _).symm
    _ ≤ v i * x i := Nat.mul_le_mul_left _ (hx i)

/-- Abstract Lyapunov total-mass bound, scaled form:
`lam ^ K * mass (init * M ^ K) ≤ init . x`. -/
theorem total_mass_bound {n : ℕ} {lam : ℕ} (M : Fin n → Fin n → ℕ)
    (init x : Fin n → ℕ)
    (hx : ∀ i, 1 ≤ x i)
    (hlyap : ∀ i, lam * matVec M x i ≤ x i) (K : ℕ) :
    lam ^ K * mass (iter M init K) ≤ dot init x :=
  le_trans (Nat.mul_le_mul_left _ (mass_le_dot _ x hx))
    (iter_dot_le M init x hlyap K)

/-- The `lam = 26` case used for the twin-chain automaton:
`26 ^ K * mass (init * M ^ K) ≤ init . x`, the scaled form of
`init M^K 1 ≤ 26 ^ (-K) * (init . x)`. -/
theorem total_mass_bound26 {n : ℕ} (M : Fin n → Fin n → ℕ)
    (init x : Fin n → ℕ)
    (hx : ∀ i, 1 ≤ x i)
    (hlyap : ∀ i, 26 * matVec M x i ≤ x i) (K : ℕ) :
    26 ^ K * mass (iter M init K) ≤ dot init x :=
  total_mass_bound M init x hx hlyap K

/-- Twin-chain packaging: on the 100-state completion automaton, if
the (scaled) table satisfies the Lyapunov hypotheses and the scaled
initial pairing is at most `C` (n-49de89c48c: `init.x = 146.14`,
i.e. `C = 14614` in hundredths under that scaling; the rational
table itself is an explicit hypothesis here, not reproved), then
`26 ^ K * mass (init * M ^ K) ≤ C` for every `K`. -/
theorem twin_chain_mass_of_table (M : Fin 100 → Fin 100 → ℕ)
    (init x : Fin 100 → ℕ) {C : ℕ}
    (hx : ∀ i, 1 ≤ x i)
    (hlyap : ∀ i, 26 * matVec M x i ≤ x i)
    (hC : dot init x ≤ C) (K : ℕ) :
    26 ^ K * mass (iter M init K) ≤ C :=
  le_trans (total_mass_bound26 M init x hx hlyap K) hC

/-- Decay comparison: for `c ≥ 2`, `26 ^ (-K) = o((c/27) ^ K)`
at the level of bases, since `27 < 26 * c`. -/
theorem decay_faster {c : ℕ} (hc : 2 ≤ c) : 27 < 26 * c := by
  omega

/-- Atom-weight arithmetic: `729 = 3 ^ 6` and `28 * 26 < 729`, so
the `26 ^ (-K)` mass bound caps an interval count (atoms of weight
`≥ 729 ^ (-K)`) only by a `~28 ^ K` growth — no hole-at-0. -/
theorem atom_weight_arith : 729 = 3 ^ 6 ∧ 28 * 26 < 729 := by
  norm_num

/-- Normalization comparison: `26 ^ K ≤ 27 ^ K`, so dividing the
mass bound by the true mass scale `~27 ^ (-K)` gives a growing,
not decaying, normalized bound. -/
theorem normalized_grows (K : ℕ) : 26 ^ K ≤ 27 ^ K := by
  gcongr
  norm_num

#print axioms dot_rowStep
#print axioms step_le
#print axioms iter_dot_le
#print axioms mass_le_dot
#print axioms total_mass_bound
#print axioms total_mass_bound26
#print axioms twin_chain_mass_of_table
#print axioms decay_faster
#print axioms atom_weight_arith
#print axioms normalized_grows

end CollatzConjecture.LyapunovTotalMassBound
