import Mathlib.Tactic

/-! # Mixed twin-chain residue monotonicity and extremal family-2 chains

Standalone formalization of notes n-20665ea9b4 and n-e34763740f
(part lean-7f1c3c3c3626).

Two pieces of obstruction arithmetic for mixed twin chains:

* Residue refinement is monotone: if an extended chain has least
  residue `r'` modulo `M` refining the parent class `r < M`
  (i.e. `r' % M = r`), then `r ≤ r'`.  Hence branch-and-bound pruning
  of every branch with `r ≥ best` is complete: no extension of a
  pruned branch can beat the incumbent `best`.

* The extremal family 2 has transition `27 * s' = 128 * s + 61`
  (fixed point `-61 / 101`).  A pure family-2 chain of length `K`
  therefore satisfies `27 ^ K ∣ 101 * s 0 + 61` and in particular
  `27 ^ K ≤ 101 * s 0 + 61`: no bounded-bottom pure chain.
  The exact extremal bottoms at depths 9, 11, 12 from n-20665ea9b4
  are recorded with their exact quotients `22`, `1`, `15`.

Enumeration completeness for the depth 9--12 census is *not* proved
here; `census_of_enumeration` packages the minima conditional on it
as an explicit hypothesis.  The all-depth exponential lower bound
(uniform small-CRT-residue exclusion) remains open.

Rank label: standalone arithmetic only.  This serves
`noDivergentOrbit` through the mixed-chain obstruction analysis
feeding `open_steps_iff_remaining`; no transfer to
`Row314ResidualBuyerRank.rank` or `Row314BuyerFootprints.weight L`
is claimed, and neither row-314 callback is discharged. -/

namespace CollatzConjecture.MixedTwinChainResidue

/-- Residue refinement monotonicity: a refined least residue is at
least the parent residue. -/
theorem residue_le_of_refine {r r' M : ℕ} (h : r' % M = r) (hr : r < M) :
    r ≤ r' := by
  rw [← h]
  exact Nat.mod_le r' M

/-- Branch-and-bound pruning is complete: if the parent residue `r`
already satisfies `best ≤ r`, every refinement `r'` satisfies
`best ≤ r'`, so no extension can beat the incumbent. -/
theorem prune_complete {r r' M best : ℕ} (h : r' % M = r) (hr : r < M)
    (hbest : best ≤ r) : best ≤ r' ∧ ¬ r' < best := by
  have hle : r ≤ r' := residue_le_of_refine h hr
  exact ⟨le_trans hbest hle, by omega⟩

/-- One family-2 step multiplies the scaled displacement
`101 * s + 61` by `128 / 27`. -/
theorem family2_error_step {s s' : ℕ} (h : 27 * s' = 128 * s + 61) :
    27 * (101 * s' + 61) = 128 * (101 * s + 61) := by
  linear_combination 101 * h

/-- Iterating a pure family-2 chain of length `K`:
`27 ^ K * (101 * s K + 61) = 128 ^ K * (101 * s 0 + 61)`. -/
theorem family2_pow_mul {s : ℕ → ℕ} {K : ℕ}
    (hchain : ∀ j, 1 ≤ j → j ≤ K → 27 * s j = 128 * s (j - 1) + 61) :
    27 ^ K * (101 * s K + 61) = 128 ^ K * (101 * s 0 + 61) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hstep := family2_error_step (hchain (K + 1) (Nat.succ_pos K) le_rfl)
    rw [Nat.succ_sub_one] at hstep
    have hih : 27 ^ K * (101 * s K + 61) = 128 ^ K * (101 * s 0 + 61) :=
      ih (fun j hj1 hjK => hchain j hj1 (le_trans hjK (Nat.le_succ K)))
    calc 27 ^ (K + 1) * (101 * s (K + 1) + 61)
        = 27 ^ K * (27 * (101 * s (K + 1) + 61)) := by ring
      _ = 27 ^ K * (128 * (101 * s K + 61)) := by rw [hstep]
      _ = 128 * (27 ^ K * (101 * s K + 61)) := by ring
      _ = 128 * (128 ^ K * (101 * s 0 + 61)) := by rw [hih]
      _ = 128 ^ (K + 1) * (101 * s 0 + 61) := by ring

/-- Coprimality of `27 ^ K` and `128 ^ K` forces
`27 ^ K ∣ 101 * s 0 + 61` for every pure family-2 chain. -/
theorem family2_dvd {s : ℕ → ℕ} {K : ℕ}
    (hchain : ∀ j, 1 ≤ j → j ≤ K → 27 * s j = 128 * s (j - 1) + 61) :
    27 ^ K ∣ 101 * s 0 + 61 := by
  have hpow := family2_pow_mul hchain
  have hdvd : 27 ^ K ∣ 128 ^ K * (101 * s 0 + 61) :=
    ⟨101 * s K + 61, hpow.symm⟩
  have hcop : Nat.Coprime (27 ^ K) (128 ^ K) :=
    (by decide : Nat.Coprime 27 128).pow K K
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- No bounded-bottom pure family-2 chain:
`27 ^ K ≤ 101 * s 0 + 61` for every length `K`. -/
theorem family2_bottom_ge {s : ℕ → ℕ} {K : ℕ}
    (hchain : ∀ j, 1 ≤ j → j ≤ K → 27 * s j = 128 * s (j - 1) + 61) :
    27 ^ K ≤ 101 * s 0 + 61 :=
  Nat.le_of_dvd (by positivity) (family2_dvd hchain)

/-- Exact depth-9 extremal bottom from n-20665ea9b4:
`101 * 1661021234353 + 61 = 22 * 27 ^ 9`. -/
theorem extremal9 : 101 * 1661021234353 + 61 = 22 * 27 ^ 9 := by
  norm_num

/-- Exact depth-11 extremal bottom from n-20665ea9b4:
`101 * 55040203629262 + 61 = 1 * 27 ^ 11` (quotient 1: the
divisibility bound is attained with no slack). -/
theorem extremal11 : 101 * 55040203629262 + 61 = 1 * 27 ^ 11 := by
  norm_num

/-- Exact depth-12 extremal bottom from n-20665ea9b4:
`101 * 22291282469851354 + 61 = 15 * 27 ^ 12`, in particular the
depth-12 minimum exceeds `2 * 10 ^ 16`. -/
theorem extremal12 :
    101 * 22291282469851354 + 61 = 15 * 27 ^ 12 ∧
      2 * 10 ^ 16 < 22291282469851354 := by
  constructor <;> norm_num

/-- The exact census minima at depths 9--12 from n-20665ea9b4
(depth 10 is the near-extremal mixed chain `2^9, 3`). -/
def censusMin : ℕ → ℕ
  | 9 => 1661021234353
  | 10 => 39789008659288
  | 11 => 55040203629262
  | 12 => 22291282469851354
  | _ => 0

/-- Census packaging with enumeration completeness as an explicit
hypothesis: if every feasible bottom at depths 9--12 is at least
`censusMin K` (the enumeration claim, not proved here) and each
`censusMin K` is itself feasible (the replayed extremal chains),
then `censusMin K` is the exact minimum at each such depth. -/
theorem census_of_enumeration {Feasible : ℕ → ℕ → Prop}
    (hcomplete : ∀ K s0, (K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12) →
      Feasible K s0 → censusMin K ≤ s0)
    (hwitness : ∀ K, (K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12) →
      Feasible K (censusMin K)) :
    ∀ K, (K = 9 ∨ K = 10 ∨ K = 11 ∨ K = 12) →
      Feasible K (censusMin K) ∧
        ∀ s0, Feasible K s0 → censusMin K ≤ s0 := by
  intro K hK
  exact ⟨hwitness K hK, fun s0 hs0 => hcomplete K s0 hK hs0⟩

#print axioms residue_le_of_refine
#print axioms prune_complete
#print axioms family2_error_step
#print axioms family2_pow_mul
#print axioms family2_dvd
#print axioms family2_bottom_ge
#print axioms extremal9
#print axioms extremal11
#print axioms extremal12
#print axioms census_of_enumeration

end CollatzConjecture.MixedTwinChainResidue
