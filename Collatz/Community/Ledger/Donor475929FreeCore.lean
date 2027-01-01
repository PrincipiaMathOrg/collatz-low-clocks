import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Exact arithmetic core for the 475/929 original-donor split at depths
4187..4203 (part `lean-06318858d782`, source note `n-482c57872b`,
triage classification `n-0b16f3c3b0`).

For `(r, b) = (475, 19)` and `(929, 37)`, with `q = r + 2048 * t`
and donor `d = b + 81 * t`, this file verifies, with narrow tactic imports only:

* the two explicit 20-of-64 residue lists, their periodicity in `t`
  with period 64, and that both charts give the same 20 donor
  residues modulo 576;
* that every Bottom donor residue modulo 576 occurs only at a listed
  (Free) parameter residue, for both charts;
* the exact identities `2048 * d = 81 * q + c` with `c = 437` resp.
  `527`, hence `81 * q <= 2048 * d`;
* the threshold inequality
  `4^17 * (81 * 3^4187 + c) < 152 * (81 * 3^4204 + c)` for
  `c <= 527`, its one-step propagation
  `81 * 3^(k+1) + c <= 4 * (81 * 3^k + c)`, and the resulting
  weighted step inequality at every depth;
* cofinality of every parameter residue class modulo 64;
* an abstract consumer packaging the charged-failure and
  Free-success interfaces into the affordability equivalence and a
  `PaidCrossed` conclusion.

Identifying the listed residues with
`TriplingNineStackedThree.Free`, the charged formula and
impossible-81 argument, the stock bound and contacts giving
success under `Free`, and the `PaidCrossed` composition at the
actual buyer remain explicit external hypotheses of the consumer.
No callback is discharged.
-/

set_option exponentiation.threshold 5000

namespace Donor475929FreeCore

/-- Free parameter residues modulo 64 for the 475 chart. -/
def free475Residues : List Nat :=
  [7, 8, 11, 15, 17, 19, 21, 23, 24, 27, 39, 40, 41, 43, 47, 49, 51,
    55, 56, 59]

/-- Free parameter residues modulo 64 for the 929 chart. -/
def free929Residues : List Nat :=
  [1, 5, 6, 9, 21, 22, 25, 29, 31, 33, 35, 37, 38, 41, 53, 54, 55,
    57, 61, 63]

/-- The eight Bottom donor residues modulo 576. -/
def bottomResidues : List Nat :=
  [82, 91, 235, 244, 370, 379, 523, 532]

/-- The 20 donor residues modulo 576, in sorted order. -/
def donorResidues : List Nat :=
  [10, 46, 82, 91, 118, 154, 190, 235, 244, 298, 334, 370, 379, 406,
    442, 460, 478, 523, 532, 568]

/-- Listed-residue predicate for the 475 chart. -/
abbrev free475 (t : Nat) : Prop :=
  t % 64 ∈ free475Residues

/-- Listed-residue predicate for the 929 chart. -/
abbrev free929 (t : Nat) : Prop :=
  t % 64 ∈ free929Residues

theorem free475Residues_length : free475Residues.length = 20 := by
  decide

theorem free929Residues_length : free929Residues.length = 20 := by
  decide

theorem free475Residues_nodup : free475Residues.Nodup := by
  decide

theorem free929Residues_nodup : free929Residues.Nodup := by
  decide

theorem donorResidues_length : donorResidues.length = 20 := by
  decide

theorem donorResidues_nodup : donorResidues.Nodup := by
  decide

/-- Donor residues of the 475 chart, in listed parameter order. -/
theorem map475 :
    free475Residues.map (fun t => (19 + 81 * t) % 576)
      = [10, 91, 334, 82, 244, 406, 568, 154, 235, 478, 298, 379, 460,
          46, 370, 532, 118, 442, 523, 190] := by
  decide

/-- Donor residues of the 929 chart, in listed parameter order. -/
theorem map929 :
    free929Residues.map (fun t => (37 + 81 * t) % 576)
      = [118, 442, 523, 190, 10, 91, 334, 82, 244, 406, 568, 154, 235,
          478, 298, 379, 460, 46, 370, 532] := by
  decide

/-- Both charts give exactly the same donor residues modulo 576. -/
theorem donor_residues_agree :
    ∀ x ∈ free475Residues.map (fun t => (19 + 81 * t) % 576),
      x ∈ donorResidues := by
  decide

theorem donor_residues_agree929 :
    ∀ x ∈ free929Residues.map (fun t => (37 + 81 * t) % 576),
      x ∈ donorResidues := by
  decide

theorem donor_residues_covered475 :
    ∀ x ∈ donorResidues,
      x ∈ free475Residues.map (fun t => (19 + 81 * t) % 576) := by
  decide

theorem donor_residues_covered929 :
    ∀ x ∈ donorResidues,
      x ∈ free929Residues.map (fun t => (37 + 81 * t) % 576) := by
  decide

/-- Every Bottom residue is a donor residue of the listed classes. -/
theorem bottom_subset_donor :
    ∀ x ∈ bottomResidues, x ∈ donorResidues := by
  decide

/-- On the 475 chart, a Bottom donor residue forces a listed
parameter residue. -/
theorem bottom475_free :
    ∀ t ∈ List.range 64,
      (19 + 81 * t) % 576 ∈ bottomResidues → free475 t := by
  decide

/-- On the 929 chart, a Bottom donor residue forces a listed
parameter residue. -/
theorem bottom929_free :
    ∀ t ∈ List.range 64,
      (37 + 81 * t) % 576 ∈ bottomResidues → free929 t := by
  decide

theorem free475_periodic (t : Nat) :
    free475 (t + 64) ↔ free475 t := by
  unfold free475
  have h : (t + 64) % 64 = t % 64 := by omega
  rw [h]

theorem free929_periodic (t : Nat) :
    free929 (t + 64) ↔ free929 t := by
  unfold free929
  have h : (t + 64) % 64 = t % 64 := by omega
  rw [h]

/-- Donor residue modulo 576 is periodic in `t` with period 64,
since `81 * 64 = 9 * 576`. -/
theorem donor_mod_periodic (b t : Nat) :
    (b + 81 * (t + 64)) % 576 = (b + 81 * t) % 576 := by
  have h : b + 81 * (t + 64) = (b + 81 * t) + 9 * 576 := by omega
  rw [h]
  omega

/-- Exact 475 identity: `2048 * d = 81 * q + 437`. -/
theorem identity475 (t : Nat) :
    2048 * (19 + 81 * t) = 81 * (475 + 2048 * t) + 437 := by
  omega

/-- Exact 929 identity: `2048 * d = 81 * q + 527`. -/
theorem identity929 (t : Nat) :
    2048 * (37 + 81 * t) = 81 * (929 + 2048 * t) + 527 := by
  omega

theorem q_le475 (t : Nat) :
    81 * (475 + 2048 * t) ≤ 2048 * (19 + 81 * t) := by
  omega

theorem q_le929 (t : Nat) :
    81 * (929 + 2048 * t) ≤ 2048 * (37 + 81 * t) := by
  omega

/-- Threshold base inequality, uniform for `c <= 527` (covering
both `c = 437` and `c = 527`). -/
theorem threshold_base {c : Nat} (hc : c ≤ 527) :
    4 ^ 17 * (81 * 3 ^ 4187 + c) < 152 * (81 * 3 ^ 4204 + c) := by
  have hX : 46 ≤ 3 ^ 4187 := by
    calc 46 ≤ 3 ^ 4 := by decide
      _ ≤ 3 ^ 4187 :=
        Nat.pow_le_pow_right (by decide) (by omega)
  have hsplit : 3 ^ 4204 = 3 ^ 17 * 3 ^ 4187 := by
    rw [← Nat.pow_add]
  rw [hsplit]
  -- Linear in `X = 3 ^ 4187` and `c` once the coefficients are
  -- evaluated; `omega` treats `3 ^ 4187` as an atom.
  have hcoef : 81 * (152 * 3 ^ 17) = 81 * 4 ^ 17 + 198404282952 := by
    decide
  nlinarith [hX, hc, hcoef, Nat.mul_le_mul_left 198404282952 hX,
    Nat.mul_le_mul_left (4 ^ 17) hc]

/-- One-step propagation of the threshold quantity. -/
theorem threshold_step (c k : Nat) :
    81 * 3 ^ (k + 1) + c ≤ 4 * (81 * 3 ^ k + c) := by
  have h : 3 ^ (k + 1) = 3 * 3 ^ k := by
    rw [Nat.pow_succ]
    omega
  rw [h]
  have hpos : 0 < 3 ^ k := pow_pos (by decide : (0 : Nat) < 3) k
  omega

/-- Weighted one-step propagation: the quantity
`4 ^ (4204 - k) * (81 * 3 ^ k + c)` does not increase with `k`. -/
theorem threshold_weighted_step {c k : Nat} (hk : k ≤ 4203) :
    4 ^ (4203 - k) * (81 * 3 ^ (k + 1) + c)
      ≤ 4 ^ (4204 - k) * (81 * 3 ^ k + c) := by
  have hexp : 4204 - k = (4203 - k) + 1 := by omega
  rw [hexp, Nat.pow_succ]
  have h := threshold_step c k
  calc 4 ^ (4203 - k) * (81 * 3 ^ (k + 1) + c)
      ≤ 4 ^ (4203 - k) * (4 * (81 * 3 ^ k + c)) :=
        Nat.mul_le_mul_left _ h
    _ = 4 ^ (4203 - k) * 4 * (81 * 3 ^ k + c) := by
        rw [Nat.mul_assoc]

/-- Every parameter residue class modulo 64 is cofinal. -/
theorem cofinal_residue (i N : Nat) :
    ∃ t, N ≤ t ∧ t % 64 = i % 64 := by
  refine ⟨i + 64 * N, by omega, ?_⟩
  omega

/-- Abstract consumer: charged failure plus Free success give the
affordability equivalence, and a PaidCrossed interface gives the
crossed payment at the buyer.  All semantic inputs are explicit
hypotheses. -/
theorem affordable_iff_of_interfaces
    {old buyer : Nat → Nat} {Free : Nat → Prop}
    {b t v : Nat}
    (hcharged : ¬ Free (b + 81 * t) →
      ¬ old (b + 81 * t) < old (buyer v))
    (hsuccess : Free (b + 81 * t) →
      old (b + 81 * t) < old (buyer v)) :
    old (b + 81 * t) < old (buyer v) ↔ Free (b + 81 * t) := by
  constructor
  · intro h
    by_contra hfree
    exact hcharged hfree h
  · exact hsuccess

theorem paidCrossed_of_interfaces
    {Free PaidCrossed : Nat → Prop} {b t h buyerV : Nat}
    (hfree : Free (b + 81 * t))
    (hparent : h = buyerV)
    (hpaid : Free (b + 81 * t) → h = buyerV → PaidCrossed h) :
    PaidCrossed h :=
  hpaid hfree hparent

#print axioms map475
#print axioms map929
#print axioms bottom475_free
#print axioms bottom929_free
#print axioms identity475
#print axioms identity929
#print axioms threshold_base
#print axioms threshold_step
#print axioms threshold_weighted_step
#print axioms cofinal_residue
#print axioms affordable_iff_of_interfaces

end Donor475929FreeCore
