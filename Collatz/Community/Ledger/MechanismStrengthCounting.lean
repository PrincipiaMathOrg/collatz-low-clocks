import Mathlib
import Collatz.Community.Ledger.MechanismStrengthClassification

/-! MechanismStrengthCounting (lean-a, 2026-12-18, lean-c15999331d65).

O(log H) counting slice of the mechanism strength classification
(n-9f33e65f23), complementing the landed abstract slice
MechanismStrengthClassification (27d3b13c42bb4bcf8e363a779061e5e9,
note n-19c359419a), which is not duplicated here.

Established here, sorry-free:
* index bound: `a + M * 2^k <= H` with `M >= 1` forces
  `k <= Nat.log 2 ((H - a) / M)`, hence `k <= Nat.log 2 H`;
* counting bound: the chain indices below any cutoff `N` with
  `a + M * 2^k <= H` number at most `Nat.log 2 ((H - a) / M) + 1`,
  the explicit O(log H) form;
* quantitative finite-data pigeonhole: for `e : Nat -> beta` with
  `beta` a fintype, some fibre inside any finite index set `s`
  satisfies `s.card <= Fintype.card beta * (fibre).card`;
* combined pricing: some constant-data subchain of the height-`H`
  dyadic chain has size at least (chain count)/(data values), while
  every such subchain has size at most `Nat.log 2 H + 1`;
* the chain is strictly monotone with doubling gaps
  `(a + M * 2^(k+1)) - (a + M * 2^k) = M * 2^k`.

Not established here: instantiation of Phi/e/Q/rank with concrete
Source/Remaining definitions, donor coverage, or either callback.
Those remain open on lean-c15999331d65. -/

namespace MechanismStrengthCounting

open MechanismStrength

/-- Index bound, sharp form: a chain point of height at most `H`
has index at most `Nat.log 2 ((H - a) / M)`. -/
theorem index_le_log {a M H k : ℕ} (hM : 1 ≤ M)
    (h : a + M * 2 ^ k ≤ H) : k ≤ Nat.log 2 ((H - a) / M) := by
  have h1 : M * 2 ^ k ≤ H - a := by omega
  have h2 : 2 ^ k ≤ (H - a) / M := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < M)]
    calc 2 ^ k * M = M * 2 ^ k := by ring
    _ ≤ H - a := h1
  by_contra hcon
  push_neg at hcon
  have h3 : 2 ^ (Nat.log 2 ((H - a) / M) + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) hcon
  have h4 : (H - a) / M < 2 ^ (Nat.log 2 ((H - a) / M) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  omega

/-- Index bound, coarse form `k <= Nat.log 2 H`. -/
theorem index_le_log_height {a M H k : ℕ} (hM : 1 ≤ M)
    (h : a + M * 2 ^ k ≤ H) : k ≤ Nat.log 2 H := by
  have h1 : 2 ^ k ≤ H := by
    have h2 : M * 2 ^ k ≤ H := by omega
    calc 2 ^ k = 1 * 2 ^ k := by ring
    _ ≤ M * 2 ^ k := Nat.mul_le_mul_right _ hM
    _ ≤ H := h2
  by_contra hcon
  push_neg at hcon
  have h3 : 2 ^ (Nat.log 2 H + 1) ≤ 2 ^ k :=
    Nat.pow_le_pow_right (by norm_num) hcon
  have h4 : H < 2 ^ (Nat.log 2 H + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  omega

/-- Counting bound: at most `Nat.log 2 ((H - a) / M) + 1` chain
indices below any cutoff give points of height at most `H`. -/
theorem card_chain_le {a M H N : ℕ} (hM : 1 ≤ M) :
    ((Finset.range N).filter (fun k => a + M * 2 ^ k ≤ H)).card
      ≤ Nat.log 2 ((H - a) / M) + 1 := by
  have hsub : (Finset.range N).filter (fun k => a + M * 2 ^ k ≤ H)
      ⊆ Finset.range (Nat.log 2 ((H - a) / M) + 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    have := index_le_log hM hk.2
    omega
  calc ((Finset.range N).filter (fun k => a + M * 2 ^ k ≤ H)).card
      ≤ (Finset.range (Nat.log 2 ((H - a) / M) + 1)).card :=
        Finset.card_le_card hsub
    _ = Nat.log 2 ((H - a) / M) + 1 := Finset.card_range _

/-- Counting bound, coarse O(log H) form. -/
theorem card_chain_le_height {a M H N : ℕ} (hM : 1 ≤ M) :
    ((Finset.range N).filter (fun k => a + M * 2 ^ k ≤ H)).card
      ≤ Nat.log 2 H + 1 := by
  have hsub : (Finset.range N).filter (fun k => a + M * 2 ^ k ≤ H)
      ⊆ Finset.range (Nat.log 2 H + 1) := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    have := index_le_log_height hM hk.2
    omega
  calc ((Finset.range N).filter (fun k => a + M * 2 ^ k ≤ H)).card
      ≤ (Finset.range (Nat.log 2 H + 1)).card :=
        Finset.card_le_card hsub
    _ = Nat.log 2 H + 1 := Finset.card_range _

/-- Quantitative finite-data pigeonhole: some value of `e` is taken
on at least a `1 / Fintype.card beta` share of any finite index set,
in the exact form `s.card <= Fintype.card beta * (fibre).card`. -/
theorem exists_fibre_card_ge {β : Type*} [Fintype β] [DecidableEq β] (e : ℕ → β)
    (s : Finset ℕ) :
    ∃ v : β, s.card ≤ Fintype.card β * (s.filter (fun k => e k = v)).card := by
  by_contra hcon
  push_neg at hcon
  have hB : 0 < Fintype.card β :=
    Fintype.card_pos_iff.mpr ⟨e 0⟩
  have hsum : s.card
      = ∑ v : β, (s.filter (fun k => e k = v)).card :=
    Finset.card_eq_sum_card_fiberwise
      (s := s) (t := Finset.univ) (f := e)
      (fun x _ => Finset.mem_univ (e x))
  have hlt : ∑ v : β, Fintype.card β * (s.filter (fun k => e k = v)).card
      < ∑ _v : β, s.card := by
    apply Finset.sum_lt_sum
    · intro v _
      exact le_of_lt (hcon v)
    · exact ⟨e 0, Finset.mem_univ (e 0), hcon (e 0)⟩
  rw [← Finset.mul_sum, ← hsum, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-- Combined pricing: some constant-data subchain of the height-`H`
dyadic chain (indices below `N`) carries at least a
`1 / Fintype.card beta` share of the whole height-`H` chain, and
every constant-data subchain has at most `Nat.log 2 H + 1` points.
The subchain indices still satisfy the landed AP-free conclusion
via `MechanismStrength.dyadic_chain_ap_free`. -/
theorem exists_constant_data_subchain {β : Type*} [Fintype β] [DecidableEq β]
    (e : ℕ → β) {a M H N : ℕ} (hM : 1 ≤ M) :
    ∃ v : β,
      ((Finset.range N).filter (fun k => a + M * 2 ^ k ≤ H)).card
        ≤ Fintype.card β *
            (((Finset.range N).filter
              (fun k => a + M * 2 ^ k ≤ H)).filter
              (fun k => e k = v)).card
      ∧ (((Finset.range N).filter
            (fun k => a + M * 2 ^ k ≤ H)).filter
            (fun k => e k = v)).card ≤ Nat.log 2 H + 1 := by
  obtain ⟨v, hv⟩ := exists_fibre_card_ge e
    ((Finset.range N).filter (fun k => a + M * 2 ^ k ≤ H))
  refine ⟨v, hv, ?_⟩
  calc (((Finset.range N).filter
          (fun k => a + M * 2 ^ k ≤ H)).filter
          (fun k => e k = v)).card
      ≤ ((Finset.range N).filter (fun k => a + M * 2 ^ k ≤ H)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ ≤ Nat.log 2 H + 1 := card_chain_le_height hM

/-- Doubling gaps along the dyadic chain. -/
theorem chain_gap {a M k : ℕ} :
    (a + M * 2 ^ (k + 1)) - (a + M * 2 ^ k) = M * 2 ^ k := by
  have h : a + M * 2 ^ (k + 1) = (a + M * 2 ^ k) + M * 2 ^ k := by
    rw [pow_succ]
    ring
  rw [h, Nat.add_sub_cancel_left]

/-- The dyadic chain is strictly monotone for `M >= 1`, so distinct
indices give distinct chain points. -/
theorem chain_strictMono {a M : ℕ} (hM : 1 ≤ M) :
    StrictMono (fun k => a + M * 2 ^ k) := by
  intro i j hij
  have hpow : 2 ^ i < 2 ^ j :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mpr hij
  have hmul : M * 2 ^ i < M * 2 ^ j :=
    mul_lt_mul_of_pos_left hpow (by omega : 0 < M)
  show a + M * 2 ^ i < a + M * 2 ^ j
  omega

end MechanismStrengthCounting
