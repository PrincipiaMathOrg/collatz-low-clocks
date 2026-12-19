import Mathlib
import Collatz.Community.Ledger.ParsevalOffsets

/-!
# The alignment-saturation finite model (n-087bafe377, item 2)

Item (1), the L² identity `∑_{k≠0} |S_k|² = q ∑ m_a² - N²`, is
`ParsevalOffsets.parseval_nonzero`.

Item (2): when all `W = q` offsets `F_σ = 2^(s+j) x_π mod q` coincide (all at `a = 0`),
the multiplicity vector is `q` at `0` and `0` elsewhere. Then `D = 1` and `S_k = q` for
every `k`. Meanwhile the sums over the residues `x_π` themselves vanish for `q ∤ k`.
-/

namespace OffsetSaturationModel

open Finset ParsevalOffsets

/-- All `q` offsets sit at `a = 0`. -/
noncomputable def satM (q : ℕ) : Fin q → ℝ := fun a => if a.val = 0 then (q : ℝ) else 0

theorem satM_support (q : ℕ) (hq : 0 < q) :
    (univ.filter fun a : Fin q => satM q a ≠ 0) = {⟨0, hq⟩} := by
  ext a
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    by_contra hne
    apply h
    have h0 : a.val ≠ 0 := fun h0 => hne (Fin.ext h0)
    show (if a.val = 0 then (q : ℝ) else 0) = 0
    rw [if_neg h0]
  · rintro rfl
    refine ⟨Finset.mem_univ _, ?_⟩
    show (if (0 : ℕ) = 0 then (q : ℝ) else 0) ≠ 0
    rw [if_pos rfl]
    exact_mod_cast hq.ne'

theorem satM_D (q : ℕ) (hq : 0 < q) :
    (univ.filter fun a : Fin q => satM q a ≠ 0).card = 1 := by
  rw [satM_support q hq, Finset.card_singleton]

theorem satM_total (q : ℕ) (hq : 0 < q) : ∑ a : Fin q, satM q a = q := by
  rw [Finset.sum_eq_single ⟨0, hq⟩]
  · simp [satM]
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [satM, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem S_satM (q : ℕ) (hq : 0 < q) (k : ℕ) : S q (satM q) k = q := by
  unfold S
  rw [Finset.sum_eq_single ⟨0, hq⟩]
  · simp [satM]
  · intro b _ hb
    have : b.val ≠ 0 := fun h => hb (Fin.ext h)
    simp [satM, this]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem residue_sum_zero (q : ℕ) (hq : 0 < q) (k : ℕ) (hk : ¬ q ∣ k) :
    ∑ x ∈ range q, zeta q ^ (x * k) = 0 := by
  have h := geom q hq k
  rw [if_neg hk] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro x _
  rw [← pow_mul, mul_comm]

end OffsetSaturationModel
