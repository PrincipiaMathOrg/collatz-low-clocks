import Collatz.Community.Ledger.Row314RunOneSourceOriginalClient
import Collatz.Community.Ledger.Row314AffineWordReplay

namespace CollatzConjecture.Row314Exact29SynchronousMerger

abbrev sourceIndex (t : ℕ) := 40296+131072*t
abbrev tubeIndex (t : ℕ) := 321148848+1162261467*sourceIndex t
abbrev issuer (t : ℕ) := 39920627478251314+129850124217090048*t
abbrev buyer (t : ℕ) := 82+576*(14923+16384*tubeIndex t)

theorem original_of_merged {t : ℕ} (same : OriginalPaidRayResidual.Merged (issuer t))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) := by
  apply Row314RunOneSourceOriginalClient.consume (tubeIndex t) _ inv prior
  intro h v hs marked
  have hv : v=sourceIndex t := by dsimp [tubeIndex] at marked; omega
  subst v
  have src : Row314CommonRank.parent h = issuer t := by
    rw [hs]
    dsimp [sourceIndex, issuer]
    omega
  apply Or.inl
  apply Or.inl
  rw [src]
  exact same

/-- An accepted pair of affine ordinary words settles the actual buyer at every lift. -/
theorem certified (r m clock final stride : ℕ)
    (lo : Row314AffineWordReplay.run clock (issuer r) (129850124217090048*m)=some (final,stride))
    (hi : Row314AffineWordReplay.run clock (9*issuer r-1) (9*129850124217090048*m)=some (final,stride))
    (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (r+m*j))) :
    ThreeLowPairRank.Q P (buyer (r+m*j)) := by
  apply original_of_merged _ inv prior
  refine ⟨clock,?_⟩
  have low := Row314AffineWordReplay.sound clock (issuer r) (129850124217090048*m) final stride lo j
  have high := Row314AffineWordReplay.sound clock (9*issuer r-1) (9*129850124217090048*m) final stride hi j
  have l : issuer (r+m*j)=issuer r+(129850124217090048*m)*j := by simp [issuer,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
  have u : 9*issuer (r+m*j)-1=(9*issuer r-1)+(9*129850124217090048*m)*j := by
    rw [l,Nat.mul_add]
    have positive : 1≤9*issuer r := by dsimp [issuer]; omega
    have scaled : 9*((129850124217090048*m)*j) = (9*129850124217090048*m)*j := by ac_rfl
    rw [scaled]
    omega
  calc
    shortcutStep^[clock] (issuer (r+m*j)) = final+stride*j := by rw [l]; exact low
    _ = shortcutStep^[clock] (9*issuer (r+m*j)-1) := by rw [u]; exact high.symm

theorem original2271 (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (2271+4096*j))) :
    ThreeLowPairRank.Q P (buyer (2271+4096*j)) :=
  certified 2271 4096 53 9247804396764347 16677181699666569 (by decide +kernel) (by decide +kernel) j inv prior

theorem original3295 (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (3295+8192*j))) :
    ThreeLowPairRank.Q P (buyer (3295+8192*j)) :=
  certified 3295 8192 54 20125649732521484 50031545098999707 (by decide +kernel) (by decide +kernel) j inv prior

#print axioms original_of_merged
#print axioms certified
#print axioms original2271
#print axioms original3295
end CollatzConjecture.Row314Exact29SynchronousMerger
