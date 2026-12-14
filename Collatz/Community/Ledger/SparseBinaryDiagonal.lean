import Collatz.Community.Ledger.PhysicalBinaryWindow
import Collatz.Community.Ledger.SparsePhysicalBinary

/-!
# The strict half-parent binary comparison on the sparse physical row

For every `B=10+144*k` let `v=B/2`. Two-way binary comparisons at positive
indices strictly below `v` identify the lower physical label with `P (4*v-1)`.
The original comparison is consequently equivalent to the single binary
comparison at `v`. A dyadic tree with 25 leaves checks both endpoints using
the `PhysicalBinaryWindow` checker and its finite label bound.
-/

namespace CollatzConjecture.SparseBinaryDiagonal

open SparsePhysicalBinary (parent wallet transverse)
open TriplingOneFamilySparseRequests (Q)
open private Certificate Certificate.leaf Certificate.two Statement verify verify_sound from Collatz.Community.Ledger.PhysicalBinaryWindow

/-- All two-way binary comparisons at positive indices strictly below v. -/
def Earlier (P : ℕ → Prop) (v : ℕ) : Prop :=
  ∀ u : ℕ, 0<u → u<v → PhysicalBinaryWindow.Edge P u

private def certificate : Certificate :=
  (Certificate.two
    (Certificate.leaf true "BA" "BBjAp")
    (Certificate.two
      (Certificate.leaf true "BA" "BBAABjA")
      (Certificate.two
        (Certificate.two
          (Certificate.leaf true "BA" "BBAABABj")
          (Certificate.two
            (Certificate.leaf true "BA" "BBAABABABA")
            (Certificate.two
              (Certificate.two
                (Certificate.leaf true "BA" "BBAABABABBj")
                (Certificate.two
                  (Certificate.leaf true "BA" "BBAABABABBABA")
                  (Certificate.leaf true "BA" "BBjAPPBBBBABjABABjA")))
              (Certificate.leaf true "BA" "BBAABABAp"))))
        (Certificate.two
          (Certificate.two
            (Certificate.two
              (Certificate.two
                (Certificate.leaf true "BA" "BBAABABBAp")
                (Certificate.two
                  (Certificate.leaf true "BA" "BBAABABBABBjA")
                  (Certificate.two
                    (Certificate.two
                      (Certificate.leaf true "BA" "BBAABABBABBABj")
                      (Certificate.two
                        (Certificate.two
                          (Certificate.two
                            (Certificate.leaf true "BA" "BBAABABBABBABABAPaJbabbbpBBjA")
                            (Certificate.leaf true "BA" "BBAABABBABBABABABA"))
                          (Certificate.leaf true "BA" "BBAABABBABBABABj"))
                        (Certificate.two
                          (Certificate.two
                            (Certificate.leaf true "BA" "BBjAPPBBBBABBBjABABAppabb")
                            (Certificate.leaf true "BA" "BBAABABBABBABABBjA"))
                          (Certificate.leaf true "BA" "BBAABABBABBABAp"))))
                    (Certificate.two
                      (Certificate.two
                        (Certificate.leaf true "BA" "BBjAPPBBBBABBBAAAppabbabbabb")
                        (Certificate.leaf true "BA" "BBAABABBABBABBjA"))
                      (Certificate.leaf true "BA" "BBAABABBABBAp")))))
              (Certificate.two
                (Certificate.leaf true "BA" "BBAABABBABj")
                (Certificate.two
                  (Certificate.leaf true "BA" "BBAABABBABAPaJaabbbabbbbbppp")
                  (Certificate.leaf true "BA" "BBAABABBABABA"))))
            (Certificate.leaf true "BA" "BBAABABBjA"))
          (Certificate.leaf true "BA" "BBAABAp")))))

private theorem checked : verify 9 (72,5) (648,44) certificate=true := by decide +kernel

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

/-- Strictly earlier binary edges identify the odd half-parent with the lower
endpoint of its own binary comparison. -/
theorem lower_of_smaller (k : ℕ) (smaller : Earlier P (wallet k)) :
    P (wallet k) ↔ P (4*wallet k-1) := by
  have h := verify_sound hp certificate 9 (72,5) (648,44) checked k
  change PhysicalBinaryWindow.Window P 9 (648*k+44) → (P (72*k+5) ↔ P (4*(72*k+5)-1)) at h
  rw [show 72*k+5=wallet k by unfold wallet;omega] at h
  apply h
  intro u up cost
  exact smaller u up (by unfold wallet;omega)

/-- The transverse comparison at `2+27*k` costs only strictly earlier binary
edges for every k. -/
theorem transverse_of_smaller (k : ℕ) (smaller : Earlier P (wallet k)) : Q P (transverse k) := by
  have step : shortcutStep (parent k)=wallet k := by
    rw [shortcutStep,ite_eq_left (show Even (parent k) from ⟨wallet k,by unfold parent wallet;omega⟩)]
    unfold parent wallet;omega
  have half := hp (parent k)
  rw [step] at half
  exact (SparsePhysicalBinary.transverse_iff hp k).mpr (half.trans (lower_of_smaller hp k smaller))

/-- At the original parent, and under comparisons strictly below half that
parent, its physical callback is exactly the two-way binary edge at half. -/
theorem physical_iff_edge (k : ℕ) (smaller : Earlier P (wallet k)) :
    Q P (parent k) ↔ PhysicalBinaryWindow.Edge P (wallet k) :=
  (SparsePhysicalBinary.comparison_triangle hp k).mp (transverse_of_smaller hp k smaller)

end CollatzConjecture.SparseBinaryDiagonal
