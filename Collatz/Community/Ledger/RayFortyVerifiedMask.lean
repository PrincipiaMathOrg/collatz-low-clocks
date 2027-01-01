import Collatz.Community.Ledger.RayFortyBinaryMeet
import Collatz.Community.Ledger.RayFortyPaidDoors
namespace CollatzConjecture.RayFortyVerifiedMask
open RayFortyPaidDoors (b x)
open RayFortyBinaryMeet (initial covered)
open FifthBatchPhysical (cost)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)

theorem pay {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (h t : ℕ) (ok : covered h t=true)
    (below : Below (cost extra) P (b t)) : Q P (b t) := by
  obtain ⟨a,l,z,r⟩:=RayFortyPaidDoors.labels inv extra t below
  have model : RayFortyBinaryMeet.Models initial P t (P (b t)) (P (9*b t-1)) := by
    change (P (b t) ↔ P (x t)) ∧ (P (b t) ↔ P (9750539572964+7625597484987*t)) ∧
      (P (9*b t-1) ↔ P (120377031761+94143178827*t)) ∧
      (P (9*b t-1) ↔ P (361131095294+282429536481*t))
    rw [←show 243*x t-1=9750539572964+7625597484987*t by unfold x;omega,
        ←show 3*x t-4=120377031761+94143178827*t by unfold x;omega,
        ←show 9*x t-1=361131095294+282429536481*t by unfold x;omega]
    exact ⟨a,l,z,r⟩
  apply RayFortyBinaryMeet.sound inv h (t%2^h) (t/2^h) ok
  rwa [Nat.mod_add_div]

theorem family20 {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (extra : ℕ → Prop) (u : ℕ) (below : Below (cost extra) P (b (20+256*u))) :
    Q P (b (20+256*u)) := pay inv extra 8 _ (RayFortyBinaryMeet.family20 u) below

#print axioms pay
#print axioms family20
end CollatzConjecture.RayFortyVerifiedMask
