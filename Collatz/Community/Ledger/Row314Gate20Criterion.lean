import Collatz.Community.Ledger.Row314Gate20Coverage
import Collatz.Community.Ledger.Row314Gate20Helpers
import Collatz.Community.Ledger.GateShieldHull
import Collatz.Community.Ledger.Axis40WitnessSieved

namespace CollatzConjecture.Row314Gate20Criterion
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314CertifiedBudgetRank (Supports)
open Row314PrepaidFrontier (old)
open Row314Gate20Table (G CS)
open Row314Gate20Helpers (X E J)
set_option maxRecDepth 95000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 8192

theorem supports_of_tables
    (edgesAll : ∃ es : List Nat, Axis40FactoryWitness.edgesOk G CS 14457 X E J 0 es=true ∧ es.length=32768)
    (prices : ∀ i : Nat, i<14457 → ∀ v : Nat, FactoryWitness.Fit 385543859986 440301256704 30 v (X i+Row314Gate20Helpers.Y i*v))
    (positive : Row314Gate20Coverage.All GateShieldHull.hull20) (t : Nat) (sh : Shield (385543859986+440301256704*t)) :
    Supports old (385543859986+440301256704*t) (old (385543859986+440301256704*t)) := by
  obtain ⟨es,edges,len⟩ := edgesAll
  have labels : Axis40FactoryWitness.LabelsSoundFit 385543859986 440301256704 30 1 G :=
    Axis40FactoryWitness.labelsSoundFit_of_edges (s:=6561) (v:=26) (D:=11) (CS:=CS)
      (X:=X) (E:=E) (J:=J) (by decide +kernel) (by decide +kernel) Row314Gate20Table.label_tree_depth edges len
      (by decide +kernel) (by decide +kernel) (fun k hk v => by
        change FactoryWitness.Fit 385543859986 440301256704 30 v
          (X k + Row314Gate20Helpers.Y k * v)
        rw [Row314Gate20Helpers.helper_affine_period k v]
        exact prices _ (lt_of_le_of_lt (Nat.mod_le k 16384) hk) v)
  have price : FactoryWitness.BuyerPriceAt (fun v => Shield (385543859986+440301256704*v)) 385543859986 440301256704 30 :=
    FactoryWitness.shield_priceAt (fun v => by omega)
  obtain ⟨p,mem,hr⟩ := GateShieldHull.hull_sound_k20 t sh
  obtain ⟨d,r,words,member,ok⟩ := positive p mem t hr
  exact Axis40WitnessSieved.shard_sound_at G CS (i1:=1) (by decide +kernel) (by decide +kernel)
    (Axis40FactoryWitness.labelsSound_at price labels sh) ok member
end CollatzConjecture.Row314Gate20Criterion
