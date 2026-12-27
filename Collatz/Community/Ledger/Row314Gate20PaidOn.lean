import Collatz.Community.Ledger.Row314BoardAxisMark
import Collatz.Community.Ledger.Row314Gate20Criterion
import Collatz.Community.Ledger.Row314Gate20AllEdges
import Collatz.Community.Ledger.Row314Gate20Ready
import Collatz.Community.Ledger.Row314Gate20ShortCertificate

namespace CollatzConjecture.Row314Gate20PaidOn

open Row314CrossedFloorBatchCriterion (weight)
open Row314CommonRank (Below)
open Row314CertifiedBudgetRank (Supports)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314BoardOriginalRemaining (Family Required)
open Row314Gate20Table (G CS)
open Row314Gate20Helpers (X E J)
open Row314Gate20Coverage (On All)
open Row314Gate20ShortCertificate.Reduction (unpaid)
open ThreeLowPairRank (Q)
set_option maxRecDepth 95000
set_option maxHeartbeats 100000000
set_option exponentiation.threshold 8192

/-- A physical forest root pays its raw buyer, including when no Shield licence is used. -/
theorem supports {d r : ℕ} (word : On d r) (t : ℕ) (inside : t % 2^d = r) :
    Supports weight (385543859986+440301256704*t) (weight (385543859986+440301256704*t)) := by
  by_cases sh : Shield (385543859986+440301256704*t)
  · obtain ⟨dd,rr,words,hr,ok⟩ := word t inside
    obtain ⟨es,edges,len⟩ := Row314Gate20Edges.covered
    have labels : Axis40FactoryWitness.LabelsSoundFit 385543859986 440301256704 30 1 G :=
      Axis40FactoryWitness.labelsSoundFit_of_edges (s:=6561) (v:=26) (D:=11) (CS:=CS)
        (X:=X) (E:=E) (J:=J) (by decide +kernel) (by decide +kernel) (by decide +kernel) edges len
        (by decide +kernel) (by decide +kernel) (fun k hk v => Row314Gate20Ready.ready k hk v)
    have price : FactoryWitness.BuyerPriceAt (fun v => Shield (385543859986+440301256704*v)) 385543859986 440301256704 30 :=
      FactoryWitness.shield_priceAt (fun v => by omega)
    exact Axis40WitnessSieved.shard_sound_at G CS (i1:=1) (by decide +kernel) (by decide +kernel)
      (Axis40FactoryWitness.labelsSound_at price labels sh) ok hr
  · intro P inv below
    have own : Row314OwnTwoLift.OwnOne (385543859986+440301256704*t) := by
      change _ % 576 = 82 ∧ _ % 147456 ≠ 65170
      omega
    have clear (extra : ℕ → Prop) : ¬Row314NestedSiblingRule.Mark extra (385543859986+440301256704*t) := by
      have eqn : 82+576*(355491+1048576*(638+729*t)) = 385543859986+440301256704*t := by omega
      exact eqn ▸ Row314BoardAxisMark.unmarked20 (638+729*t) extra
    exact Row314OwnerFloorDiscount.unmarked_unshielded inv own sh (clear _) below

/-- Roots established by physical words can be removed from the original guarded callbacks. -/
theorem restrict_remaining (roots : List (ℕ × ℕ)) (proved : All roots) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    Family P 19 ↔ ∀ t : ℕ, (∃ p ∈ unpaid.filter (fun q => !roots.contains q), t % 2^p.1 = p.2) →
      Required P (355491+1048576*(638+729*t)) := by
  rw [Row314Gate20ShortCertificate.Reduction.family_iff inv]
  constructor
  · intro orig t hy
    obtain ⟨p,mem,mod⟩ := hy
    exact orig t ⟨p,(List.mem_filter.mp mem).1,mod⟩
  · intro rest t hy
    obtain ⟨p,mem,mod⟩ := hy
    by_cases done : p ∈ roots
    · intro _ _ _ _ below
      change Below weight P (82+288*(2*(355491+1048576*(638+729*t)))) at below
      change Q P (82+288*(2*(355491+1048576*(638+729*t))))
      have eqn : 82+288*(2*(355491+1048576*(638+729*t))) =
          385543859986+440301256704*t := by omega
      rw [eqn] at below ⊢
      exact supports (proved p done) t mod P inv below
    · exact rest t ⟨p,List.mem_filter.mpr ⟨mem,by simpa using done⟩,mod⟩

end CollatzConjecture.Row314Gate20PaidOn
