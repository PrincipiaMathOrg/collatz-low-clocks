import Collatz.Community.Ledger.Row314Exact31PriceDispatch
import Collatz.Community.Ledger.Row314AffineWordReplay
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314Exact31SignedLeaf
open Row314Exact31PriceDispatch (Chart Cover Leaf receive compatible Reading)
open Row314Exact31ChargeBuyer (source)
open Row314Exact31ThirdCharge (lower upper buyer)
open Row314RunOneSourceOriginal (stock)
open Row314AffineWordReplay (sound)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

abbrev parameter (j : ℕ) := 1391878+4782969*j

namespace contracted
abbrev donor (j : ℕ) := 1050487654235557630805990908210+3609833154556168881605846237184*j

theorem wallet (j : ℕ) : stock (donor j)=donor j := by
  apply stock_floor (by dsimp [donor]; omega) (by unfold Row314OwnThreeFourFive.Raised; dsimp [donor]; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b124416_106674,.b124416_106674Path,Row314JointInterior.b124416_106674[4]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (1050487654235557630805990908210+3609833154556168881605846237184*j)%38654705664=110451958066%38654705664
  omega

theorem chart (j : ℕ) : Chart (parameter j) .direct .contracted := by
  refine ⟨donor j,by dsimp [donor]; omega,by dsimp [donor]; omega,?_,Or.inl ⟨?_,?_⟩⟩
  · rw [wallet]; dsimp [source,donor,parameter]; omega
  · refine ⟨0,92,?_⟩
    change receive .direct (lower (parameter j)) = shortcutStep^[92] (donor j)
    have dest : donor j = 1050487654235557630805990908210+3609833154556168881605846237184*j := by dsimp [donor] <;> omega
    rw [dest, sound 92 1050487654235557630805990908210 3609833154556168881605846237184 859726444992569185733 2954312706550833698643 (by decide +kernel)]
    dsimp [receive,lower,parameter]
    omega
  · refine ⟨0,92,?_⟩
    change receive .contracted (upper (parameter j)) = shortcutStep^[92] (9*donor j-1)
    have dest : 9*donor j-1 = 9454388888120018677253918173889+32488498391005519934452616134656*j := by dsimp [donor] <;> omega
    rw [dest, sound 92 9454388888120018677253918173889 32488498391005519934452616134656 7737538004933122671484 26588814358957503287787 (by decide +kernel)]
    dsimp [receive,upper,parameter]
    omega
end contracted

namespace expanded
abbrev donor (j : ℕ) := 108791717780513983040156172855054898+373845373814507589254195735703846912*j

theorem wallet (j : ℕ) : stock (donor j)=donor j := by
  apply stock_floor (by dsimp [donor]; omega) (by unfold Row314OwnThreeFourFive.Raised; dsimp [donor]; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),?_⟩
  change (108791717780513983040156172855054898+373845373814507589254195735703846912*j)%1207959552=1579979314%1207959552
  omega

theorem chart (j : ℕ) : Chart (parameter j) .direct .expanded := by
  refine ⟨donor j,by dsimp [donor]; omega,by dsimp [donor]; omega,?_,Or.inl ⟨?_,?_⟩⟩
  · rw [wallet]; dsimp [source,donor,parameter]; omega
  · refine ⟨0,115,?_⟩
    change receive .direct (lower (parameter j)) = shortcutStep^[115] (donor j)
    have dest : donor j = 108791717780513983040156172855054898+373845373814507589254195735703846912*j := by dsimp [donor] <;> omega
    rw [dest, sound 115 108791717780513983040156172855054898 373845373814507589254195735703846912 859726444992569185733 2954312706550833698643 (by decide +kernel)]
    dsimp [receive,lower,parameter]
    omega
  · refine ⟨0,115,?_⟩
    change receive .expanded (upper (parameter j)) = shortcutStep^[115] (9*donor j-1)
    have dest : 9*donor j-1 = 979125460024625847361405555695494081+3364608364330568303287761621334622208*j := by dsimp [donor] <;> omega
    rw [dest, sound 115 979125460024625847361405555695494081 3364608364330568303287761621334622208 69637842044398104043364 239299329230617529590083 (by decide +kernel)]
    dsimp [receive,upper,parameter]
    omega
end expanded

theorem covered : Cover 1391878 14 := by
  apply Cover.leaf
  intro lo hi
  cases hi with
  | false => exact ⟨.direct,.contracted,True.intro,rfl,contracted.chart⟩
  | true => exact ⟨.direct,.expanded,True.intro,rfl,expanded.chart⟩

theorem original {t : ℕ} (seen : Reading 1391878 14 t)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer t)) :
    ThreeLowPairRank.Q P (buyer t) :=
  Row314Exact31PriceDispatch.original covered seen inv prior

#print axioms covered
#print axioms original
end CollatzConjecture.Row314Exact31SignedLeaf
