import Collatz.Community.Ledger.OriginalExpandingPairDescent
import Collatz.Community.Ledger.OriginalTransientUpperCycleTerminal

/-! # Sharp prices and the surviving upper test on the 328-step reduction

The terminal lower label pays the outer original tariff from the 202nd
edge, and its raw source pays from the 225th. Both ordinary arrivals fit
the outer binary horizon. The raw source arrives at the fourth iterate
of the outer upper arm. A fourth-residual outer parent excludes every
paid arrival to the initial upper arm throughout that same horizon.
-/
namespace CollatzConjecture.OriginalTransientUpperCyclePrice

open Function
open OriginalTransientUpperCycleTerminal (data certified Node Run)
open OriginalTransientUpperCycleChart (period odds intercept den)
open OriginalExpandingPairDescent (fee Path)
open OriginalSinglePairReduction (upper Invariant Q)
open OriginalTwoDonorInterval (Affordable)
open TriplingFullHorizonResidual (Residual4)
open OneFamilyChainEndToEnd (V)
local notation "T" => shortcutStep
set_option Elab.async false
set_option exponentiation.threshold 1600
set_option maxRecDepth 14000

private abbrev A : ℕ := 2^period
private abbrev G : ℕ := 3^odds

private theorem scaled {H k P Z : ℕ} (way : Run H k P Z) : Path A G k P Z :=
  OriginalExpandingPairDescent.of_run certified (Nat.mul_comm ..).le way

private theorem shift {H k P Z : ℕ} (way : Run H k P Z) : A^k*(P+171) ≤ G^k*(Z+171) := by
  induction way with
  | zero => simp
  | @succ k P C Z root edge tail ih =>
    have room : intercept+171*A ≤ 171*G := by decide +kernel
    have base : A*P=G*C+intercept := edge.symm
    have step : A*(P+171) ≤ G*(C+171) := by
      rw [Nat.mul_add,Nat.mul_add,base,Nat.mul_comm A 171,Nat.mul_comm G 171]
      omega
    calc
      _ = A^k*(A*(P+171)) := by rw [pow_succ,Nat.mul_assoc]
      _ ≤ A^k*(G*(C+171)) := Nat.mul_le_mul_left _ step
      _ = G*(A^k*(C+171)) := by ring
      _ ≤ G*(G^k*(Z+171)) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [pow_succ];ring

private theorem before {H k P Z r t : ℕ} (way : Run H k P Z) (bound : G^r ≤ t*A^r) (early : k≤r) :
    P ≤ t*(Z+171) := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le early
  have ratio : G^k ≤ t*A^k := Nat.le_of_mul_le_mul_right (c:=A^s) (calc
    G^k*A^s ≤ G^k*G^s := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide +kernel) _)
    _ = G^(k+s) := (pow_add ..).symm
    _ ≤ t*A^(k+s) := bound
    _ = _ := by rw [pow_add,Nat.mul_assoc]) (by positivity)
  apply Nat.le_of_mul_le_mul_left (c:=A^k) _ (by positivity)
  calc
    A^k*P ≤ A^k*(P+171) := Nat.mul_le_mul_left _ (Nat.le_add_right ..)
    _ ≤ G^k*(Z+171) := shift way
    _ ≤ (t*A^k)*(Z+171) := Nat.mul_le_mul_right _ ratio
    _ = _ := by ring

theorem large {H Z : ℕ} (node : Node H Z) : 11066≤Z := by
  have d : 16384 ∣ den*Z+intercept := (pow_dvd_pow 2
    (by omega : 14 ≤ max H ((Z.log2+1)/3)+21)).trans node.address
  have near : Z ≡ 11066 [MOD 16384] :=
    Nat.ModEq.cancel_left_of_coprime (by decide +kernel : Nat.Coprime 16384 den)
      (Nat.ModEq.add_right_cancel' intercept ((Nat.modEq_zero_iff_dvd.mpr d).trans
        (by decide +kernel : 0 ≡ den*11066+intercept [MOD 16384])))
  exact (show Z%16384=11066 from near) ▸ Nat.mod_le Z 16384

theorem thresholds {H k P Z : ℕ} (way : Run H k P Z) :
    (fee*Z≤P ↔ 202≤k) ∧ (fee*(4*Z-1)≤P ↔ 225≤k) := by
  have size:=large way.last
  have gain : A≤G := by decide +kernel
  constructor
  · constructor
    · intro price
      by_contra! short
      have cap:=before way (by decide +kernel : G^201 ≤ 189886*A^201) (by omega)
      dsimp only [fee] at price
      omega
    · intro deep
      exact (scaled way).price (by positivity) (OriginalExpandingPairDescent.monotone_rate gain
        (by decide +kernel : fee*A^202 ≤ G^202) deep)
  · constructor
    · intro price
      by_contra! short
      have cap:=before way (by decide +kernel : G^224 ≤ 762953*A^224) (by omega)
      dsimp only [fee] at price
      omega
    · intro deep
      have paid:=(scaled way).price (by positivity) (OriginalExpandingPairDescent.monotone_rate gain
        (by decide +kernel : (4*fee)*A^225 ≤ G^225) deep)
      dsimp only [fee] at paid ⊢
      omega

/-- At every deeper run the first 202 edges already provide this fixed
affordable clock to the *initial* lower value. -/
theorem lower_witness {H k P Z : ℕ} (way : Run H k P Z) (deep : 202≤k) :
    ∃ y, 0<y ∧ fee*y≤P ∧ 66256≤P.log2+1 ∧ T^[66256] y=P := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le deep
  obtain ⟨X,front,_⟩:=OriginalExpandingPairDescent.split way
  have clock : 328*202+21 ≤ P.log2+1 := OriginalExpandingPairDescent.inside certified front (by decide)
  have arrive:=OriginalTransientUpperCycleTerminal.Run.lower front
  rw [show (328:ℕ)*202=66256 by decide +kernel] at arrive
  exact ⟨X,(by decide : 0<154).trans_le front.last.large,(thresholds front).1.mpr le_rfl,
    (by decide : 66256 ≤ 328*202+21).trans clock,arrive⟩

/-- At the 225th edge the terminal and the row-zero source fund two
ordinary contacts within the same outer horizon, with upper offset four. -/
theorem contacts {H k P Z : ℕ} (way : Run H k P Z) (deep : 225≤k) :
    fee*Z≤P ∧ fee*(4*Z-1)≤P ∧ 328*k+6≤P.log2+1 ∧
    T^[328*k] Z=P ∧ T^[328*k+6] (4*Z-1)=T^[4] (upper P) := by
  have time : 328*k+21 ≤ P.log2+1 := OriginalExpandingPairDescent.inside certified way (by omega)
  refine ⟨(thresholds way).1.mpr (by omega),(thresholds way).2.mpr deep,by omega,
    OriginalTransientUpperCycleTerminal.Run.lower way,?_⟩
  rw [show 328*k+6=(328*k+4)+2 by omega,iterate_add_apply,
    show T^[2] (4*Z-1)=upper Z from OriginalRowZeroInheritedCallback.source_upper Z]
  exact OriginalTransientUpperCycleTerminal.Run.upper way

theorem callback {H k P Z : ℕ} (way : Run H k P Z) (deep : 225≤k) {I : ℕ→Prop}
    (inv : Invariant I) (below : TriplingAgreementBelowWith V I P) :
    (I P ↔ I 1) ∧ (I (upper P) ↔ I 1) ∧ Q I P :=
  (scaled way).callback (by positivity) (OriginalExpandingPairDescent.monotone_rate
    (by decide +kernel) (by decide +kernel : (4*fee)*A^225 ≤ G^225) deep) way.first.sparse inv below

theorem residual_upper {H k P Z : ℕ} (way : Run H k P Z) (deep : 202≤k) (res : Residual4 P) :
    ∀ {y j : ℕ}, 0<y → fee*y≤P → T^[j] y=upper P → P.log2+1<j := by
  obtain ⟨z,pos,paid,scope,hit⟩:=lower_witness way deep
  have lower : TriplingShortAncestorResidual.search P (P.log2+1) P=true :=
    (TriplingShortAncestorResidual.search_iff ..).mpr ⟨z,66256,pos,paid,scope,hit⟩
  intro y j yp money upperHit
  by_contra! early
  have upperFound : TriplingShortAncestorResidual.search P (P.log2+1) (9*P-1)=true :=
    (TriplingShortAncestorResidual.search_iff ..).mpr ⟨y,j,yp,money,early,upperHit⟩
  have phase:=way.first.profile
  have row : 10+144*(P/144)=P := by omega
  change TriplingFullHorizonResidual.test4 (P/144)=false at res
  delta TriplingFullHorizonResidual.test4 TriplingFullHorizonResidual.fullPair at res
  simp only [row,lower,upperFound,Bool.and_self,Bool.or_true] at res
  exact (by decide : ¬true=false) res

#print axioms thresholds
#print axioms lower_witness
#print axioms contacts
#print axioms callback
#print axioms residual_upper
end CollatzConjecture.OriginalTransientUpperCyclePrice
