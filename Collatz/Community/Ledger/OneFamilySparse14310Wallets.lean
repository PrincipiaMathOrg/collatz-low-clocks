import Collatz.Community.Ledger.OneFamilySparse14310Adjacent

namespace CollatzConjecture.OneFamilySparse14310Wallets
open TriplingMersenneSupport TriplingOneFamilySparseRequests OneFamilyChainEndToEnd
open OneFamilySparse14310Adjacent
open private replay result from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

/-- Two physical contacts reduce the actual raw buyer to an ordinary adjacent pair. -/
theorem adjacent_contacts {B y i j k l : ℕ}
    (left : shortcutStep^[i] B = shortcutStep^[j] (2*y+1))
    (right : shortcutStep^[k] (9*B-1) = shortcutStep^[l] y)
    {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a)) :
    Q P B ↔ (P y ↔ P (2*y+1)) := by
  have lo := (label_iterate inv i B).trans ((Iff.of_eq (congrArg P left)).trans (label_iterate inv j _).symm)
  have hi := (label_iterate inv k (9*B-1)).trans ((Iff.of_eq (congrArg P right)).trans (label_iterate inv l _).symm)
  change (P B ↔ P (9*B-1)) ↔ _
  exact ⟨fun q => (lo.symm.trans (q.trans hi)).symm, fun q => lo.trans (q.symm.trans hi.symm)⟩

/-- True wallet at an arbitrary original buyer whose required comparison has this form. -/
theorem paid_adjacent {B y A C h k : ℕ} {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    (below : TriplingAgreementBelowWith V P B)
    (reading : Q P B ↔ (P y ↔ P (2*y+1)))
    (lo : shortcutStep^[h] A=y) (up : shortcutStep^[k] C=2*y+1)
    (pa : 0<A) (pc : 0<C) (fa : 196609*A≤B) (fc : 196609*C≤B) : Q P B := by
  have floor : B≤V B := by unfold V rank; split <;> omega
  have a := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pa (fa.trans floor)
  have c := TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pc (fc.trans floor)
  have left := (label_iterate inv h A).trans (Iff.of_eq (congrArg P lo))
  have right := (label_iterate inv k C).trans (Iff.of_eq (congrArg P up))
  exact reading.mpr (left.symm.trans (a.trans (c.symm.trans right)))

structure Offer where
  r : ℕ
  m : ℕ
  a : ℕ
  da : ℕ
  h : ℕ
  c : ℕ
  dc : ℕ
  k : ℕ
  deriving DecidableEq

def Valid (t : Offer) : Prop :=
    0<t.a ∧ 0<t.c ∧ 196609*t.a≤534757258+1528823808*t.r ∧
    196609*t.da≤1528823808*t.m ∧ 196609*t.c≤534757258+1528823808*t.r ∧
    196609*t.dc≤1528823808*t.m ∧
    replay t.h t.a t.da=some (5019011+14348907*t.r,14348907*t.m) ∧
    replay t.k t.c t.dc=some (10038023+28697814*t.r,28697814*t.m)
instance (t : Offer) : Decidable (Valid t) := by unfold Valid; infer_instance

private theorem affine_fee (x s b d j : ℕ) (f : 196609*x≤b) (g : 196609*s≤d) :
    196609*(x+s*j)≤b+d*j := by
  calc
    196609*(x+s*j)=196609*x+(196609*s)*j := by ring
    _≤b+d*j := Nat.add_le_add f (Nat.mul_le_mul_right j g)

theorem original (t : Offer) (ok : Valid t) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a))
    (below : TriplingAgreementBelowWith V P (buyer (3*(t.r+t.m*j)))) :
    Q P (buyer (3*(t.r+t.m*j))) := by
  rcases ok with ⟨pa,pc,fa,ga,fc,gc,lo,up⟩
  have hb : buyer (3*(t.r+t.m*j))=(534757258+1528823808*t.r)+(1528823808*t.m)*j := by unfold buyer; ring
  apply paid_adjacent inv below (adjacent_iff _ inv) (A:=t.a+t.da*j) (C:=t.c+t.dc*j) (h:=t.h) (k:=t.k)
  · rw [result _ _ _ _ _ j lo]; unfold head; ring
  · rw [result _ _ _ _ _ j up]; unfold head; ring
  · omega
  · omega
  · rw [hb]; exact affine_fee _ _ _ _ _ fa ga
  · rw [hb]; exact affine_fee _ _ _ _ _ fc gc

def offers : List Offer := [
  ⟨145123938951700314, 450283905890997363, 963135453827017211903, 2988372539940947361792, 65, 760995914134927179775, 2361183241434822606848, 70⟩,
  ⟨855320215710145017, 1350851717672992089, 6386009667567882338303, 10085757322300697346048, 62, 5980131595417934626815, 9444732965739290427392, 72⟩,
  ⟨243681783273335033, 450283905890997363, 1617228464288390184959, 2988372539940947361792, 65, 1277810144622925578239, 2361183241434822606848, 70⟩,
  ⟨13746001742893287, 450283905890997363, 91227275958618685439, 2988372539940947361792, 65, 72080810633970319359, 2361183241434822606848, 70⟩,
  ⟨667819632039285, 5559060566555523, 4432079014839975935, 36893488147419103232, 65, 3739566668771229695, 31128880624384868352, 59⟩,
  ⟨29196460617958722, 50031545098999707, 217987224363973214207, 373546567492618420224, 62, 172236819250546737151, 295147905179352825856, 67⟩,
  ⟨222878921845538825, 450283905890997363, 1168724816156635955199, 2361183241434822606848, 71, 1479167345448242380799, 2988372539940947361792, 64⟩,
  ⟨441676993077732887, 450283905890997363, 2316050608379777777663, 2361183241434822606848, 71, 2473243496350866210815, 2521439330575174336512, 59⟩,
  ⟨164865761919237, 205891132094649, 1168416327361757183, 1459166279268040704, 54, 923193147545092095, 1152921504606846976, 59⟩,
  ⟨1765378402478064, 5559060566555523, 9885528838851526655, 31128880624384868352, 60, 11716182327527735295, 36893488147419103232, 64⟩,
  ⟨393720346020165096, 450283905890997363, 2204702306067384631295, 2521439330575174336512, 60, 2064577193793325891583, 2361183241434822606848, 70⟩,
  ⟨245185235370152, 617673396283947, 1830607127786291199, 4611686018427387904, 62, 1544574764069683199, 3891110078048108544, 56⟩,
  ⟨47856110648729192, 50031545098999707, 282314503380910735359, 295147905179352825856, 68, 357304293341465149439, 373546567492618420224, 61⟩,
  ⟨374630395732200, 617673396283947, 2360030587599716351, 3891110078048108544, 57, 2797073289007071231, 4611686018427387904, 61⟩,
  ⟨45280114320010755, 50031545098999707, 338071335723180490751, 373546567492618420224, 62, 267118092423253721087, 295147905179352825856, 67⟩]

theorem validated : offers.all (fun t => decide (Valid t))=true := by decide +kernel

theorem purchased (t : Offer) (member : t ∈ offers) (j : ℕ) {P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a))
    (below : TriplingAgreementBelowWith V P (buyer (3*(t.r+t.m*j)))) :
    Q P (buyer (3*(t.r+t.m*j))) :=
  original t (of_decide_eq_true (List.all_eq_true.mp validated t member)) j inv below

#print axioms adjacent_contacts
#print axioms paid_adjacent
#print axioms original
#print axioms validated
#print axioms purchased
end CollatzConjecture.OneFamilySparse14310Wallets
