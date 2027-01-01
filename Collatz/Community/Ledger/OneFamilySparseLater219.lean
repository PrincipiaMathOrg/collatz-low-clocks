import Collatz.Community.Ledger.OneFamilySparseMixed219Charge

namespace CollatzConjecture.OneFamilySparseLater219
open OneFamilyChainEndToEnd (V)
open OneFamilyResidual (StepOn)
open TriplingFullHorizonResidual (Residual4)
open Row314CofactorCharge (reading decode)
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private theorem at_lift {a d h r s : ℕ} (multiple : 2^h ∣ d)
    (head : shortcutStep^[h] a = r) (slope : shortcutSlope h a*(d/2^h)=s)
    (t : ℕ) : shortcutStep^[h] (a+d*t)=r+s*t := by
  obtain ⟨z,rfl⟩ := multiple
  rw [Nat.mul_assoc,shortcutIterate_add_pow,head]
  rw [Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0 < 2^h)] at slope
  rw [←slope,Nat.mul_assoc]

private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h n : ℕ, P n ↔ P (shortcutStep^[h] n)
  | 0, _ => Iff.rfl
  | h+1, n => by rw [Function.iterate_succ_apply]; exact (inv n).trans (along inv h _)

private theorem relate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {a d h j : ℕ} (meet : shortcutStep^[h] a=shortcutStep^[j] d) : P a ↔ P d := by
  have lo := along inv h a
  rw [meet] at lo
  exact lo.trans (along inv j d).symm

abbrev buyer (t : ℕ) := 568454133522225901990383108969652469760746519012895623360640846394+881831192809982054582262160396862718552905094310022966788909453144740384083017728*t
abbrev residue : ℕ := 3947598149459902097155438256733697706671850826478441828893339211
abbrev period : ℕ := 2^43*3^138
abbrev Selected (b : ℕ) := reading 10 4 2 residue 43 138 b

abbrev lower (t : ℕ) := 1968124960878969106606353091979326858099940000135662899560447+3053111727937048121519938081283763195349892173801069559634135515833646972928*t
theorem lower_meet (t : ℕ) : shortcutStep^[11] (buyer t)=shortcutStep^[210] (lower t) := by
  have src : buyer t = 568454133522225901990383108969652469760746519012895623360640846394+881831192809982054582262160396862718552905094310022966788909453144740384083017728*t := rfl
  rw [src]
  exact (at_lift (a:=568454133522225901990383108969652469760746519012895623360640846394) (d:=881831192809982054582262160396862718552905094310022966788909453144740384083017728) (h:=11) (r:=202345245770362637964350237518982739480265728691602006557571863783) (s:=313894013456287557514877497524078575109896393433597042377497554366462763670175744)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) t).trans
    (at_lift (a:=1968124960878969106606353091979326858099940000135662899560447) (d:=3053111727937048121519938081283763195349892173801069559634135515833646972928) (h:=210) (r:=202345245770362637964350237518982739480265728691602006557571863783) (s:=313894013456287557514877497524078575109896393433597042377497554366462763670175744)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) t).symm

abbrev upper (t : ℕ) := 2332592546226926348570492553456979979970299259420044917997567+3618502788666131106986593281521497120414687020801267626233049500247285301248*t
theorem upper_meet (t : ℕ) : shortcutStep^[47] (9*buyer t-1)=shortcutStep^[251] (upper t) := by
  have src : 9*buyer t-1 = 5116087201700033117913447980726872227846718671116060610245767617545+7936480735289838491240359443571764466976145848790206701100185078302663456747159552*t := by dsimp [buyer]; omega
  rw [src]
  exact (at_lift (a:=5116087201700033117913447980726872227846718671116060610245767617545) (d:=7936480735289838491240359443571764466976145848790206701100185078302663456747159552) (h:=47) (r:=30800623640328340443403000344485944838730388006811380160735626847) (s:=47780373265559358009192445772039644256794138579444188363337645975725833060824587)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) t).trans
    (at_lift (a:=2332592546226926348570492553456979979970299259420044917997567) (d:=3618502788666131106986593281521497120414687020801267626233049500247285301248) (h:=251) (r:=30800623640328340443403000344485944838730388006811380160735626847) (s:=47780373265559358009192445772039644256794138579444188363337645975725833060824587)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) t).symm

theorem paid {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (below : TriplingAgreementBelowWith V P (buyer t)) :
    TriplingOneFamilySparseRequests.Q P (buyer t) := by
  have wallet : buyer t ≤ V (buyer t) := by unfold V TriplingOneFamilySparseRequests.rank; split <;> omega
  have cheap (x : ℕ) (pos : 0<x) (fee : 196609*x≤buyer t) : P x ↔ P 1 :=
    TriplingOneFamilySparseRequests.interval (fuel:=Nat.size) OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below pos (fee.trans wallet)
  have lo := (relate inv (lower_meet t)).trans
    (cheap (lower t) (by dsimp [lower]; omega) (by dsimp [lower,buyer]; omega))
  have hi := (relate inv (upper_meet t)).trans
    (cheap (upper t) (by dsimp [upper]; omega) (by dsimp [upper,buyer]; omega))
  exact lo.trans hi.symm

theorem support (v : ℕ) : Selected (10+144*v) ↔ ∃ t, v=residue+period*t :=
  decode 10 4 2 v residue 43 138

theorem buyer_support (b : ℕ) : Selected b ↔ ∃ t, b=buyer t := by
  unfold Selected reading Row314CofactorCharge.stride
  rw [HeightOneJacobiChargeSeries.observed_iff,HeightOneBuyerCoefficient.selected_iff]
  constructor
  · rintro ⟨t,e⟩
    exact ⟨t,by dsimp only [residue] at e; dsimp only [buyer]; omega⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t,by dsimp only [residue,buyer]; omega⟩

theorem coefficient_paid (b : ℕ) (sel : Selected b) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (below : TriplingAgreementBelowWith V P b) :
    TriplingOneFamilySparseRequests.Q P b := by
  obtain ⟨t,rfl⟩ := (buyer_support b).mp sel
  exact paid inv t below

theorem remaining_iff : StepOn Residual4 ↔ StepOn (fun b => Residual4 b ∧ ¬Selected b) := by
  constructor
  · intro all P inv b pos sparse h below
    exact all P inv b pos sparse h.1 below
  · intro other P inv b pos sparse h below
    by_cases sel : Selected b
    · exact coefficient_paid b sel inv below
    · exact other P inv b pos sparse ⟨h,sel⟩ below

#print axioms lower_meet
#print axioms upper_meet
#print axioms support
#print axioms buyer_support
#print axioms coefficient_paid
#print axioms remaining_iff
end CollatzConjecture.OneFamilySparseLater219
