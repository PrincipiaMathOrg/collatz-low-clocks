import Collatz.Community.Ledger.Row314BuyerFootprints

namespace CollatzConjecture.Row314H2PortTwoSources
open ThreeHeightSixGateCertificates
open Row314LocalizedFootprints (LowDonors)
open Row314TwoFamilyIndependentFootprints (CheapSix)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 300000
set_option maxHeartbeats 100000000

abbrev source (k : ℕ) := 11314+147456*k
abbrev floorCaller : Form := ⟨526546,419904⟩
abbrev floorGate : Form := ⟨290830429234,231928233984⟩
def Low (b : ℕ) : Prop := ∃ t, b=value floorGate t ∧
  (Row314FootRank.Foot (value floorCaller t) ∨ ∃ z, t=24911+16384*z)

def sixShapes : List (Form × Form) := [
  (⟨18783154,10077696⟩,⟨162103405618,86973087744⟩),
  (⟨141918130,90699264⟩,⟨45981473842,29386561536⟩),
  (⟨612570034,272097792⟩,⟨1321658903602,587068342272⟩),
  (⟨703269298,272097792⟩,⟨94834273330,36691771392⟩),
  (⟨713346994,272097792⟩,⟨96193227826,36691771392⟩),
  (⟨804046258,272097792⟩,⟨108423818290,36691771392⟩)]

def Donated (b : ℕ) : Prop := ∃ f g t, (f,g)∈sixShapes ∧ CheapSix (value f t) ∧ b=value g t
def Miss (g : Form) : Prop := Avoids g.constant g.slope 147456 11314
instance (g : Form) : Decidable (Miss g) := by unfold Miss; infer_instance

private theorem no_hit {g : Form} (miss : Miss g) (k t : ℕ) : source k ≠ value g t := by
  have prior := avoids_at miss t
  unfold source value
  omega

private theorem interior_books {rs : List Row314FootInterior.Receipt} (book : Row314JointInterior.PathData rs) :
    rs.all (fun r => decide (Avoids (source 0) 147456 r.gate.form.slope (r.gate.form.constant%r.gate.form.slope)))=true := by
  cases book <;> decide +kernel

private theorem paired_books {f : Form} {gs : List Gate} (paired : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g => decide (Miss g.form ∨ f=floorCaller ∧ g.form=floorGate))=true := by
  cases paired <;> decide +kernel

private theorem virtual_books {gs : List Gate} {a d : ℕ} (used : Row314VirtualLocalRays.Used gs a d) :
    gs.all (fun g => decide (Miss g.form ∨ a=24911 ∧ d=16384 ∧ g.form=floorGate))=true := by
  cases used <;> decide +kernel

private theorem floor_to_low (k : ℕ) (fl : Row314StratifiedPrice.Floor LowDonors (source k)) :
    Low (source k) := by
  rcases fl with low|⟨t,e,_⟩|⟨t,e,_⟩
  · rcases low with called|intr|dr|virt
    · obtain ⟨f,gs,reg,g,hm,t,ft,eq⟩ := called
      rcases of_decide_eq_true (List.all_eq_true.mp (paired_books reg) g hm) with miss|⟨rfl,hit⟩
      · exact (no_hit miss k t eq).elim
      exact ⟨t,hit ▸ eq,Or.inl ft⟩
    · obtain ⟨rs,bk,r,mem,eq⟩ := intr
      have av := of_decide_eq_true (List.all_eq_true.mp (interior_books bk) r mem)
      exact (avoids_at av k eq).elim
    · unfold source at dr
      generalize e : 11314+147456*k=b at dr
      cases dr <;> omega
    · obtain ⟨gs,a,d,used,g,mem,t,eq⟩ := virt
      rcases of_decide_eq_true (List.all_eq_true.mp (virtual_books used) g mem) with miss|⟨rfl,rfl,hit⟩
      · exact (no_hit miss k _ eq).elim
      exact ⟨_,hit ▸ eq,Or.inr ⟨t,rfl⟩⟩
  all_goals change 11314+147456*k=82+288*_ at e
  all_goals omega

private theorem low_floor {b : ℕ} (low : Low b) : Row314StratifiedPrice.Floor LowDonors b := by
  obtain ⟨t,rfl,ft|⟨z,rfl⟩⟩ := low
  · apply Or.inl; apply Or.inl
    let gs := Row314JointCheap.book729_185
    exact ⟨floorCaller,gs,.of729_185,gs[12]'(by decide +kernel),List.getElem_mem (by decide +kernel),t,ft,rfl⟩
  · apply Or.inl; apply Or.inr; apply Or.inr; apply Or.inr
    let gs := Row314JointCheap.book729_185
    exact ⟨gs,24911,16384,.u109284,gs[12]'(by decide +kernel),List.getElem_mem (by decide +kernel),z,rfl⟩

private theorem six_books {f : Form} {gs : List Gate} (bk : Row314CarrySix.Book f gs) :
    gs.all (fun g=>decide (Miss g.form ∨ (f,g.form)∈sixShapes))=true := by
  cases bk <;> decide +kernel

private theorem one_books {rs : List Row314FootOne.Ticket} (bk : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r=>decide (Miss r.gate.form))=true := by
  cases bk <;> decide +kernel

private theorem selected {f g : Form} (hit : (f,g)∈sixShapes) (t : ℕ) :
    Row314SixWithoutFive.Selected ((value f t-946)/4608) := by
  simp only [sixShapes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have e : (value ⟨18783154,10077696⟩ t-946)/4608=1889+2187*(t+1) := by
      change (18783154+10077696*t-946)/4608=1889+2187*(t+1); omega
    rw [e]
    exact .of18 (.ray2187_1889 _)
  · have e : (value ⟨141918130,90699264⟩ t-946)/4608=11115+19683*(t+1) := by
      change (141918130+90699264*t-946)/4608=11115+19683*(t+1); omega
    rw [e]
    exact .of29 (.ray19683_11115 _)
  · have e : (value ⟨612570034,272097792⟩ t-946)/4608=14838+59049*(t+2) := by
      change (612570034+272097792*t-946)/4608=14838+59049*(t+2); omega
    rw [e]
    exact .of32 (.ray59049_14838 _)
  · have e : (value ⟨703269298,272097792⟩ t-946)/4608=34521+59049*(t+2) := by
      change (703269298+272097792*t-946)/4608=34521+59049*(t+2); omega
    rw [e]
    exact .of33 (.ray59049_34521 _)
  · have e : (value ⟨713346994,272097792⟩ t-946)/4608=36708+59049*(t+2) := by
      change (713346994+272097792*t-946)/4608=36708+59049*(t+2); omega
    rw [e]
    exact .of33 (.ray59049_36708 _)
  · have e : (value ⟨804046258,272097792⟩ t-946)/4608=56391+59049*(t+2) := by
      change (804046258+272097792*t-946)/4608=56391+59049*(t+2); omega
    rw [e]
    exact .of35 (.ray59049_56391 _)

private theorem donor_to_named {k : ℕ} (hit : Row314MiddleFootprints.SixDonor (source k)) :
    Donated (source k) := by
  obtain ⟨b,early,f,gs,bk,gate,mem,t,rfl,eq⟩ := hit
  rcases of_decide_eq_true (List.all_eq_true.mp (six_books bk) gate mem) with miss|pair
  · exact (no_hit miss k t eq).elim
  refine ⟨f,gate.form,t,pair,?_,eq⟩
  rcases early with cheap|unselected
  · exact cheap
  · exact (unselected (selected pair t)).elim

private theorem named_edge {b : ℕ} (hit : Donated b) : Row314FootRank.Foot b ∧
    (∃ q, CheapSix q ∧ Row314CarrySix.Edge q b) := by
  obtain ⟨f,g,t,pair,cheap,rfl⟩ := hit
  simp only [sixShapes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at pair
  rcases pair with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · let gs := Row314FootRank.b2187_1889
    let gate := gs[3]'(by decide +kernel)
    have mem : gate∈gs := List.getElem_mem (by decide +kernel)
    exact ⟨Row314FootRank.in_foot (.of2187_1889) mem t,
      ⟨_,cheap,⟨_,gs,.b2187_1889,gate,mem,t,rfl,rfl⟩⟩⟩
  · let gs := Row314FootRank.b19683_11115
    let gate := gs[3]'(by decide +kernel)
    have mem : gate∈gs := List.getElem_mem (by decide +kernel)
    exact ⟨Row314FootRank.in_foot (.of19683_11115) mem t,
      ⟨_,cheap,⟨_,gs,.b19683_11115,gate,mem,t,rfl,rfl⟩⟩⟩
  · let gs := Row314FootRank.b59049_14838
    let gate := gs[16]'(by decide +kernel)
    have mem : gate∈gs := List.getElem_mem (by decide +kernel)
    exact ⟨Row314FootRank.in_foot (.of59049_14838) mem t,
      ⟨_,cheap,⟨_,gs,.b59049_14838,gate,mem,t,rfl,rfl⟩⟩⟩
  · let gs := Row314FootRank.b59049_34521
    let gate := gs[2]'(by decide +kernel)
    have mem : gate∈gs := List.getElem_mem (by decide +kernel)
    exact ⟨Row314FootRank.in_foot (.of59049_34521) mem t,
      ⟨_,cheap,⟨_,gs,.b59049_34521,gate,mem,t,rfl,rfl⟩⟩⟩
  · let gs := Row314FootRank.b59049_36708
    let gate := gs[2]'(by decide +kernel)
    have mem : gate∈gs := List.getElem_mem (by decide +kernel)
    exact ⟨Row314FootRank.in_foot (.of59049_36708) mem t,
      ⟨_,cheap,⟨_,gs,.b59049_36708,gate,mem,t,rfl,rfl⟩⟩⟩
  · let gs := Row314FootRank.b59049_56391
    let gate := gs[2]'(by decide +kernel)
    have mem : gate∈gs := List.getElem_mem (by decide +kernel)
    exact ⟨Row314FootRank.in_foot (.of59049_56391) mem t,
      ⟨_,cheap,⟨_,gs,.b59049_56391,gate,mem,t,rfl,rfl⟩⟩⟩

theorem kept_iff (L k : ℕ) : Row314BuyerFootprints.Kept L (source k) ↔
    Low (source k) ∨ Donated (source k) := by
  constructor
  · intro keep
    have old : Row314MiddleFootprints.Kept (source k) := by
      refine ⟨keep.1,fun p => keep.2 ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,Or.inl p.2.2.2.2⟩⟩
    have eq : Row314TariffBottom.parent (39+512*k)=source k := by unfold Row314TariffBottom.parent source; omega
    have reason := Row314MiddleFootprints.kept_reason (h:=39+512*k) (by omega) (by omega) (eq ▸ old)
    rw [eq] at reason
    rcases reason with floor|⟨_,six|one|four|legacy⟩
    · exact Or.inl (floor_to_low k floor)
    · exact Or.inr (donor_to_named six)
    · obtain ⟨_,rs,bk,r,mem,t,hit⟩ := one
      have miss := of_decide_eq_true (List.all_eq_true.mp (one_books bk) r mem)
      exact (no_hit miss k t hit).elim
    · unfold source at four
      generalize e : 11314+147456*k=b at four
      cases four <;> omega
    · obtain ⟨t,e,_⟩ := legacy
      change 11314+147456*k=82+288*(1007+1728*t) at e
      omega
  · rintro (low|six)
    · have floor := low_floor low
      exact ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inl floor),fun p => p.2.2.2.1 floor⟩
    obtain ⟨foot,b,cheap,edge⟩ := named_edge six
    refine ⟨(Row314TwoFamilyIndependentFootprints.protected_five_iff _).2 (Or.inr (Or.inl foot)),?_⟩
    intro p
    rcases p.2.2.2.2 with old|free
    · exact old (Or.inl ⟨b,Or.inl cheap,edge⟩)
    · exact free (Or.inl ⟨b,Or.inl cheap,edge⟩)

#print axioms kept_iff
end CollatzConjecture.Row314H2PortTwoSources

