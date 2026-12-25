import Collatz.Community.Ledger.Row314GuardedSeedShield

set_option maxRecDepth 60000
set_option maxHeartbeats 120000000

namespace CollatzConjecture.Row314GuardedBridgeNoShield

open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private no_transition no_direct from Collatz.Community.Ledger.Row314GuardedSeedShield
open Row314GuardedSeedShield (B)
open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314CommonRank (parent)
open Row314ResidualBuyerRank (Source)

private abbrev step := 4831838208
private structure Exception where
  buyerBase : ℕ
  buyerStep : ℕ
  donorBase : ℕ
  donorStep : ℕ
  donorSeed : ℕ

private def exceptions : List Exception :=
  [⟨1526194,1119744,405541387090,297538935552,1168927⟩,
   ⟨5682610,3359232,18641790802,11019960576,620441⟩,
   ⟨2056114,1119744,15176431954,8264970432,5327284⟩,
   ⟨113164210,90699264,41248353106,33059881728,820551⟩,
   ⟨143397298,90699264,52268313682,33059881728,121500⟩,
   ⟨31114162,30233088,11341110610,11019960576,751267⟩,
   ⟨180348850,90699264,65737154386,33059881728,2063307⟩]

private def buyerRay (e : Exception) : ℕ × ℕ :=
  (e.buyerBase+e.buyerStep*e.donorSeed,e.buyerStep*(step/Nat.gcd step e.donorStep))

private def buyerRays : List (ℕ × ℕ) := exceptions.map buyerRay
private def OnRay (r : ℕ × ℕ) (b : ℕ) : Prop := b%r.2=r.1%r.2
private def InBuyerRays (b : ℕ) : Prop := ∃ r∈buyerRays, OnRay r b

private def EdgeMatch (e : Exception) (f g : Form) : Prop :=
  f.constant=e.buyerBase ∧ f.slope=e.buyerStep ∧ g.constant=e.donorBase ∧ g.slope=e.donorStep

private instance (e : Exception) (f g : Form) : Decidable (EdgeMatch e f g) := by
  unfold EdgeMatch
  infer_instance

private def Classified (f : Form) (g : Gate) : Prop :=
  Avoids g.form.constant g.form.slope step 82 ∨ exceptions.any (fun e => decide (EdgeMatch e f g.form))=true

private instance (f : Form) (g : Gate) : Decidable (Classified f g) := by
  unfold Classified
  infer_instance

private theorem all_gates_classified {f : Form} {gs : List Gate} (book : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (Classified f g))=true := by
  cases book <;> decide +kernel

private theorem exception_seed {e : Exception} (mem : e∈exceptions) :
    Nat.ModEq step (e.donorBase+e.donorStep*e.donorSeed) 82 := by
  have checked : exceptions.all (fun es => decide ((es.donorBase+es.donorStep*es.donorSeed)%step=82))=true := by
    decide +kernel
  change _ % step = 82 % step
  exact of_decide_eq_true (List.all_eq_true.mp checked _ mem)

private theorem buyer_ray_of_carry {b t : ℕ} (edge : Row314CarrySix.Edge b (B t)) : InBuyerRays b := by
  obtain ⟨f,gs,book,g,member,u,rfl,endpoint⟩ := edge
  have atBridge : value g.form u % step = 82 := by
    rw [←endpoint]
    exact Nat.add_mul_mod_self_left _ _ _
  rcases of_decide_eq_true (List.all_eq_true.mp (all_gates_classified book) g member) with avoid|listed
  · exact (avoids_at avoid u atBridge).elim
  obtain ⟨e,mem,checked⟩ := List.any_eq_true.mp listed
  obtain ⟨fb,fd,gb,gd⟩ : EdgeMatch e f g.form := of_decide_eq_true checked
  have same : Nat.ModEq step (e.donorBase+e.donorStep*u) (e.donorBase+e.donorStep*e.donorSeed) := by
    apply Nat.ModEq.trans (b:=82) _ (exception_seed mem).symm
    change (e.donorBase+e.donorStep*u)%step=82%step
    change (g.form.constant+g.form.slope*u)%step=82 at atBridge
    rw [gb,gd] at atBridge
    exact atBridge
  have params := (same.add_left_cancel' e.donorBase).cancel_left_div_gcd (by decide : 0<step)
  have image := (params.mul_left' e.buyerStep).add_left e.buyerBase
  refine ⟨buyerRay e,List.mem_map_of_mem mem,?_⟩
  unfold OnRay buyerRay value
  rw [fb,fd]
  exact image

private def AvoidBuyerRays (a d : ℕ) : Prop :=
  buyerRays.all (fun r => decide (Avoids a d r.2 (r.1%r.2)))=true

private instance (a d : ℕ) : Decidable (AvoidBuyerRays a d) := by
  unfold AvoidBuyerRays
  infer_instance

private theorem avoids_buyer_rays {a d : ℕ} (tested : AvoidBuyerRays a d) (t : ℕ) :
    ¬InBuyerRays (a+d*t) := by
  rintro ⟨ray,mem,hit⟩
  exact avoids_at (of_decide_eq_true (List.all_eq_true.mp tested ray mem)) t hit

private theorem checked_carry_no_buyer {f : Form} {gs : List Gate} (book : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (AvoidBuyerRays g.form.constant g.form.slope))=true := by
  cases book <;> decide +kernel

private theorem checked_tickets_no_buyer {rs : List Ticket}
    (used : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => decide (AvoidBuyerRays r.gate.form.constant r.gate.form.slope))=true := by
  cases used <;> decide +kernel

private theorem no_cheap_six_on_buyer_rays {b : ℕ} (here : InBuyerRays b) : ¬CheapSix b := by
  intro cheap
  rcases cheap with ticket|carry|direct
  · obtain ⟨_,rs,used,r,member,v,rfl⟩ := ticket
    have tested := of_decide_eq_true (List.all_eq_true.mp (checked_tickets_no_buyer used) r member)
    exact avoids_buyer_rays tested v here
  · obtain ⟨_,_,f,gs,book,g,member,v,_,rfl⟩ := carry
    have tested := of_decide_eq_true (List.all_eq_true.mp (checked_carry_no_buyer book) g member)
    exact avoids_buyer_rays tested v here
  · have avoid {c : ℕ} (present : Row314TwoFamilyLower.SixImages c) : ¬InBuyerRays c := by
      cases present <;> exact avoids_buyer_rays (by decide +kernel) _
    exact avoid direct here

/-- Every CarrySix edge that could seed Shield on this bridge has a buyer
    outside all three branches of the exact CheapSix predicate. -/
theorem no_shield_on_bridge (t : ℕ) : ¬Shield (B t) := by
  intro shield
  cases shield with
  | seed _ source =>
    rcases source with direct|⟨b,cheap,edge⟩
    · exact no_direct direct
    · exact no_cheap_six_on_buyer_rays (buyer_ray_of_carry edge) cheap
  | next _ edge => exact no_transition edge

/-- Every actual guarded source on this bridge must be marked. -/
theorem mark_of_source {t : ℕ} (source : Source (2^24*t)) : Thin43Transport.Mark (B t) := by
  classical
  by_contra off
  have address : parent (2^24*t)=B t := by show 82+288*(2^24*t) = 82+4831838208*t; omega
  have shield := (Thin43Transport.source_price source (by rwa [address])).1
  exact no_shield_on_bridge t (by rwa [←address])

#print axioms no_shield_on_bridge
#print axioms mark_of_source
end CollatzConjecture.Row314GuardedBridgeNoShield
