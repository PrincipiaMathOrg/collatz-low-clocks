import Collatz.Ledger.PowerDepth13Paths
import Collatz.Ledger.PowerDepth14Paths

/- Adapted from Row314Depth14Shield (site 781994b9cd6a).
Project the full depth-13 class once, then prove that the resulting
twelve rows are covered by the two path libraries. -/

set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace CollatzConjecture.PowerDepth13Shield

open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314ConditionalInterior (Registered Transition)
open Row314FootInterior (Receipt)
open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314CommonRank (parent)

private abbrev step : ℕ := 2359296
abbrev B (t : ℕ) := 82+2359296*t

private structure Pencil where
  buyerBase : ℕ
  buyerStep : ℕ
  donorBase : ℕ
  donorStep : ℕ
  u0 : ℕ
  uStep : ℕ
  t0 : ℕ
  tStep : ℕ
  deriving DecidableEq

private def pencils : List Pencil := [
  ⟨1526194,1119744,405541387090,297538935552,543,1024,68651489,129140163⟩,
  ⟨5682610,3359232,18641790802,11019960576,921,1024,4309771,4782969⟩,
  ⟨2056114,1119744,15176431954,8264970432,2484,4096,8708260,14348907⟩,
  ⟨113164210,90699264,41248353106,33059881728,327,1024,4599605,14348907⟩,
  ⟨143397298,90699264,52268313682,33059881728,668,1024,9382574,14348907⟩,
  ⟨31114162,30233088,11341110610,11019960576,675,1024,3157643,4782969⟩,
  ⟨180348850,90699264,65737154386,33059881728,971,1024,13634102,14348907⟩]

private def owner (p : Pencil) : ℕ × ℕ :=
  (p.buyerBase+p.buyerStep*p.u0,p.buyerStep*p.uStep)

private def owners : List (ℕ × ℕ) := pencils.map owner

private def tickets : List (ℕ × ℕ) := [
  (66909106,37748736),
  (60762034,37748736),
  (4656670642,2415919104),
  (220197234610,77309411328),
  (138832640434,77309411328),
  (4697225650,2415919104)]

private structure Match where
  pencil : Pencil
  ticket : ℕ × ℕ
  root : ℕ
  period : ℕ

private def matchRows : List Match := [
  ⟨⟨5682610,3359232,18641790802,11019960576,921,1024,4309771,4782969⟩,(60762034,37748736),4,8⟩,
  ⟨⟨1526194,1119744,405541387090,297538935552,543,1024,68651489,129140163⟩,(66909106,37748736),7,8⟩,
  ⟨⟨5682610,3359232,18641790802,11019960576,921,1024,4309771,4782969⟩,(4656670642,2415919104),346,512⟩,
  ⟨⟨31114162,30233088,11341110610,11019960576,675,1024,3157643,4782969⟩,(4697225650,2415919104),504,512⟩,
  ⟨⟨113164210,90699264,41248353106,33059881728,327,1024,4599605,14348907⟩,(4697225650,2415919104),42,512⟩,
  ⟨⟨180348850,90699264,65737154386,33059881728,971,1024,13634102,14348907⟩,(4697225650,2415919104),231,512⟩,
  ⟨⟨143397298,90699264,52268313682,33059881728,668,1024,9382574,14348907⟩,(4697225650,2415919104),383,512⟩,
  ⟨⟨31114162,30233088,11341110610,11019960576,675,1024,3157643,4782969⟩,(138832640434,77309411328),291,16384⟩,
  ⟨⟨5682610,3359232,18641790802,11019960576,921,1024,4309771,4782969⟩,(220197234610,77309411328),11233,16384⟩,
  ⟨⟨143397298,90699264,52268313682,33059881728,668,1024,9382574,14348907⟩,(138832640434,77309411328),1336,16384⟩,
  ⟨⟨113164210,90699264,41248353106,33059881728,327,1024,4599605,14348907⟩,(138832640434,77309411328),12259,16384⟩,
  ⟨⟨180348850,90699264,65737154386,33059881728,971,1024,13634102,14348907⟩,(138832640434,77309411328),13472,16384⟩]

/-- The twelve exact candidate Shield progressions in the parameter t. -/
def shieldRays : List (ℕ × ℕ) :=
  matchRows.map (fun m => (m.pencil.t0+m.pencil.tStep*m.root,m.pencil.tStep*m.period))

private def pairMatches (p : Pencil) (f g : Form) : Prop :=
  f.constant=p.buyerBase ∧ f.slope=p.buyerStep ∧ g.constant=p.donorBase ∧ g.slope=p.donorStep

private instance (p : Pencil) (f g : Form) : Decidable (pairMatches p f g) := by
  unfold pairMatches
  infer_instance

private def carryClass (f : Form) (g : Gate) : Prop :=
  Avoids g.form.constant g.form.slope step 82 ∨ pencils.any (fun p => decide (pairMatches p f g.form))=true

private instance (f : Form) (g : Gate) : Decidable (carryClass f g) := by unfold carryClass; infer_instance

private theorem carry_checked {f : Form} {gs : List Gate} (book : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (carryClass f g))=true := by cases book <;> decide +kernel

private def pencilValid (p : Pencil) : Prop :=
  p.u0<p.uStep ∧ p.uStep=step/Nat.gcd step p.donorStep ∧
  p.donorBase+p.donorStep*p.u0=82+step*p.t0 ∧ p.donorStep*p.uStep=step*p.tStep

private instance (p : Pencil) : Decidable (pencilValid p) := by unfold pencilValid; infer_instance

private theorem all_pencils_valid : pencils.all (fun p => decide (pencilValid p))=true := by decide +kernel

private theorem carry_pencil {b t : ℕ} (edge : Row314CarrySix.Edge b (B t)) :
    ∃ p∈pencils, ∃ w, b=(owner p).1+(owner p).2*w ∧ t=p.t0+p.tStep*w := by
  obtain ⟨f,gs,book,g,mem,u,rfl,endpoint⟩ := edge
  have on : value g.form u % step=82 := by
    rw [←endpoint]
    exact Nat.add_mul_mod_self_left _ _ _
  rcases of_decide_eq_true (List.all_eq_true.mp (carry_checked book) g mem) with avoid|found
  · exact (avoids_at avoid u on).elim
  obtain ⟨p,has,good⟩ := List.any_eq_true.mp found
  obtain ⟨fb,fd,gb,gd⟩ : pairMatches p f g.form := of_decide_eq_true good
  obtain ⟨small,period,base,stride⟩ : pencilValid p :=
    of_decide_eq_true (List.all_eq_true.mp all_pencils_valid p has)
  have orig : Nat.ModEq step (p.donorBase+p.donorStep*u) 82 := by
    change (p.donorBase+p.donorStep*u)%step=82
    change (g.form.constant+g.form.slope*u)%step=82 at on
    simpa only [gb,gd] using on
  have seed : Nat.ModEq step (p.donorBase+p.donorStep*p.u0) 82 := by
    rw [base]
    exact Nat.add_mul_mod_self_left _ _ _
  have same := (orig.trans seed.symm).add_left_cancel' p.donorBase
  have param := same.cancel_left_div_gcd (by decide : 0<step)
  rw [←period] at param
  have nmod := (show u%p.uStep=p.u0%p.uStep from param).trans (Nat.mod_eq_of_lt small)
  let w := u/p.uStep
  have uEq : u=p.u0+p.uStep*w := by
    dsimp [w]
    nth_rw 1 [← Nat.mod_add_div u p.uStep]
    rw [nmod]
  refine ⟨p,has,w,?_,?_⟩
  · unfold value owner
    rw [fb,fd,uEq]
    ring
  · change 82+step*t = g.form.constant+g.form.slope*u at endpoint
    rw [gb,gd,uEq,Nat.mul_add,←Nat.add_assoc,base,←Nat.mul_assoc,stride] at endpoint
    have grouped : 82+step*t=82+step*(p.t0+p.tStep*w) := endpoint.trans (by ring)
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<step) (Nat.add_left_cancel grouped)

private def avoidOwners (a d : ℕ) : Prop :=
  owners.all (fun r => decide (Avoids a d r.2 (r.1%r.2)))=true

private instance (a d : ℕ) : Decidable (avoidOwners a d) := by unfold avoidOwners; infer_instance

private def usefulTicket (f : Form) : Prop :=
  avoidOwners f.constant f.slope ∨ (f.constant,f.slope)∈tickets

private instance (f : Form) : Decidable (usefulTicket f) := by unfold usefulTicket; infer_instance

private theorem used_checked {rs : List Ticket} (used : Row314TwoFamilyIndependentOne.Used rs) :
    rs.all (fun r => decide (usefulTicket r.gate.form))=true := by cases used <;> decide +kernel

private theorem incoming_checked {f : Form} {gs : List Gate} (book : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (avoidOwners g.form.constant g.form.slope))=true := by
  cases book <;> decide +kernel

private theorem outside_owners {a d : ℕ} (avoid : avoidOwners a d) (v : ℕ)
    {ray : ℕ × ℕ} (has : ray∈owners) : (a+d*v)%ray.2≠ray.1%ray.2 :=
  avoids_at (of_decide_eq_true (List.all_eq_true.mp avoid ray has)) v

private theorem cheap_as_ticket {b : ℕ} {ray : ℕ × ℕ} (has : ray∈owners)
    (on : b%ray.2=ray.1%ray.2) (cheap : CheapSix b) :
    ∃ ticket∈tickets, ∃ q, b=ticket.1+ticket.2*q := by
  rcases cheap with used|incoming|direct
  · obtain ⟨_,rs,data,r,mem,q,rfl⟩ := used
    rcases of_decide_eq_true (List.all_eq_true.mp (used_checked data) r mem) with avoid|use
    · exact (outside_owners avoid q has on).elim
    · exact ⟨_,use,q,rfl⟩
  · obtain ⟨_,_,f,gs,book,g,mem,q,_,rfl⟩ := incoming
    have avoid := of_decide_eq_true (List.all_eq_true.mp (incoming_checked book) g mem)
    exact (outside_owners avoid q has on).elim
  · have excluded {b : ℕ} (seen : Row314TwoFamilyLower.SixImages b) : b%ray.2≠ray.1%ray.2 := by
      cases seen <;> exact outside_owners (by decide +kernel) _ has
    exact (excluded direct on).elim

private def permits (p : Pencil) (ticket : ℕ × ℕ) (m : Match) : Prop :=
  m.pencil=p ∧ m.ticket=ticket ∧ m.root< m.period ∧
  m.period=ticket.2/Nat.gcd ticket.2 (owner p).2 ∧
  ((owner p).1+(owner p).2*m.root)%ticket.2=ticket.1%ticket.2

private instance (p : Pencil) (ticket : ℕ × ℕ) (m : Match) : Decidable (permits p ticket m) := by
  unfold permits
  infer_instance

private def pairChecked (p : Pencil) (ticket : ℕ × ℕ) : Prop :=
  Avoids (owner p).1 (owner p).2 ticket.2 (ticket.1%ticket.2) ∨
  matchRows.any (fun m => decide (permits p ticket m))=true

private instance (p : Pencil) (ticket : ℕ × ℕ) : Decidable (pairChecked p ticket) := by
  unfold pairChecked
  infer_instance

private theorem all_pairs_checked : pencils.all (fun p => tickets.all (fun t => decide (pairChecked p t)))=true := by
  decide +kernel

private theorem qualified_carry {b t : ℕ} (edge : Row314CarrySix.Edge b (B t)) (cheap : CheapSix b) :
    ∃ r∈shieldRays, ∃ v, t=r.1+r.2*v := by
  obtain ⟨p,mem,w,rfl,tEq⟩ := carry_pencil edge
  have ownMem : owner p∈owners := List.mem_map_of_mem mem
  obtain ⟨ticket,has,q,equ⟩ := cheap_as_ticket ownMem (Nat.add_mul_mod_self_left _ _ _) cheap
  have seen := List.all_eq_true.mp (List.all_eq_true.mp all_pairs_checked p mem) ticket has
  have physical : ((owner p).1+(owner p).2*w)%ticket.2=ticket.1%ticket.2 := by
    rw [equ,Nat.add_mul_mod_self_left]
  rcases of_decide_eq_true seen with avoid|candidate
  · exact (avoids_at avoid w physical).elim
  obtain ⟨m,listed,test⟩ := List.any_eq_true.mp candidate
  obtain ⟨pEq,_,small,period,seed⟩ : permits p ticket m := of_decide_eq_true test
  have eq : Nat.ModEq ticket.2 ((owner p).1+(owner p).2*w) ((owner p).1+(owner p).2*m.root) :=
    physical.trans seed.symm
  have modulusPos : 0<ticket.2 := by
    have all : tickets.all (fun r => decide (0<r.2))=true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all ticket has)
  have param := (eq.add_left_cancel' (owner p).1).cancel_left_div_gcd modulusPos
  rw [←period] at param
  have resid : w%m.period=m.root := (show w%m.period=m.root%m.period from param).trans (Nat.mod_eq_of_lt small)
  refine ⟨_,List.mem_map_of_mem listed,w/m.period,?_⟩
  change t=m.pencil.t0+m.pencil.tStep*m.root+m.pencil.tStep*m.period*(w/m.period)
  rw [pEq,tEq]
  have wEq : w=m.root+m.period*(w/m.period) := by
    nth_rw 1 [←Nat.mod_add_div w m.period]
    rw [resid]
  conv_lhs => rw [wEq]
  ring

private theorem interior_checked {f : Form} {rs : List Receipt} (hit : Registered f rs) :
    rs.all (fun r => decide (Avoids r.gate.form.constant r.gate.form.slope step 82))=true := by
  cases hit <;> decide +kernel

private theorem no_interior {b t : ℕ} : ¬Transition b (B t) := by
  rintro ⟨_,f,rs,reg,r,mem,u,_,endpoint⟩
  have avoid := of_decide_eq_true (List.all_eq_true.mp (interior_checked reg) r mem)
  apply avoids_at avoid u
  change value r.gate.form u % step=82
  rw [←endpoint]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem no_direct {t : ℕ} : ¬Row314RepriceLower.DirectImages (B t) := by
  have away {c : ℕ} (res : c%step=82) (hit : Row314RepriceLower.DirectImages c) : False := by
    cases hit <;> exact avoids_at (by decide +kernel) _ res
  exact away (Nat.add_mul_mod_self_left _ _ _)

theorem shield_in_twelve_rays {t : ℕ} (hit : Shield (B t)) : ∃ r∈shieldRays, ∃ v, t=r.1+r.2*v := by
  cases hit with
  | seed _ start =>
    rcases start with direct|⟨b,cheap,edge⟩
    · exact (no_direct direct).elim
    · exact qualified_carry edge cheap
  | next _ transition => exact (no_interior transition).elim

private def both : List (ℕ × ℕ) :=
  PowerDepth14Paths.rays.map (fun p => (2*p.1,2*p.2)) ++
  PowerDepth13Paths.rays.map (fun p => (2*p.1+1,2*p.2))

theorem address (t : ℕ) : parent (2^13*t)=B t := by unfold B parent; ring

theorem partition {t : ℕ} (sh : Shield (parent (2^13*t))) :
    (∃ u, t=2*u ∧ ∃ r ∈ PowerDepth14Paths.rays, ∃ v, u=r.1+r.2*v) ∨
    (∃ u, t=2*u+1 ∧ ∃ r ∈ PowerDepth13Paths.rays, ∃ v, u=r.1+r.2*v) := by
  rw [address] at sh
  obtain ⟨r,mem,v,eq⟩ := shield_in_twelve_rays sh
  have checked : shieldRays.all (fun r => decide (r ∈ both))=true := by decide +kernel
  have good : r ∈ both := of_decide_eq_true (List.all_eq_true.mp checked r mem)
  rcases List.mem_append.mp good with even|odd
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp even
    refine .inl ⟨p.1+p.2*v,?_,p,hp,v,rfl⟩
    rw [eq]; dsimp; ring
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp odd
  refine .inr ⟨p.1+p.2*v,?_,p,hp,v,rfl⟩
  rw [eq]; dsimp; ring

theorem joined (even : PowerDepth14Paths.Clear) (odd : PowerDepth13Paths.Clear)
    {t : ℕ} (sh : Shield (parent (2^13*t))) : PowerThreadLine.Joined (parent (2^13*t)) := by
  rcases partition sh with ⟨u,rfl,onRay⟩|⟨u,rfl,onRay⟩
  · rw [show 2^13*(2*u)=2^14*u by ring]
    exact PowerThreadLine.by_rank.mpr (fun _ inv =>
      PowerThreadTernary.use_covered (PowerDepth14Paths.all even onRay) inv)
  exact PowerDepth13Paths.all odd onRay

#print axioms shield_in_twelve_rays
#print axioms address
#print axioms partition
#print axioms joined
end CollatzConjecture.PowerDepth13Shield
