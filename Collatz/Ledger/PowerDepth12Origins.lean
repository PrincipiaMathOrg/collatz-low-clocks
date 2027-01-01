import Collatz.Ledger.PowerStockShield

/-!
# Shield projection at exact binary depth 12

The two wide carry outputs are kept whole. On seven other pencils
a CheapSix receipt forces one of just 21 ticket intersections.
-/
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace CollatzConjecture.PowerDepth12Origins

open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open private avoids_at from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open Row314ConditionalInterior (Registered Transition)
open Row314FootInterior (Receipt)
open Row314FootOne (Ticket)
open Row314TwoFamilyIndependentFootprints (CheapSix Shield)
open Row314CommonRank (parent)

private abbrev step : ℕ := 2359296
abbrev B (t : ℕ) := 1179730+2359296*t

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

private def narrow : List Pencil := [
  ⟨1526194,1119744,405541387090,297538935552,31,1024,4081407,129140163⟩,
  ⟨5682610,3359232,18641790802,11019960576,409,1024,1918286,4782969⟩,
  ⟨2056114,1119744,15176431954,8264970432,436,4096,1533806,14348907⟩,
  ⟨113164210,90699264,41248353106,33059881728,839,1024,11774058,14348907⟩,
  ⟨143397298,90699264,52268313682,33059881728,156,1024,2208120,14348907⟩,
  ⟨31114162,30233088,11341110610,11019960576,163,1024,766158,4782969⟩,
  ⟨180348850,90699264,65737154386,33059881728,459,1024,6459648,14348907⟩]

private def wide : List Pencil := [
  ⟨93008818,90699264,1354539073618,1320903770112,0,1,574128,559872⟩,
  ⟨138918322,90699264,2023144685650,1320903770112,0,1,857520,559872⟩]

private def pencils := narrow ++ wide

private def owner (p : Pencil) : ℕ × ℕ :=
  (p.buyerBase+p.buyerStep*p.u0,p.buyerStep*p.uStep)

private def owners : List (ℕ × ℕ) := narrow.map owner

private def tickets : List (ℕ × ℕ) := [
  (11418523570,9663676416),
  (126066489778,154618822656),
  (3619027378,1811939328),
  (134696794546,77309411328),
  (1665530290,1207959552),
  (615526037938,309237645312),
  (2411067826,1811939328)]

private structure Match where
  pencil : Pencil
  ticket : ℕ × ℕ
  root : ℕ
  period : ℕ

private def matchRows : List Match := [
  ⟨⟨31114162,30233088,11341110610,11019960576,163,1024,766158,4782969⟩,(2411067826,1811939328),100,128⟩,
  ⟨⟨31114162,30233088,11341110610,11019960576,163,1024,766158,4782969⟩,(1665530290,1207959552),134,256⟩,
  ⟨⟨180348850,90699264,65737154386,33059881728,459,1024,6459648,14348907⟩,(3619027378,1811939328),54,128⟩,
  ⟨⟨143397298,90699264,52268313682,33059881728,156,1024,2208120,14348907⟩,(3619027378,1811939328),78,128⟩,
  ⟨⟨113164210,90699264,41248353106,33059881728,839,1024,11774058,14348907⟩,(3619027378,1811939328),120,128⟩,
  ⟨⟨143397298,90699264,52268313682,33059881728,156,1024,2208120,14348907⟩,(1665530290,1207959552),4,256⟩,
  ⟨⟨180348850,90699264,65737154386,33059881728,459,1024,6459648,14348907⟩,(1665530290,1207959552),108,256⟩,
  ⟨⟨113164210,90699264,41248353106,33059881728,839,1024,11774058,14348907⟩,(1665530290,1207959552),174,256⟩,
  ⟨⟨2056114,1119744,15176431954,8264970432,436,4096,1533806,14348907⟩,(11418523570,9663676416),369,512⟩,
  ⟨⟨31114162,30233088,11341110610,11019960576,163,1024,766158,4782969⟩,(134696794546,77309411328),14343,16384⟩,
  ⟨⟨31114162,30233088,11341110610,11019960576,163,1024,766158,4782969⟩,(126066489778,154618822656),4354,32768⟩,
  ⟨⟨143397298,90699264,52268313682,33059881728,156,1024,2208120,14348907⟩,(134696794546,77309411328),559,16384⟩,
  ⟨⟨113164210,90699264,41248353106,33059881728,839,1024,11774058,14348907⟩,(134696794546,77309411328),11481,16384⟩,
  ⟨⟨180348850,90699264,65737154386,33059881728,459,1024,6459648,14348907⟩,(134696794546,77309411328),12695,16384⟩,
  ⟨⟨31114162,30233088,11341110610,11019960576,163,1024,766158,4782969⟩,(615526037938,309237645312),3316,65536⟩,
  ⟨⟨143397298,90699264,52268313682,33059881728,156,1024,2208120,14348907⟩,(126066489778,154618822656),8152,32768⟩,
  ⟨⟨113164210,90699264,41248353106,33059881728,839,1024,11774058,14348907⟩,(126066489778,154618822656),19074,32768⟩,
  ⟨⟨180348850,90699264,65737154386,33059881728,459,1024,6459648,14348907⟩,(126066489778,154618822656),20288,32768⟩,
  ⟨⟨113164210,90699264,41248353106,33059881728,839,1024,11774058,14348907⟩,(615526037938,309237645312),18728,65536⟩,
  ⟨⟨143397298,90699264,52268313682,33059881728,156,1024,2208120,14348907⟩,(615526037938,309237645312),40574,65536⟩,
  ⟨⟨180348850,90699264,65737154386,33059881728,459,1024,6459648,14348907⟩,(615526037938,309237645312),52710,65536⟩]

/-- The twelve exact candidate Shield progressions in the parameter t. -/
def shieldRays : List (ℕ × ℕ) :=
  wide.map (fun p => (p.t0,p.tStep)) ++
  matchRows.map (fun m => (m.pencil.t0+m.pencil.tStep*m.root,m.pencil.tStep*m.period))

private def pairMatches (p : Pencil) (f g : Form) : Prop :=
  f.constant=p.buyerBase ∧ f.slope=p.buyerStep ∧ g.constant=p.donorBase ∧ g.slope=p.donorStep

private instance (p : Pencil) (f g : Form) : Decidable (pairMatches p f g) := by
  unfold pairMatches
  infer_instance

private def carryClass (f : Form) (g : Gate) : Prop :=
  Avoids g.form.constant g.form.slope step 1179730 ∨ pencils.any (fun p => decide (pairMatches p f g.form))=true

private instance (f : Form) (g : Gate) : Decidable (carryClass f g) := by unfold carryClass; infer_instance

private theorem carry_checked {f : Form} {gs : List Gate} (book : Row314CarrySix.Book f gs) :
    gs.all (fun g => decide (carryClass f g))=true := by cases book <;> decide +kernel

private def pencilValid (p : Pencil) : Prop :=
  p.u0<p.uStep ∧ p.uStep=step/Nat.gcd step p.donorStep ∧
  p.donorBase+p.donorStep*p.u0=1179730+step*p.t0 ∧ p.donorStep*p.uStep=step*p.tStep

private instance (p : Pencil) : Decidable (pencilValid p) := by unfold pencilValid; infer_instance

private theorem all_pencils_valid : pencils.all (fun p => decide (pencilValid p))=true := by decide +kernel

private theorem carry_pencil {b t : ℕ} (edge : Row314CarrySix.Edge b (B t)) :
    ∃ p∈pencils, ∃ w, b=(owner p).1+(owner p).2*w ∧ t=p.t0+p.tStep*w := by
  obtain ⟨f,gs,book,g,mem,u,rfl,endpoint⟩ := edge
  have on : value g.form u % step=1179730 := by
    rw [←endpoint]
    exact Nat.add_mul_mod_self_left _ _ _
  rcases of_decide_eq_true (List.all_eq_true.mp (carry_checked book) g mem) with avoid|found
  · exact (avoids_at avoid u on).elim
  obtain ⟨p,has,good⟩ := List.any_eq_true.mp found
  obtain ⟨fb,fd,gb,gd⟩ : pairMatches p f g.form := of_decide_eq_true good
  obtain ⟨small,period,base,stride⟩ : pencilValid p :=
    of_decide_eq_true (List.all_eq_true.mp all_pencils_valid p has)
  have orig : Nat.ModEq step (p.donorBase+p.donorStep*u) 1179730 := by
    change (p.donorBase+p.donorStep*u)%step=1179730
    change (g.form.constant+g.form.slope*u)%step=1179730 at on
    simpa only [gb,gd] using on
  have seed : Nat.ModEq step (p.donorBase+p.donorStep*p.u0) 1179730 := by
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
  · change 1179730+step*t = g.form.constant+g.form.slope*u at endpoint
    rw [gb,gd,uEq,Nat.mul_add,←Nat.add_assoc,base,←Nat.mul_assoc,stride] at endpoint
    have grouped : 1179730+step*t=1179730+step*(p.t0+p.tStep*w) := endpoint.trans (by ring)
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

private theorem all_pairs_checked : narrow.all (fun p => tickets.all (fun t => decide (pairChecked p t)))=true := by
  decide +kernel

private theorem qualified_carry {b t : ℕ} (edge : Row314CarrySix.Edge b (B t)) (cheap : CheapSix b) :
    ∃ r∈shieldRays, ∃ v, t=r.1+r.2*v := by
  obtain ⟨p,mem,w,rfl,tEq⟩ := carry_pencil edge
  rcases List.mem_append.mp mem with small|large
  case inr =>
    refine ⟨_,List.mem_append_left _ (List.mem_map_of_mem large),w,?_⟩
    exact tEq
  have ownMem : owner p∈owners := List.mem_map_of_mem small
  obtain ⟨ticket,has,q,equ⟩ := cheap_as_ticket ownMem (Nat.add_mul_mod_self_left _ _ _) cheap
  have seen := List.all_eq_true.mp (List.all_eq_true.mp all_pairs_checked p small) ticket has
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
  refine ⟨_,List.mem_append_right _ (List.mem_map_of_mem listed),w/m.period,?_⟩
  change t=m.pencil.t0+m.pencil.tStep*m.root+m.pencil.tStep*m.period*(w/m.period)
  rw [pEq,tEq]
  have wEq : w=m.root+m.period*(w/m.period) := by
    nth_rw 1 [←Nat.mod_add_div w m.period]
    rw [resid]
  conv_lhs => rw [wEq]
  ring

private theorem interior_checked {f : Form} {rs : List Receipt} (hit : Registered f rs) :
    rs.all (fun r => decide (Avoids r.gate.form.constant r.gate.form.slope step 1179730))=true := by
  cases hit <;> decide +kernel

private theorem no_interior {b t : ℕ} : ¬Transition b (B t) := by
  rintro ⟨_,f,rs,reg,r,mem,u,_,endpoint⟩
  have avoid := of_decide_eq_true (List.all_eq_true.mp (interior_checked reg) r mem)
  apply avoids_at avoid u
  change value r.gate.form u % step=1179730
  rw [←endpoint]
  exact Nat.add_mul_mod_self_left _ _ _

private theorem no_direct {t : ℕ} : ¬Row314RepriceLower.DirectImages (B t) := by
  have away {c : ℕ} (res : c%step=1179730) (hit : Row314RepriceLower.DirectImages c) : False := by
    cases hit <;> exact avoids_at (by decide +kernel) _ res
  exact away (Nat.add_mul_mod_self_left _ _ _)

theorem shield_rays {t : ℕ} (hit : Shield (B t)) : ∃ r∈shieldRays, ∃ v, t=r.1+r.2*v := by
  cases hit with
  | seed _ start =>
    rcases start with direct|⟨b,cheap,edge⟩
    · exact (no_direct direct).elim
    · exact qualified_carry edge cheap
  | next _ transition => exact (no_interior transition).elim

theorem length : shieldRays.length=23 := by decide +kernel

theorem address (t : ℕ) : parent (2^12*(2*t+1))=B t := by unfold B parent;ring

#print axioms shield_rays
#print axioms length
#print axioms address
end CollatzConjecture.PowerDepth12Origins
