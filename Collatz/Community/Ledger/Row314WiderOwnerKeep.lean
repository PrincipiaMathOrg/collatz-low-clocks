import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option maxRecDepth 60000
set_option maxHeartbeats 200000000

namespace CollatzConjecture.Row314WiderOwnerKeep

open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314GraphModularAvoid (Ray In)
open Row314CommonRank (parent)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314LocalizedFootprints (LowDonors)
open Row314FootInterior (Receipt)
open Row314StratifiedPrice (Floor Middle Image)
open Row314FootRank (CompanionBook Foot)

/-- Physical companion-five callers from the guarded bridge terminal
pullbacks, before applying the frozen selector. -/
def ownerRays : List Ray := [
  (254603314,286654464),(353184562,3057647616),(994913074,1528823808),
  (1108159282,9172942848),(1221405490,3057647616),(1723928626,3057647616),
  (2240621362,3057647616),(2391616306,3057647616),(2711971378,12230590464),
  (2730336562,3057647616),(2730336562,9172942848),(3258818866,27518828544),
  (4070925874,36691771392),(5066719282,24461180928),(6052225330,9172942848),
  (6336868402,9172942848),(6506228530,9172942848),(7297933618,9172942848),
  (7675420978,27518828544),(7826415922,9172942848),(8317149490,18345885696),
  (8845631794,9172942848),(9374114098,27518828544),(11741059378,110075314176),
  (12263419954,27518828544),(20547739954,36691771392),(25550975026,55037657088),
  (26172301618,27518828544),(26192703538,27518828544),(34439274802,36691771392),
  (50275378738,110075314176),(67356172594,110075314176),(90156409138,110075314176),
  (105260737330,165112971264),(167141391922,880602513408),(263678183218,660451885056),
  (393921506098,990677827584),(611893589554,660451885056)]

private def pairedFoot : Ray := (468761214610,1174136684544)
private def footRays : List Ray := pairedFoot::ownerRays

def Any (rays : List Ray) (b : ℕ) : Prop := ∃ r∈rays, In r b

def AvoidEvery (rays : List Ray) (a d : ℕ) : Prop :=
  rays.all (fun ray => decide (Avoids a d ray.2 ray.1)) = true

instance (rays : List Ray) (a d : ℕ) : Decidable (AvoidEvery rays a d) := by
  unfold AvoidEvery
  infer_instance

/-- Two congruence classes with different residues at the gcd cannot meet. -/
theorem incompatible {a d x : ℕ} {ray : Ray}
    (avoid : Avoids a d ray.2 ray.1) (form : x ≡ a [MOD d]) (hit : In ray x) : False :=
  avoid ((form.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans
    ((show Nat.ModEq ray.2 x ray.1 from hit).of_dvd (Nat.gcd_dvd_right _ _)))

private theorem avoid_every_sound {rays : List Ray} {a d x : ℕ} (ok : AvoidEvery rays a d)
    (form : x ≡ a [MOD d]) : ¬Any rays x := by
  rintro ⟨ray,mem,hit⟩
  exact incompatible (of_decide_eq_true (List.all_eq_true.mp ok ray mem)) form hit

private theorem form_residue (f : Form) (u : ℕ) : value f u ≡ f.constant [MOD f.slope] :=
  Nat.add_mul_mod_self_left _ _ _

private theorem foot_checked {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g => decide (AvoidEvery footRays g.form.constant g.form.slope))=true := by
  cases book <;> decide +kernel

private theorem no_foot {b : ℕ} (owner : Any footRays b) : ¬Foot b := by
  rintro ⟨gs,book,g,mem,res⟩
  have ok := of_decide_eq_true (List.all_eq_true.mp (foot_checked book) g mem)
  exact avoid_every_sound ok res owner

private theorem called_checked {f : Form} {gs : List Gate} (paired : Row314FootCallerCheap.Paired f gs) :
    gs.all (fun g => decide (AvoidEvery ownerRays g.form.constant g.form.slope))=true := by
  cases paired <;> decide +kernel

private theorem interior_checked {rs : List Receipt} (interior : Row314JointInterior.PathData rs) :
    rs.all (fun r => decide (AvoidEvery ownerRays r.gate.form.constant r.gate.form.slope))=true := by
  cases interior <;> decide +kernel

private theorem virtual_checked {gs : List Gate} {a d : ℕ} (used : Row314VirtualLocalRays.Used gs a d) :
    gs.all (fun g => decide (AvoidEvery ownerRays (value g.form a) (g.form.slope*d)))=true := by
  cases used <;> decide +kernel

private theorem no_low_donor {b : ℕ} (owner : Any ownerRays b) : ¬LowDonors b := by
  rintro (called|interior|direct|virtual)
  · obtain ⟨f,gs,paired,g,mem,u,_,rfl⟩ := called
    have ok := of_decide_eq_true (List.all_eq_true.mp (called_checked paired) g mem)
    exact avoid_every_sound ok (form_residue _ _) owner
  · obtain ⟨rs,tag,r,mem,res⟩ := interior
    have ok := of_decide_eq_true (List.all_eq_true.mp (interior_checked tag) r mem)
    exact avoid_every_sound ok res owner
  · have no_direct {x : ℕ} (tag : Row314DirectSupport.Donors x) : ¬Any ownerRays x := by
      cases tag <;> exact avoid_every_sound (by decide +kernel)
        (Nat.add_mul_mod_self_left _ _ _)
    exact no_direct direct owner
  · obtain ⟨gs,a,d,used,g,mem,u,rfl⟩ := virtual
    have ok := of_decide_eq_true (List.all_eq_true.mp (virtual_checked used) g mem)
    apply avoid_every_sound ok _ owner
    have eq : value g.form (a+d*u)=value g.form a+g.form.slope*d*u := by unfold value; ring
    rw [eq]
    exact Nat.add_mul_mod_self_left _ _ _

private theorem no_second_image {b : ℕ} (owner : Any ownerRays b) :
    ¬∃ u, b=parent (1007+1728*u) := by
  rintro ⟨u,rfl⟩
  have checked : AvoidEvery ownerRays 290098 497664 := by decide +kernel
  have residue : Nat.ModEq 497664 (parent (1007+1728*u)) 290098 := by
    rw [show parent (1007+1728*u)=290098+497664*u by unfold parent; ring]
    exact Nat.add_mul_mod_self_left _ _ _
  exact avoid_every_sound checked residue owner

private abbrev special : Ray := (263678183218,660451885056)

private theorem no_first_image {b : ℕ} (owner : Any ownerRays b) :
    ¬∃ u, b=parent (127+288*u) ∧ Foot (parent (226+512*u)) := by
  rintro ⟨u,rfl,foot⟩
  obtain ⟨ray,mem,hit⟩ := owner
  have checked : ownerRays.all (fun r => decide (r=special ∨ Avoids 36658 82944 r.2 r.1))=true := by
    decide +kernel
  have source : Nat.ModEq 82944 (parent (127+288*u)) 36658 := by
    rw [show parent (127+288*u)=36658+82944*u by unfold parent; ring]
    exact Nat.add_mul_mod_self_left _ _ _
  rcases of_decide_eq_true (List.all_eq_true.mp checked ray mem) with same|avoid
  · subst ray
    rw [show parent (127+288*u)=36658+82944*u by unfold parent; ring] at hit
    have parameter : Nat.ModEq (82944*7962624) (36658+82944*u) (36658+82944*3178990) := hit
    have reduced := Nat.ModEq.mul_left_cancel' (by decide : (82944:ℕ)≠0) (parameter.add_left_cancel' 36658)
    have paired := (reduced.mul_left' 147456).add_left 65170
    apply no_foot _ foot
    refine ⟨pairedFoot,List.mem_cons_self,?_⟩
    rw [show parent (226+512*u)=65170+147456*u by unfold parent; ring]
    exact paired
  · exact incompatible avoid source hit

/-- None of the 38 physically compatible owner pencils meets the exact
protected companion-five predicate, even before selecting an owner. -/
theorem not_keep_of_owner_ray {b : ℕ} (on : Any ownerRays b) : ¬Keep b := by
  have noFoot : ¬Foot b := no_foot (by obtain ⟨r,mem,hit⟩ := on; exact ⟨r,List.mem_cons_of_mem _ mem,hit⟩)
  intro kept
  have branches := (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mp kept
  rcases branches with (cheap|first|⟨u,eq,_⟩)|(foot|⟨u,eq,_⟩)
  · exact no_low_donor on cheap
  · exact no_first_image on first
  · exact no_second_image on ⟨u,eq⟩
  · exact noFoot foot
  · exact no_second_image on ⟨u,eq⟩

#print axioms not_keep_of_owner_ray
end CollatzConjecture.Row314WiderOwnerKeep
