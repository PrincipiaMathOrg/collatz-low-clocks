import Collatz.Ledger.PowerDirectPullback

/- Extended from Row314WiderOwnerKeep (site 2325b121dacc) for one less binary digit. -/
set_option maxRecDepth 60000
set_option maxHeartbeats 200000000

namespace CollatzConjecture.PowerDepth13OwnersKeep

open ThreeHeightSixGateCertificates (Form Gate value Avoids)
abbrev Ray := ℕ × ℕ
def In (r : Ray) (b : ℕ) := b ≡ r.1 [MOD r.2]
open Row314CommonRank (parent)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314LocalizedFootprints (LowDonors)
open Row314FootInterior (Receipt)
open Row314StratifiedPrice (Floor Middle Image)
open Row314FootRank (CompanionBook Foot)

/-- Physical companion-five callers from the guarded bridge terminal
pullbacks, before applying the frozen selector. -/
def ownerRays : List Ray := [
  (111276082,143327232),
  (195104818,1528823808),
  (230501170,764411904),
  (353184562,1528823808),
  (711797554,1528823808),
  (862792498,1528823808),
  (1108159282,4586471424),
  (1201512754,1528823808),
  (1221405490,1528823808),
  (1465753906,4586471424),
  (1750396978,4586471424),
  (1919757106,4586471424),
  (2201854258,18345885696),
  (2711462194,4586471424),
  (2711971378,6115295232),
  (2730336562,4586471424),
  (3239944498,4586471424),
  (3258818866,13759414272),
  (4070925874,18345885696),
  (4259160370,4586471424),
  (5066719282,12230590464),
  (7675420978,13759414272),
  (8317149490,9172942848),
  (9374114098,13759414272),
  (11741059378,55037657088),
  (12263419954,13759414272),
  (12318515506,55037657088),
  (12412887346,13759414272),
  (12433289266,13759414272),
  (16093389106,18345885696),
  (22704251698,82556485632),
  (25550975026,27518828544),
  (35118752050,55037657088),
  (50275378738,55037657088),
  (167141391922,440301256704),
  (263678183218,330225942528),
  (281667647026,330225942528),
  (393921506098,495338913792)]

private def pairedFoot : Ray := (468761214610,587068342272)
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

def A : Ray := (113053134898,587068342272)
def B : Ray := (2818661570866,7044820107264)
private def left : Ray := (111276082,143327232)
private def right : Ray := (11741059378,55037657088)

private def classify (g : Gate) :=
  (g.form.constant=4336775218 ∧ g.form.slope=2415919104) ∨
  (g.form.constant=122495850802 ∧ g.form.slope=86973087744) ∨
  AvoidEvery footRays g.form.constant g.form.slope
private instance (g : Gate) : Decidable (classify g) := by unfold classify; infer_instance

private theorem foot_checked {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g => decide (classify g))=true := by
  cases book <;> decide +kernel

private theorem narrow {b : ℕ} (owner : Any footRays b) (foot : Foot b) :
    In A b ∨ In B b := by
  obtain ⟨gs,book,g,mem,res⟩ := foot
  have ok := of_decide_eq_true (List.all_eq_true.mp (foot_checked book) g mem)
  rcases ok with ⟨c,m⟩|⟨c,m⟩|away
  · have f : b ≡ 4336775218 [MOD 2415919104] := by rw [←c,←m]; exact res
    have check : footRays.all (fun r => decide
        (r=left ∨ Avoids 4336775218 2415919104 r.2 r.1))=true := by decide +kernel
    obtain ⟨r,mem,hit⟩ := owner
    rcases of_decide_eq_true (List.all_eq_true.mp check r mem) with rfl|no
    · have h : b ≡ 111276082 [MOD 143327232] := hit
      left
      exact (Nat.modEq_and_modEq_iff_modEq_lcm (m:=143327232) (n:=2415919104)).mp
        ⟨h.trans (by decide),f.trans (by decide)⟩
    exact (incompatible no f hit).elim
  · have f : b ≡ 122495850802 [MOD 86973087744] := by rw [←c,←m]; exact res
    have check : footRays.all (fun r => decide
        (r=right ∨ Avoids 122495850802 86973087744 r.2 r.1))=true := by decide +kernel
    obtain ⟨r,mem,hit⟩ := owner
    rcases of_decide_eq_true (List.all_eq_true.mp check r mem) with rfl|no
    · have h : b ≡ 11741059378 [MOD 55037657088] := hit
      right
      exact (Nat.modEq_and_modEq_iff_modEq_lcm (m:=55037657088) (n:=86973087744)).mp
        ⟨h.trans (by decide),f.trans (by decide)⟩
    exact (incompatible no f hit).elim
  exact (avoid_every_sound away res owner).elim

private theorem no_paired {b : ℕ} (hit : In pairedFoot b) : ¬Foot b := by
  intro foot
  rcases narrow ⟨pairedFoot,List.mem_cons_self,hit⟩ foot with a|c
  · exact incompatible (by decide +kernel : Avoids 468761214610 587068342272 A.2 A.1) hit a
  exact incompatible (by decide +kernel : Avoids 468761214610 587068342272 B.2 B.1) hit c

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

private abbrev special : Ray := (263678183218,330225942528)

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
    have parameter : Nat.ModEq (82944*3981312) (36658+82944*u) (36658+82944*3178990) := hit
    have reduced := Nat.ModEq.mul_left_cancel' (by decide : (82944:ℕ)≠0) (parameter.add_left_cancel' 36658)
    have paired := (reduced.mul_left' 147456).add_left 65170
    apply no_paired _ foot
    rw [show parent (226+512*u)=65170+147456*u by unfold parent; ring]
    exact paired
  · exact incompatible avoid source hit

theorem restrict {b : ℕ} (on : Any ownerRays b) (kept : Keep b) :
    (In A b ∨ In B b) ∧ ¬Floor LowDonors b := by
  have deny : ¬Floor LowDonors b := by
    rintro (cheap|first|⟨u,eq,_⟩)
    · exact no_low_donor on cheap
    · exact no_first_image on first
    exact no_second_image on ⟨u,eq⟩
  have branches := (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mp kept
  refine ⟨?_,deny⟩
  rcases branches with cheap|(foot|⟨u,eq,_⟩)
  · exact (deny cheap).elim
  · exact narrow (by obtain ⟨r,mem,hit⟩ := on; exact ⟨r,List.mem_cons_of_mem _ mem,hit⟩) foot
  exact (no_second_image on ⟨u,eq⟩).elim

#print axioms restrict
end CollatzConjecture.PowerDepth13OwnersKeep
