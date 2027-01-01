-- Collatz/Community/Ledger/Row314Depth13OwnerKeepCRT.lean
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

set_option maxRecDepth 60000
set_option maxHeartbeats 200000000

namespace CollatzConjecture.Row314Depth13OwnerKeepCRT

open ThreeHeightSixGateCertificates (Form Gate value Avoids)
open Row314GraphModularAvoid (Ray In)
open Row314CommonRank (parent)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314LocalizedFootprints (LowDonors)
open Row314FootInterior (Receipt)
open Row314StratifiedPrice (Floor Middle Image)
open Row314FootRank (CompanionBook Foot)

/-- The two remaining depth-13 Mark owner pencils (odd half of A, even half
of B), from n-108509cbfe. -/
def ownerRays : List Ray := [
  (66778716466,110075314176),(111276082,286654464)]

private def pairedFoot : Ray := (468761214610,1174136684544)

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

private theorem no_first_image {b : ℕ} (owner : Any ownerRays b) :
    ¬∃ u, b=parent (127+288*u) ∧ Foot (parent (226+512*u)) := by
  rintro ⟨u,rfl,foot⟩
  obtain ⟨ray,mem,hit⟩ := owner
  have checked : ownerRays.all (fun r => decide (Avoids 36658 82944 r.2 r.1))=true := by
    decide +kernel
  have source : Nat.ModEq 82944 (parent (127+288*u)) 36658 := by
    rw [show parent (127+288*u)=36658+82944*u by unfold parent; ring]
    exact Nat.add_mul_mod_self_left _ _ _
  exact incompatible (of_decide_eq_true (List.all_eq_true.mp checked ray mem)) source hit

/-- The paired companion ray meets no Foot gate of any book. -/
private theorem paired_checked {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g => decide (Avoids g.form.constant g.form.slope 1174136684544 468761214610))=true := by
  cases book <;> decide +kernel

theorem not_foot_of_paired {b : ℕ} (on : In (468761214610,1174136684544) b) : ¬Foot b := by
  rintro ⟨gs,book,g,mem,res⟩
  have ok := of_decide_eq_true (List.all_eq_true.mp (paired_checked book) g mem)
  exact incompatible ok res on

/-- Every Foot gate avoids ray A' except the unique gate of book
b19683_8039 with form (122495850802, 86973087744). -/
private theorem foot_checked_exceptA {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g => decide (Avoids g.form.constant g.form.slope 110075314176 66778716466 ∨
      (g.form.constant = 122495850802 ∧ g.form.slope = 86973087744)))=true := by
  cases book <;> decide +kernel

/-- Every Foot gate avoids ray B' except the unique gate of book
b243_193 with form (4336775218, 2415919104). -/
private theorem foot_checked_exceptB {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g => decide (Avoids g.form.constant g.form.slope 286654464 111276082 ∨
      (g.form.constant = 4336775218 ∧ g.form.slope = 2415919104)))=true := by
  cases book <;> decide +kernel

theorem foot_rayA_iff (k : ℕ) :
    Foot (66778716466+110075314176*k) ↔ k%64=25 := by
  constructor
  · rintro ⟨gs,book,g,mem,res⟩
    have ok := of_decide_eq_true (List.all_eq_true.mp (foot_checked_exceptA book) g mem)
    rcases ok with avoid|⟨hc,hd⟩
    · exact (incompatible (ray := (66778716466,110075314176)) avoid res (Nat.add_mul_mod_self_left _ _ _)).elim
    · rw [hc,hd] at res
      omega
  · intro hk
    obtain ⟨s, rfl⟩ : ∃ s, k = 25+64*s := ⟨k/64, by omega⟩
    obtain ⟨g,hg,hc,hd⟩ : ∃ g∈Row314FootRank.b19683_8039,
        g.form.constant = 122495850802 ∧ g.form.slope = 86973087744 := by decide +kernel
    refine ⟨Row314FootRank.b19683_8039, CompanionBook.of19683_8039, g, hg, ?_⟩
    rw [hc,hd]
    omega

theorem foot_rayB_iff (k : ℕ) :
    Foot (111276082+286654464*k) ↔ k%2048=394 := by
  constructor
  · rintro ⟨gs,book,g,mem,res⟩
    have ok := of_decide_eq_true (List.all_eq_true.mp (foot_checked_exceptB book) g mem)
    rcases ok with avoid|⟨hc,hd⟩
    · exact (incompatible (ray := (111276082,286654464)) avoid res (Nat.add_mul_mod_self_left _ _ _)).elim
    · rw [hc,hd] at res
      omega
  · intro hk
    obtain ⟨s, rfl⟩ : ∃ s, k = 394+2048*s := ⟨k/2048, by omega⟩
    obtain ⟨g,hg,hc,hd⟩ : ∃ g∈Row314FootRank.b243_193,
        g.form.constant = 4336775218 ∧ g.form.slope = 2415919104 := by decide +kernel
    refine ⟨Row314FootRank.b243_193, CompanionBook.of243_193, g, hg, ?_⟩
    rw [hc,hd]
    omega

private theorem any_rayA (k : ℕ) : Any ownerRays (66778716466+110075314176*k) :=
  ⟨(66778716466,110075314176), by decide, Nat.add_mul_mod_self_left _ _ _⟩

private theorem any_rayB (k : ℕ) : Any ownerRays (111276082+286654464*k) :=
  ⟨(111276082,286654464), by decide, Nat.add_mul_mod_self_left _ _ _⟩

/-- On the two depth-13 owner pencils, Keep is exactly Foot: every other
protected branch is excluded by the template lemmas above. -/
private theorem keep_iff_foot {b : ℕ} (on : Any ownerRays b) : Keep b ↔ Foot b := by
  constructor
  · intro kept
    have branches := (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mp kept
    rcases branches with (cheap|first|⟨u,eq,_⟩)|(foot|⟨u,eq,_⟩)
    · exact (no_low_donor on cheap).elim
    · exact (no_first_image on first).elim
    · exact (no_second_image on ⟨u,eq⟩).elim
    · exact foot
    · exact (no_second_image on ⟨u,eq⟩).elim
  · intro foot
    exact (Row314TwoFamilyIndependentFootprints.protected_five_iff b).mpr (Or.inr (Or.inl foot))

theorem keep_rayA_iff (k : ℕ) :
    Keep (66778716466+110075314176*k) ↔ k%64=25 :=
  (keep_iff_foot (any_rayA k)).trans (foot_rayA_iff k)

theorem keep_rayB_iff (k : ℕ) :
    Keep (111276082+286654464*k) ↔ k%2048=394 :=
  (keep_iff_foot (any_rayB k)).trans (foot_rayB_iff k)

/-- Cap threshold on pencil A: at fee 205 the buyer price
82+2359296*(1020340+4782969v) strictly exceeds 205 times the owner
11741059378+55037657088v (exact identity 6561C-32B=-4046), so a terminal
price test B ≤ fee*C needs fee ≥ 206. -/
theorem fee_ge_206 (v : ℕ) :
    205*32*(11741059378+55037657088*v) < 32*(82+2359296*(1020340+4782969*v)) := by
  omega

/-- Cap threshold on pencil B: B=2916*C+1738 exactly, so a terminal price
test B ≤ fee*C needs fee ≥ 2917. -/
theorem fee_ge_2917 (v : ℕ) :
    2916*(111276082+143327232*v) < 82+2359296*(137533+177147*v) := by
  omega

#print axioms not_foot_of_paired
#print axioms foot_rayA_iff
#print axioms foot_rayB_iff
#print axioms keep_rayA_iff
#print axioms keep_rayB_iff
#print axioms fee_ge_206
#print axioms fee_ge_2917
end CollatzConjecture.Row314Depth13OwnerKeepCRT
