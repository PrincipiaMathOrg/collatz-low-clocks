import Collatz.Community.Ledger.Row314BoardAxisIssuerTest
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314BoardAxisIssuerKeep
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314BoardB16IssuerTest (Port comp apart miss)
open Row314BoardAxisIssuerTest (ports)
open Row314FootRank (CompanionBook)
open Row314JointCheap (Known)
open Row314JointInterior (PathData)
open Row314FootInterior (Receipt)

private def onlyFoot : Form := ⟨235629874,150994944⟩

private def clear (g : Form) : Bool :=
  ports.all (fun p => apart (comp p.source p.phase) g || decide (p.index=2526 ∧ g=onlyFoot))

private theorem requireFoot {p : Port} (mem : p∈ports) {g : Form} (ok : clear g=true)
    (j : ℕ) (hit : Nat.ModEq g.slope (value (comp p.source p.phase) j) g.constant) :
    p.index=2526 ∧ Nat.ModEq onlyFoot.slope (value (comp p.source p.phase) j) onlyFoot.constant := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok p mem) with away | allowed
  swap
  · obtain ⟨id,rfl⟩ := of_decide_eq_true allowed
    exact ⟨id,hit⟩
  exfalso
  let f := comp p.source p.phase
  have apart := of_decide_eq_true away
  have zero : Nat.ModEq (Nat.gcd f.slope g.slope) (f.slope*j) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have lhs : Nat.ModEq (Nat.gcd f.slope g.slope) (value f j) f.constant := by
    change Nat.ModEq _ (f.constant+f.slope*j) f.constant
    simpa only [Nat.add_zero] using zero.add_left f.constant
  exact apart (lhs.symm.trans (hit.of_dvd (Nat.gcd_dvd_right _ _)))

set_option maxRecDepth 90000
set_option maxHeartbeats 100000000

private theorem foot {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g=>clear g.form)=true := by cases book <;> decide +kernel

private theorem cheap {gs : List Gate} (book : Known gs) :
    gs.all (fun g=>clear g.form)=true := by cases book <;> decide +kernel

private theorem interior {rs : List Receipt} (book : PathData rs) :
    rs.all (fun r=>clear r.gate.form)=true := by cases book <;> decide +kernel

private theorem lower_images :
    ports.all (fun p => apart (comp p.source p.phase) ⟨36658,82944⟩)=true ∧
    ports.all (fun p => apart (comp p.source p.phase) ⟨290098,497664⟩)=true := by decide +kernel

private theorem classifyKeep {p : Port} (mp : p∈ports) (w : ℕ)
    (keep : Row314TwoFamilyIndependentPointed.Keep (value (comp p.source p.phase) w)) :
    p.index=2526 ∧ Nat.ModEq onlyFoot.slope (value (comp p.source p.phase) w) onlyFoot.constant := by
  rcases keep with ((h | (low | vacant)) | image | image)
  · obtain ⟨gs,book,g,mem,addr⟩ := h
    exact requireFoot mp (List.all_eq_true.mp (foot book) g mem) w addr
  · rcases Row314LocalizedFootprints.lowDonors_subset low with own | inside
    · obtain ⟨gs,book,g,mem,addr⟩ := own
      exact requireFoot mp (List.all_eq_true.mp (cheap book) g mem) w addr
    · obtain ⟨rs,book,r,mem,addr⟩ := inside
      exact requireFoot mp (List.all_eq_true.mp (interior book) r mem) w addr
  · exact vacant.elim
  · obtain ⟨t,h,_⟩ := image
    exfalso
    apply miss (List.all_eq_true.mp lower_images.1 p mp) w t
    change value (comp p.source p.phase) w = 82+288*(127+288*t) at h
    change value (comp p.source p.phase) w = 36658+82944*t
    omega
  · obtain ⟨t,h,_⟩ := image
    exfalso
    apply miss (List.all_eq_true.mp lower_images.2 p mp) w t
    change value (comp p.source p.phase) w = 82+288*(1007+1728*t) at h
    change value (comp p.source p.phase) w = 290098+497664*t
    omega

private theorem footPhase {u j : ℕ} (hit : 39513394+71663616*u = 84634930+150994944*j) :
    u = 323+512*(u/512) := by
  have eqn : (39513394 : ℤ)+71663616*(u : ℤ) = 84634930+150994944*(j : ℤ) := by exact_mod_cast hit
  have residue : (u : ℤ)-323 = 512*(59*(j : ℤ)-28*(u : ℤ)+(17)) := by
    linarith only [eqn]
  have small : (u : ℤ) % 512 = 323 := by
    calc
      (u : ℤ) % 512 = ((u : ℤ)-323+323) % 512 := by rw [sub_add_cancel]
      _ = 323 := by rw [residue,Int.add_emod]; simp
  have natSmall : u % 512 = 323 := by exact_mod_cast small
  have division := Nat.mod_add_div u 512
  rw [natSmall] at division
  exact division.symm

/-- A protected issuer on the full coarse progression has one possible buyer progression. -/
theorem output {p : Port} (mp : p∈ports) (w : ℕ)
    (keep : Row314TwoFamilyIndependentPointed.Keep (value (comp p.source p.phase) w)) :
    ∃ t, value p.gate (value p.phase w) = 1923211028885266+3043362286338048*t := by
  obtain ⟨hi,hg⟩ := classifyKeep mp w keep
  have items : ports.all (fun q => decide (q.index≠2526 ∨
      (q.source=⟨3681586,8957952⟩ ∧ q.phase=⟨4,8⟩ ∧ q.gate=⟨305365544722,743008370688⟩)))=true := by decide +kernel
  obtain bad | ⟨hs,hp,hb⟩ := of_decide_eq_true (List.all_eq_true.mp items p mp)
  · contradiction
  rw [hs,hp] at hg
  change (39513394+71663616*w)%150994944=84634930 at hg
  have div := Nat.mod_add_div (39513394+71663616*w) 150994944
  rw [hg] at div
  have residue := footPhase div.symm
  refine ⟨w/512,?_⟩
  rw [hb,hp]
  change 305365544722+743008370688*(4+8*w)=1923211028885266+3043362286338048*(w/512)
  omega

#print axioms output
end CollatzConjecture.Row314BoardAxisIssuerKeep
