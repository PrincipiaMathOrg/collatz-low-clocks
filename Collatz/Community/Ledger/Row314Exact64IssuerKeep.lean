import Collatz.Community.Ledger.Row314Exact64IssuerTest
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314Exact64IssuerKeep

open ThreeHeightSixGateCertificates (Form Gate value)
open Row314BoardB16IssuerTest (Port comp apart miss)
open Row314Exact64IssuerTest (ports)
open Row314FootRank (CompanionBook)
open Row314JointCheap (Known)
open Row314JointInterior (PathData)
open Row314FootInterior (Receipt)

abbrev src (t : ℕ) := 2349052303633803954801690418+4461616295151514883576561664*t

private def clear (g : Form) : Bool :=
  ports.all (fun p => decide (p.index=4575 ∧ g=⟨57027151666,30958682112⟩) || apart (comp p.source p.phase) g)

private theorem phase_of_hit (w : ℕ)
    (hit : Nat.ModEq 30958682112 (35621632073759200354584370+165245047968574625317650432*w) 57027151666) :
    ∃ t, 35621632073759200354584370+165245047968574625317650432*w = src t := by
  let r : Fin 27 := ⟨w%27,Nat.mod_lt _ (by decide)⟩
  have split := Nat.mod_add_div w 27
  have eqn : 35621632073759200354584370+165245047968574625317650432*w =
      (35621632073759200354584370+165245047968574625317650432*r.val) +
      (144115188075855872*(w/27))*30958682112 := by dsimp [r]; omega
  have test : ∀ i : Fin 27, (35621632073759200354584370+165245047968574625317650432*i.val)%30958682112 =
      57027151666%30958682112 → i.val=14 := by decide +kernel
  have residue : r.val=14 := by
    apply test
    change _ % 30958682112 = _ % 30958682112 at hit
    simpa only [eqn,Nat.add_mul_mod_self_right] using hit
  refine ⟨w/27,?_⟩
  dsimp [r] at residue
  unfold src
  omega

private theorem index_of_entry {p : Port} (mp : p∈ports) {g : Form} (ok : clear g=true)
    (w : ℕ) (hit : Nat.ModEq g.slope (value (comp p.source p.phase) w) g.constant) :
    ∃ t, value (comp p.source p.phase) w = src t := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp ok p mp) with yes | away
  · obtain ⟨ind,rfl⟩ := of_decide_eq_true yes
    have data : ports.all (fun q => decide (q.index=4575 →
        comp q.source q.phase=⟨35621632073759200354584370,165245047968574625317650432⟩))=true := by decide +kernel
    have form := (of_decide_eq_true (List.all_eq_true.mp data p mp)) ind
    rw [form] at hit ⊢
    exact phase_of_hit w hit
  exfalso
  let f := comp p.source p.phase
  have excluded := of_decide_eq_true away
  have zero : Nat.ModEq (Nat.gcd f.slope g.slope) (f.slope*w) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have lhs : Nat.ModEq (Nat.gcd f.slope g.slope) (value f w) f.constant := by
    change Nat.ModEq _ (f.constant+f.slope*w) f.constant
    simpa only [Nat.add_zero] using zero.add_left f.constant
  exact excluded (lhs.symm.trans (hit.of_dvd (Nat.gcd_dvd_right _ _)))

set_option maxRecDepth 90000
set_option maxHeartbeats 100000000

private theorem foot {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g => clear g.form)=true := by cases book <;> decide +kernel

private theorem cheap {gs : List Gate} (book : Known gs) :
    gs.all (fun g => clear g.form)=true := by cases book <;> decide +kernel

private theorem interior {rs : List Receipt} (book : PathData rs) :
    rs.all (fun r => clear r.gate.form)=true := by cases book <;> decide +kernel

private theorem images :
    ports.all (fun p => apart (comp p.source p.phase) ⟨36658,82944⟩)=true ∧
    ports.all (fun p => apart (comp p.source p.phase) ⟨290098,497664⟩)=true := by decide +kernel

theorem index {p : Port} (mp : p∈ports) (w : ℕ)
    (keep : Row314TwoFamilyIndependentPointed.Keep (value (comp p.source p.phase) w)) :
    ∃ t, value (comp p.source p.phase) w = src t := by
  rcases keep with ((h | (low | empty)) | image | image)
  · obtain ⟨gs,book,g,mem,addr⟩ := h
    exact index_of_entry mp (List.all_eq_true.mp (foot book) g mem) w addr
  · rcases Row314LocalizedFootprints.lowDonors_subset low with own | inside
    · obtain ⟨gs,book,g,mem,addr⟩ := own
      exact index_of_entry mp (List.all_eq_true.mp (cheap book) g mem) w addr
    · obtain ⟨rs,book,r,mem,addr⟩ := inside
      exact index_of_entry mp (List.all_eq_true.mp (interior book) r mem) w addr
  · exact empty.elim
  · obtain ⟨t,eqn,_linkedFoot⟩ := image
    exfalso
    apply miss (List.all_eq_true.mp images.1 p mp) w t
    change value (comp p.source p.phase) w = 82+288*(127+288*t) at eqn
    change value (comp p.source p.phase) w = 36658+82944*t
    omega
  · obtain ⟨t,eqn,_linkedImage⟩ := image
    exfalso
    apply miss (List.all_eq_true.mp images.2 p mp) w t
    change value (comp p.source p.phase) w = 82+288*(1007+1728*t) at eqn
    change value (comp p.source p.phase) w = 290098+497664*t
    omega

#print axioms index
end CollatzConjecture.Row314Exact64IssuerKeep
