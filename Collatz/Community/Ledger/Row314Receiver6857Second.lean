import Collatz.Community.Ledger.Row314UnshieldedThreeCore

namespace CollatzConjecture.Row314Receiver6857
open ThreeHeightSixGateCertificates (Form Gate value)
open Row314ShieldOriginalLookup (cheapSix)
open Row314UnshieldedThree (entire entire_at)
open Row314BoardB16IssuerTest (apart miss)
open Row314ShieldTrees (select onRay_iff)
open private sixTable from Collatz.Community.Ledger.Row314ShieldNamedInputs
set_option maxRecDepth 160000
set_option maxHeartbeats 200000000

def source : Form := ⟨57477054898,123834728448⟩
def exceptions : List Form := [⟨304976642482,173946175488⟩, ⟨551513637298,309237645312⟩]
def usedTest (rs : List Row314FootOne.Ticket) := rs.all fun r => apart r.gate.form source || decide (r.gate.form∈exceptions)

theorem cheap_source (j : ℕ) (hit : cheapSix (value source j)=true) :
   ∃ g∈exceptions,∃ k,value g k=value source j := by
  have c1 : entire (fun g => apart g source) sixTable=true := by decide +kernel
  have c2 : entire (fun q : Form × List Gate => q.2.all (fun g => apart g.form source)) Row314ShieldCarryBooks.charts=true := by decide +kernel
  have c3 : entire usedTest Row314ShieldUsedBooks.charts=true := by decide +kernel
  obtain h|h := Bool.or_eq_true_iff.mp hit
  · obtain hu|hc := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    · obtain ⟨rs,irs,rest⟩ := (select _ _).mp hu
      obtain ⟨r,hr,app⟩ := List.any_eq_true.mp rest
      obtain ⟨k,eq⟩ := (onRay_iff _ _).mp app
      have good := List.all_eq_true.mp (entire_at (A:=usedTest) (t:=Row314ShieldUsedBooks.charts) (x:=rs) c3 irs) r hr
      obtain wrong|right := Bool.or_eq_true_iff.mp good
      · exact (miss wrong k j eq.symm).elim
      · exact ⟨_,of_decide_eq_true right,k,eq.symm⟩
    · obtain ⟨_,_,f,gs,book,g,mg,t,_,eq⟩ := (Row314ShieldOriginalLookup.incoming_iff _ _).mp hc
      exact (miss (List.all_eq_true.mp (entire_at (A:=fun q : Form × List Gate => q.2.all (fun g => apart g.form source)) (t:=Row314ShieldCarryBooks.charts) (x:=(f,gs)) c2 (Row314ShieldCarryBooks.listed book)) g mg) t j eq.symm).elim
  · obtain ⟨g,hg,app⟩ := (select _ _).mp (Bool.and_eq_true_iff.mp h).2
    obtain ⟨t,eq⟩ := (onRay_iff _ _).mp app
    exact (miss (f:=g) (g:=source) (entire_at (A:=fun f : Form => apart f source) (t:=sixTable) (x:=g) c1 hg) t j eq.symm).elim

#print axioms cheap_source
end CollatzConjecture.Row314Receiver6857
