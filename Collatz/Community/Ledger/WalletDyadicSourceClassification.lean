import Collatz.Community.Ledger.WalletDyadicTerminalOwners
import Collatz.Community.Ledger.WalletDyadicTerminals
import Collatz.Community.Ledger.WalletDyadicShield
import Collatz.Community.Ledger.Row314CompFiveLocate
namespace CollatzConjecture.WalletDyadicSourceClassification
open Row314CommonRank (parent)
open Row314TwoFamilyIndependentPointed (Keep)
open Row314CompFiveData (header)
open ThreeHeightSixGateCertificates (value)
open Row314CompFiveGraph (Used)
open Row314ResidualBuyerRank (Source)
open RayFortyClass1841 (Mark)
open WalletDyadicShield (B)
open Row314NeighbourSources (Live)
open private Extra from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000
def owner (t : ℕ) :=23186861362+36691771392*t
def terminal (t : ℕ) :=1923211028885266+3043362286338048*t
theorem selected {i u c h} {g : Row314EnvelopePaths.Claim}
    (use : Used i u c) (dy : c%1073741824=909405970) (head : header i=some g)
    (phys : value g.form u=parent h) (keep : Keep (parent h)) :
    ∃ t, i=2526 ∧ u=2588+4096*t ∧ parent h=owner t ∧ c=terminal t :=by
  obtain ⟨x,mem,idx,phase⟩:=WalletDyadicTerminals.record use dy
  simp only [WalletDyadicTerminals.records,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change i=143 at idx
    subst i
    have claim : (header 143).map (fun v=>(v.form.constant,v.form.slope))=some (548146,559872) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%131072=25853%131072 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(14474918962,73383542784),by decide +kernel,?_⟩
      change parent h%73383542784=14474918962%73383542784
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    omega
  · change i=837 at idx
    subst i
    have claim : (header 837).map (fun v=>(v.form.constant,v.form.slope))=some (2375218,4478976) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%1048576=246241%1048576 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(1102909904434,4696546738176),by decide +kernel,?_⟩
      change parent h%4696546738176=1102909904434%4696546738176
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    omega
  · change i=1050 at idx
    subst i
    have claim : (header 1050).map (fun v=>(v.form.constant,v.form.slope))=some (3317554,13436928) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%524288=135202%524288 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(1816702857010,7044820107264),by decide +kernel,?_⟩
      change parent h%7044820107264=1816702857010%7044820107264
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    omega
  · change i=1495 at idx
    subst i
    have claim : (header 1495).map (fun v=>(v.form.constant,v.form.slope))=some (20355634,26873856) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%65536=14627%65536 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(393104247346,1761205026816),by decide +kernel,?_⟩
      change parent h%1761205026816=393104247346%1761205026816
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    omega
  · change i=2526 at idx
    subst i
    have claim : (header 2526).map (fun v=>(v.form.constant,v.form.slope))=some (3681586,8957952) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%256=28%256 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(254504242,2293235712),by decide +kernel,?_⟩
      change parent h%2293235712=254504242%2293235712
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    have eq:=WalletDyadicTerminals.gate use dy
    exact ⟨u/4096,rfl,by omega,by unfold owner;omega,by unfold terminal;omega⟩
  · change i=3207 at idx
    subst i
    have claim : (header 3207).map (fun v=>(v.form.constant,v.form.slope))=some (24649138,161243136) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%4194304=489078%4194304 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(78860495117746,676302730297344),by decide +kernel,?_⟩
      change parent h%676302730297344=78860495117746%676302730297344
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    omega
  · change i=4041 at idx
    subst i
    have claim : (header 4041).map (fun v=>(v.form.constant,v.form.slope))=some (29435698,80621568) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%4194304=455612%4194304 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(36732183275314,338151365148672),by decide +kernel,?_⟩
      change parent h%338151365148672=36732183275314%338151365148672
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    omega
  · change i=4244 at idx
    subst i
    have claim : (header 4244).map (fun v=>(v.form.constant,v.form.slope))=some (8448562,8957952) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%65536=15834%65536 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(141848660530,587068342272),by decide +kernel,?_⟩
      change parent h%587068342272=141848660530%587068342272
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    omega
  · change i=4319 at idx
    subst i
    have claim : (header 4319).map (fun v=>(v.form.constant,v.form.slope))=some (4540978,5971968) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%32768=26988%32768 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(161176013362,195689447424),by decide +kernel,?_⟩
      change parent h%195689447424=161176013362%195689447424
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    omega
  · change i=4575 at idx
    subst i
    have claim : (header 4575).map (fun v=>(v.form.constant,v.form.slope))=some (829234,8957952) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%4194304=2098292%4194304 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(18796399847218,37572373905408),by decide +kernel,?_⟩
      change parent h%37572373905408=18796399847218%37572373905408
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    omega
  · change i=4683 at idx
    subst i
    have claim : (header 4683).map (fun v=>(v.form.constant,v.form.slope))=some (11812402,80621568) :=by decide +kernel
    rw [head,Option.map_some] at claim
    obtain ⟨aa,ss⟩:=Prod.mk.inj (Option.some.inj claim)
    rw [value,aa,ss] at phys
    change u%65536=41180%65536 at phase
    have here : WalletDyadicTerminalOwners.occurs (parent h) :=by
      refine ⟨(3320007982642,5283615080448),by decide +kernel,?_⟩
      change parent h%5283615080448=3320007982642%5283615080448
      omega
    have sole:=WalletDyadicTerminalOwners.sole here keep
    omega
theorem mark_witness (extra : ℕ→Prop) {v : ℕ} (m : Mark extra (B v)) :
    ∃ h t, parent h=owner t ∧ B v=terminal t ∧ v=1791129+2834352*t :=by
  obtain ⟨_,h,_,res,five,⟨z,pick,used,_⟩,_⟩:=m
  obtain ⟨w,hw,head,phys,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
  obtain rfl : z=w :=Option.some.inj (pick.symm.trans hw)
  have keep : Keep (parent h) :=by
    rcases res.1 with ⟨even,_⟩|⟨_,kp⟩
    · omega
    · exact kp
  have at_parent : value z.claim.form z.parameter=parent h :=by unfold parent;omega
  obtain ⟨t,_,_,ow,gate⟩:=selected used (by unfold B;omega) head at_parent keep
  exact ⟨h,t,ow,gate,by unfold B terminal at gate;omega⟩

theorem source {h v : ℕ} (physical : parent h=B v) (src : Source h) :
    (∃ z,v=5484+6561*z ∧ Live z) ∨ ∃ t,v=1791129+2834352*t ∧ B v=terminal t :=by
  rcases src.stalled with ⟨_,sh⟩|⟨m,_⟩
  · exact Or.inl ((WalletDyadicShield.shield_iff v).mp (physical ▸ sh))
  · obtain ⟨_,t,_,g,r⟩:=mark_witness Extra (physical ▸ m)
    exact Or.inr ⟨t,r,g⟩

theorem terminal_unshielded (t : ℕ) : ¬Row314TwoFamilyIndependentFootprints.Shield (terminal t) :=by
  rw [show terminal t=B (1791129+2834352*t) by unfold terminal B;ring,WalletDyadicShield.shield_iff]
  rintro ⟨z,eq,_⟩;omega
#print axioms source
#print axioms selected
#print axioms mark_witness
#print axioms terminal_unshielded
end CollatzConjecture.WalletDyadicSourceClassification
