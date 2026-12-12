import Collatz.Community.Ledger.Row314SelectivePromotion
import Collatz.Community.Ledger.Row314Ray29Transfer

namespace CollatzConjecture.Row314PromotionSources

open ThreeHeightSixGateCertificates
open Row314SelectivePromotion (Lender Buyer Ready)
open Row314CarrySix (Edge)
open Row314OppositeAnchorSixDonor (miss)
open Row314DirectDemand (Called)
open Row314RequestedShield (Need)
set_option maxRecDepth 80000
set_option maxHeartbeats 120000000
set_option exponentiation.threshold 4096

abbrev Entry := Form × Form × Form
/-- Target progression, calling book, requested gate before substitution. -/
def table : List Entry := [
    (⟨17792197998994,10567230160896⟩,⟨586162,373248⟩,⟨17073191314,10871635968⟩),
    (⟨180146004739858,106993205379072⟩,⟨586162,373248⟩,⟨172866062098,110075314176⟩),
    (⟨142337584061074,84537841287168⟩,⟨586162,373248⟩,⟨136585599634,86973087744⟩),
    (⟨40032445516498,23776267862016⟩,⟨586162,373248⟩,⟨38414699218,24461180928⟩),
    (⟨63261148470418,37572373905408⟩,⟨586162,373248⟩,⟨60704709778,38654705664⟩),
    (⟨7907643558802,4696546738176⟩,⟨586162,373248⟩,⟨7588088722,4831838208⟩),
    (⟨5004055690642,2972033482752⟩,⟨586162,373248⟩,⟨4801838482,3057647616⟩),
    (⟨8896099005586,5283615080448⟩,⟨586162,373248⟩,⟨8536601746,5435817984⟩),
    (⟨5188563825210514,4057816381784064⟩,⟨45426610,30233088⟩,⟨31755506693266,21134460321792⟩),
    (⟨2918567151680914,2282521714753536⟩,⟨45426610,30233088⟩,⟨17862472514962,11888133931008⟩),
    (⟨1297140956301970,1014454095446016⟩,⟨45426610,30233088⟩,⟨7938876672658,5283615080448⟩),
    (⟨45602611744978,35664401793024⟩,⟨45426610,30233088⟩,⟨279101133010,185752092672⟩),
    (⟨144126772922386,112717121716224⟩,⟨45426610,30233088⟩,⟨882097408018,587068342272⟩),
    (⟨96084515281042,75144747810816⟩,⟨45426610,30233088⟩,⟨588064938130,391378894848⟩),
    (⟨27023769890578,21134460321792⟩,⟨45426610,30233088⟩,⟨165393231634,110075314176⟩),
    (⟨108095079563218,84537841287168⟩,⟨45426610,30233088⟩,⟨661572927442,440301256704⟩)]

def Listed (b : ℕ) : Prop := ∃ x ∈ table, ∃ t, b=value x.1 t

private theorem origin {x : Entry} (entry : x ∈ table) {a t : ℕ}
    (hit : Edge a (value x.1 t)) : ∃ u, a=value x.2.1 u ∧ value x.1 t=value x.2.2 u := by
  obtain ⟨f,gs,reg,g,mem,u,ha,eqn⟩ := hit
  have ok : ∀ g ∈ gs, ∀ r ∈ table,
      r.1.constant % Nat.gcd g.form.slope r.1.slope ≠ g.form.constant % Nat.gcd g.form.slope r.1.slope ∨
        (f=r.2.1 ∧ g.form=r.2.2) := by
    cases reg <;> decide +kernel
  rcases ok g mem x entry with sep|⟨hf,hg⟩
  · exact (miss (w:=t) (t:=u) sep eqn).elim
  rw [hf] at ha
  rw [hg] at eqn
  exact ⟨u,ha,eqn⟩

theorem no_interior {a b : ℕ} (listed : Listed b) : ¬Row314ConditionalInterior.Transition a b := by
  obtain ⟨x,hx,t,rfl⟩ := listed
  rintro ⟨_,f,rs,reg,r,mem,u,_,eqn⟩
  have ok : ∀ r ∈ rs, ∀ y ∈ table,
      y.1.constant % Nat.gcd r.gate.form.slope y.1.slope ≠
        r.gate.form.constant % Nat.gcd r.gate.form.slope y.1.slope := by
    cases reg <;> decide +kernel
  exact miss (w:=t) (t:=u) (ok r mem x hx) eqn

private theorem lender29 (t : ℕ) : Lender (610846642+362797056*t) :=
  ⟨.inr (.inr (.ray3 t (by omega))),by omega,fun _ => Row314Ray29Transfer.no_six (t:=t),.inl ⟨t,rfl⟩⟩

private theorem lender40 (t : ℕ) : Lender (7422300082+5804752896*t) :=
  ⟨Row314Ray40Price.lender_cheap ⟨t,rfl⟩,by omega,
   fun _ => Row314Ray40Requests.no_six (t:=t),.inr ⟨t,rfl⟩⟩

theorem original_source {a b : ℕ} (listed : Listed b) (hit : Edge a b) : Lender a := by
  obtain ⟨x,hx,t,rfl⟩ := listed
  obtain ⟨u,eq,g⟩ := origin hx (t:=t) hit
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change a=586162+373248*u at eq
    change 17792197998994+10567230160896*t=17073191314+10871635968*u at g
    have same : a=610846642+362797056*t := by omega
    rw [same]
    exact lender29 t
  · change a=586162+373248*u at eq
    change 180146004739858+106993205379072*t=172866062098+110075314176*u at g
    have same : a=610846642+362797056*t := by omega
    rw [same]
    exact lender29 t
  · change a=586162+373248*u at eq
    change 142337584061074+84537841287168*t=136585599634+86973087744*u at g
    have same : a=610846642+362797056*t := by omega
    rw [same]
    exact lender29 t
  · change a=586162+373248*u at eq
    change 40032445516498+23776267862016*t=38414699218+24461180928*u at g
    have same : a=610846642+362797056*t := by omega
    rw [same]
    exact lender29 t
  · change a=586162+373248*u at eq
    change 63261148470418+37572373905408*t=60704709778+38654705664*u at g
    have same : a=610846642+362797056*t := by omega
    rw [same]
    exact lender29 t
  · change a=586162+373248*u at eq
    change 7907643558802+4696546738176*t=7588088722+4831838208*u at g
    have same : a=610846642+362797056*t := by omega
    rw [same]
    exact lender29 t
  · change a=586162+373248*u at eq
    change 5004055690642+2972033482752*t=4801838482+3057647616*u at g
    have same : a=610846642+362797056*t := by omega
    rw [same]
    exact lender29 t
  · change a=586162+373248*u at eq
    change 8896099005586+5283615080448*t=8536601746+5435817984*u at g
    have same : a=610846642+362797056*t := by omega
    rw [same]
    exact lender29 t
  · change a=45426610+30233088*u at eq
    change 5188563825210514+4057816381784064*t=31755506693266+21134460321792*u at g
    have same : a=7422300082+5804752896*t := by omega
    rw [same]
    exact lender40 t
  · change a=45426610+30233088*u at eq
    change 2918567151680914+2282521714753536*t=17862472514962+11888133931008*u at g
    have same : a=7422300082+5804752896*t := by omega
    rw [same]
    exact lender40 t
  · change a=45426610+30233088*u at eq
    change 1297140956301970+1014454095446016*t=7938876672658+5283615080448*u at g
    have same : a=7422300082+5804752896*t := by omega
    rw [same]
    exact lender40 t
  · change a=45426610+30233088*u at eq
    change 45602611744978+35664401793024*t=279101133010+185752092672*u at g
    have same : a=7422300082+5804752896*t := by omega
    rw [same]
    exact lender40 t
  · change a=45426610+30233088*u at eq
    change 144126772922386+112717121716224*t=882097408018+587068342272*u at g
    have same : a=7422300082+5804752896*t := by omega
    rw [same]
    exact lender40 t
  · change a=45426610+30233088*u at eq
    change 96084515281042+75144747810816*t=588064938130+391378894848*u at g
    have same : a=7422300082+5804752896*t := by omega
    rw [same]
    exact lender40 t
  · change a=45426610+30233088*u at eq
    change 27023769890578+21134460321792*t=165393231634+110075314176*u at g
    have same : a=7422300082+5804752896*t := by omega
    rw [same]
    exact lender40 t
  · change a=45426610+30233088*u at eq
    change 108095079563218+84537841287168*t=661572927442+440301256704*u at g
    have same : a=7422300082+5804752896*t := by omega
    rw [same]
    exact lender40 t

theorem no_direct {b : ℕ} (listed : Listed b) : ¬Called Need b := by
  obtain ⟨x,hx,t,eq⟩ := listed
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hx
  intro hit
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    dsimp only [value] at eq <;> cases hit <;> omega

theorem one {b : ℕ} (listed : Listed b) : b%576=82 := by
  obtain ⟨x,hx,t,rfl⟩ := listed
  simp only [table,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only [value] <;> omega

theorem eligible {b : ℕ} (listed : Listed b) (path : Ready b) : Buyer b :=
  ⟨one listed,no_direct listed,fun _ => no_interior listed,fun _ _ => original_source listed,path⟩

#print axioms no_interior
#print axioms original_source
#print axioms no_direct
#print axioms eligible
end CollatzConjecture.Row314PromotionSources
