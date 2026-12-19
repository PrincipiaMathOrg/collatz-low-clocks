import Collatz.Community.Ledger.Row314ExceptionalOwnerSieve

/-! The six 127-image cases from n-0e5ce419b2. Each is reached by the
actual selector, including its rebased parameter. The old companion
source misses Foot, and the physical companion-five owner misses Keep. -/
namespace CollatzConjecture.Row314ExceptionalSixSources
open Row314CommonRank (parent)
open Row314CompFiveGraph (book Used)
open Row314CompFiveLocate (pick take44 take3)
open Row314EnvelopePaths (Claim)
open Row314EnvelopeLocate (Contact)
open Row314FootRank (Foot)
open Row314TwoFamilyIndependentPointed (Keep)
open ThreeHeightSixGateCertificates (value)
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 4096

def Visit (c t s : ℕ) : Prop :=
  s = parent (226+512*t) ∧ Row314CostedPointed.terminal (127+288*t) c ∧
    ¬ Foot s ∧ ¬ Keep (parent (127+288*t))

private theorem miss0 {s : ℕ} (hit : s%1769472=1539730) : ¬ Foot s :=
  Row314ExceptionalOwnerSieve.off_foot ⟨(1539730,1769472),List.mem_cons.mpr (Or.inl rfl),hit⟩

private theorem miss1 {s : ℕ} (hit : s%10616832=4046482) : ¬ Foot s :=
  Row314ExceptionalOwnerSieve.off_foot
    ⟨(4046482,10616832),List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))),hit⟩

private def claim139 : Claim := ⟨⟨409906,559872⟩,2228226⟩

private theorem selected139 (p : ℕ) :
    pick (177+486*p) = some ⟨139,claim139,2*p⟩ := by
  let x0 := 177+486*p
  change (if x0%3=0 then _ else if x0%3=1 then _ else _) = _
  rw [if_pos (show x0%3=0 by unfold x0; omega)]
  change take44 (0+1*(x0/3)) = _
  let x1 := 59+162*p
  rw [show 0+1*(x0/3) = x1 by unfold x0 x1; omega]
  change (if x1%3=0 then _ else if x1%3=1 then _ else _) = _
  rw [if_neg (show x1%3≠0 by unfold x1; omega), if_neg (show x1%3≠1 by unfold x1; omega)]
  change take3 (0+1*(x1/3)) = _
  let x2 := 19+54*p
  rw [show 0+1*(x1/3) = x2 by unfold x1 x2; omega]
  change (if x2%3=0 then _ else if x2%3=1 then _ else _) = _
  rw [if_neg (show x2%3≠0 by unfold x2; omega), if_pos (show x2%3=1 by unfold x2; omega)]
  change (if x2/3%2=0 then _ else _) = _
  rw [if_pos (show x2/3%2=0 by unfold x2; omega)]
  change (if x2/3/2%3=0 then _ else if x2/3/2%3=1 then _ else _) = _
  rw [if_pos (show x2/3/2%3=0 by unfold x2; omega)]
  change (if x2/3/2/3%3=0 then _ else if x2/3/2/3%3=1 then _ else _) = _
  rw [if_neg (show x2/3/2/3%3≠0 by unfold x2; omega), if_pos (show x2/3/2/3%3=1 by unfold x2; omega)]
  change some (⟨139,claim139,0+2*(x2/3/2/3/3)⟩ : Contact) = _
  rw [show 0+2*(x2/3/2/3/3) = 2*p by unfold x2; omega]


private def claim412 : Claim := ⟨⟨45655858,161243136⟩,21251097391217144602955⟩

private theorem selected412 (p : ℕ) :
    pick (19815+69984*p) = some ⟨412,claim412,1*p⟩ := by
  let x0 := 19815+69984*p
  change (if x0%3=0 then _ else if x0%3=1 then _ else _) = _
  rw [if_pos (show x0%3=0 by unfold x0; omega)]
  change take44 (0+1*(x0/3)) = _
  let x1 := 6605+23328*p
  rw [show 0+1*(x0/3) = x1 by unfold x0 x1; omega]
  change (if x1%3=0 then _ else if x1%3=1 then _ else _) = _
  rw [if_neg (show x1%3≠0 by unfold x1; omega), if_neg (show x1%3≠1 by unfold x1; omega)]
  change take3 (0+1*(x1/3)) = _
  let x2 := 2201+7776*p
  rw [show 0+1*(x1/3) = x2 by unfold x1 x2; omega]
  change (if x2%3=0 then _ else if x2%3=1 then _ else _) = _
  rw [if_neg (show x2%3≠0 by unfold x2; omega), if_neg (show x2%3≠1 by unfold x2; omega)]
  change (if x2/3%2=0 then _ else _) = _
  rw [if_neg (show x2/3%2≠0 by unfold x2; omega)]
  change (if x2/3/2%2=0 then _ else _) = _
  rw [if_pos (show x2/3/2%2=0 by unfold x2; omega)]
  change (if x2/3/2/2%2=0 then _ else _) = _
  rw [if_neg (show x2/3/2/2%2≠0 by unfold x2; omega)]
  change (if x2/3/2/2/2%3=0 then _ else if x2/3/2/2/2%3=1 then _ else _) = _
  rw [if_neg (show x2/3/2/2/2%3≠0 by unfold x2; omega), if_pos (show x2/3/2/2/2%3=1 by unfold x2; omega)]
  change (if x2/3/2/2/2/3%3=0 then _ else if x2/3/2/2/2/3%3=1 then _ else _) = _
  rw [if_pos (show x2/3/2/2/2/3%3=0 by unfold x2; omega)]
  change (if x2/3/2/2/2/3/3%2=0 then _ else _) = _
  rw [if_pos (show x2/3/2/2/2/3/3%2=0 by unfold x2; omega)]
  change (if x2/3/2/2/2/3/3/2%2=0 then _ else _) = _
  rw [if_neg (show x2/3/2/2/2/3/3/2%2≠0 by unfold x2; omega)]
  change (if x2/3/2/2/2/3/3/2/2%3=0 then _ else if x2/3/2/2/2/3/3/2/2%3=1 then _ else _) = _
  rw [if_neg (show x2/3/2/2/2/3/3/2/2%3≠0 by unfold x2; omega), if_neg (show x2/3/2/2/2/3/3/2/2%3≠1 by unfold x2; omega)]
  change (if x2/3/2/2/2/3/3/2/2/3%3=0 then _ else if x2/3/2/2/2/3/3/2/2/3%3=1 then _ else _) = _
  rw [if_pos (show x2/3/2/2/2/3/3/2/2/3%3=0 by unfold x2; omega)]
  change some (⟨412,claim412,0+1*(x2/3/2/2/2/3/3/2/2/3/3)⟩ : Contact) = _
  rw [show 0+1*(x2/3/2/2/2/3/3/2/2/3/3) = 1*p by unfold x2; omega]


private def site139 : Bool :=
  match book.get 139 with
  | none => false
  | some n => n.edges.any (fun e => decide (e.prior = none ∧ e.gate.form = ⟨3279250,4478976⟩))

private theorem primitive139 (p : ℕ) : Used 139 p (3279250 + 4478976*p) := by
  have ok : site139 = true := by decide +kernel
  unfold site139 at ok
  split at ok
  · contradiction
  · rename_i n found
    obtain ⟨e,mem,tag⟩ := List.any_eq_true.mp ok
    obtain ⟨bare,form⟩ : e.prior = none ∧ e.gate.form = ⟨3279250,4478976⟩ :=
      of_decide_eq_true tag
    have step : Used 139 p (value e.gate.form p) := .primitive found mem bare
    rw [form] at step
    exact step

private theorem actual139 {t c : ℕ} (p : ℕ)
    (addr : (127+288*t)/8 = 177+486*p)
    (term : c = 3279250+4478976*(2*p)) :
    Row314CostedPointed.terminal (127+288*t) c := by
  refine ⟨⟨139,claim139,2*p⟩,?_,?_,?_⟩
  · rw [addr]
    exact selected139 p
  · rw [term]
    exact primitive139 _
  · change c ≤ 2228226 * (82+288*(127+288*t))
    omega

private def site412 : Bool :=
  match book.get 412 with
  | none => false
  | some n => n.edges.any (fun e => decide (e.prior = none ∧ e.gate.form = ⟨173349586,612220032⟩))

private theorem primitive412 (p : ℕ) : Used 412 p (173349586 + 612220032*p) := by
  have ok : site412 = true := by decide +kernel
  unfold site412 at ok
  split at ok
  · contradiction
  · rename_i n found
    obtain ⟨e,mem,tag⟩ := List.any_eq_true.mp ok
    obtain ⟨bare,form⟩ : e.prior = none ∧ e.gate.form = ⟨173349586,612220032⟩ :=
      of_decide_eq_true tag
    have step : Used 412 p (value e.gate.form p) := .primitive found mem bare
    rw [form] at step
    exact step

private theorem actual412 {t c : ℕ} (p : ℕ)
    (addr : (127+288*t)/8 = 19815+69984*p)
    (term : c = 173349586+612220032*(1*p)) :
    Row314CostedPointed.terminal (127+288*t) c := by
  refine ⟨⟨412,claim412,1*p⟩,?_,?_,?_⟩
  · rw [addr]
    exact selected412 p
  · rw [term]
    exact primitive412 _
  · change c ≤ 21251097391217144602955 * (82+288*(127+288*t))
    omega

theorem form7 (z : ℕ) : Visit
    (3436455966507434194 + 3458764513820540928*(376273+1594323*z))
    (4132510086003032134+17509995351216488448*z)
    (609363407241663106416274+2581953874508978520588288*z) := by
  refine ⟨?_,actual412 (2125776793211436+9007199254740992*z) (by omega) (by omega),?_,?_⟩
  · unfold parent
    omega
  · exact miss0 (by omega)
  · apply Row314ExceptionalOwnerSieve.not_keep (r := (1025058610,1528823808)) (by decide +kernel)
    change (82+288*(127+288*(4132510086003032134+17509995351216488448*z))) % 1528823808 = 1025058610 % 1528823808
    omega

theorem form9 (z : ℕ) : Visit
    (61856207397133679314 + 62257761248769736704*(103974+177147*z))
    (20554699246453099558+35019990702432976896*z)
    (3030913732084988248489618+5163907749017957041176576*z) := by
  refine ⟨?_,actual412 (10573404962167232+18014398509481984*z) (by omega) (by omega),?_,?_⟩
  · unfold parent
    omega
  · exact miss0 (by omega)
  · apply Row314ExceptionalOwnerSieve.not_keep (r := (45655858,382205952)) (by decide +kernel)
    change (82+288*(127+288*(20554699246453099558+35019990702432976896*z))) % 382205952 = 45655858 % 382205952
    omega

theorem form12 (z : ℕ) : Visit
    (1319599091138854691026 + 1328165573307087716352*(173471+531441*z))
    (731594300177326093894+2241279404955710521344*z)
    (107877969126947796501298834+330490095937149250635300864*z) := by
  refine ⟨?_,actual412 (376334516552122476+1152921504606846976*z) (by omega) (by omega),?_,?_⟩
  · unfold parent
    omega
  · exact miss0 (by omega)
  · apply Row314ExceptionalOwnerSieve.not_keep (r := (642852658,764411904)) (by decide +kernel)
    change (82+288*(127+288*(731594300177326093894+2241279404955710521344*z))) % 764411904 = 642852658 % 764411904
    omega

theorem form17 (z : ℕ) : Visit
    (3518930909703607540114 + 3541774862152233910272*(272+729*z))
    (1457130252663108891+3891110078048108544*z)
    (214862598536691384696466+573767527668661893464064*z) := by
  refine ⟨?_,actual139 (107935574271341399+288230376151711744*z) (by omega) (by omega),?_,?_⟩
  · unfold parent
    omega
  · exact miss1 (by omega)
  · apply Row314ExceptionalOwnerSieve.not_keep (r := (193379122,382205952)) (by decide +kernel)
    change (82+288*(127+288*(1457130252663108891+3891110078048108544*z))) % 382205952 = 193379122 % 382205952
    omega

theorem form18 (z : ℕ) : Visit
    (3518930909703608469970 + 3541774862152233910272*(294931+1594323*z))
    (3316893768735489391222+17930235239645684170752*z)
    (489095887562660323672096402+2643920767497194005082406912*z) := by
  refine ⟨?_,actual412 (1706221074452412238+9223372036854775808*z) (by omega) (by omega),?_,?_⟩
  · unfold parent
    omega
  · exact miss0 (by omega)
  · apply Row314ExceptionalOwnerSieve.not_keep (r := (1920853810,3057647616)) (by decide +kernel)
    change (82+288*(127+288*(3316893768735489391222+17930235239645684170752*z))) % 3057647616 = 1920853810 % 3057647616
    omega

theorem form19 (z : ℕ) : Visit
    (7037861819407215073234 + 7083549724304467820544*(432464+1594323*z))
    (9727262376903377212438+35860470479291368341504*z)
    (1434343201048664390237322898+5287841534994388010164813824*z) := by
  refine ⟨?_,actual412 (5003735790588157002+18446744073709551616*z) (by omega) (by omega),?_,?_⟩
  · unfold parent
    omega
  · exact miss0 (by omega)
  · apply Row314ExceptionalOwnerSieve.not_keep (r := (129263410,191102976)) (by decide +kernel)
    change (82+288*(127+288*(9727262376903377212438+35860470479291368341504*z))) % 191102976 = 129263410 % 191102976
    omega

#print axioms form7
#print axioms form9
#print axioms form12
#print axioms form17
#print axioms form18
#print axioms form19
end CollatzConjecture.Row314ExceptionalSixSources
