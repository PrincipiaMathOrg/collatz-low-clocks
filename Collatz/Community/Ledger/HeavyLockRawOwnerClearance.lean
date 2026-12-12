import Collatz.Community.Ledger.HeavyLockOwnerAtlas
import Collatz.Community.Ledger.Row314LocalizedFootprints
import Collatz.Community.Ledger.HeavyLockRawGraphData
import Collatz.Community.Ledger.HeavyLockOwnerClearance
import Collatz.Community.Ledger.Row314CompFiveHeaders

namespace CollatzConjecture.HeavyLockRawExtra
open ThreeHeightSixGateCertificates
open HeavyLockOwnerCover (Mask clear_sound)
set_option maxRecDepth 30000
set_option maxHeartbeats 50000000
def cells : Mask := (.fork 0 1 (.leaf 38674738 42467328) (.fork 0 1 (.leaf 9902386 63700992) (.leaf 49955122 84934656)))
def safeForm (a m : ℕ) := cells.clear a m
def safeBook (gs : List Gate) := gs.all (fun g=>safeForm g.form.constant g.form.slope)
theorem safe_gate {gs : List Gate} (ok : safeBook gs=true) {g : Gate} (mem : g∈gs)
    {b : ℕ} (h : cells.hit b=true) : b%g.form.slope ≠ g.form.constant%g.form.slope := by
  intro e
  have yes:=List.all_eq_true.mp ok g mem
  have no:=clear_sound cells h e
  change cells.clear g.form.constant g.form.slope=true at yes
  rw [no] at yes
  contradiction
theorem noFoot {b : ℕ} (h : cells.hit b=true) : ¬Row314FootRank.Foot b := by
  rintro ⟨gs,tag,g,mem,eqn⟩
  have ok : safeBook gs=true := by cases tag <;> decide +kernel
  exact safe_gate ok mem h eqn
theorem noCalled {b : ℕ} (h : cells.hit b=true) : ¬Row314FootCallerCheap.Called b := by
  rintro ⟨f,gs,tag,g,mem,t,_,rfl⟩
  have ok : safeBook gs=true := by
    cases tag <;> decide +kernel
  exact safe_gate ok mem h (by simp [value,Nat.add_mod])
def safeReceipts (rs : List Row314FootInterior.Receipt) := rs.all (fun r=>safeForm r.gate.form.constant r.gate.form.slope)
theorem noInterior {b : ℕ} (h : cells.hit b=true) : ¬Row314JointInterior.Donors b := by
  rintro ⟨rs,tag,r,mem,eqn⟩
  have ok : safeReceipts rs=true := by
    cases tag <;> decide +kernel
  have yes:=List.all_eq_true.mp ok r mem
  change cells.clear r.gate.form.constant r.gate.form.slope=true at yes
  rw [clear_sound cells h eqn] at yes
  contradiction
theorem noAffine {b a m : ℕ} (h : cells.hit b=true) (ok : safeForm a m=true) (t : ℕ) :
    b ≠ a+m*t := by
  rintro rfl
  have eqn : (a+m*t)%m=a%m := by simp [Nat.add_mod]
  change cells.clear a m=true at ok
  rw [clear_sound cells h eqn] at ok
  contradiction
theorem noDirect {b : ℕ} (h : cells.hit b=true) : ¬Row314DirectSupport.Donors b := by
  intro tag
  cases tag with
  | gate0 t => exact noAffine (a:=31129325362) (m:=19327352832) h (by decide +kernel) t rfl
  | gate1 t => exact noAffine (a:=102956847922) (m:=57982058496) h (by decide +kernel) t rfl
  | gate2 t => exact noAffine (a:=64302142258) (m:=57982058496) h (by decide +kernel) t rfl
  | gate3 t => exact noAffine (a:=132185465650) (m:=77309411328) h (by decide +kernel) t rfl
  | gate4 t => exact noAffine (a:=810292663090) (m:=463856467968) h (by decide +kernel) t rfl
  | gate5 t => exact noAffine (a:=14296163122) (m:=9663676416) h (by decide +kernel) t rfl
  | gate6 t => exact noAffine (a:=655673840434) (m:=463856467968) h (by decide +kernel) t rfl
  | gate7 t => exact noAffine (a:=83629495090) (m:=57982058496) h (by decide +kernel) t rfl
  | gate8 t => exact noAffine (a:=501055017778) (m:=463856467968) h (by decide +kernel) t rfl
  | gate9 t => exact noAffine (a:=678889313074) (m:=463856467968) h (by decide +kernel) t rfl
  | gate10 t => exact noAffine (a:=833508135730) (m:=463856467968) h (by decide +kernel) t rfl
  | gate11 t => exact noAffine (a:=524270490418) (m:=463856467968) h (by decide +kernel) t rfl
  | gate12 t => exact noAffine (a:=136054711090) (m:=77309411328) h (by decide +kernel) t rfl
def safeVirtual (gs : List Gate) (a d : ℕ) :=
  gs.all (fun g=>safeForm (value g.form a) (g.form.slope*d))
theorem noVirtual {b : ℕ} (h : cells.hit b=true) : ¬Row314VirtualLocalRays.Donors b := by
  rintro ⟨gs,a,d,tag,g,mem,t,rfl⟩
  have ok : safeVirtual gs a d=true := by
    cases tag <;> decide +kernel
  have yes:=List.all_eq_true.mp ok g mem
  exact noAffine h yes t (by unfold value; ring)
theorem noLow {b : ℕ} (h : cells.hit b=true) : ¬Row314LocalizedFootprints.LowDonors b :=
  fun tag=>tag.elim (noCalled h) (fun row=>row.elim (noInterior h) (fun q=>q.elim (noDirect h) (noVirtual h)))
#print axioms noFoot
#print axioms noLow
end CollatzConjecture.HeavyLockRawExtra
namespace CollatzConjecture.HeavyLockRawPhysical
open HeavyLockOwnerCover (apart apart_sound certified_hit residue_hit)
open HeavyLockRawGraphData (Entry Book table bad target)
open ThreeHeightSixGateCertificates (value)
open Row314CompFiveData (header)
set_option maxRecDepth 32000
set_option maxHeartbeats 50000000
def owners : List (ℕ × ℕ) := [(669440818,12230590464),(15858699058,24461180928),(7704972082,24461180928),(20086557490,24461180928),(657111435058,5283615080448),(65650032946,73383542784),(6212684037682,7044820107264),(47832629554,220150628352),(168628584754,220150628352),(84373406002,220150628352),(86119948594,293534171136),(62620100146,293534171136),(475742266930,880602513408),(197306013106,293534171136),(14954947859890,23776267862016),(15217721650,24461180928),(24918395698,73383542784),(190069477426,220150628352),(15217721650,73383542784),(39678902578,73383542784),(318261014578,440301256704),(57835293490,73383542784),(353079009586,880602513408),(246778569010,293534171136),(16874811442,24461180928),(3681346562866,7925422620672),(4204390659634,5283615080448),(485954560306,880602513408),(147779671474,293534171136),(133535694898,195689447424),(18539610418,73383542784),(11932830514,24461180928),(938887750450,1320903770112),(41792442418,73383542784),(217550946610,220150628352),(73491736114,97844723712),(36073656370,220150628352),(143367233842,146767085568),(47832629554,73383542784),(337022212402,880602513408),(31780511794,73383542784),(4780394290,12230590464),(24080606002,24461180928),(15926879026,24461180928),(3847283506,24461180928),(3010293761842,5283615080448),(66263652658,73383542784),(4910269480498,7044820107264),(121829792050,220150628352),(22475118898,220150628352),(158370568498,220150628352),(184782831922,293534171136),(193352451634,293534171136),(312940447282,880602513408),(219396322738,293534171136),(1768000468402,23776267862016),(21966676786,24461180928),(8770180402,9172942848),(15831341362,24461180928),(57601483570,73383542784),(1817341048882,1981355655168),(4459148589106,5944066965504),(496437278770,5944066965504),(1156889163826,1981355655168),(716587907122,1981355655168),(103119116338,220150628352),(15831341362,73383542784),(40292522290,73383542784),(23809024306,36691771392),(260294107186,440301256704),(17134838578,73383542784),(745276064050,880602513408),(51907281202,293534171136),(10491061042,24461180928),(2637942229810,7925422620672),(3972523030066,5283615080448),(878151614770,880602513408),(169869981106,293534171136),(148262567986,195689447424),(19153230130,73383542784),(20154737458,24461180928),(276286650418,660451885056),(2477792933938,5944066965504),(56136022066,1981355655168),(1225981154098,1320903770112),(28225624114,73383542784),(71397480754,220150628352),(8534640178,97844723712),(42104461618,220150628352),(144594473266,146767085568),(1377039792178,1981355655168),(48446249266,73383542784),(869823281458,880602513408)]
def On (b : ℕ) := ∃ x∈owners, ∃ k, b=x.1+x.2*k
abbrev P (t : ℕ) := 82+288*t
private theorem test : owners.all (fun x=>
    (HeavyLockOwnerCover.cells.covers x.1 x.2 || HeavyLockRawExtra.cells.covers x.1 x.2 ||
      apart x.1 x.2 2098 2304) && apart x.1 x.2 (P 1007) (288*1728))=true := by decide +kernel
theorem hits {b : ℕ} (addr : b%2304=2098) (on : On b) :
    HeavyLockOwnerCover.cells.hit b=true ∨ HeavyLockRawExtra.cells.hit b=true := by
  obtain ⟨x,mem,k,rfl⟩:=on
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp test x mem)).1 with good|off
  · exact (Bool.or_eq_true_iff.mp good).imp (fun yes=>certified_hit _ yes k) (fun yes=>certified_hit _ yes k)
  · have h : (x.1+x.2*k)%x.2=x.1%x.2 := by simp [Nat.add_mod]
    have j : (x.1+x.2*k)%2304=2098%2304 := addr
    rw [apart_sound h j] at off
    contradiction
theorem no1007 {b : ℕ} (on : On b) (t : ℕ) : b ≠ P (1007+1728*t) := by
  obtain ⟨x,mem,k,rfl⟩:=on
  intro eqn
  have no:=(Bool.and_eq_true_iff.mp (List.all_eq_true.mp test x mem)).2
  have h : (x.1+x.2*k)%x.2=x.1%x.2 := by simp [Nat.add_mod]
  have j : (x.1+x.2*k)%(288*1728)=P 1007%(288*1728) := by rw [eqn]; unfold P; omega
  rw [apart_sound h j] at no
  contradiction
private theorem img0 (n t : ℕ) (h : 657111435058+5283615080448*n=P (127+288*t)) :
    HeavyLockOwnerCover.cells.hit (P (226+512*t))=true := by
  apply residue_hit (a:=1539730) (m:=1769472) (by decide +kernel)
  unfold P at *
  omega
private theorem img1 (n t : ℕ) (h : 3010293761842+5283615080448*n=P (127+288*t)) :
    HeavyLockOwnerCover.cells.hit (P (226+512*t))=true := by
  apply residue_hit (a:=1539730) (m:=1769472) (by decide +kernel)
  unfold P at *
  omega
private theorem img2 (n t : ℕ) (h : 21966676786+24461180928*n=P (127+288*t)) :
    HeavyLockOwnerCover.cells.hit (P (226+512*t))=true := by
  apply residue_hit (a:=507538) (m:=2654208) (by decide +kernel)
  unfold P at *
  omega
def special : List (ℕ × ℕ) := [(657111435058,5283615080448),(3010293761842,5283615080448),(21966676786,24461180928)]
private theorem test127 : owners.all (fun x=>apart x.1 x.2 (P 127) (288*288) || decide (x∈special))=true := by decide +kernel
theorem image127 {b : ℕ} (on : On b) (t : ℕ) (eqn : b=P (127+288*t)) :
    HeavyLockOwnerCover.cells.hit (P (226+512*t))=true := by
  obtain ⟨x,mem,n,rfl⟩:=on
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp test127 x mem) with off|inside
  · have one : (x.1+x.2*n)%x.2=x.1%x.2 := by simp [Nat.add_mod]
    have two : (x.1+x.2*n)%(288*288)=P 127%(288*288) := by rw [eqn];unfold P; omega
    rw [apart_sound one two] at off
    contradiction
  · have h:=of_decide_eq_true inside
    simp only [special,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl
    · exact img0 n t eqn
    · exact img1 n t eqn
    · exact img2 n t eqn
abbrev Keep := Row314StratifiedPrice.Keep Row314LocalizedFootprints.LowDonors (fun _=>False)
theorem not_keep {b : ℕ} (addr : b%2304=2098) (on : On b) : ¬Keep b := by
  have c:=hits addr on
  rintro (base|⟨t,eqn,comp⟩|⟨t,eqn,_⟩)
  · rcases base with foot|low|bad
    · exact c.elim (fun h=>HeavyLockOwnerCover.noFoot h foot) (fun h=>HeavyLockRawExtra.noFoot h foot)
    · exact c.elim (fun h=>HeavyLockOwnerCover.noLow h low) (fun h=>HeavyLockRawExtra.noLow h low)
    · exact bad
  · exact HeavyLockOwnerCover.noFoot (image127 on t eqn) comp
  · exact no1007 on t eqn
def agrees (e : Entry) : Bool :=
  (header e.index).any (fun c=>decide (c.form.constant=e.base ∧ c.form.slope=e.stride)) &&
    decide ((e.base+e.stride*e.residue,e.stride*e.period)∈owners)
private theorem recorded (side : Bool) : (table side).all agrees=true := by cases side <;> decide +kernel
theorem physical {side : Bool} {i u : ℕ} {c : Row314EnvelopePaths.Claim}
    (hd : header i=some c) {ray : ℕ × ℕ} (mem : ray∈bad (table side) i)
    (res : u%ray.2=ray.1%ray.2) :
    On (value c.form u) := by
  cases eqn : (table side).get i with
  | none => simp [bad,eqn] at mem
  | some e =>
    have h:=HeavyLockRawGraphData.locate (table side) (recorded side) eqn
    obtain ⟨good,item⟩:=Bool.and_eq_true_iff.mp h.1
    rw [←h.2,hd] at good
    have shapes : c.form.constant=e.base ∧ c.form.slope=e.stride := of_decide_eq_true good
    simp only [bad,eqn,List.mem_singleton] at mem
    subst ray
    change u%e.period=e.residue%e.period at res
    have bound : e.residue < e.period := by
      have table_good : (table side).all (fun e=>decide (e.residue < e.period))=true := by cases side <;> decide +kernel
      exact of_decide_eq_true (HeavyLockRawGraphData.locate _ table_good eqn).1
    rw [Nat.mod_eq_of_lt bound] at res
    refine ⟨_,of_decide_eq_true item,u/e.period,?_⟩
    unfold value
    rw [shapes.1,shapes.2]
    have ue : u=e.residue+e.period*(u/e.period) := by rw [←res]; exact (Nat.mod_add_div ..).symm
    calc e.base+e.stride*u = e.base+e.stride*(e.residue+e.period*(u/e.period)) := congrArg (fun x=>e.base+e.stride*x) ue
         _ = _ := by ring
#print axioms physical
#print axioms not_keep
end CollatzConjecture.HeavyLockRawPhysical
