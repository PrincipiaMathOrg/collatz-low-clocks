import Collatz.Community.Ledger.RegistryChunkRange000
import Collatz.Community.Ledger.OriginalPhysicalNarrowSteps
import Collatz.Community.Ledger.WalletLastPivotPurchase
import Collatz.Community.Ledger.AffineMergeChecker

namespace CollatzConjecture.WalletReversibleOwner
open AffineMergeChecker (Aff)

inductive Move | step | double | prior deriving DecidableEq, Repr
def Move.next (m : Move) (f : Aff) : Aff := match m with
  | .step => f.step
  | .double => ⟨2*f.a,2*f.s⟩
  | .prior => ⟨(2*f.a-1)/3,2*f.s/3⟩

def linked (f g : Aff) : Bool :=
  decide ((f.s%2=0 ∧ f.step=g) ∨ (g.s%2=0 ∧ g.step=f))

def run (f : Aff) : List Move → Option Aff
  | [] => some f
  | m::ms => if linked f (m.next f) then run (m.next f) ms else none

theorem run_sound {P : ℕ→Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (t : ℕ)
    {f g : Aff} {path : List Move} (hit : run f path=some g) : P (f.eval t) ↔ P (g.eval t) :=by
  induction path generalizing f with
  | nil => have e : f=g :=Option.some.inj hit;rw [e]
  | cons m ms ih =>
    rw [run] at hit
    split at hit
    next ok =>
      have edge := of_decide_eq_true (show decide ((f.s%2=0 ∧ f.step=m.next f) ∨
        ((m.next f).s%2=0 ∧ (m.next f).step=f))=true from ok)
      apply Iff.trans _ (ih hit)
      rcases edge with ⟨ev,eq⟩|⟨ev,eq⟩
      · simpa only [Aff.eval_step f ev t,eq] using inv (f.eval t)
      · simpa only [Aff.eval_step (m.next f) ev t,eq] using (inv ((m.next f).eval t)).symm
    next => contradiction

structure Row where
  node : ℕ
  owner : Aff
  terminal : Aff
  factor : ℕ
  lo : List Move
  hi : List Move
deriving Repr

def small (f c : Aff) (k : ℕ) : Bool :=
  decide (0<f.a ∧ f.a<k*c.a ∧ f.s≤k*c.s)

def check (r : Row) : Bool :=
  match run r.owner r.lo, run r.owner.nine r.hi with
  | some l,some u => decide (0<r.owner.a) && small l r.terminal 1 && small u r.terminal r.factor
  | _,_ => false

private theorem bound {f c : Aff} {k : ℕ} (h : small f c k=true) (t : ℕ) :
    0<f.eval t ∧ f.eval t<k*c.eval t :=by
  obtain ⟨p,a,s⟩:=of_decide_eq_true h
  have v:=Nat.mul_le_mul_right t s
  simp only [Aff.eval,Nat.mul_add,←Nat.mul_assoc] at *
  omega

theorem representatives {r : Row} (ok : check r=true) (t : ℕ) :
    ∃ l u, 0<l ∧ l<r.terminal.eval t ∧ 0<u ∧ u<r.factor*r.terminal.eval t ∧
      ∀ P : ℕ→Prop, (∀ x,P x ↔ P (shortcutStep x)) →
        (P (r.owner.eval t) ↔ P l) ∧ (P (9*r.owner.eval t-1) ↔ P u) :=by
  cases low : run r.owner r.lo with
  | none => simp [check,low] at ok
  | some l =>
    cases high : run r.owner.nine r.hi with
    | none => simp [check,low,high] at ok
    | some u =>
      simp only [check,low,high,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨pos,below⟩,above⟩:=ok
      obtain ⟨lp,lt⟩:=bound below t
      obtain ⟨up,ut⟩:=bound above t
      refine ⟨l.eval t,u.eval t,lp,by simpa only [one_mul] using lt,up,ut,?_⟩
      intro P inv
      rw [←Aff.eval_nine r.owner pos t]
      exact ⟨run_sound inv t low,run_sound inv t high⟩

#print axioms run_sound
#print axioms representatives
end CollatzConjecture.WalletReversibleOwner

namespace CollatzConjecture.WalletReversibleOwnerTable
open WalletReversibleOwner (Row check representatives)

def selected : List Row := [
  ⟨3246,⟨2490418,11943936⟩,⟨3151954,15116544⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4273,⟨1502002,2239488⟩,⟨1582354,2359296⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨196,⟨942130,1119744⟩,⟨992530,1179648⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨15922,124416⟩,⟨28306,221184⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨1156402,2239488⟩,⟨256978,497664⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨1156402,2239488⟩,⟨456850,884736⟩,6,[.step,.prior],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨215,⟨98866,1492992⟩,⟨175762,2654208⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨2008,⟨347698,746496⟩,⟨618130,1327104⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1988,⟨223282,248832⟩,⟨396946,442368⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨57394,248832⟩,⟨102034,442368⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨97,⟨181810,248832⟩,⟨323218,442368⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨398,⟨11317042,80621568⟩,⟨2514898,17915904⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨409,⟨132249394,161243136⟩,⟨29388754,35831808⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3993,⟨21051442,80621568⟩,⟨35524306,136048896⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨12701746,26873856⟩,⟨17841682,37748736⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4020,⟨26138674,26873856⟩,⟨36716050,37748736⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨2951,⟨11022130,26873856⟩,⟨15482386,37748736⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1872,⟨98244658,241864704⟩,⟨184000978,452984832⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1015,⟨30023218,35831808⟩,⟨31629394,37748736⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1600,⟨28239922,80621568⟩,⟨52890130,150994944⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1638,⟨68550706,80621568⟩,⟨128387602,150994944⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1106,⟨2287666,8957952⟩,⟨2711314,10616832⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1106,⟨5273650,8957952⟩,⟨6250258,10616832⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1106,⟨7264306,8957952⟩,⟨8609554,10616832⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4289,⟨18586162,322486272⟩,⟨22028050,382205952⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3307,⟨102193714,322486272⟩,⟨121118482,382205952⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3340,⟨25788466,161243136⟩,⟨48298834,301989888⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1924,⟨106410034,161243136⟩,⟨199293778,301989888⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨886,⟨2895922,13436928⟩,⟨4067794,18874368⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3922,⟨19692082,26873856⟩,⟨27660754,37748736⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3183,⟨7651378,107495424⟩,⟨4030354,56623104⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3183,⟨43483186,107495424⟩,⟨22904722,56623104⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3183,⟨79314994,107495424⟩,⟨41779090,56623104⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3185,⟨34525234,53747712⟩,⟨18186130,28311552⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4864,⟨33529906,35831808⟩,⟨37721170,40310784⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩]
theorem selected_checked : selected.all check=true :=by decide_cbv
theorem selected_summary : selected.length=35 ∧ (selected.filter (fun r=>r.factor==1)).length=21 :=by decide_cbv

def active : List Row := [
  ⟨3246,⟨71869153330,391378894848⟩,⟨90959397202,495338913792⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4273,⟨2293400696626,2348273369088⟩,⟨2416092914962,2473901162496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4273,⟨1177233202,9172942848⟩,⟨1240212754,9663676416⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨4273,⟨128075581234,587068342272⟩,⟨134927361298,618475290624⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior]⟩,
  ⟨4273,⟨80141580082,293534171136⟩,⟨84428989714,309237645312⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4273,⟨6628146994,36691771392⟩,⟨6982739218,38654705664⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨4273,⟨5918383943073586,9618527719784448⟩,⟨6235005306283282,10133099161583616⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4273,⟨1084175714098,1174136684544⟩,⟨1142176883986,1236950581248⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4273,⟨147984629554,587068342272⟩,⟨155901502738,618475290624⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4273,⟨123632437042,146767085568⟩,⟨130246518034,154618822656⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior]⟩,
  ⟨4273,⟨612882226,4586471424⟩,⟨645670162,4831838208⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩,
  ⟨4273,⟨1741584178,4586471424⟩,⟨1834755346,4831838208⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨196,⟨538911334450,1174136684544⟩,⟨567741981970,1236950581248⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨196,⟨16116297778,18345885696⟩,⟨16978486546,19327352832⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior]⟩,
  ⟨196,⟨7404794111026,9393093476352⟩,⟨7800935359762,9895604649984⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩,
  ⟨196,⟨780283954,4586471424⟩,⟨822027538,4831838208⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior]⟩,
  ⟨196,⟨607965946930,2348273369088⟩,⟨640490874130,2473901162496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩,
  ⟨196,⟨36092530738,293534171136⟩,⟨38023406866,309237645312⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior]⟩,
  ⟨196,⟨104262545458,587068342272⟩,⟨109840377106,618475290624⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior]⟩,
  ⟨196,⟨6401398834,9172942848⟩,⟨6743860498,9663676416⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨196,⟨74358662194,587068342272⟩,⟨78336697618,618475290624⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩,
  ⟨196,⟨92626165810,293534171136⟩,⟨97581475090,309237645312⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩,
  ⟨196,⟨2085905458,4586471424⟩,⟨2197497106,4831838208⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩,
  ⟨196,⟨840131428402,1174136684544⟩,⟨885076731154,1236950581248⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior]⟩,
  ⟨196,⟨174940786738,293534171136⟩,⟨184299758866,309237645312⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨196,⟨552791681074,587068342272⟩,⟨582364898578,618475290624⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨87,⟨44183602,509607936⟩,⟨78548626,905969664⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨1620783154,2038431744⟩,⟨2881392274,3623878656⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨16457639986,65229815808⟩,⟨29258026642,115964116992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨59611186,1019215872⟩,⟨105975442,1811939328⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨29985640498,32614907904⟩,⟨53307805330,57982058496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨2577293362,130459631616⟩,⟨4581854866,231928233984⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨24537215026,65229815808⟩,⟨43621715602,115964116992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨657305650,859963392⟩,⟨1168543378,1528823808⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨370651186,859963392⟩,⟨658935442,1528823808⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨42878124082,130459631616⟩,⟨76227776146,231928233984⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨2160574804018,2641807540224⟩,⟨3841021873810,4696546738176⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨87,⟨21597016114,32614907904⟩,⟨38394695314,57982058496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨13523184946,36691771392⟩,⟨3005152210,8153726976⟩,1,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨239492003122,587068342272⟩,⟨53220445138,130459631616⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior]⟩,
  ⟨1958,⟨39068738237746,75144747810816⟩,⟨8681941830610,16698832846848⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨34003636719922,37572373905408⟩,⟨7556363715538,8349416423424⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
  ⟨1958,⟨807372082,1146617856⟩,⟨179416018,254803968⟩,1,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨27737215282,36691771392⟩,⟨6163825618,8153726976⟩,1,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨139530216754,146767085568⟩,⟨31006714834,32614907904⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨159452702002,587068342272⟩,⟨35433933778,130459631616⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
  ⟨1958,⟨2029971617074,2348273369088⟩,⟨451104803794,521838526464⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior,.prior,.prior,.prior,.prior,.prior]⟩,
  ⟨1958,⟨7026430258,18345885696⟩,⟨1561428946,4076863488⟩,1,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨3067015474,4586471424⟩,⟨681558994,1019215872⟩,1,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨1958,⟨1174442411314,2348273369088⟩,⟨260987202514,521838526464⟩,1,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior]⟩,
  ⟨1958,⟨1277664562,18345885696⟩,⟨283925458,4076863488⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨29725880626,36691771392⟩,⟨6605751250,8153726976⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
  ⟨1958,⟨877907326258,1174136684544⟩,⟨195090516946,260919263232⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior,.prior]⟩,
  ⟨1958,⟨39068738237746,75144747810816⟩,⟨15434563254418,29686813949952⟩,6,[.step,.prior],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨139530216754,146767085568⟩,⟨55123048594,57982058496⟩,6,[.step,.prior],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨1277664562,18345885696⟩,⟨504756370,7247757312⟩,6,[.step,.prior],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1958,⟨877907326258,1174136684544⟩,⟨346827585682,463856467968⟩,1,[.step,.prior],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior]⟩,
  ⟨1988,⟨89550381106,130459631616⟩,⟨159200677522,231928233984⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1988,⟨941305906,2038431744⟩,⟨1673432722,3623878656⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1988,⟨38200911922,65229815808⟩,⟨67912732306,115964116992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1988,⟨399349810,1019215872⟩,⟨709955218,1811939328⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1988,⟨129851211826,130459631616⟩,⟨230846598802,231928233984⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1988,⟨19114004530,32614907904⟩,⟨33980452498,57982058496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1988,⟨46280486962,65229815808⟩,⟨82276421266,115964116992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1988,⟨10725380146,32614907904⟩,⟨19067342482,57982058496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1988,⟨383922226,509607936⟩,⟨682528402,905969664⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨59944183858,65229815808⟩,⟨106567437970,115964116992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨8242368562,32614907904⟩,⟨14653099666,57982058496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨739088434,1019215872⟩,⟨1313934994,1811939328⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨46063837234,130459631616⟩,⟨81891266194,231928233984⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨214052914,509607936⟩,⟨380538514,905969664⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨16594912306,29386561536⟩,⟨29502066322,52242776064⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨86364667954,130459631616⟩,⟨153537187474,231928233984⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨2793943090,65229815808⟩,⟨4967009938,115964116992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨32468652082,32614907904⟩,⟨57722048146,57982058496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1951,⟨261828658,2038431744⟩,⟨465473170,3623878656⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨398,⟨562881981726514,676302730297344⟩,⟨125084884828114,150289495621632⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
  ⟨398,⟨4725402660658,10567230160896⟩,⟨1050089480146,2348273369088⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
  ⟨398,⟨81805668286258,338151365148672⟩,⟨18179037396946,75144747810816⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
  ⟨398,⟨39167615567019826,86566749478060032⟩,⟨8703914570448850,19237055439568896⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨398,⟨176975658802,5283615080448⟩,⟨39327924178,1174136684544⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨398,⟨1843745955634,2641807540224⟩,⟨409721323474,587068342272⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨398,⟨172783337266,330225942528⟩,⟨38396297170,73383542784⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨398,⟨567184047922,660451885056⟩,⟨126040899538,146767085568⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨398,⟨672314572594,2641807540224⟩,⟨149403238354,587068342272⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨398,⟨7942122602290,10567230160896⟩,⟨1764916133842,2348273369088⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨398,⟨12104552242,20639121408⟩,⟨2689900498,4586471424⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
  ⟨398,⟨227283517234,21134460321792⟩,⟨50507448274,4696546738176⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
  ⟨398,⟨13386013359922,42268920643584⟩,⟨2974669635538,9393093476352⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
  ⟨409,⟨12386727730,41278242816⟩,⟨2752606162,9172942848⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩,
  ⟨409,⟨109132609330,2641807540224⟩,⟨24251690962,587068342272⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩,
  ⟨409,⟨11258025778,41278242816⟩,⟨2501783506,9172942848⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩,
  ⟨409,⟨11464519218994,42268920643584⟩,⟨2547670937554,9393093476352⟩,1,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨409,⟨560452146994,2641807540224⟩,⟨124544921554,587068342272⟩,1,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨409,⟨14063758571314,21134460321792⟩,⟨3125279682514,4696546738176⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩,
  ⟨409,⟨33773797029682,42268920643584⟩,⟨7505288228818,9393093476352⟩,6,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3993,⟨1649618954290,5283615080448⟩,⟨2783731985362,8916100448256⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3993,⟨20821415986,82556485632⟩,⟨35136139474,139314069504⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3993,⟨82013186098,82556485632⟩,⟨138397251538,139314069504⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨59242680370,440301256704⟩,⟨83216055826,618475290624⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨216078503986,880602513408⟩,⟨303517679122,1236950581248⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨1893871666,13759414272⟩,⟨2660253202,19327352832⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨266225119282,880602513408⟩,⟨373956820498,1236950581248⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨551732965426,880602513408⟩,⟨774999391762,1236950581248⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨61392588850,880602513408⟩,⟨86235954706,1236950581248⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨1012431478834,3522410053632⟩,⟨1422125973010,4947802324992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨2162766884914,3522410053632⟩,⟨3037960617490,4947802324992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨12643414066,55037657088⟩,⟨17759747602,77309411328⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨859680481330,880602513408⟩,⟨1207562157586,1236950581248⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4019,⟨139514888242,3522410053632⟩,⟨195971530258,4947802324992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4020,⟨2928515122,27518828544⟩,⟨4113579538,38654705664⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨4020,⟨1026311825458,1761205026816⟩,⟨1441623195154,2473901162496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨2951,⟨34436431666,1761205026816⟩,⟨48371613202,2473901162496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1872,⟨180045584434,247669456896⟩,⟨337204715986,463856467968⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1015,⟨717167828530,2348273369088⟩,⟨755534831698,2473901162496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1600,⟨27842680882,82556485632⟩,⟨52146145810,154618822656⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1638,⟨1501967740978,2641807540224⟩,⟨2813013199378,4947802324992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1638,⟨37557579826,165112971264⟩,⟨70341036562,309237645312⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1638,⟨6651186667570,10567230160896⟩,⟨12456909277714,19791209299968⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1638,⟨26270560306,2641807540224⟩,⟨49201744402,4947802324992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1638,⟨414382788658,1320903770112⟩,⟨776091404818,2473901162496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1638,⟨2255860023346,10567230160896⟩,⟨4224966920722,19791209299968⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1638,⟨2177737723954,2641807540224⟩,⟨4078652819986,4947802324992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1638,⟨1451821125682,2641807540224⟩,⟨2719094344210,4947802324992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1638,⟨13048623154,41278242816⟩,⟨24438573586,77309411328⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1106,⟨5457680434,9172942848⟩,⟨6468362002,10871635968⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1106,⟨579366791218,587068342272⟩,⟨686656937746,695784701952⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨1106,⟨187987896370,587068342272⟩,⟨222800469778,695784701952⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨1106,⟨8485299894322,15850845241344⟩,⟨10056651726610,18786186952704⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1106,⟨8515328050,9172942848⟩,⟨10092240658,10871635968⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1106,⟨7496112178,9172942848⟩,⟨8884281106,10871635968⟩,6,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1106,⟨122758080562,587068342272⟩,⟨145491058450,695784701952⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨3340,⟨8005747490866,10567230160896⟩,⟨14993846238034,19791209299968⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1924,⟨812126842930,5283615080448⟩,⟨1521020369746,9895604649984⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1924,⟨8491053106,165112971264⟩,⟨15902767954,309237645312⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1924,⟨2202570802,2641807540224⟩,⟨4125162322,4947802324992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1924,⟨622021185586,660451885056⟩,⟨1164974291794,1236950581248⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1924,⟨1918093512754,2641807540224⟩,⟨3592369011538,4947802324992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨1924,⟨25260339250,41278242816⟩,⟨47309716306,77309411328⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨886,⟨1130196346930,1761205026816⟩,⟨1587546034642,2473901162496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨886,⟨6452621362,55037657088⟩,⟨9063764434,77309411328⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨886,⟨9462493234,13759414272⟩,⟨13291622866,19327352832⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨886,⟨24256550962,27518828544⟩,⟨34072302034,38654705664⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨886,⟨319963025458,880602513408⟩,⟨449440518610,1236950581248⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨886,⟨2004604436530,3522410053632⟩,⟨2815795532242,4947802324992⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨886,⟨94598869042,1761205026816⟩,⟨132879618514,2473901162496⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨886,⟨124643840050,220150628352⟩,⟨175082705362,309237645312⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨886,⟨165277110322,880602513408⟩,⟨232158794194,1236950581248⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3183,⟨26666516530,55037657088⟩,⟨14046560146,28991029248⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3183,⟨32901251122,440301256704⟩,⟨17330700178,231928233984⟩,1,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3183,⟨120187535410,3522410053632⟩,⟨63308660626,1855425871872⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3183,⟨8320630834,55037657088⟩,⟨4382883730,28991029248⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3183,⟨2468460904498,3522410053632⟩,⟨1300259241874,1855425871872⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3183,⟨179668336690,440301256704⟩,⟨94640111506,231928233984⟩,1,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3183,⟨1294324219954,3522410053632⟩,⟨681783951250,1855425871872⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3183,⟨326435422258,440301256704⟩,⟨171949522834,231928233984⟩,1,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3183,⟨45012402226,55037657088⟩,⟨23710236562,28991029248⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3185,⟨42065236018,880602513408⟩,⟨22157819794,463856467968⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3185,⟨1732592021554,1761205026816⟩,⟨912641064850,927712935936⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3185,⟨3288534536242,3522410053632⟩,⟨1732232183698,1855425871872⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3185,⟨2102161289266,3522410053632⟩,⟨1107311296402,1855425871872⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨3185,⟨1431965746,220150628352⟩,⟨754286482,115964116992⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.prior]⟩,
  ⟨3185,⟨79204905010,440301256704⟩,⟨41721102226,231928233984⟩,1,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.double,.double,.prior,.prior,.prior,.double,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior]⟩,
  ⟨3185,⟨196751151154,880602513408⟩,⟨103638466450,463856467968⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3185,⟨3055215718450,3522410053632⟩,⟨1609331736466,1855425871872⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3185,⟨48353718322,55037657088⟩,⟨25470271378,28991029248⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3185,⟨237545664562,440301256704⟩,⟨125126934418,231928233984⟩,1,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior]⟩,
  ⟨3185,⟨381965766706,880602513408⟩,⟨201200074642,463856467968⟩,1,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.prior]⟩,
  ⟨3185,⟨10085347378,13759414272⟩,⟨5312446354,7247757312⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior,.prior,.prior,.prior,.prior,.prior,.double,.prior,.prior]⟩,
  ⟨3185,⟨22774176297010,28179280429056⟩,⟨11996273934226,14843406974976⟩,6,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
  ⟨4864,⟨285899694130,293534171136⟩,⟨321637155922,330225942528⟩,1,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.prior]⟩]
theorem active_checked : active.all check=true :=by decide_cbv
theorem active_summary : active.length=171 ∧ (active.filter (fun r=>r.factor==1)).length=115 :=by decide_cbv

theorem actual {r : Row} (member : r∈selected ∨ r∈active) (t : ℕ) :
    ∃ l u, 0<l ∧ l<r.terminal.eval t ∧ 0<u ∧ u<r.factor*r.terminal.eval t ∧
      ∀ P : ℕ→Prop, (∀ x,P x ↔ P (shortcutStep x)) →
        (P (r.owner.eval t) ↔ P l) ∧ (P (9*r.owner.eval t-1) ↔ P u) :=by
  apply representatives _ t
  rcases member with m|m
  · exact List.all_eq_true.mp selected_checked _ m
  · exact List.all_eq_true.mp active_checked _ m

#print axioms selected_checked
#print axioms active_checked
#print axioms actual
end CollatzConjecture.WalletReversibleOwnerTable
