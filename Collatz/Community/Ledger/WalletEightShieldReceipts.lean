import Collatz.Community.Ledger.WalletReversibleOwnerAudit
import Collatz.Community.Ledger.OriginalPhysicalComponents
namespace CollatzConjecture.WalletEightShieldReceipts
open AffineMergeChecker (Aff)
open WalletReversibleOwner (Move run run_sound)
open OriginalPhysicalComponents (rep)
private abbrev OrbitJoin := OriginalPhysicalComponents.Joined
structure Case where
  crossed : Bool
  owner : Aff
  gate : Aff
  donor : Aff
  l : Aff
  u : Aff
  lower : List Move
  middle : List Move
  other : List Move
def transfer (e : Case) : Aff := if e.crossed then e.donor else e.donor.nine
def companion (e : Case) : Aff := if e.crossed then e.donor.nine else e.donor
def test (e : Case) : Bool := decide (
  0<e.donor.a ∧ 0<e.owner.a ∧
  e.donor.a<7*e.owner.a ∧ e.donor.s≤7*e.owner.s ∧
  5086988434≤e.donor.a ∧ e.donor.a%4831838208=5086988434%4831838208 ∧ e.donor.s%4831838208=0 ∧
  e.owner.a%9437184≠6010930 ∧ e.owner.s%9437184=0 ∧
  e.owner.a%2304=2098 ∧ e.owner.s%2304=0 ∧
  0<e.l.a ∧ e.l.a<e.gate.a ∧ e.l.s≤e.gate.s ∧
  0<e.u.a ∧ e.u.a<e.gate.a ∧ e.u.s≤e.gate.s ∧
  run e.owner e.lower=some e.l ∧ run e.owner.nine e.middle=some (transfer e) ∧
  run (companion e) e.other=some e.u)
def cases : List Case := [
⟨true,⟨150929461553764402,307792887033102336⟩,⟨159003877192443154,324259173170675712⟩,⟨917931792956475538,1871953121312243712⟩,⟨150929461553764402,307792887033102336⟩,⟨122529103466541260,249875578388054016⟩,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.double],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
⟨true,⟨285978649502275485490,709154811724267782144⟩,⟨63550811000505663442,157589958160948396032⟩,⟨550319692660029606034,1364653825436625666048⟩,⟨60323621379386235221,149587343098087735296⟩,⟨36729405757064353894,91079648322445688832⟩,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
⟨true,⟨62659021670700850,173133498956120064⟩,⟨13924227037933522,38474110879137792⟩,⟨225827183266187410,623984373770747904⟩,⟨13217137383663461,36520347436056576⟩,⟨7536072537279539,20822964865671168⟩,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.double],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
⟨true,⟨72397943051491378,307792887033102336⟩,⟨85804969542508306,364791569817010176⟩,⟨440314124144298130,1871953121312243712⟩,⟨72397943051491378,307792887033102336⟩,⟨58774840667943116,249875578388054016⟩,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.double],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
⟨true,⟨7073718951299489074,9849372385059274752⟩,⟨2794555635081279634,3891110078048108544⟩,⟨12099759027520882834,16847578091810193408⟩,⟨2357906317099829691,3283124128353091584⟩,⟨1615122863353770188,2248880205492486144⟩,[.step,.prior],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
⟨true,⟨12678468769391231026,14774058577588912128⟩,⟨6678370380584681362,7782220156096217088⟩,⟨4819291678386243730,5615859363936731136⟩,⟨6339234384695615513,7387029288794456064⟩,⟨3430921517132394218,3998009254208864256⟩,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
⟨false,⟨92271889949377409074,118192468620711297024⟩,⟨48604123100906618770,62257761248769736704⟩,⟨13152765905835739282,16847578091810193408⟩,⟨46135944974688704537,59096234310355648512⟩,⟨13152765905835739282,16847578091810193408⟩,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior],[]⟩,
⟨true,⟨10172734607185714,19237055439568896⟩,⟨10716954977117458,20266198323167232⟩,⟨36663196155988114,69331597085638656⟩,⟨10172734607185714,19237055439568896⟩,⟨9787891844866456,18509302102818816⟩,[],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior,.double],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩]
theorem checked : cases.all test=true :=by decide_cbv
private theorem join {a b : Aff} {ms : List Move} (hit : run a ms=some b) (t : ℕ) :
    OrbitJoin (a.eval t) (b.eval t) :=by
  apply OriginalPhysicalComponents.rep_iff.mp
  have inv (x : ℕ) : (rep (a.eval t)=rep x) ↔ (rep (a.eval t)=rep (shortcutStep x)) :=by
    rw [←OriginalPhysicalComponents.step x]
  exact (run_sound inv t hit).mp rfl

theorem facts {e : Case} (mem : e∈cases) (t : ℕ) :
    let o:=e.owner.eval t; let b:=e.gate.eval t; let d:=e.donor.eval t
    0<d ∧ d<7*o ∧ (∃ j,d=5086988434+4831838208*j) ∧ o%9437184≠6010930 ∧ o%2304=2098 ∧
    ∃ l u, 0<l ∧ l<b ∧ 0<u ∧ u<b ∧ OrbitJoin o l ∧
      (if e.crossed then OrbitJoin (9*o-1) d ∧ OrbitJoin (9*d-1) u
       else OrbitJoin (9*o-1) (9*d-1) ∧ OrbitJoin d u) :=by
  have good:=of_decide_eq_true (List.all_eq_true.mp checked _ mem)
  rcases good with ⟨dp,op,dm,ds,minimum,df,dfs,nr,nrs,h,hds,lp,lm,ls,up,um,us,lo,mid,oth⟩
  have order (f g : Aff) (aa : f.a<g.a) (ss : f.s≤g.s) : f.eval t<g.eval t :=Nat.add_lt_add_of_lt_of_le aa (Nat.mul_le_mul_right t ss)
  have pos (f : Aff) (aa : 0<f.a) : 0<f.eval t :=aa.trans_le (Nat.le_add_right ..)
  have modfix (f : Aff) (m : ℕ) (zero : f.s%m=0) : f.eval t%m=f.a%m :=by
    simp only [Aff.eval,Nat.add_mod,Nat.mul_mod,zero,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  have scaled:=Nat.mul_le_mul_right t ds
  have fit : e.donor.eval t<7*e.owner.eval t :=by simp only [Aff.eval,Nat.mul_add,←Nat.mul_assoc];omega
  have dd:=(modfix _ _ dfs).trans df
  have dmin:=minimum.trans (Nat.le_add_right e.donor.a (e.donor.s*t))
  refine ⟨pos _ dp,fit,⟨(e.donor.eval t-5086988434)/4831838208,by change e.donor.eval t≥5086988434 at dmin;omega⟩,?_,(modfix _ _ hds).trans h,
    e.l.eval t,e.u.eval t,pos _ lp,order _ _ lm ls,pos _ up,order _ _ um us,join lo t,?_⟩
  · rwa [modfix _ _ nrs]
  · have m:=join mid t;have n:=join oth t
    cases eq : e.crossed <;>
      simp only [transfer,companion,eq,Bool.false_eq_true,ite_false,ite_true,Aff.eval_nine e.owner op,
        Aff.eval_nine e.donor dp] at m n ⊢ <;> exact ⟨m,n⟩
#print axioms facts
end CollatzConjecture.WalletEightShieldReceipts
