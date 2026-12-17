import Collatz.Community.Ledger.WalletReversibleOwnerAudit
import Collatz.Community.Ledger.OriginalPhysicalComponents
namespace CollatzConjecture.WalletMixedOwnerReceipts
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
  e.donor.a<e.owner.a ∧ e.donor.s≤e.owner.s ∧
  e.donor.a%301989888=571723570%301989888 ∧ e.donor.s%301989888=0 ∧
  e.donor.a%9437184≠6010930 ∧ e.donor.s%9437184=0 ∧
  e.donor.a%2304=2098 ∧ e.donor.s%2304=0 ∧
  0<e.l.a ∧ e.l.a<e.gate.a ∧ e.l.s≤e.gate.s ∧
  0<e.u.a ∧ e.u.a<e.gate.a ∧ e.u.s≤e.gate.s ∧
  run e.owner e.lower=some e.l ∧ run e.owner.nine e.middle=some (transfer e) ∧
  run (companion e) e.other=some e.u)
def cases : List Case := [
⟨true,⟨6607718025449043250,59096234310355648512⟩,⟨1468381783433120722,13132496513412366336⟩,⟨3178871359171448626,28430288029929701376⟩,⟨1393815520993157561,12465611924840644608⟩,⟨1272984313203361477,11384956040305711104⟩,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
⟨true,⟨19307686487662572850,118192468620711297024⟩,⟨4290596997258349522,26264993026824732672⟩,⟨13932945841008660274,85290864089789104128⟩,⟨4072715118491323961,24931223849681289216⟩,⟨4184603469674277652,25616151090687849984⟩,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
⟨true,⟨73934903066816818,3693514644397228032⟩,⟨16429978459292626,820781032088272896⟩,⟨21077892147695410,1052973630738137088⟩,⟨15595643615656673,779100745302540288⟩,⟨8440676903139013,421665038529841152⟩,[.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step]⟩,
⟨false,⟨4696075663253418034,22161087866383368192⟩,⟨2473653024265174930,11673330234144325632⟩,⟨669395456284151602,3158920892214411264⟩,⟨2348037831626709017,11080543933191684096⟩,⟨669395456284151602,3158920892214411264⟩,[.step],[.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.step,.prior,.double,.prior],[]⟩]

theorem checked : cases.all test=true :=by decide_cbv
private theorem join {a b : Aff} {ms : List Move} (hit : run a ms=some b) (t : ℕ) :
    OrbitJoin (a.eval t) (b.eval t) :=by
  apply OriginalPhysicalComponents.rep_iff.mp
  have inv (x : ℕ) : (rep (a.eval t)=rep x) ↔ (rep (a.eval t)=rep (shortcutStep x)) :=by
    rw [←OriginalPhysicalComponents.step x]
  exact (run_sound inv t hit).mp rfl

theorem facts {e : Case} (mem : e∈cases) (t : ℕ) :
    let o:=e.owner.eval t; let b:=e.gate.eval t; let d:=e.donor.eval t
    0<d ∧ d<o ∧ d%2304=2098 ∧ d%9437184≠6010930 ∧ d%301989888=571723570%301989888 ∧
    ∃ l u, 0<l ∧ l<b ∧ 0<u ∧ u<b ∧ OrbitJoin o l ∧
      (if e.crossed then OrbitJoin (9*o-1) d ∧ OrbitJoin (9*d-1) u
       else OrbitJoin (9*o-1) (9*d-1) ∧ OrbitJoin d u) :=by
  have good:=of_decide_eq_true (List.all_eq_true.mp checked _ mem)
  rcases good with ⟨dp,op,dm,ds,df,dfs,nr,nrs,h,hds,lp,lm,ls,up,um,us,lo,mid,oth⟩
  have order (f g : Aff) (aa : f.a<g.a) (ss : f.s≤g.s) : f.eval t<g.eval t :=Nat.add_lt_add_of_lt_of_le aa (Nat.mul_le_mul_right t ss)
  have pos (f : Aff) (aa : 0<f.a) : 0<f.eval t :=aa.trans_le (Nat.le_add_right ..)
  have modfix (f : Aff) (m : ℕ) (zero : f.s%m=0) : f.eval t%m=f.a%m :=by
    simp only [Aff.eval,Nat.add_mod,Nat.mul_mod,zero,Nat.zero_mul,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  refine ⟨pos _ dp,order _ _ dm ds,(modfix _ _ hds).trans h,?_,(modfix _ _ dfs).trans df,
    e.l.eval t,e.u.eval t,pos _ lp,order _ _ lm ls,pos _ up,order _ _ um us,join lo t,?_⟩
  · rwa [modfix _ _ nrs]
  · have m:=join mid t;have n:=join oth t
    cases eq : e.crossed <;>
      simp only [transfer,companion,eq,Bool.false_eq_true,ite_false,ite_true,Aff.eval_nine e.owner op,
        Aff.eval_nine e.donor dp] at m n ⊢ <;> exact ⟨m,n⟩
#print axioms facts
end CollatzConjecture.WalletMixedOwnerReceipts
