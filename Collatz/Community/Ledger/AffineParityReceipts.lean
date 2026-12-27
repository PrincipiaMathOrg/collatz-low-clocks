import Collatz.Community.Ledger.AffineParity
import Collatz.Community.Ledger.Row314D7Full
import Collatz.Community.Ledger.Row314DemandedFloorChains
namespace CollatzConjecture.AffineParity
open private supports_iff_path from Collatz.Community.Ledger.AffineParity
open AffineHelperChain (Chain Hop)
open ThreeHeightSixGateCertificates (Form value)

open Row314D7Full (b)
open private c c_ready c_cheap from Collatz.Community.Ledger.Row314D7Full
set_option maxHeartbeats 15000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 2048

/-- Row 7 on t=12+16u, retaining both E7 occurrences from the inlined
Interior proof. The central equality at E7 clock 4 is the raw contact
with D7 at clock 8. No price premise is used for either occurrence. -/
def expanded : Chain :=
  ⟨⟨238775698,301989888⟩,19,
    [⟨c 0,false,28,33⟩,⟨c 1,true,25,22⟩,⟨c 2,true,28,19⟩,
     ⟨c 3,true,17,27⟩,⟨c 4,true,32,31⟩,
     ⟨⟨1770706,2239488⟩,true,6,4⟩,⟨⟨1770706,2239488⟩,false,4,5⟩],20⟩

theorem expanded_valid : expanded.Valid := by decide +kernel

theorem row_seven (F : ℕ → Prop) (L u : ℕ) :
    let W := Row314MiddleRaise.weight F L
    Path W (W (b u)) (b u) (9*b u-1) := by
  let W := Row314MiddleRaise.weight F L
  have budget (i : Fin 5) :
      Path W (W (b u)) (value (c i) u) (9*value (c i) u-1) := by
    apply (supports_iff_path _ _ _).mp
    intro P _ below
    exact below _ (c_ready i u).1 (c_ready i u).2 (c_cheap F L i u)
  change Path W (W (b u)) (value expanded.caller u) (9*value expanded.caller u-1)
  apply pay expanded_valid
  intro x odd
  by_cases found : ∃ i : Fin 5, value (c i) u=x
  · obtain ⟨i,rfl⟩ := found
    exact budget i
  have absent (i : Fin 5) : value (c i) u ≠ x := fun eq => found ⟨i,eq⟩
  have eq : values expanded.hops u =
      [value (c 0) u,value (c 1) u,value (c 2) u,value (c 3) u,value (c 4) u,
       1770706+2239488*u,1770706+2239488*u] := rfl
  rw [eq,Nat.odd_iff] at odd
  by_cases e : 1770706+2239488*u=x <;>
    simp [List.count_cons,absent,e] at odd

/-- The last two forms on the real Ray188 chart have different slopes.
At z=0 their values coincide. The equivalence holds at every budget,
even when that common comparison is unavailable. -/
theorem ray188 (W : ℕ → ℕ) (k : ℕ) :
    Path W k 94029890459040179506 (9*94029890459040179506-1) ↔
      Path W k 810292663090 (9*810292663090-1) := by
  let C := Row314DemandedFloorChains.Ray188.chain
  have valid : C.Valid  := by unfold C; decide +kernel
  have eq : values C.hops 0=[810292663090,5317453992754,5317453992754]  := by unfold C; decide +kernel
  have a : value C.caller 0=94029890459040179506 := by unfold C; decide +kernel
  rw [←a]
  apply survivor valid 0
  · rw [eq]; decide
  intro x ne o
  rw [eq,Nat.odd_iff] at o
  by_cases e : 5317453992754=x <;>
    simp [List.count_cons,Ne.symm ne,e] at o

#print axioms row_seven
#print axioms ray188

open Row314Cell28FloorCover (Ready)
open Row314DemandedFloorChains (Ticket donor)
open private live from Collatz.Community.Ledger.Row314Cell28FloorCover
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxHeartbeats 60000000

/-- Original zero-based indices 174 through 190 of Mali's 191 literal
chains in n-46005d0a2c. Their paired values only coincide at the centre. -/
def sample : Fin 17 → Chain := ![
⟨⟨97134488697771251506, 2^633*3^8⟩, 297, [⟨⟨810292663090, 2^639*3^4⟩, true, 303, 195⟩, ⟨⟨5317453992754, 2^552*3^59⟩, false, 108, 265⟩, ⟨⟨5317453992754, 2^387*3^163⟩, false, 100, 387⟩], 633⟩,
⟨⟨93595169031733882162, 2^698*3^8⟩, 698, [⟨⟨566813315890, 2^452*3^163⟩, true, 452, 160⟩, ⟨⟨566813315890, 2^609*3^64⟩, true, 317, 181⟩, ⟨⟨856723608370, 2^703*3^3⟩, true, 275, 213⟩], 208⟩,
⟨⟨131116042860900705586, 2^540*3^8⟩, 204, [⟨⟨810292663090, 2^519*3^5⟩, true, 183, 183⟩, ⟨⟨5317453992754, 2^546*3^3⟩, false, 210, 273⟩, ⟨⟨5317453992754, 2^391*3^102⟩, false, 118, 391⟩], 540⟩,
⟨⟨96709846842528765490, 2^576*3^8⟩, 576, [⟨⟨810292663090, 2^311*3^175⟩, false, 311, 189⟩, ⟨⟨5317453992754, 2^395*3^122⟩, true, 273, 100⟩, ⟨⟨5317453992754, 2^560*3^18⟩, true, 265, 224⟩], 240⟩,
⟨⟨118479219094023134770, 2^562*3^8⟩, 562, [⟨⟨810292663090, 2^313*3^165⟩, false, 313, 170⟩, ⟨⟨856723608370, 2^413*3^102⟩, true, 270, 123⟩, ⟨⟨856723608370, 2^565*3^3⟩, true, 275, 205⟩], 202⟩,
⟨⟨112462498816123622194, 2^554*3^8⟩, 192, [⟨⟨810292663090, 2^535*3^3⟩, true, 173, 183⟩, ⟨⟨856723608370, 2^557*3^3⟩, false, 205, 275⟩, ⟨⟨856723608370, 2^405*3^102⟩, false, 123, 405⟩], 554⟩,
⟨⟨131627164700303985970, 2^513*3^8⟩, 199, [⟨⟨810292663090, 2^489*3^3⟩, true, 175, 183⟩, ⟨⟨5317453992754, 2^512*3^3⟩, false, 206, 273⟩, ⟨⟨5317453992754, 2^389*3^86⟩, false, 150, 389⟩], 513⟩,
⟨⟨114585623994536227378, 2^581*3^8⟩, 245, [⟨⟨810292663090, 2^519*3^31⟩, true, 183, 183⟩, ⟨⟨5317453992754, 2^554*3^25⟩, false, 218, 265⟩, ⟨⟨5317453992754, 2^389*3^129⟩, false, 100, 389⟩], 581⟩,
⟨⟨141947046569059547698, 2^632*3^8⟩, 272, [⟨⟨810292663090, 2^543*3^48⟩, true, 183, 183⟩, ⟨⟨856723608370, 2^581*3^40⟩, false, 221, 270⟩, ⟨⟨856723608370, 2^405*3^151⟩, false, 94, 405⟩], 632⟩,
⟨⟨87833459305091971378, 2^606*3^8⟩, 270, [⟨⟨810292663090, 2^519*3^47⟩, true, 183, 183⟩, ⟨⟨5317453992754, 2^552*3^42⟩, false, 216, 265⟩, ⟨⟨5317453992754, 2^387*3^146⟩, false, 100, 387⟩], 606⟩,
⟨⟨109294450603801129522, 2^573*3^8⟩, 237, [⟨⟨810292663090, 2^519*3^26⟩, true, 183, 183⟩, ⟨⟨5317453992754, 2^552*3^21⟩, false, 216, 273⟩, ⟨⟨5317453992754, 2^389*3^124⟩, false, 110, 389⟩], 573⟩,
⟨⟨110161549671066890290, 2^638*3^8⟩, 237, [⟨⟨810292663090, 2^527*3^61⟩, false, 126, 175⟩, ⟨⟨856723608370, 2^579*3^45⟩, false, 227, 275⟩, ⟨⟨856723608370, 2^405*3^155⟩, false, 101, 405⟩], 638⟩,
⟨⟨116729119748316533554, 2^619*3^8⟩, 221, [⟨⟨50456678194, 2^604*3^9⟩, true, 206, 206⟩, ⟨⟨566813315890, 2^611*3^13⟩, false, 213, 317⟩, ⟨⟨566813315890, 2^454*3^112⟩, false, 160, 454⟩], 619⟩,
⟨⟨125304911353225548082, 2^532*3^8⟩, 196, [⟨⟨810292663090, 2^513*3^3⟩, true, 177, 183⟩, ⟨⟨5317453992754, 2^536*3^3⟩, false, 206, 273⟩, ⟨⟨5317453992754, 2^389*3^98⟩, false, 126, 389⟩], 532⟩,
⟨⟨94029890459040179506, 2^530*3^8⟩, 187, [⟨⟨810292663090, 2^511*3^3⟩, true, 168, 183⟩, ⟨⟨5317453992754, 2^534*3^3⟩, false, 206, 273⟩, ⟨⟨5317453992754, 2^387*3^98⟩, false, 126, 387⟩], 530⟩,
⟨⟨99300866884552078642, 2^538*3^8⟩, 202, [⟨⟨810292663090, 2^519*3^4⟩, true, 183, 183⟩, ⟨⟨5317453992754, 2^544*3^3⟩, false, 208, 273⟩, ⟨⟨5317453992754, 2^389*3^102⟩, false, 118, 389⟩], 538⟩,
⟨⟨99764972963528693554, 2^492*3^8⟩, 216, [⟨⟨810292663090, 2^459*3^3⟩, false, 183, 175⟩, ⟨⟨856723608370, 2^479*3^3⟩, false, 195, 275⟩, ⟨⟨856723608370, 2^403*3^64⟩, false, 199, 403⟩], 492⟩]

def leftGate : Fin 17 → Form := ![
⟨810292663090, 2^639*3^4⟩,
⟨856723608370, 2^703*3^3⟩,
⟨810292663090, 2^519*3^5⟩,
⟨810292663090, 2^311*3^175⟩,
⟨810292663090, 2^313*3^165⟩,
⟨810292663090, 2^535*3^3⟩,
⟨810292663090, 2^489*3^3⟩,
⟨810292663090, 2^519*3^31⟩,
⟨810292663090, 2^543*3^48⟩,
⟨810292663090, 2^519*3^47⟩,
⟨810292663090, 2^519*3^26⟩,
⟨810292663090, 2^527*3^61⟩,
⟨50456678194, 2^604*3^9⟩,
⟨810292663090, 2^513*3^3⟩,
⟨810292663090, 2^511*3^3⟩,
⟨810292663090, 2^519*3^4⟩,
⟨810292663090, 2^459*3^3⟩]

private theorem checked (i : Fin 17) :
    let C := sample i
    let f := leftGate i
    let xs := values C.hops 0
    C.Valid ∧ Ready C.caller ∧ Ticket f ∧
    0<value f 0 ∧ value f 0%9=1 ∧ value f 0<value C.caller 0 ∧
    xs.count (value f 0)=1 ∧
    xs.all (fun x => decide (x=value f 0 ∨ xs.count x=2))=true := by
  revert i
  decide +kernel

theorem centres_iff (i : Fin 17) (W : ℕ → ℕ) (k : ℕ) :
    let b := value (sample i).caller 0
    let d := value (leftGate i) 0
    Path W k b (9*b-1) ↔ Path W k d (9*d-1) := by
  obtain ⟨ok,_,_,_,_,_,single,other⟩ := checked i
  apply survivor ok 0
  · rw [single]; decide
  intro x ne odd
  have mem : x ∈ values (sample i).hops 0 := by
    by_contra absent
    rw [List.count_eq_zero_of_not_mem absent,Nat.odd_iff] at odd
    omega
  have twice := (of_decide_eq_true (List.all_eq_true.mp other x mem)).resolve_left ne
  rw [twice,Nat.odd_iff] at odd
  omega

theorem centres (i : Fin 17) (E : ℕ → Prop) (L : ℕ) :
    let b := value (sample i).caller 0
    let W := Row314MiddleRaise.weight E L
    Path W (W b) b (9*b-1) := by
  obtain ⟨_,ready,ticket,pos,phase,lt,_,_⟩ := checked i
  apply (centres_iff i _ _).mpr
  apply (supports_iff_path _ _ _).mp
  intro P _ below
  apply below _ pos phase
  rw [Row314MiddleThreeFloorCuts.direct_key L (live ticket.1 0) (donor ticket 0)]
  exact lt.trans_le (Row314MiddleThreeFloorCuts.caller_lower L (live ready 0)
    (mod_val _ 0 _ _ ready.2.1 ready.2.2))

#print axioms centres
#print axioms centres_iff

end CollatzConjecture.AffineParity
