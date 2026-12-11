import Collatz.Community.Ledger.OriginalSharpTowerRequestDescent
import Collatz.Community.Ledger.OriginalSharedTowerCycleCrossing
import Collatz.Community.Ledger.OriginalSparseBlockResidues

/-! # Literal reduction to one smaller original pair on sharp residual parents

The index class that enforces the second ordinary meeting can vary between
blocks. It is one of 2^46 classes, and every such class contains a genuine
residual site once the proportion of exclusions is sufficiently small.
-/
namespace CollatzConjecture.OriginalSharpTowerPairDescent

open Function Filter
open OriginalSharedTowerCycleCrossing (residue)
open OriginalSharedTowerRequestCrossing (Crossing child ray)
open OriginalSharpTowerRequestDescent (Funded)
open OriginalSharpTowerObservation (Hard parent)
open OriginalSharpTowerObservationBlock (Placed origin spec)
open OriginalOddTowerObservationBlock (depth head_line)
open OriginalRowZeroTwelveShortPath (accepts)
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper Coupled FromOne)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open WidePaidDiophantine (CZRational23)
open TriplingMersenneSupport (paperRequests)
open TriplingOneFamilySparseRequests (SourceRule RayBounds)
open private linear_class division_class from Collatz.Community.Ledger.TowerDescentPlacement
open private floor short node_hard from Collatz.Community.Ledger.OriginalSharpTowerObservation
open private upgrade from Collatz.Community.Ledger.OriginalSharpTowerRequestDescent
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 450000

abbrev laps (m : ℕ) := 500*m+36
abbrev period : ℕ := 2^46

private theorem address_class {m : ℕ} (large : 200 ≤ m) :
    ∃ a<period,∀ t, t%period=a → ∃ w,729*parent m t+166=2^38*(4^(laps m)*w) ∧
      (3^(laps m)*w)%2^45=residue := by
  have pop : 0<count m := (by positivity : 0<(2:ℕ)^(200*m)).trans_le
    (WidePaidEnumeration.count_lower (by omega : 4 ≤ m))
  have start : Placed m (origin m) := by simpa using (spec large).points 0 pop
  obtain ⟨v,crest⟩:=start.tail
  have root : 729*origin m+166=2^(1000*m+109)*v := by
    rw [←head_line start.physical.binary,crest,
      show 1000*m+109=7+depth m by dsimp only [depth];omega,pow_add];ring
  let s:=729*3^(10*m-1)
  have stride_line (t : ℕ) : 729*parent m t+166=2^(1000*m+109)*(s*t+v) := by
    unfold parent stride
    calc
      _ = (729*origin m+166)+2^(1000*m+109)*(729*3^(10*m-1)*t) := by ring
      _ = _ := by rw [root];dsimp only [s];ring
  have cop : Nat.Coprime (2^45) (3^(laps m)) := (by decide : Nat.Coprime 2 3).pow ..
  obtain ⟨b,_,phase⟩:=linear_class (b:=0) (t:=residue) (by positivity : 0<(2:ℕ)^45) cop
  have odd : Nat.Coprime (2*2^45) s := by
    dsimp only [s]
    exact (by decide +kernel : Nat.Coprime (2*2^45) 729).mul_right
      ((by decide +kernel : Nat.Coprime (2*2^45) 3).pow_right _)
  obtain ⟨a,ab,select⟩:=division_class (b:=v) (s:=b) (by decide : 0<2)
    (by positivity : 0<(2:ℕ)^45) odd
  refine ⟨a,ab,?_⟩
  intro t entry
  have same : t ≡ a [MOD 2*2^45] := entry.trans (Nat.mod_eq_of_lt ab).symm
  obtain ⟨w,even,wphase⟩:=(select t).mpr same
  have gate:= (phase w).mpr wphase
  have asPow : (4:ℕ)^(laps m)=2^(2*(laps m)) := (pow_mul 2 2 (laps m)).symm
  have cg : 3^(laps m)*w ≡ residue [MOD 2^45] := by simpa only [Nat.zero_add] using gate
  refine ⟨w,?_,Eq.trans cg (by decide +kernel : residue%2^45=residue)⟩
  rw [stride_line,even,asPow]
  have exps : (1000*m+109)+1=38+2*laps m := by dsimp only [laps];ring
  calc
    2^(1000*m+109)*(2*w) = (2^(1000*m+109)*2)*w := (Nat.mul_assoc ..).symm
    _ = 2^((1000*m+109)+1)*w := congrArg (fun x : ℕ=>x*w) (pow_succ 2 (1000*m+109)).symm
    _ = 2^(38+2*laps m)*w := congrArg (fun i : ℕ=>2^i*w) exps
    _ = 2^38*(2^(2*laps m)*w) := by rw [pow_add 2 38 (2*laps m),Nat.mul_assoc]

/-- There are arbitrarily large genuinely residual parents where the
ordinary original meeting is equivalent to the meeting of a single sparse
original parent more than 114 times smaller. -/
theorem cofinal {K : ℕ} (cz : CZRational23) (raw : SourceRule paperRequests) (rows : RayBounds paperRequests K)
    (L : ℕ) : ∃ B>L,∃ C, Crossing B C ∧ (∀ F≥155670, Hard F B) ∧ Coupled B C ∧
      (Meet B (upper B) ↔ Meet C (upper C)) ∧ FromOne B C ∧
      (∀ i ≤ B.log2+1,∀ j ≤ B.log2+1,T^[i] B<T^[j] (upper B)) := by
  have exists_class:=OriginalSparseBlockResidues.all_residues cz floor short
    (fun m t=>Funded m (parent m t)) upgrade period (by decide)
  obtain ⟨m,large,all⟩:=((eventually_ge_atTop (max 200 (L+1))).and exists_class).exists
  have big : 200 ≤ m := (le_max_left 200 (L+1)).trans large
  obtain ⟨a,ap,choose⟩:=address_class big
  obtain ⟨t,_,phase,funded⟩:=all a ap
  obtain ⟨w,rate,wphase⟩:=choose t phase
  obtain ⟨u,i,node,call,route,_⟩:=funded.witness
  have line := OriginalSharedTowerRequestCrossing.child_line i
  rw [call] at line
  have coupled:=(OriginalSharedTowerCycleCrossing.swapped node.fifty.site.power line rate wphase route.contact).2
  have bigger : L<parent m t := calc
    L < m := (le_max_right 200 (L+1)).trans large
    _ < 2^(1000*m) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m≤1000*m))
    _ ≤ origin m := (spec big).large
    _ ≤ _ := Nat.le_add_right ..
  exact ⟨_,bigger,_,route,fun _ h=>node_hard node h raw rows,coupled,coupled.meeting,
    (fun _ inv smaller=>(coupled.agreement inv).mpr smaller),
    fun _ left _ right=>node.fifty.site.separated left right⟩

#print axioms cofinal
end CollatzConjecture.OriginalSharpTowerPairDescent
