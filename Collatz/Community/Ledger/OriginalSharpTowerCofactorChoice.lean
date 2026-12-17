import Collatz.Community.Ledger.OriginalSharpTowerPairDescent

/-! # Prescribing any finite binary class after both long cycle runs

The physical blocks at the sharp fee have vanishing relative exclusions.
Their normalized last cofactor can therefore be put in any given dyadic
class while retaining all the ordinary and induction properties at the site.
-/
namespace CollatzConjecture.OriginalSharpTowerCofactorChoice

open Function Filter
open OriginalSharedTowerRequestCrossing (Crossing child ray)
open OriginalSharpTowerRequestDescent (Funded)
open OriginalSharpTowerObservation (Node parent)
open OriginalSharpTowerObservationBlock (Placed origin spec)
open OriginalSharpTowerPairDescent (laps)
open OriginalOddTowerObservationBlock (depth head_line)
open OriginalFourthSharedTowerReduction (upperStart)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open WidePaidDiophantine (CZRational23)
open TriplingOneFamilySparseRequests (source)
open private linear_class division_class from Collatz.Community.Ledger.TowerDescentPlacement
open private floor short from Collatz.Community.Ledger.OriginalSharpTowerObservation
open private upgrade from Collatz.Community.Ledger.OriginalSharpTowerRequestDescent
set_option Elab.async false
set_option maxHeartbeats 240000

/-- The normalized cofactor is the coefficient left after the same number
of positive-cycle laps on both matched upper and lower representatives. -/
def Normalized (m B w : ℕ) : Prop := 729*B+166=2^38*(4^(laps m)*w)

private theorem select_bits {s : ℕ} (v k d r : ℕ) (unit : Nat.Coprime (2*2^d) s) (small : r<2^d) :
    ∃ a<2*2^d,∀ t,t%(2*2^d)=a → ∃ w,s*t+v=2*w ∧ (3^k*w)%(2^d)=r := by
  have cop : Nat.Coprime (2^d) (3^k) := (by decide : Nat.Coprime 2 3).pow ..
  obtain ⟨b,_,ph⟩:=linear_class (b:=0) (t:=r) (by positivity : 0<(2:ℕ)^d) cop
  obtain ⟨a,ab,select⟩:=division_class (b:=v) (s:=b) (by decide : 0<2) (by positivity : 0<(2:ℕ)^d) unit
  refine ⟨a,ab,?_⟩
  intro t entry
  have equal : t ≡ a [MOD 2*2^d] := Eq.trans entry (Nat.mod_eq_of_lt ab).symm
  obtain ⟨w,line,left⟩:=(select t).mpr equal
  have other : 3^k*w ≡ r [MOD 2^d] := by simpa only [Nat.zero_add] using (ph w).mpr left
  exact ⟨w,line,Eq.trans other (Nat.mod_eq_of_lt small)⟩

private theorem classes {m : ℕ} (big : 200 ≤ m) (d r : ℕ) (small : r<2^d) :
    ∃ a<2*2^d,∀ t,t%(2*2^d)=a → ∃ w,Normalized m (parent m t) w ∧ (3^(laps m)*w)%(2^d)=r := by
  have population : 0<count m := (by positivity : 0<(2:ℕ)^(200*m)).trans_le
    (WidePaidEnumeration.count_lower (by omega : 4 ≤ m))
  have first : Placed m (origin m) := by simpa using (spec big).points 0 population
  obtain ⟨v,crest⟩:=first.tail
  have root : 729*origin m+166=2^(1000*m+109)*v := by
    rw [←head_line first.physical.binary,crest,
      show 1000*m+109=7+depth m by dsimp only [depth];omega,pow_add];ring
  let s:=729*3^(10*m-1)
  have cop : Nat.Coprime (2*2^d) s := by
    have basic : Nat.Coprime (2*2^d) 3 :=
      (by decide : Nat.Coprime 2 3).mul_left ((by decide : Nat.Coprime 2 3).pow_left d)
    exact (basic.pow_right 6).mul_right (basic.pow_right (10*m-1))
  obtain ⟨a,ab,select⟩:=select_bits v (laps m) d r cop small
  refine ⟨a,ab,?_⟩
  intro t entry
  obtain ⟨w,even,good⟩:=select t entry
  refine ⟨w,?_,good⟩
  have indexLine : 729*parent m t+166=2^(1000*m+109)*(s*t+v) := by
    unfold parent stride
    calc
      _ = (729*origin m+166)+2^(1000*m+109)*(729*3^(10*m-1)*t) := by ring
      _ = _ := by rw [root];dsimp only [s];ring
  unfold Normalized
  have exps : (1000*m+109)+1=38+2*laps m := by dsimp only [laps];ring
  rw [indexLine,even,show (4:ℕ)^(laps m)=2^(2*laps m) from (pow_mul 2 2 (laps m)).symm]
  calc
    _ = (2^(1000*m+109)*2)*w := (Nat.mul_assoc ..).symm
    _ = 2^((1000*m+109)+1)*w := congrArg (fun x : ℕ=>x*w) (pow_succ 2 (1000*m+109)).symm
    _ = 2^(38+2*laps m)*w := congrArg (fun i : ℕ=>2^i*w) exps
    _ = _ := by rw [pow_add 2 38 (2*laps m),Nat.mul_assoc]

/-- The choice refers to actual residual sites, even after requiring the
specific earlier gate on the published request. -/
theorem cofinal (cz : CZRational23) (L d r : ℕ) (fits : r<2^d) :
    ∃ m>L,∃ B>L,∃ u t w,Node m B u ∧ source ray t=upperStart 50 u ∧ Crossing B (child t) ∧
      Normalized m B w ∧ (3^(laps m)*w)%(2^d)=r := by
  have net:=OriginalSparseBlockResidues.all_residues cz floor short
    (fun m t=>Funded m (parent m t)) upgrade (2*2^d) (by positivity)
  obtain ⟨m,late,all⟩:=((eventually_ge_atTop (max 200 (L+1))).and net).exists
  have big : 200 ≤ m := (le_max_left 200 (L+1)).trans late
  have after : L < m := (le_max_right 200 (L+1)).trans late
  obtain ⟨a,ab,choose⟩:=classes big d r fits
  obtain ⟨t,_,congruent,full⟩:=all a ab
  obtain ⟨w,shape,requested⟩:=choose t congruent
  obtain ⟨u,i,node,call,route,_⟩:=full.witness
  have high : L<parent m t := calc
    L < m := after
    _ < 2^(1000*m) := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega : m ≤ 1000*m))
    _ ≤ origin m := (spec big).large
    _ ≤ _ := Nat.le_add_right ..
  exact ⟨m,after,parent m t,high,u,i,w,node,call,route,shape,requested⟩

#print axioms cofinal
end CollatzConjecture.OriginalSharpTowerCofactorChoice
