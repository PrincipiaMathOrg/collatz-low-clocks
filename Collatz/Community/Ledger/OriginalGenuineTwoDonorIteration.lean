import Collatz.Community.Ledger.OriginalIteratedTwoDonors

/-! # Arbitrarily long paid chains on genuine original sparse parents

The plan and its common terminal progression are fixed before the
physical input is selected. One genuine original parent realizes all
rounds of a plan. The terminal and final donor pair keep both original
ordinary components and an arbitrarily prescribed independent delay.
-/
namespace CollatzConjecture.OriginalGenuineTwoDonorIteration

open Function
open OriginalDonorAffineRays (Address Ray)
open OriginalIteratedTwoDonors (Rule Chain ApartPair lowerClock upperClock)
open OriginalParentReturnWords (Meet)
open OriginalSinglePairReduction (upper Coupled)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private grade_centers from Collatz.Community.Ledger.OriginalGradeTwoInverseBarrier
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private prefix_replay from Collatz.Community.Ledger.OriginalSignedWallInverseClocks
open private trans from Collatz.Community.Ledger.OriginalSinglePairReduction
local notation "T" => shortcutStep

/-- The two final starts belong to the actual original components, in the
order dictated by the original two runs. -/
def Components (B A C : ℕ) : Prop :=
  (Meet B A ∧ Meet (upper B) C) ∨ (Meet B C ∧ Meet (upper B) A)

theorem components {wallet B Y A C : ℕ} {word : List Rule} (outer : Coupled B Y)
    (path : Chain wallet word (Y,upper Y) (A,C)) : Components B A C := by
  have low : Meet Y A := ⟨0,lowerClock word,path.routes.1.symm⟩
  have high : Meet (upper Y) C := ⟨0,upperClock word,path.routes.2.symm⟩
  rcases outer with ⟨l,r⟩|⟨l,r⟩
  · exact .inl ⟨trans l low,trans r high⟩
  · exact .inr ⟨trans l high,trans r low⟩

/-- Arbitrary finite depth, both independent clocks, the requested
ternary sector, and all original rank prices on a single sparse B. -/
theorem cofinal (d k₀ r rounds H b N M : ℕ) (deep : 244≤d) (sector : b=1 ∨ b=19) :
    ∃ word : List Rule, word.length=rounds ∧ (∀ q∈word,q.longer M) ∧ ∀ L,
      ∃ w>L, Odd w ∧ ∃ B C₀ Z Y A C, L<B ∧ S B ∧ S C₀ ∧ ExactChain d k₀ w B C₀ Z ∧
        Apart B (N+max (lowerClock word) (upperClock word)+52) ∧ TerminalRun r Z Y ∧
        L<Y ∧ Y ≡ b [MOD 3^H] ∧ L<A ∧ L<C ∧ Chain (V B) word (Y,upper Y) (A,C) ∧
        Components B A C ∧ (Meet B (upper B) ↔ Meet A C) ∧
        Apart Y (N+max (lowerClock word) (upperClock word)) ∧ ApartPair (A,C) N := by
  let p:=max H 3
  have high : 3≤p := le_max_right ..
  have bp : 0<b := by omega
  have bu : ¬3∣b := by omega
  have upos : 0<upper b := by unfold upper;omega
  have unit : ¬3∣upper b := by unfold upper;omega
  let x : Ray:=⟨b,p,1,bp,by omega,by decide,bu,by decide⟩
  let y : Ray:=⟨upper b,p+2,1,upos,by omega,by decide,unit,by decide⟩
  have upper_form (n : ℕ) : y.eval n=upper (x.eval n) := by
    dsimp only [x,y,Ray.eval,upper,Nat.mul_one]
    simp only [Nat.mul_one]
    rw [pow_add,show (3:ℕ)^2=9 by decide,Nat.mul_add,show 3^p*9*n=9*(3^p*n) by ring]
    omega
  obtain ⟨a,c,f,word,len,long,all⟩:=OriginalIteratedTwoDonors.build rounds M x y
  refine ⟨word,len,long,?_⟩
  intro L
  let center:=x.eval a.start
  let precision:=p+a.digits
  have near : center ≡ b [MOD 3^p] := by
    dsimp only [center,x,Ray.eval]
    rw [Nat.mul_one]
    exact Nat.add_mul_mod_self_left ..
  have grade:=grade_of_class high (grade_centers sector) near
  have p_le : p≤precision := Nat.le_add_right ..
  let cutoff:=center+3^precision*L
  have old : L≤cutoff := (Nat.le_mul_of_pos_left L (by positivity : 0<3^precision)).trans (Nat.le_add_left ..)
  obtain ⟨w,big,odd,B,C₀,Z,Y,bLarge,start,late,term,far,addr⟩:=
    OriginalSignedWallExitTerminalClass.cofinal_final d k₀ r precision center
      (N+max (lowerClock word) (upperClock word)+52) cutoff deep (high.trans p_le) grade
  obtain ⟨z,rep⟩:=(Nat.modEq_iff_exists_eq_add ((Nat.le_add_right center _).trans far.le)).mp addr.symm
  have zl : L<z := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_left (far.trans_eq rep))
  have lo : x.eval (a.eval z)=Y := by
    rw [rep]
    dsimp only [center,precision,x,Ray.eval,Address.eval,Nat.mul_one]
    rw [pow_add];ring
  have up : y.eval (a.eval z)=upper Y := (upper_form _).trans (congrArg upper lo)
  have smaller : Y<B := (term.run.le.trans start.run.le).trans_lt start.first.same_pair.smaller
  have rank : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse start.first.parent_sparse
  have path:=all z (V B) (by rw [lo,rank];omega) (by rw [up,rank];unfold upper;omega)
  rw [lo,up] at path
  have init:=(term.original start).1
  have delayed:=(prefix_replay start term).apart late
  have oldNear:=(addr.of_dvd (pow_dvd_pow 3 p_le)).trans near
  exact ⟨w,old.trans_lt big,odd,B,C₀,Z,Y,c.eval z,f.eval z,old.trans_lt bLarge,
    start.first.parent_sparse,start.first.child_sparse,start,late,term,old.trans_lt far,
    oldNear.of_dvd (pow_dvd_pow 3 (le_max_left ..)),zl.trans (c.large z),zl.trans (f.large z),
    path,components init path,init.meeting.trans path.meeting,delayed,path.apart delayed⟩

#print axioms components
#print axioms cofinal
end CollatzConjecture.OriginalGenuineTwoDonorIteration
