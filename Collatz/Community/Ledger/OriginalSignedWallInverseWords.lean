import Collatz.Community.Ledger.OriginalElasticInverseLetter
import Collatz.Community.Ledger.OriginalGradeTwoNineteenLetter

/-! # Prescribed strict descents after the two original rules stop

Each letter selects a source class in one of the two grade-two sectors
and can prescribe the next child's ternary digits. The two previous
run lengths, initial ordinary meeting delay, word, final digits and
final size can all be prescribed together on actual sparse parents.
-/
namespace CollatzConjecture.OriginalSignedWallInverseWords

open OriginalTernaryReturnWords (Letter Path Trace)
open OriginalSinglePairReduction (Coupled upper)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun grade)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSignedWallIterationTariff (tariff)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open private grade_of_class from Collatz.Community.Ledger.OriginalSignedWallExitTerminalClass
open private cost from Collatz.Community.Ledger.OriginalSignedWallExitIteration
open private rank_bounds from Collatz.Community.Ledger.OriginalSignedWallIterationTariff

inductive Rule where
  | elastic (b : OriginalElasticInversePair.Branch) (n : ℕ)
  | nineteen (h : ℕ) (deep : 13≤h)

def letter : Rule→Letter
  | .elastic b n => OriginalElasticInverseLetter.letter b n
  | .nineteen h deep => OriginalGradeTwoNineteenLetter.letter h deep

abbrev Route (word : List Rule) (Y W : ℕ) := Path (word.map letter) Y W

private theorem grade_one : grade 1=2 := by
  have lo:=(cost 1 2).mp (by decide +kernel)
  have hi : ¬3≤grade 1 := fun h=>(by decide +kernel : ¬3^3∣OriginalSignedWallExitIteration.centered 1) ((cost 1 3).mpr h)
  omega

theorem source_grade {rule : Rule} {Y C : ℕ} (e : (letter rule).edge Y C) : grade Y=2 := by
  cases rule with
  | elastic b n => exact grade_of_class (s:=3) (by decide) grade_one e.address.mod27
  | nineteen h deep => exact OriginalGradeTwoNineteenLetter.source_grade deep e

theorem child_profile {rule : Rule} {Y C : ℕ} (e : (letter rule).edge Y C) :
    C%144=73 ∨ C%144=127 := by
  cases rule with
  | elastic b n =>
    have prof:=e.profile
    cases b <;> simp_all +decide [OriginalElasticInversePair.base]
  | nineteen h deep => exact .inl e.profile

theorem paid_edge {rule : Rule} {Y C : ℕ} (e : (letter rule).edge Y C) (cheaper : C<Y) (ns : ¬S Y) :
    ¬S C ∧ V C<V Y := by
  have odd:=child_profile e
  have child : ¬S C := by intro s;have := TriplingOneFamilySparseRequests.sparse_profile s;omega
  have vy : V Y=tariff*Y := by unfold V TriplingOneFamilySparseRequests.rank;exact ite_eq_right ns
  exact ⟨child,by rw [vy];exact (rank_bounds C).2.trans_lt (Nat.mul_lt_mul_of_pos_left cheaper (by decide))⟩

/-- The intermediate witnesses here carry actual ordinary edges and
strict payments of the paper's rank at every step. -/
inductive Paid : List Rule→ℕ→ℕ→Prop where
  | nil (Y : ℕ) : Paid [] Y Y
  | cons {rule word Y C W} (edge : (letter rule).edge Y C) (rank : V C<V Y) (rest : Paid word C W) :
      Paid (rule::word) Y W

theorem paid {word : List Rule} {Y W : ℕ} (path : Route word Y W) (outside : ¬S Y) :
    Paid word Y W := by
  induction word generalizing Y with
  | nil => cases path;exact .nil _
  | cons hd tl ih =>
    cases path with
    | cons _ _ small e tail =>
      have step:=paid_edge (rule:=hd) e small outside
      exact .cons e step.2 (ih tail step.1)

/-- The same original sparse input realizes the whole requested word,
with independently prescribed prior lengths, outer meeting delay,
last ternary digits and last size. -/
theorem cofinal (head : Rule) (tail : List Rule) (d k r p c N L : ℕ)
    (deep : 244≤d) (digits : 2≤p) (admitted : c%9=1) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y W, L<B ∧ ExactChain d k w B C Z ∧ Apart B N ∧
      TerminalRun r Z Y ∧ L<W ∧ W ≡ c [MOD 3^p] ∧
      Route (head::tail) Y W ∧ Paid (head::tail) Y W ∧ Coupled B W := by
  obtain ⟨s,a,sa,_,build⟩:=OriginalTernaryReturnWords.realize ((head::tail).map letter) p c digits admitted
  obtain ⟨M,applyWord⟩:=build L
  let b:=a+3^s*(M+1)
  have addr : b ≡ a [MOD 3^s] := by dsimp only [b];simp [Nat.ModEq]
  have size : M<b := by
    have inc:=Nat.le_mul_of_pos_left (M+1) (by positivity : 0<3^s)
    dsimp only [b];omega
  obtain ⟨_,_,_,sample⟩:=applyWord b size addr
  have g : grade b=2 := by cases sample with | cons _ _ _ e _ => exact source_grade (rule:=head) e
  obtain ⟨w,big,odd,B,C,Z,Y,grow,chain,apart,second,large,phase⟩:=
    OriginalSignedWallExitTerminalClass.cofinal_final d k r (max 3 s) b N (max M L) deep (le_max_left ..) g
  have source : Y ≡ a [MOD 3^s] := (phase.of_dvd (pow_dvd_pow 3 (le_max_right ..))).trans addr
  obtain ⟨W,largest,final,path⟩:=applyWord Y ((le_max_left ..).trans_lt large) source
  have pair:=second.original chain
  exact ⟨w,(le_max_right ..).trans_lt big,odd,B,C,Z,Y,W,(le_max_right ..).trans_lt grow,chain,apart,second,
    largest,final,path,paid (word:=head::tail) path pair.2.1,pair.1.trans path.coupled⟩

#print axioms paid
#print axioms cofinal
end CollatzConjecture.OriginalSignedWallInverseWords
