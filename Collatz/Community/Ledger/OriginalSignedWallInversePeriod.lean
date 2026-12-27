import Collatz.Community.Ledger.OriginalSignedWallInverseBalance
import Collatz.Community.Ledger.OriginalSignedWallWordBounds
import Collatz.Community.Ledger.OriginalAffineWordStopping

/-! # The exact number of repetitions of any prescribed physical word

One ternary valuation determines the longest prefix consisting of full
copies of a fixed nonempty word. An integral admitted return reconstructs
every intermediate child, so the formula holds pointwise at every size.
-/
namespace CollatzConjecture.OriginalSignedWallInversePeriod

open OriginalSignedWallInverseWords (Rule Route)
open OriginalSignedWallInversePrice (coeff steps degree)
open OriginalAffineReturnPrice (total)
open OriginalAffineWordStopping (Block)

def block (word : List Rule) (nonempty : word≠[]) : Block :=
  let b:=OriginalSignedWallWordBounds.bounds nonempty
  { j := (word.map steps).sum
    q := (word.map degree).sum
    K := (total (word.map coeff)).K
    clock_pos := b.shift_pos
    digits := b.degree_ge
    contracts := by rw [←b.binary,←b.ternary];exact b.contracts
    offset_pos := b.K_pos
    compatible := by rw [←b.binary];exact b.admitted.symm
    offset_odd := Nat.odd_iff.mpr b.K_odd
    room := by
      rw [←b.binary,←b.ternary]
      have center:=b.center
      omega }

def copies (word : List Rule) : ℕ→List Rule
  | 0 => []
  | n+1 => word++copies word n

theorem append_iff {word rest : List Rule} {Y W : ℕ} :
    Route (word++rest) Y W ↔ ∃ C, Route word Y C ∧ Route rest C W := by
  induction word generalizing Y with
  | nil =>
    refine ⟨fun p=>⟨Y,.nil Y,p⟩,?_⟩
    rintro ⟨C,p,q⟩
    cases p
    exact q
  | cons h t ih =>
    constructor
    · intro p
      cases p with
      | cons pos admit small e rr =>
        obtain ⟨C,first,last⟩:=ih.mp rr
        exact ⟨C,.cons pos admit small e first,last⟩
    · rintro ⟨C,p,q⟩
      cases p with
      | cons pos admit small e rr =>
        exact .cons pos admit small e (ih.mpr ⟨C,rr,q⟩)

private theorem final_admission {word : List Rule} {Y W : ℕ} (p : Route word Y W) (admit : Y%9=1) :
    W%9=1 := by
  induction word generalizing Y with
  | nil => cases p;exact admit
  | cons hd tl ih => cases p with | cons _ phase _ _ rest => exact ih rest phase

theorem edge_iff {word : List Rule} (nonempty : word≠[]) {Y W : ℕ} :
    (block word nonempty).Edge Y W ↔ Route word Y W := by
  have nums:=OriginalSignedWallWordBounds.bounds nonempty
  have eqn : (block word nonempty).Q*W+(block word nonempty).K=(block word nonempty).A*Y ↔
      (total (word.map coeff)).Balance Y W := by
    change 3^(word.map degree).sum*W+(total (word.map coeff)).K=2^(word.map steps).sum*Y ↔ _
    rw [←nums.ternary,←nums.binary];rfl
  constructor
  · intro e
    exact (OriginalSignedWallInverseBalance.route_iff e.admitted).mpr (eqn.mp e.balance)
  · intro p
    refine ⟨?_,eqn.mpr (OriginalSignedWallInversePrice.word_balance p)⟩
    cases word with
    | nil => contradiction
    | cons hd tl => cases p with | cons _ phase _ _ rest => exact final_admission rest phase

/-- The arithmetic run is exactly the concatenation of actual ordinary
return paths, including the identity at length zero. -/
theorem run_iff {word : List Rule} (nonempty : word≠[]) {n Y W : ℕ} :
    (block word nonempty).Run n Y W ↔ Route (copies word n) Y W := by
  induction n generalizing Y with
  | zero =>
    constructor <;> intro h <;> cases h
    · exact .nil _
    · exact .zero _
  | succ n ih =>
    constructor
    · intro h
      cases h with
      | succ e rest => exact append_iff.mpr ⟨_,(edge_iff nonempty).mp e,ih.mp rest⟩
    · intro p
      obtain ⟨C,first,last⟩:=append_iff.mp p
      exact .succ ((edge_iff nonempty).mpr first) (ih.mpr last)

def duration (word : List Rule) (Y : ℕ) :=
  let f:=total (word.map coeff)
  ((((f.Q-f.A)*Y+f.K).factorization 3)-2)/(word.map degree).sum

/-- At a given original pair, both directions hold for every natural
number of repetitions and every nonempty block of the four rules. -/
theorem possible {word : List Rule} (nonempty : word≠[]) (Y n : ℕ) :
    (∃ W, Route (copies word n) Y W) ↔ n≤duration word Y := by
  have b:=OriginalSignedWallWordBounds.bounds nonempty
  have eqn : (block word nonempty).duration Y=duration word Y := by
    unfold duration Block.duration Block.grade Block.mass Block.D
    change (((((3^(word.map degree).sum-2^(word.map steps).sum)*Y+
      (total (word.map coeff)).K).factorization 3)-2)/(word.map degree).sum)=_
    rw [←b.ternary,←b.binary]
  rw [←eqn,←(block word nonempty).possible Y n]
  exact exists_congr fun _=>(run_iff nonempty).symm

/-- This congruence tests a whole prescribed word and the final ternary
digits on a given parent, including the smallest natural representatives. -/
theorem address_iff {word : List Rule} (nonempty : word≠[]) (Y : ℕ)
    {p c : ℕ} (digits : 2≤p) (admitted : c%9=1) :
    (∃ W, Route word Y W ∧ W ≡ c [MOD 3^p]) ↔
      (total (word.map coeff)).A*Y ≡ (total (word.map coeff)).Q*c+(total (word.map coeff)).K
        [MOD (total (word.map coeff)).Q*3^p] := by
  have b:=OriginalSignedWallWordBounds.bounds nonempty
  have test:=(block word nonempty).edge_residue_iff Y digits admitted
  have ha : (block word nonempty).A=(total (word.map coeff)).A := b.binary.symm
  have hq : (block word nonempty).Q=(total (word.map coeff)).Q := b.ternary.symm
  have hk : (block word nonempty).K=(total (word.map coeff)).K := rfl
  simpa only [edge_iff nonempty,ha,hq,hk] using test

theorem unique_address {word : List Rule} (nonempty : word≠[]) (p c : ℕ)
    (digits : 2≤p) (admitted : c%9=1) :
    ∃! a : Fin ((block word nonempty).Q*3^p), ∀ Y,
      (∃ W, Route word Y W ∧ W ≡ c [MOD 3^p]) ↔ Y ≡ a.val [MOD (block word nonempty).Q*3^p] := by
  simpa only [edge_iff nonempty] using (block word nonempty).edge_input_unique p c digits admitted

#print axioms edge_iff
#print axioms run_iff
#print axioms possible
#print axioms unique_address
end CollatzConjecture.OriginalSignedWallInversePeriod
