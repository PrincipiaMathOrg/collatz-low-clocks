import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314EnvelopeLocate

namespace CollatzConjecture.Row314EnvelopeLocateAvoid

open Row314EnvelopePaths (Claim)
open Row314EnvelopeSelector (Header Tree)
open Row314EnvelopeFootprintCover (sub)
open Row314EnvelopeLocate (Contact Directory locate)
open Row314GraphModularAvoid (Ray Safe disjoint disjoint_sound)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
open private parameter from Collatz.Community.Ledger.Row314EnvelopeLocate

/-- Every contact returned by the directory avoids its bad parameter residues. -/
def ChosenSafe (bad : ℕ → List Ray) (f : ℕ → Option Contact) : Prop :=
  ∀ u z, f u = some z → Safe bad z.index z.parameter

def DirectorySafe (bad : ℕ → List Ray) (early : Directory) : Prop :=
  ∀ (i : ℕ) (f : ℕ → Option Contact), early[i]? = some f → ChosenSafe bad f

/-- A leaf checks the whole affine parameter image. A prior-directory leaf
inherits the safety of an earlier chapter for every parameter. -/
def checkTree (bad : ℕ → List Ray) (header : Header) : Tree → Claim → Bool
  | .leaf i, n => match bad i with
      | [] => true
      | r :: rs => match header i with
        | some d => (r :: rs).all (disjoint (offset d.form n.form) (stride d.form n.form))
        | none => false
  | .prior _, _ => true
  | .two lo hi, n => checkTree bad header lo (sub n 0 2) && checkTree bad header hi (sub n 1 2)
  | .three lo mid hi, n => (checkTree bad header lo (sub n 0 3) &&
      checkTree bad header mid (sub n 1 3)) && checkTree bad header hi (sub n 2 3)

theorem locate_safe {bad : ℕ → List Ray} {header : Header} {prior : Array Claim}
    {early : Directory} {tree : Tree} {n : Claim}
    (ok : checkTree bad header tree n = true) (ready : DirectorySafe bad early) :
    ChosenSafe bad (locate header prior early tree n) := by
  intro u z hit
  induction tree generalizing n u z with
  | leaf i =>
    change (header i).map (fun d => ⟨i,d,parameter d n u⟩) = some z at hit
    cases found : header i with
    | none => simp only [found,Option.map_none,reduceCtorEq] at hit
    | some d =>
      simp only [found,Option.map_some,Option.some.injEq] at hit
      subst z
      intro r mem
      cases rays : bad i with
      | nil => simp only [rays,List.not_mem_nil] at mem
      | cons first rest =>
        simp only [checkTree,rays,found] at ok
        rw [rays] at mem
        exact disjoint_sound (List.all_eq_true.mp ok r mem) u
  | prior i =>
    change (match prior[i]?, early[i]? with
      | some d, some f => f (parameter d n u)
      | _, _ => none) = some z at hit
    cases tag : prior[i]? with
    | none => simp only [tag,reduceCtorEq] at hit
    | some d =>
      cases found : early[i]? with
      | none => simp only [tag,found,reduceCtorEq] at hit
      | some f =>
        rw [tag,found] at hit
        exact ready i f found (parameter d n u) z hit
  | two lo hi low high =>
    obtain ⟨okLow,okHigh⟩ := Bool.and_eq_true_iff.mp ok
    change (if u%2=0 then locate header prior early lo (sub n 0 2) (u/2)
      else locate header prior early hi (sub n 1 2) (u/2)) = some z at hit
    by_cases phase : u%2=0
    · simp only [phase,ite_true] at hit
      exact low okLow (u/2) z hit
    · simp only [phase,ite_false] at hit
      exact high okHigh (u/2) z hit
  | three lo mid hi low middle high =>
    obtain ⟨okLeft,okHigh⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨okLow,okMid⟩ := Bool.and_eq_true_iff.mp okLeft
    change (if u%3=0 then locate header prior early lo (sub n 0 3) (u/3)
      else if u%3=1 then locate header prior early mid (sub n 1 3) (u/3)
      else locate header prior early hi (sub n 2 3) (u/3)) = some z at hit
    by_cases phase : u%3=0
    · simp only [phase,ite_true] at hit
      exact low okLow (u/3) z hit
    · simp only [phase,ite_false] at hit
      by_cases next : u%3=1
      · simp only [next,ite_true] at hit
        exact middle okMid (u/3) z hit
      · simp only [next,ite_false] at hit
        exact high okHigh (u/3) z hit

theorem empty {bad : ℕ → List Ray} : DirectorySafe bad #[] := by
  intro i f hit
  simp at hit

theorem push {bad : ℕ → List Ray} {early : Directory} {f : ℕ → Option Contact}
    (before : DirectorySafe bad early) (last : ChosenSafe bad f) :
    DirectorySafe bad (early.push f) := by
  intro i g hit
  rw [Array.getElem?_push] at hit
  by_cases atLast : i = early.size
  · simp only [atLast,ite_true] at hit
    cases Option.some.inj hit
    exact last
  · simp only [atLast,ite_false] at hit
    exact before i g hit

#print axioms locate_safe

end CollatzConjecture.Row314EnvelopeLocateAvoid
