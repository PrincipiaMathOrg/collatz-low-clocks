import Collatz.Community.Ledger.OriginalNativeOwnerTable
import Collatz.Community.Ledger.Row314EnvelopeLocate
namespace CollatzConjecture.OriginalSelectorLeaves
open Row314EnvelopeLocate (Contact Directory locate)
open Row314EnvelopePaths (Claim)
open Row314EnvelopeSelector (Header Tree)
open OriginalNativeOwnerTable (exceptions)

def Good (f : ℕ→Option Contact) := ∀ u z,f u=some z → z.index∉exceptions
def Safe (d : Directory) := ∀ (i : ℕ) (f : ℕ→Option Contact),d[i]?=some f → Good f
def scan : Tree → Bool
  | .leaf i => decide (i∉exceptions)
  | .prior _ => true
  | .two l r => scan l && scan r
  | .three l m r => scan l && scan m && scan r
theorem empty : Safe #[] := by intro i f h;simp at h
theorem push {a : Directory} {f : ℕ→Option Contact} (all : Safe a) (next : Good f) : Safe (a.push f) := by
  intro i g hit
  rw [Array.getElem?_push] at hit
  split at hit
  · cases hit;exact next
  · exact all _ _ hit

theorem sound {header : Header} {prior : Array Claim} {d : Directory} (ready : Safe d)
    {tree : Tree} (pass : scan tree=true) (n : Claim) : Good (locate header prior d tree n) := by
  induction tree generalizing n with
  | leaf i =>
    intro u z found
    simp only [locate] at found
    cases eq : header i with
    | none => simp [eq] at found
    | some h =>
      simp [eq] at found
      subst z
      exact of_decide_eq_true pass
  | prior i =>
    intro u z found
    simp only [locate] at found
    split at found
    next h f had take =>exact ready _ f take _ z found
    next =>cases found
  | two l r left right =>
    obtain ⟨pl,pr⟩:=Bool.and_eq_true_iff.mp pass
    intro u z found
    simp only [locate] at found
    split at found
    · exact left pl _ _ _ found
    · exact right pr _ _ _ found
  | three l m r left mid right =>
    obtain ⟨half,pr⟩:=Bool.and_eq_true_iff.mp pass
    obtain ⟨pl,pm⟩:=Bool.and_eq_true_iff.mp half
    intro u z found
    simp only [locate] at found
    split at found
    · exact left pl _ _ _ found
    · split at found
      · exact mid pm _ _ _ found
      · exact right pr _ _ _ found
#print axioms sound
end CollatzConjecture.OriginalSelectorLeaves
