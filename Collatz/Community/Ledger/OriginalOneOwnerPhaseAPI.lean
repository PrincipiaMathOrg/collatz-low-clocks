import Collatz.Community.Ledger.OriginalSelectorLeaves
namespace CollatzConjecture.OriginalOneOwnerPhaseAPI
open Row314EnvelopeLocate (Contact Directory locate)
open Row314EnvelopePaths (Claim)
open Row314EnvelopeSelector (Header Tree)
open Row314EnvelopeFootprintCover (sub)
open private parameter from Collatz.Community.Ledger.Row314EnvelopeLocate
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

def Good (f : ℕ→Option Contact) := ∀ u z,f u=some z → z.index=1958 → z.parameter%3=1
def Safe (d : Directory) := ∀ (i : ℕ) (f : ℕ→Option Contact),d[i]?=some f → Good f
def scan (header : Header) : Tree → Claim → Bool
  | .leaf i,n => if i=1958 then match header i with
      | none => true
      | some d => decide (offset d.form n.form%3=1 ∧ stride d.form n.form%3=0)
    else true
  | .prior _,_ => true
  | .two l r,n => scan header l (sub n 0 2) && scan header r (sub n 1 2)
  | .three l m r,n => scan header l (sub n 0 3) && scan header m (sub n 1 3) && scan header r (sub n 2 3)
theorem empty : Safe #[] :=by intro i f h;simp at h
theorem push {a : Directory} {f : ℕ→Option Contact} (all : Safe a) (next : Good f) : Safe (a.push f) :=by
  intro i g hit
  rw [Array.getElem?_push] at hit
  split at hit
  · cases hit;exact next
  · exact all _ _ hit

theorem sound {header : Header} {prior : Array Claim} {d : Directory} (ready : Safe d)
    {tree : Tree} (n : Claim) (ok : scan header tree n=true) : Good (locate header prior d tree n) :=by
  induction tree generalizing n with
  | leaf i =>
    intro u z found idx
    cases h : header i with
    | none =>simp [locate,h] at found
    | some desc =>
      simp [locate,h] at found
      subst z
      change i=1958 at idx
      subst i
      have cap : offset desc.form n.form%3=1 ∧ stride desc.form n.form%3=0 :=by simpa [scan,h] using ok
      change (offset desc.form n.form+stride desc.form n.form*u)%3=1
      simp [Nat.add_mod,Nat.mul_mod,cap.1,cap.2]
  | prior i =>
    intro u z found
    simp only [locate] at found
    split at found
    next h f had take =>exact ready _ f take _ z found
    next =>cases found
  | two l r left right =>
    obtain ⟨pl,pr⟩:=Bool.and_eq_true_iff.mp ok
    intro u z found
    simp only [locate] at found
    split at found
    · exact left _ pl _ _ found
    · exact right _ pr _ _ found
  | three l m r left mid right =>
    obtain ⟨half,pr⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨pl,pm⟩:=Bool.and_eq_true_iff.mp half
    intro u z found
    simp only [locate] at found
    split at found
    · exact left _ pl _ _ found
    · split at found
      · exact mid _ pm _ _ found
      · exact right _ pr _ _ found
#print axioms sound
end CollatzConjecture.OriginalOneOwnerPhaseAPI
