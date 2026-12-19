import Collatz.Community.Ledger.SuffixSafeCompressedRuns
import Collatz.Community.Ledger.SuffixSafeBandDefectWitness

namespace CollatzConjecture.SuffixSafeWallet.AffineWalks
open Function CompressedRuns
abbrev Line := ℕ × ℕ
def value (p : Line) (k : ℕ) := p.1+p.2*k

def stepOK (a b : Line) : Bool := decide
  (0<a.1 ∧ a.2%2=0 ∧ shortcutStep a.1=b.1 ∧ shortcutSlope 1 a.1*(a.2/2)=b.2)

private theorem step_sound {a b : Line} (h : stepOK a b=true) (k : ℕ) :
    0<value a k ∧ shortcutStep (value a k)=value b k := by
  obtain ⟨pos,ev,base,sl⟩ := of_decide_eq_true h
  have twice : 2*(a.2/2)=a.2 := by omega
  have form : a.1+2^1*((a.2/2)*k)=value a k := by
    unfold value
    rw [pow_one,←Nat.mul_assoc,twice]
  have run := shortcutIterate_add_pow 1 a.1 ((a.2/2)*k)
  rw [form] at run
  simp only [Function.iterate_one,base,←Nat.mul_assoc,sl] at run
  exact ⟨by unfold value; omega,run⟩

private theorem link {a b : Line} (h : (stepOK a b || stepOK b a)=true) (k : ℕ) :
    ∃ d : Dart (value a k) (value b k), d.col.price=0 := by
  simp only [Bool.or_eq_true] at h
  rcases h with f | r
  · obtain ⟨pos,e⟩ := step_sound f k
    rw [←e]
    exact ⟨.forward (.ordinary _ pos),rfl⟩
  · obtain ⟨pos,e⟩ := step_sound r k
    rw [←e]
    exact ⟨.backward (.ordinary _ pos),rfl⟩

def checked (low last x : Line) : List Line → Bool
  | [] => decide (low.1≤x.1 ∧ low.2≤x.2 ∧ x=last)
  | y::ys => decide (low.1≤x.1 ∧ low.2≤x.2) && (stepOK x y || stepOK y x) && checked low last y ys

theorem realize (low last x : Line) (xs : List Line) (h : checked low last x xs=true) (k : ℕ) :
    ∃ p : Walk (value x k) (value last k), p.length=xs.length ∧ p.allBelow 1 ∧
      value low k ≤ minimum p := by
  induction xs generalizing x with
  | nil =>
    obtain ⟨a,b,rfl⟩ := of_decide_eq_true h
    exact ⟨.nil _,rfl,trivial,Nat.add_le_add a (Nat.mul_le_mul_right k b)⟩
  | cons y ys ih =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨a,b⟩,edge⟩,rest⟩ := h
    obtain ⟨d,dc⟩ := link edge k
    obtain ⟨p,len,free,lowest⟩ := ih y rest
    refine ⟨.cons d p,?_,⟨by omega,free⟩,le_min (Nat.add_le_add a (Nat.mul_le_mul_right k b)) lowest⟩
    simp only [Walk.length,List.length_cons,len]

end CollatzConjecture.SuffixSafeWallet.AffineWalks
