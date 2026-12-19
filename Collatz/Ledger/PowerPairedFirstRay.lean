import Collatz.Ledger.PowerPairedFoldSlide
import Collatz.Ledger.MixedResiduesMore

/-!
# A forced pair of failed joins above the least failure

At H=m+1 divisible by 512 with H=7 modulo 9, first try
R=243H/64−1.  Acceptance of its conclusion supplies both inputs
of r=(128H−41)/9, whose conclusion leads to the original failure.
The same predicate and the original high prices are used throughout.
-/
namespace CollatzConjecture.PowerPairedPropagation.FirstRay
open PowerPairedGaps (Data U)
open PowerPairedLists (Earlier Off)
open PowerShortWitness (Missing)
open PowerSixBand (First)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)

set_option maxHeartbeats 3600000
set_option maxRecDepth 32000

variable {P : ℕ → Prop} {s : Data} {m u R r : ℕ}

/-- Both inputs of the second join reach precisely the same first output. -/
theorem clocks (hm : m=4608*u+1023) (hR : R=17496*u+3887)
    (hr : r=65536*u+14559) :
    shortcutStep^[12] r=6*R+1 ∧ shortcutStep^[12] (3*r)=6*R+1 ∧
    shortcutStep^[11] (6*r+1)=shortcutStep^[3] m := by
  refine ⟨?_,?_,?_⟩
  · rw [show r=14559+2^12*(16*u) by omega, shortcutIterate_add_pow,
        show shortcutStep^[12] 14559=23323 by decide,
        show shortcutSlope 12 14559=6561 by decide]
    omega
  · rw [show 3*r=43677+2^12*(48*u) by omega, shortcutIterate_add_pow,
        show shortcutStep^[12] 43677=23323 by decide,
        show shortcutSlope 12 43677=2187 by decide]
    omega
  rw [show 6*r+1=87355+2^11*(192*u) by omega, shortcutIterate_add_pow,
      show shortcutStep^[11] 87355=3455 by decide,
      show shortcutSlope 11 87355=81 by decide,
      show m=1023+2^3*(576*u) by omega, shortcutIterate_add_pow,
      show shortcutStep^[3] 1023=3455 by decide,
      show shortcutSlope 3 1023=27 by decide]
  omega

/-- The first failure forces a missing join at one of two exact prices. -/
theorem pair (p : Inv P) (f : First P m) (hm : m=4608*u+1023)
    (hR : R=17496*u+3887) (hr : r=65536*u+14559) :
    Missing P R ∨ Missing P r := by
  obtain ⟨a,b,c⟩ := clocks hm hR hr
  by_cases q : P (6*R+1)
  · right
    refine ⟨by omega,?_,?_,?_⟩
    · rwa [iterate p 12 r,a]
    · rw [iterate p 11 (6*r+1),c,← iterate p 3 m]
      exact f.missing
    rwa [iterate p 12 (3*r),b]
  left
  have er : R=8*(3^5*(9*u+2))-1 := by omega
  rw [er] at q ⊢
  exact FoldSlide.paid p f (n:=9*u+2) (j:=5) (X:=17496*u+3888)
    (by omega) (by omega) (by omega) q

theorem forced (p : Inv P) (f : First P m) (g : 512 ∣ m+1)
    (h : (m+1)%9=7) :
    ∃ n, m<n ∧ Missing P n ∧ (64*(n+1)=243*(m+1) ∨ 9*n+41=128*(m+1)) := by
  obtain ⟨a,ha⟩ := g
  obtain ⟨u,hu⟩ : ∃ u, m=4608*u+1023 := ⟨a/9, by omega⟩
  rcases pair p f hu (R:=17496*u+3887) (r:=65536*u+14559) rfl rfl with x|x
  · exact ⟨_,by omega,x,.inl (by omega)⟩
  exact ⟨_,by omega,x,.inr (by omega)⟩

/-- The first high price is bounded even without a hypothesis on the low price. -/
theorem price (d : U s) (g : 512 ∣ s.m+1) (h : (s.m+1)%9=7) :
    9*s.u+41 ≤ 128*(s.m+1) ∧
    (9*s.c+41 ≤ 128*(s.m+1) ∨
      64*(s.u+1)=243*(s.m+1) ∨ ∃ k : ℕ, 9*(3^k*s.u)+41=128*(s.m+1)) := by
  obtain ⟨n,l,x,eq⟩ := forced d.frame.inv d.frame.first g h
  have forbid (e : Earlier s.m s.w s.u s.c n) := x.middle (.join x.odd e x.start x.last)
  have a : s.u ≤ n := le_of_not_gt fun z => forbid (.inr ⟨l.le,.inl z⟩)
  have b : 9*n+41 ≤ 128*(s.m+1) := by omega
  refine ⟨by omega,?_⟩
  by_cases w : n<s.c
  · have q : ¬Off s.u n := fun o => forbid (.inr ⟨l.le,.inr ⟨o,w⟩⟩)
    unfold Off at q
    push Not at q
    obtain ⟨k,e⟩ := q
    right
    rcases eq with hR|hr
    · left
      cases k with
      | zero => rw [pow_zero,one_mul] at e; omega
      | succ k =>
        rw [pow_succ',mul_assoc] at e
        omega
    exact .inr ⟨k,by rw [e,hr]⟩
  exact .inl (by omega)

/-- When the price reaches 64W+21 the low price is strictly below 2m/9. -/
theorem low (d : U s) (g : 512 ∣ s.m+1) (h : (s.m+1)%9=7)
    (t : 64*s.w+21 ≤ s.u) : 9*s.w < 2*s.m := by
  have := (price d g h).1
  omega

#print axioms clocks
#print axioms pair
#print axioms forced
#print axioms price
#print axioms low
end CollatzConjecture.PowerPairedPropagation.FirstRay
