import Collatz.Ledger.PowerPairedClockContact

/-!
# Paying a clock meeting at the actual site

A hit with a reversed index must respect the minimum. A hit in the
size budget either buys the actual contact, or isolates a smaller
right index with opposite labels on its C and B arms.
-/
namespace CollatzConjecture.PowerPairedPropagation
open PowerPairedGaps (Data U Reverse Pinned)
open PowerCofactorJoins (A B left)
open PowerPairedLists (Earlier)
open PowerPairedHeight (odd_three)
open PowerShortWitness (Missing)
open PowerPairedColumn (Exit)
open PowerLeftRay (iterate)
open Row314CriticalTransfer (Inv)
open PowerPairedThird (inv early minfail)
open PowerBoundaryQuartet (halves)
open Row314TowerZero (minus_line zero_line)

set_option maxHeartbeats 520000
set_option maxRecDepth 6000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


open PowerPairedGaps (Price Affordable Arrives Common)
open PowerCofactorJoins (C right second_iff)
open PowerTradedPrice (factor)
open PowerPairedControls (Fwd)

variable {p n c : ℕ}


/-- The only obstruction to affordability inside the size budget. -/
theorem right_obstruction (d : U s) (sz : 2^40*p≤ s.m) (o : 0<p) :
    s.C p ∨ ∃ v, 0<v ∧ s.d=right v ∧ 4608*factor v*v≤p ∧ s.P (B v) ∧ ¬s.P (C v) := by
  by_cases e : ∀ v, 0<v → s.d=right v → p<4608*factor v*v
  · exact .inl ⟨o,sz,e⟩
  push Not at e
  obtain ⟨v,k,a₀,e₀⟩:=e
  have g:=Nat.mul_le_mul_right v (PowerTradedPrice.band v).1
  have f : v<4608*factor v*v:=by
    rw [mul_assoc]
    omega
  have low : s.P (B v):=d.frame.pay_right k a₀ k (by unfold A; omega) f
  refine .inr ⟨v,k,a₀,e₀,low,?_⟩
  intro y₀
  apply d.frame.fail
  rw [a₀,second_iff d.frame.inv k]
  exact iff_of_true y₀ low

theorem pay_exceptions (d : U s) (sz : 2^40*p≤ s.m) (o : 0<p)
    (h₀ : ∀ v, 0<v → s.d=right v → 4608*factor v*v≤p → s.P (C v)) : s.C p := by
  rcases right_obstruction d sz o with g|⟨v,k₀,a₀,e₀,_,bad⟩
  · exact g
  exact (bad (h₀ v k₀ a₀ e₀)).elim

theorem buy_first (d : U s) (w₀ : s.m+1=2^41*p) (e : 4*t+1=3^40*p)
    (r₀ : shortcutStep^[k] (9*t+1)=shortcutStep^[k] (9*t+2))
    (h₀ : ∀ v, 0<v → s.d=right v → 4608*factor v*v≤p → s.P (C v)) :
    Affordable s :=
  ⟨p,⟨s.m,d.start.2.1,(pair_clock e w₀ r₀).common⟩,
    pay_exceptions d (by clear e; omega) (by clear e; omega) h₀⟩

/-- No helper permission is required between a failure and the exit. -/
theorem rejected_contact (d : U s) (h₀ : ¬s.P (9*t+2))
    (e : 4*t+1=3^40*p) (r₀ : Common (9*t+1) (9*t+2)) : ¬s.P (B p) := by
  intro b₀
  exact h₀ ((r₀.labels d.frame.inv).mp (((J_clock e).labels d.frame.inv).mp b₀))

theorem compress_contact (d : U s) (h₀ : ¬s.P (9*t+2))
    (e : 4*t+1=3^40*(9^i*b)) (o : 0<b) (r₀ : Common (9*t+1) (9*t+2)) :
    ¬s.P (B (8^i*b)) :=
  fun g => rejected_contact d h₀ e r₀ ((PowerPairedContact.replace_nines d.frame.inv o i).mpr g)

/-- Gap B. Excludes all cheaper exits, including those only cheaper
    after compression. No height assumption or right test is needed. -/
theorem reverse_bound (d : U s) (r₁ : Reverse s q) (h₀ : ¬s.P (9*t+2))
    (e : 4*t+1=3^40*(9^i*b)) (o : 0<b) (r₀ : Common (9*t+1) (9*t+2)) :
    q≤8^i*b :=
  (d.pin r₁).minimum (by positivity) (compress_contact d h₀ e o r₀)

/-- Gap A on all rejected exits, with the exact outstanding right label. -/
theorem stepped_contact (d : U s) (h₀ : ¬s.P (9*t+2))
    (e : 4*t+1=3^40*(9^i*b)) (o : 0<b) (r₀ : Common (9*t+1) (9*t+2))
    (sz : 2^40*(8^i*b)≤ s.m) :
    (∃ q, q≤8^i*b ∧ Pinned s q) ∨
    ∃ v, 0<v ∧ s.d=right v ∧ 4608*factor v*v≤8^i*b ∧ s.P (B v) ∧ ¬s.P (C v) := by
  rcases right_obstruction d sz (by positivity) with g|z₀
  · exact .inl (d.locate g (compress_contact d h₀ e o r₀))
  exact .inr z₀

theorem buy_folded (d : U s) (h₀ : ¬s.P (9*t+2)) (e : 4*t+1=3^40*(9^i*b))
    (o : 0<b) (a₀ : u%2=1) (a₁ : t=4^l*u) (a₂ : 3*(3^l*u)+1=2^h*z)
    (a₃ : 3^h*z%4=3) (sz : 2^40*(8^i*b)≤ s.m)
    (r₀ : ∀ v, 0<v → s.d=right v → 4608*factor v*v≤8^i*b → s.P (C v)) :
    Affordable s :=
  d.affordable_iff.mpr ⟨8^i*b,pay_exceptions d sz (by positivity) r₀,
    compress_contact d h₀ e o ⟨_,_,fold_exit a₀ a₁ a₂ a₃⟩⟩

#print axioms right_obstruction
#print axioms pay_exceptions
#print axioms buy_first
#print axioms rejected_contact
#print axioms compress_contact
#print axioms reverse_bound
#print axioms stepped_contact
#print axioms buy_folded
end CollatzConjecture.PowerPairedPropagation
