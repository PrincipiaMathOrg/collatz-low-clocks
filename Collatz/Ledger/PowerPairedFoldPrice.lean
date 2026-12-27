import Collatz.Ledger.PowerPairedFoldChild

/-!
# A price paid by a smaller rejected inverse

The forward charge and the prices of all eligible preceding losses
live in the same natural numbers. No first index or selected path
enters the definition. The predicate P is held fixed throughout.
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

set_option maxHeartbeats 1700000
set_option maxRecDepth 11000

variable {s : Data} {P : ℕ → Prop} {q t u v l w a b j i k r x y h z : ℕ}


open PowerPairedGaps (Price Affordable Arrives Common)
open PowerCofactorJoins (C right second_iff)
open PowerTradedPrice (factor)
open PowerPairedControls (Fwd)

variable {p n c : ℕ}


inductive Quote (P : ℕ → Prop) (x : ℕ) : ℕ → Prop where
  | forward : Quote P x (charge x)
  | prior {v k : ℕ} (f : Loss P v) (c : 4*v+1=3^k*toll v)
      (h : 2^(k+1)*toll v≤3*x) (j₀ : Child v x) : Quote P x (toll v)

theorem listed (P : ℕ → Prop) (x : ℕ) : ∃ y, Quote P x y := ⟨_,.forward⟩

noncomputable def fare (P : ℕ → Prop) (x : ℕ) : ℕ := by
  classical
  exact Nat.find (listed P x)

theorem fare_spec (P : ℕ → Prop) (x : ℕ) : Quote P x (fare P x) := by
  classical
  exact Nat.find_spec (listed P x)

theorem fare_le (f : Quote P x y) : fare P x≤y := by
  classical
  exact Nat.find_min' (listed P x) f

theorem Quote.first (f : Quote s.P a y) (d : U s) (e : s.m=3*a) :
    y=charge a := by
  cases f with
  | forward => rfl
  | prior g c h _ => have p:=g.floor d c;omega

theorem fare_first (d : U s) (e : s.m=3*a) : fare s.P a=charge a :=
  (fare_spec s.P a).first d e

theorem Lowest.quoted (f : Lowest s t) (d : U s) (b₀ : Break s x)
    (q₀ : Quote s.P x y) : toll t≤y := by
  cases q₀ with
  | forward =>
    obtain ⟨k,z,_,p,c⟩:=account x
    have o:=b₀.odd
    have p₀ : 3*x+1=2^(k+1)*z:=by rw [pow_succ',mul_assoc,← p];omega
    rw [← c]
    exact (f.trit d b₀ p₀).trans (Nat.le_mul_of_pos_left _ (by positivity))
  | prior g _ _ _ => exact f.least _ g

theorem Lowest.fare_bound (f : Lowest s t) (d : U s) (b₀ : Break s x) :
    toll t≤fare s.P x := f.quoted d b₀ (fare_spec _ _)

theorem Restart.discount (r₀ : Restart s a v) (g : Break s a)
    (h₀ : a<x) (c₀ : Child v x) : fare s.P x≤toll v := by
  obtain ⟨k,z,p⟩:=r₀.invoice g.odd
  exact fare_le (.prior r₀.loss p (by omega) c₀)

theorem Restart.renew (r₀ : Restart s a v) (g : Break s a)
    (p : 3∣a ∨ s.P (9*a)) (w₀ : toll v<fare s.P a) :
    ∃ x, Break s x ∧ Child v x ∧ (x<a ∨ a<x ∧ fare s.P x<fare s.P a) := by
  obtain ⟨x,b₀,n₀,c₀⟩:=r₀.child g p
  refine ⟨x,b₀,c₀,?_⟩
  rcases lt_or_gt_of_ne n₀ with h₀|h₀
  · exact .inr ⟨h₀,(r₀.discount g h₀ c₀).trans_lt w₀⟩
  exact .inl h₀

theorem Restart.first_cut (r₀ : Restart s a v) (d : U s) (e : s.m=3*a) :
    3*toll v≤fare s.P a ∧ (s.m%8=7 → toll v<toll a) := by
  have g:=(PowerTriplingBand.at_first d.frame.inv d.frame.first).bits
  obtain ⟨k,b₀,c₀⟩:=r₀.invoice (at_minimum d e).1.odd
  have h₀ : 1≤k := by
    by_contra! y₀
    rw [show k=0 by omega] at b₀
    have j₀:=toll_odd v
    norm_num at b₀
    omega
  have u₀:=Nat.mul_le_mul_right (toll v)
    (Nat.pow_le_pow_right (by decide : 0<3) h₀)
  rw [pow_one,← c₀] at u₀
  rw [fare_first d e,r₀.value]
  exact ⟨u₀,fun _ => (r₀.first d e (by omega)).2.2⟩

/-- No restriction on the binary height of v. -/
theorem first_discount (d : U s) (e : s.m=3*a) :
    Break s a ∧ ∃ v x, Restart s a v ∧ Child v x ∧ Break s x ∧ a<x ∧
      fare s.P x≤toll v ∧ 3*toll v≤fare s.P a ∧ fare s.P x<fare s.P a ∧
      (s.m%8=7 → toll v<toll a) := by
  obtain ⟨g,v,r₀⟩:=at_minimum d e
  obtain ⟨x,b₀,h₀,c₀⟩:=r₀.first_child d e
  obtain ⟨l₀,y₀⟩:=r₀.first_cut d e
  have q₀:=r₀.discount g h₀ c₀
  have w₀:=toll_pos v
  exact ⟨g,v,x,r₀,c₀,b₀,h₀,q₀,l₀,by omega,y₀⟩

#print axioms listed
#print axioms fare_spec
#print axioms fare_le
#print axioms Quote.first
#print axioms fare_first
#print axioms Lowest.quoted
#print axioms Lowest.fare_bound
#print axioms Restart.discount
#print axioms Restart.renew
#print axioms Restart.first_cut
#print axioms first_discount
end CollatzConjecture.PowerPairedPropagation
