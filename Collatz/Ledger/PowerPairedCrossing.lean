import Collatz.Ledger.PowerPairedHeight

/-!
# A common label for the two premises and the strict walks

Use the original eight directed cutoffs and both physical prices.
Choose a least missing middle only after forming the union of Walks.
The inductive derivation may change its originating input at a join.
-/
namespace CollatzConjecture.PowerPairedHeight
open PowerPairTransfer (Inv)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Walk Path Input Output Bridge Anchor Balance Strict certify path_iff)
open PowerPhaseBoundary (Demand)
open PowerTwinPrice (Site Buy)
open PowerSquareFirst (Limit)
open PowerInterior (Residual)
open PowerSixBand (First)
open PowerShortWitness (Missing)
set_option maxHeartbeats 4600000
set_option maxRecDepth 65000

inductive Derive (d b x z m : ℕ) (t : Slot → ℕ) (w : ℕ) : ℕ → Prop where
  | input {n} : Input x z m t n → Derive d b x z m t w n
  | single : Derive d b x z m t w w
  | triple : Derive d b x z m t w (3*w)
  | walk {n l} : Derive d b x z m t w n → Walk d b x z t n l → Derive d b x z m t w l
  | join {r} : r%2=1 → r<w → Derive d b x z m t w r → Derive d b x z m t w (3*r) →
      Derive d b x z m t w (6*r+1)

def Win (d b x z m : ℕ) (t : Slot → ℕ) (w : ℕ) :=
  ∃ n, (Output x z m t n ∨ n=6*w+1) ∧ Derive d b x z m t w n

def Common (d b x z m : ℕ) (t : Slot → ℕ) (n : ℕ) :=
  ∃ a, Input x z m t a ∧ Walk d b x z t a n

variable {d b x z m n a y h v k l j w u r : ℕ} {t : Slot → ℕ} {s : Bool}

theorem Derive.inv : Inv (Derive d b x z m t w) := by
  intro i
  exact ⟨fun q => q.walk (.base (.hop .seed)),fun q => q.walk (.base (.back .seed))⟩

theorem Derive.early : Early (Derive d b x z m t w) w :=
  fun _ o e => .join o e

/-- Both proofs may use the original strict rules and earlier joins. -/
theorem Derive.lift (o : u%2=1) (e : Index s k u r) (p : r<w)
    (a : Derive d b x z m t w u) (c : Derive d b x z m t w (side s (3^k*u))) :
    Derive d b x z m t w (side s (3^(k+1)*u)) :=
  transfer Derive.inv Derive.early o e p a c

theorem win_of_index (hi : 7 ≤ m) (o : u%2=1) (f : m=3^(k+1)*u) (e : Index s k u r)
    (p : r<w) : Win d b x z m t w := by
  obtain ⟨a,c⟩:=small hi o f s
  have g : Derive d b x z m t w (side s (3^(k+1)*u)) :=
    Derive.lift o e p (.input (.inl a)) (.input (.inl c))
  rw [← f] at g
  refine ⟨_,.inl ?_,g⟩
  cases s
  · exact .inr (.inr (.inr (.inl rfl)))
  exact .inr (.inr (.inl rfl))

theorem Common.input (f : Input x z m t a) : Common d b x z m t a :=
  ⟨a,f,.base .seed⟩

theorem Common.move (g : Common d b x z m t a) (p : Path d b x z t a y) :
    Common d b x z m t y := by
  obtain ⟨c,h,f⟩:=g
  exact ⟨c,h,p _ (certify _ _ _ _ _ _) f⟩

theorem Common.strict (hi : 1 < m) : Strict d b x z t (Common d b x z m t) := by
  refine ⟨⟨input (.inl ⟨by decide,hi⟩),?_,?_,?_,?_,?_⟩,?_⟩
  · exact fun n => ⟨fun g => g.move (fun _ q => (q.1.inv n).mp),
      fun g => g.move (fun _ q => (q.1.inv n).mpr)⟩
  · exact fun i p o e => ⟨fun g => g.move (fun _ q => (q.1.left i p o e).mp),
      fun g => g.move (fun _ q => (q.1.left i p o e).mpr)⟩
  · exact fun i p o e => ⟨fun g => g.move (fun _ q => (q.1.right i p o e).mp),
      fun g => g.move (fun _ q => (q.1.right i p o e).mpr)⟩
  · exact fun i o e g => g.move (fun _ q => q.1.up i o e)
  · exact fun i o e g => g.move (fun _ q => q.1.down i o e)
  exact fun s mem i e h g => g.move (fun _ q => q.2 s mem i e h)

theorem Common.out (no : ¬Bridge d b x z m t) (o : Output x z m t y) :
    ¬Common d b x z m t y := by
  rintro ⟨a,h,g⟩
  exact no ⟨a,y,h,o,g⟩

theorem Common.first (hi : 1 < m) (no : ¬Bridge d b x z m t) :
    First (Common d b x z m t) m :=
  ⟨hi,out no (.inr (.inr (.inl rfl))),fun _ p e => input (.inl ⟨p,e⟩)⟩

theorem Derive.sound (f : Derive d b x z m t w n)
    (g : Missing (Common d b x z m t) w) (p : Early (Common d b x z m t) w) :
    Common d b x z m t n := by
  induction f with
  | input h => exact Common.input h
  | single => exact g.start
  | triple => exact g.last
  | walk _ q ih => exact ih.move q.sound
  | join o l _ _ a c => exact p _ o l a c

theorem blocked (no : ¬Bridge d b x z m t) (g : Missing (Common d b x z m t) w)
    (p : Early (Common d b x z m t) w) : ¬Win d b x z m t w := by
  rintro ⟨n,f,h⟩
  have y:=h.sound g p
  rcases f with a|rfl
  · exact Common.out no a y
  exact g.middle y

/-- The original common cut, with the entire family of cheaper calls removed.
    The last universally quantified disjunction remains open. -/
theorem joint_iff : (NoNontrivialCycle ∧ NoDivergentOrbit) ↔
    ∀ d b a y x z h v k l j t m w, Demand d → Site d b a y x z h v k l j →
      Limit d b a x z h v k l → Anchor d b a y x z t m → Balance d b a x z m t →
      Residual x z m t → x≤203*m → z≤769*m → Allowed m w →
      Buy d b a x z v k j ∨ Win d b x z m t w := by
  rw [PowerInterior.joint_iff]
  constructor
  · intro ok d b a y x z h v k l j t m w g s e f c r _ _ _
    rcases ok d b a y x z h v k l j t m g s e f c r with q|⟨i,n,p,o,u⟩
    · exact .inl q
    exact .inr ⟨n,.inl o,.walk (.input p) u⟩
  intro solve d b a y x z h v k l j t m g s e f c r
  by_cases no : Bridge d b x z m t
  · exact .inr no
  have hi:=f.price.high
  have st : Strict d b x z t (Common d b x z m t) := Common.strict (by omega)
  have fst:=Common.first (by omega) no
  have u : x≤203*m := le_of_not_gt fun p =>
    fst.missing (PowerInterior.cheap st (by omega) (.inl p))
  have v₀ : z≤769*m := le_of_not_gt fun p =>
    fst.missing (PowerInterior.cheap st (by omega) (.inr (.inl p)))
  obtain ⟨w,h₀,h₁,h₂⟩:=select st.1.inv fst
  exact .inl ((solve _ _ _ _ _ _ _ _ _ _ _ _ _ _ g s e f c r u v₀ h₀).resolve_right
    (blocked no h₁ h₂))

#print axioms Derive.inv
#print axioms Derive.early
#print axioms Derive.lift
#print axioms win_of_index
#print axioms Common.input
#print axioms Common.move
#print axioms Common.strict
#print axioms Common.out
#print axioms Common.first
#print axioms Derive.sound
#print axioms blocked
#print axioms joint_iff
end CollatzConjecture.PowerPairedHeight
