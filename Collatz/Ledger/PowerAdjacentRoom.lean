import Collatz.Ledger.PowerJointCut
import Collatz.Ledger.PowerAdjacentRules

/-!
# Six simultaneous thresholds at the two old prices

The two original prices stay fixed. Every universal implication
in the smaller pool is witnessed by a finite succession of strict
adjacent steps and paths at the original strict prices.
-/
namespace CollatzConjecture.PowerAdjacentRoom
open PowerAdjacentWalk (In Zone)
open PowerAdjacentRules (Slot src dst rule Prior Gap)
open PowerJointCut (Stable Rule Room Maps Sep Ends joint)
open PowerTwinPrice (Reach Closed Corner Label closed)
set_option maxHeartbeats 4400000
set_option maxRecDepth 65000

def slots : Finset Slot :=
  {(.low,true),(.low,false),(.middle,true),(.middle,false),(.top,true),(.top,false)}

theorem mem (r : Slot) : r ∈ slots := by
  rcases r with ⟨_|_|_,_|_⟩ <;> decide

def test (r : Slot) : Rule := ⟨In r.1,src r,dst r⟩

abbrev Base (d b x z : ℕ) := Closed d b (x-1) (z-1)
abbrev Strict (d b x z : ℕ) (t : Slot → ℕ) := Room (Base d b x z) test slots t
abbrev Path (d b x z : ℕ) (t : Slot → ℕ) := Maps (Strict d b x z t)

variable {d b x z a y m n v u : ℕ} {P : ℕ → Prop} {t : Slot → ℕ} {r : Slot}

theorem stable (d b x z : ℕ) : Stable (Base d b x z) := by
  constructor
  · intro P Q f g
    exact ⟨⟨f.one,g.one⟩,fun j => and_congr (f.inv j) (g.inv j),
      fun j p o k => and_congr (f.left j p o k) (g.left j p o k),
      fun j p o k => and_congr (f.right j p o k) (g.right j p o k),
      fun j o k h => ⟨f.up j o k h.1,g.up j o k h.2⟩,
      fun j o k h => ⟨f.down j o k h.1,g.down j o k h.2⟩⟩
  intro P Q f g
  exact ⟨.inl f.one,fun j => or_congr (f.inv j) (g.inv j),
    fun j p o k => or_congr (f.left j p o k) (g.left j p o k),
    fun j p o k => or_congr (f.right j p o k) (g.right j p o k),
    fun j o k h => h.imp (f.up j o k) (g.up j o k),
    fun j o k h => h.imp (f.down j o k) (g.down j o k)⟩

theorem prior (h : Strict d b x z t P) (r : Slot) : Prior P r (t r) :=
  h.2 r (mem r)

theorem force (p : 0<y) (r : Slot) :
    (test r).Forces (Base d b x z) y ((rule r).cap*y+1) := by
  intro P h n
  obtain ⟨m,e,f⟩:=PowerSixBand.first h.one p n
  obtain ⟨v,l,g⟩:=PowerAdjacentRules.witness r h.inv f
  have a:=Nat.mul_le_mul_left (rule r).cap e
  exact ⟨v,by omega,g⟩

theorem joint_six (g : Corner d b a y x z) (p : 0<y) :
    ∃ t, Sep (Strict d b x z t) a y ∧
      ∀ r, Ends (Strict d b x z t) a y (test r) (t r) := by
  have s : Sep (Base d b x z) a y := ⟨Label d b a x z,closed _ _ _ _ _,.seed,g.out⟩
  obtain ⟨t,q,w⟩:=joint slots (stable d b x z) s (R:=test) (c:=fun r => (rule r).cap*y+1)
    (fun r _ => force p r)
  exact ⟨t,q,fun r => w r (mem r)⟩

inductive Walk (d b x z : ℕ) (t : Slot → ℕ) (a : ℕ) : ℕ → Prop where
  | base {y : ℕ} : Label d b a x z y → Walk d b x z t a y
  | step {r : Slot} {v y : ℕ} : v<t r → In r.1 v →
      Walk d b x z t a (src r v) → Label d b (dst r v) x z y → Walk d b x z t a y

theorem Walk.tail (f : Walk d b x z t a n) (g : Label d b n x z y) :
    Walk d b x z t a y := by
  cases f with
  | base h => exact .base (h.trans g)
  | step l o h p => exact .step l o h (p.trans g)

theorem Walk.sound (f : Walk d b x z t a n) : Path d b x z t a n := by
  intro P p h
  induction f with
  | base g => exact g.sound p.1 h
  | @step r v y l o _ g ih => exact g.sound p.1 (prior p r v l o ih)

theorem certify (d b x z : ℕ) (t : Slot → ℕ) (a : ℕ) :
    Strict d b x z t (Walk d b x z t a) := by
  refine ⟨⟨.base .one,?_,?_,?_,?_,?_⟩,?_⟩
  · intro n
    exact ⟨fun w => w.tail (.hop .seed),fun w => w.tail (.back .seed)⟩
  · intro n p o h
    exact ⟨fun w => w.tail (.left ⟨⟨p,o⟩,.inl h⟩ .seed),
      fun w => w.tail (.right ⟨⟨p,o⟩,.inl h⟩ .seed)⟩
  · intro n p o h
    exact ⟨fun w => w.tail (.left ⟨⟨p,o⟩,.inr h⟩ .seed),
      fun w => w.tail (.right ⟨⟨p,o⟩,.inr h⟩ .seed)⟩
  · exact fun _ o h w => w.tail (.up o h .seed)
  · exact fun _ o h w => w.tail (.down o h .seed)
  exact fun r _ _ l o w => .step (r:=r) l o w .seed

theorem path_iff : Path d b x z t a y ↔ Walk d b x z t a y :=
  ⟨fun f => f _ (certify _ _ _ _ _ _) (.base .seed),Walk.sound⟩

#print axioms mem
#print axioms stable
#print axioms prior
#print axioms force
#print axioms joint_six
#print axioms Walk.tail
#print axioms Walk.sound
#print axioms certify
#print axioms path_iff
end CollatzConjecture.PowerAdjacentRoom
