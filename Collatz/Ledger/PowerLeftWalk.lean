import Collatz.Ledger.PowerLeftRay

/-!
# Finite paths using arbitrarily deep left comparisons

The parameter k is fixed for the whole walk. The allowed comparisons
are exactly L(3^k u) up to a grade budget. A path has no bound on its
length or its ordinary clocks. The minimum budget has a matching
separating predicate at every strictly lower budget.
-/
namespace CollatzConjecture.PowerLeftWalk
open PowerCofactorJoins (left)
open PowerDoorTree (grade)
open PowerLeftRay (Ray)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

def edge (k u : ℕ) := left (3^k*u)

def Grants (P : ℕ → Prop) (k b : ℕ) :=
  ∀ u, 0 < u → grade (edge k u) ≤ b → Q P (edge k u)

inductive Walk (k b : ℕ) : ℕ → ℕ → Prop
  | stay (x : ℕ) : Walk k b x x
  | hop (x : ℕ) : Walk k b x (shortcutStep x)
  | pay (u : ℕ) (p : 0 < u) (h : grade (edge k u) ≤ b) :
      Walk k b (edge k u) (9*edge k u-1)
  | flip {x y : ℕ} : Walk k b x y → Walk k b y x
  | join {x y z : ℕ} : Walk k b x y → Walk k b y z → Walk k b x z

variable {P : ℕ → Prop} {k b c x y z : ℕ}

theorem Walk.mono (l : b ≤ c) (w : Walk k b x y) : Walk k c x y := by
  induction w with
  | stay x => exact .stay _
  | hop x => exact .hop _
  | pay u p h => exact .pay u p (h.trans l)
  | flip _ a => exact .flip a
  | join _ _ a d => exact .join a d

theorem Walk.sound (w : Walk k b x y) (inv : Inv P) (g : Grants P k b) :
    P x ↔ P y := by
  induction w with
  | stay x => rfl
  | hop x => exact inv _
  | pay u p h => exact g u p h
  | flip _ a => exact a.symm
  | join _ _ a d => exact a.trans d

theorem invariant (k b x : ℕ) : Inv (Walk k b x) :=
  fun n => ⟨fun a => .join a (.hop n),fun a => .join a (.flip (.hop n))⟩

theorem available (k b x : ℕ) : Grants (Walk k b x) k b :=
  fun u p h => ⟨fun a => .join a (.pay u p h),fun a => .join a (.flip (.pay u p h))⟩

theorem exact_walk (k b x y : ℕ) :
    Walk k b x y ↔ ∀ P : ℕ → Prop, Inv P → Grants P k b → (P x ↔ P y) := by
  refine ⟨fun w _ i g => w.sound i g,fun a => ?_⟩
  exact (a _ (invariant k b x) (available k b x)).mp (.stay x)

def Reach (k x y : ℕ) := ∃ b, Walk k b x y

theorem inv_reach (k x : ℕ) : Inv (Reach k x) := by
  intro n
  exact ⟨fun ⟨b,w⟩ => ⟨b,(invariant k b x n).mp w⟩,
    fun ⟨b,w⟩ => ⟨b,(invariant k b x n).mpr w⟩⟩

theorem free (k x : ℕ) : Ray (Reach k x) k := by
  intro u p
  let l:=grade (edge k u)
  change Reach k x (edge k u) ↔ Reach k x (9*edge k u-1)
  constructor
  · rintro ⟨b,w⟩
    exact ⟨max b l,.join (w.mono (le_max_left _ _)) (.pay u p (le_max_right _ _))⟩
  rintro ⟨b,w⟩
  exact ⟨max b l,.join (w.mono (le_max_left _ _)) (.flip (.pay u p (le_max_right _ _)))⟩

theorem finite (k : ℕ) (a : 0 < x) (d : 0 < y) : Reach k x y :=
  (PowerLeftRay.universal (inv_reach k x) (free k x) a d).mp ⟨0,.stay x⟩

def price (k x y : ℕ) : ℕ := by
  classical
  exact if a : 0 < x ∧ 0 < y then Nat.find (finite k a.1 a.2) else 0

theorem purchase (k : ℕ) (a : 0 < x) (d : 0 < y) : Walk k (price k x y) x y := by
  classical
  rw [price,dite_eq_left (And.intro a d)]
  exact Nat.find_spec (finite k a d)

theorem cheapest (w : Walk k b x y) : price k x y ≤ b := by
  classical
  unfold price
  split
  · exact Nat.find_min' _ w
  exact Nat.zero_le _

theorem pay (inv : Inv P) (g : Grants P k b) (a : 0 < x) (d : 0 < y)
    (l : price k x y ≤ b) : P x ↔ P y :=
  ((purchase k a d).mono l).sound inv g

theorem obstruction (l : b < price k x y) :
    ∃ P, Inv P ∧ Grants P k b ∧ P x ∧ ¬P y :=
  ⟨_,invariant k b x,available k b x,.stay x,fun w => l.not_ge (cheapest w)⟩

theorem triangle (k : ℕ) (a : 0 < x) (d : 0 < y) (f : 0 < z) :
    price k x z ≤ max (price k x y) (price k y z) :=
  cheapest (.join ((purchase k a d).mono (le_max_left _ _))
    ((purchase k d f).mono (le_max_right _ _)))

theorem subray (a : 0 < x) (d : 0 < y) (l : k ≤ c) : price k x y ≤ price c x y := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le l
  apply cheapest
  apply (exact_walk k (price (k+t) x y) x y).mpr
  intro P i g
  apply (purchase (k+t) a d).sound i
  intro u p h
  rw [edge,pow_add,mul_assoc] at h ⊢
  exact g _ (by positivity) h

#print axioms exact_walk
#print axioms finite
#print axioms purchase
#print axioms pay
#print axioms obstruction
#print axioms triangle
#print axioms subray
end
end CollatzConjecture.PowerLeftWalk
