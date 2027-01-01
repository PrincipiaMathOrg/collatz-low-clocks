import Collatz.Ledger.PowerPairedMultiple

/-!
# Locating a failed minus-five contact in the two real orders

All assertions concern the same separating label, with the two old strict
prefixes. In particular a turn failure in either order is a failure to
double at A, because the comparison L(2v) is strictly cheaper there.
-/

namespace CollatzConjecture.PowerPairedContact
open PowerCofactorJoins (A B C left turn right first_iff second_iff third_iff)
open PowerDoorDrop (doorL doorT doorR)
open PowerTradedPrice (cap capL capR capT factor)
open PowerTradedRank (rank)
open PowerSixBand (First)
open Row314CriticalTransfer (Link Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 6000000
set_option maxRecDepth 62000
set_option exponentiation.threshold 8192

structure Frame (P : ℕ → Prop) (d b m : ℕ) : Prop where
  first : First P m
  inv : Inv P
  link : Link rank d PowerDoorOrder.rank b
  one : Below rank P d
  two : Below PowerDoorOrder.rank P b
  fail : ¬Q P d

/-- The second prefix might have a representative outside the three families. -/
structure Located (P : ℕ → Prop) (d b p v : ℕ) : Prop where
  buyer : d=left v
  pos : 0<v
  upper : v≤p
  low : P (A v)
  bad : ¬P (B v)
  before : ∀ s, 0<s → s<v → P (B s)
  other : ∀ j, 0<j → b≠turn j

variable {P : ℕ → Prop} {d b m p v s : ℕ}

theorem Frame.other (h : Frame P d b m) : ¬Q P b :=
  fun q => h.fail ((h.link.agreement h.inv h.one h.two).mpr q)

theorem Frame.table (h : Frame P d b m) : PowerTradedRank.Tab P d :=
  PowerTradedRank.table h.link.active h.one

/-- These two strict inequalities are used in different physical orders. -/
theorem before_turn (k : 0<v) (f : 0<s) (l : s≤2*v) :
    cap (left s)<cap (turn v) ∧
    PowerDoorTree.grade (left s)<PowerDoorTree.grade (turn v) := by
  rw [capL f,capT k,PowerDoorTree.gradeL f,PowerDoorTree.gradeT k]
  unfold left turn
  omega

theorem Frame.turn_prefix (h : Frame P d b m) (k : 0<v)
    (e : d=turn v ∨ b=turn v) (f : 0<s) (l : s≤2*v) : Q P (left s) := by
  rcases e with rfl|rfl
  · exact h.table _ (doorL f) (before_turn k f l).1
  exact PowerDoorOrder.all_lower h.link.flip.active (doorT k) h.two
    (doorL f) (before_turn k f l).2

theorem Frame.turn_failure (h : Frame P d b m) (k : 0<v)
    (e : d=turn v ∨ b=turn v) : ¬(P (A (2*v)) ↔ P (A v)) := by
  have fail : ¬Q P (turn v) := by
    rcases e with rfl|rfl
    · exact h.fail
    exact h.other
  have lo := h.turn_prefix k e (by omega) (le_refl (2*v))
  exact fun q => fail ((third_iff h.inv k).mpr
    (((first_iff h.inv (by omega)).mp lo).trans q))

theorem Frame.turn_min (h : Frame P d b m) (k : 0<v)
    (e : d=turn v ∨ b=turn v) : m≤A (2*v) := by
  by_contra! big
  apply h.turn_failure k e
  unfold A at *
  exact iff_of_true (h.first.earlier _ (by omega) big)
    (h.first.earlier _ (by omega) (by omega))

theorem Frame.pay_turn (h : Frame P d b m) (k : 0<v)
    (e : d=turn v ∨ b=turn v) (f : 0<p) (sm : A p < m) : P (B p) := by
  have lo:=h.turn_min k e
  apply ((first_iff h.inv f).mp
    (h.turn_prefix k e f (by unfold A at *;omega))).mpr
  exact h.first.earlier _ (by unfold A;omega) sm

theorem Frame.right_min (h : Frame P d b m) (k : 0<v)
    (e : d=right v) : m≤C v := by
  subst d
  by_contra! big
  apply h.fail
  apply (second_iff h.inv k).mpr
  unfold B C at *
  exact iff_of_true (h.first.earlier _ (by omega) big)
    (h.first.earlier _ (by omega) (by omega))

/-- The endpoint is strict: the affine offsets decide which side owns the tie. -/
theorem right_price (k : 0<v) (f : 0<p) :
    cap (left p)<cap (right v) ↔ p<4608*factor v*v := by
  rw [capL f,capR k]
  have g:=PowerTradedPrice.band v
  have e : right v+877166=9*2^80*v := by unfold right;omega
  have a:=congrArg (fun x => 36864*factor v*x) e
  change 36864*factor v*(right v+877166)=36864*factor v*(9*2^80*v) at a
  have c : 36864*factor v*right v + (36864*877166)*factor v =
      (36864*9*2^80)*(factor v*v) := by
    calc
      _ = 36864*factor v*(right v+877166) := by ring
      _ = _ := a.trans (by ring)
  rw [mul_assoc 4608]
  unfold left
  omega

theorem Frame.pay_right (h : Frame P d b m) (k : 0<v) (e : d=right v)
    (f : 0<p) (sm : A p < m) (l : p<4608*factor v*v) : P (B p) := by
  subst d
  have eq:=h.table _ (doorL f) ((right_price k f).mpr l)
  exact ((first_iff h.inv f).mp eq).mpr (h.first.earlier _ (by unfold A;omega) sm)

theorem Frame.locate (h : Frame P d b m) (f : 0<p) (sm : A p < m)
    (cost : ∀ v, 0<v → d=right v → p<4608*factor v*v)
    (bad : ¬P (B p)) : ∃ v, Located P d b p v := by
  obtain ⟨v,k,e|e|e⟩:=PowerTradedRank.member h.link.active
  · subst d
    have clear (s : ℕ) (a : 0<s) (l : s<v) (b : s≤p) : P (B s) := by
      have q:=h.table _ (doorL a) (by rw [capL a,capL k];unfold left;omega)
      apply ((first_iff h.inv a).mp q).mpr
      exact h.first.earlier _ (by unfold A;omega) (by unfold A at *;omega)
    have l : v≤p := le_of_not_gt fun g => bad (clear p f g le_rfl)
    have low:=h.first.earlier (A v) (by unfold A;omega) (by unfold A at *;omega)
    exact ⟨v,rfl,k,l,low,fun q => h.fail ((first_iff h.inv k).mpr (iff_of_true q low)),
      fun s a j => clear s a j (by omega),
      fun j a eq => bad (h.pay_turn a (.inr eq) f sm)⟩
  · exact (bad (h.pay_right k e f sm (cost v k e))).elim
  exact (bad (h.pay_turn k (.inl e) f sm)).elim

theorem Frame.scale (h : Frame P d b m) (k : 0<v) (e : d=right v)
    (l : 2^63*p≤288*factor v*m) : p<4608*factor v*v := by
  have a:=h.right_min k e
  have f:=PowerTradedPrice.band v
  have b : m<2^67*v := by unfold C at a;omega
  have c := lt_of_le_of_lt l (Nat.mul_lt_mul_of_pos_left b (show 0<288*factor v by omega))
  rw [show 288*factor v*(2^67*v)=2^63*(4608*factor v*v) by ring] at c
  omega

theorem Frame.locate_small (h : Frame P d b m) (f : 0<p) (l : 2^63*p≤74016*m)
    (bad : ¬P (B p)) : ∃ v, Located P d b p v := by
  apply h.locate f (by unfold A;omega) _ bad
  intro v k e
  exact h.scale k e (l.trans (Nat.mul_le_mul_right _ (by
    have b:=PowerTradedPrice.band v
    omega)))

#print axioms Frame.other
#print axioms Frame.table
#print axioms before_turn
#print axioms Frame.turn_prefix
#print axioms Frame.turn_failure
#print axioms Frame.turn_min
#print axioms Frame.pay_turn
#print axioms Frame.right_min
#print axioms right_price
#print axioms Frame.pay_right
#print axioms Frame.locate
#print axioms Frame.scale
#print axioms Frame.locate_small
end CollatzConjecture.PowerPairedContact
