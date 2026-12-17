import Collatz.Ledger.PowerTradedContact

/-!
# Arbitrary signed centres on either side

At a wide right input either arm may first take an arbitrary
funded path. The final contact can be different on each arm.
In particular neither signed entry is required to arrive at
the same cycle, time or trit phase as its partner.
-/
namespace CollatzConjecture.PowerTradedJoin
open PowerTradedPrice (cap Wide)
open PowerTradedRank (Tab rank discharge)
open PowerTradedReplay (wide)
open PowerTradedContact (Room signed)
open PowerSignedLifts (Entry size)
open PowerNormalizedDoors (pair)
open PowerCofactorJoins (A B C right second)
open PowerDoorDrop (doorR)
open PowerBridgeChain (Chain)
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open ThreeLowPairRank (Q)
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

variable {P : ℕ → Prop} {u w x y v m H d : ℕ}

inductive Exit (u w x : ℕ) : Prop
  | path : Chain (2^28*u) x (A w) → Exit u w x
  | entry {m z H y : ℕ} : Chain (2^28*u) x y →
      Entry m z H → z≤1 → (z=1 → m≠25) →
      y+m=2^H*(3^z*w) → Room u H w → Exit u w x
  | right_edge {v : ℕ} : Chain (2^28*u) x (C v) → 0<v → cap (right v)<cap (right u) →
      Chain (2^28*u) (B v) (A w) → Exit u w x

theorem attach (p : 0<u) (s : Wide u) (q : 0<w) (a : Exit u w x)
    (i : Inv P) (g : Tab P (right u)) : P x ↔ P (A w) := by
  have h:=wide p s g
  cases a with
  | path c => exact c.agree i h
  | entry c f j n e b => exact (c.agree i h).trans (signed p s q b f j n e i g)
  | right_edge c t b l =>
    exact (c.agree i h).trans ((second i t (g _ (doorR t) b)).trans (l.agree i h))

def Test (d : ℕ) := ∃ u, d=right u ∧ 0<u ∧ Wide u ∧ ∃ w, 0<w ∧
  Exit u w (3^42*u-5) ∧ Exit u w (3*(3^42*u)-25)

theorem covered (f : Test d) (i : Inv P) (l : Below rank P d) : Q P d := by
  obtain ⟨u,rfl,p,s,w,q,a,b⟩:=f
  refine discharge (doorR p) (fun _ j g => ?_) i l
  exact (pair .R j p).mpr ((attach p s q a j g).trans (attach p s q b j g).symm)

private theorem shift (n m : ℕ) (t : 9≤n) : 3*n-25+(3*m+10)=3*(n-5+m) := by omega

theorem all_entries (p : 0<u) (s : Wide u) (q : 0<w) (f : Entry m 0 H)
    (g : Entry (3*m+10) 1 H) (e : 3^42*u-5+m=2^H*w) : Test (right u) := by
  have a:=size f
  have b:=Nat.le_mul_of_pos_right (2^H) q
  have z : 9≤3^42*u := le_trans (by decide : 9≤3^42) (Nat.le_mul_of_pos_right _ p)
  have n:=PowerTradedSeventeen.native s (le_trans (by decide) a.1) e p
  have r : Room u H w := by unfold Room;omega
  refine ⟨u,rfl,p,s,w,q,?_,?_⟩
  · exact .entry (Chain.refl _ _) f (by decide) (by simp) (by rw [pow_zero,one_mul];exact e) r
  exact .entry (Chain.refl _ _) g (by decide) (fun _ => by omega)
    (by rw [shift _ _ z,e,pow_one,mul_left_comm]) r

theorem paid (p : 0<u) (s : Wide u) (q : 0<w) (f : Entry m 0 H)
    (g : Entry (3*m+10) 1 H) (e : 3^42*u-5+m=2^H*w)
    (i : Inv P) (l : Below rank P (right u)) : Q P (right u) :=
  covered (all_entries p s q f g e) i l

#print axioms attach
#print axioms covered
#print axioms all_entries
#print axioms paid
end CollatzConjecture.PowerTradedJoin
