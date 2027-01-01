import Collatz.Community.Ledger.Row314B08GateFourInterior
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314B08RegisteredNetwork

open Axis36OddGate (Agree B N)
open Axis36ReturnPrice (buyer)
open Row314B08GateFourInterior (BuyerExclusion live35 helpers35)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314TwoFamilyIndependentFootprints (Shield)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open ThreeHeightSixGateCertificates (Gate value)

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def gate (i : Fin 11) : Gate :=
  Row314FootRank.b729_521[i.val]'(i.isLt.trans_le (by decide +kernel))

theorem gate_mem (i : Fin 11) : gate i ∈ Row314FootRank.b729_521 := by
  unfold gate
  exact List.getElem_mem _

def face (g : Gate) (w : ℕ) := value g.form (35+64*w)

theorem form (g : Gate) (w : ℕ) :
    face g w = face g 0 + (64*g.form.slope)*w := by
  unfold face value
  ring

abbrev Active (i : Fin 11) : Prop := i.val ∈ ([0,1,3,4,5,6,10] : List ℕ)

private theorem phases : ∀ i : Fin 11, (64*(gate i).form.slope)%576 = 0 ∧
    (face (gate i) 0 % 576 = 82 ↔ Active i) := by decide +kernel

theorem phase_iff (i : Fin 11) (w : ℕ) : face (gate i) w % 576 = 82 ↔ Active i := by
  obtain ⟨stride,start⟩ := phases i
  have dw : ((64*(gate i).form.slope)*w)%576=0 := by
    rw [Nat.mul_mod,stride,zero_mul,Nat.zero_mod]
  rw [form (gate i) w,Nat.add_mod,dw,Nat.add_zero,Nat.mod_mod]
  exact start

/-- The named incoming caller remains genuine at the independent parameter w. -/
theorem shield {g : Gate} (mem : g ∈ Row314FootRank.b729_521) {w : ℕ}
    (phase : face g w % 576 = 82) : Shield (face g w) := by
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨phase,Row314FootRank.b729_521,.of729_521,by decide +kernel,g,mem,?_⟩
    simp [face,value,Nat.add_mod]
  · refine Or.inr ⟨Row314B08GateFourInterior.caller (35+64*w),live35 w,?_⟩
    exact ⟨⟨5760946,3359232⟩,Row314FootRank.b729_521,.b729_521,g,mem,35+64*w,rfl,rfl⟩

theorem price (excluded : BuyerExclusion) {g : Gate} (mem : g ∈ Row314FootRank.b729_521)
    {w v : ℕ} (phase : face g w % 576 = 82) (small : face g w < buyer v) :
    old (face g w) < old (buyer v) :=
  Axis36ShortReturn.cheaper phase (Axis36ReturnPrice.buyer_mod v)
    (shield mem phase) (excluded _) small

theorem funded (excluded : BuyerExclusion) {g : Gate} (mem : g ∈ Row314FootRank.b729_521)
    {w v : ℕ} (phase : face g w % 576 = 82) (small : face g w < buyer v)
    {P : ℕ → Prop} (below : Below old P (buyer v)) : Agree P (face g w) :=
  below _ (by omega) (by omega) (price excluded mem phase small)

/-- A finite chain may use different w on different gates. Its original buyer stays fixed. -/
inductive Path (v : ℕ) : ℕ → ℕ → Prop where
  | same (x : ℕ) : Path v x x
  | physical {x y : ℕ} (meeting : ShortcutMeets x y) : Path v x y
  | registered (g : Gate) (mem : g ∈ Row314FootRank.b729_521) (w : ℕ)
      (phase : face g w % 576 = 82) (small : face g w < buyer v) :
      Path v (face g w) (9*face g w-1)
  | flip {x y : ℕ} (p : Path v x y) : Path v y x
  | join {x y z : ℕ} (first : Path v x y) (second : Path v y z) : Path v x z

theorem named {v : ℕ} (i : Fin 11) (active : Active i) (w : ℕ)
    (small : face (gate i) w < buyer v) :
    Path v (face (gate i) w) (9*face (gate i) w-1) :=
  Path.registered (gate i) (gate_mem i) w ((phase_iff i w).mpr active) small

theorem contact {v a b c d e f i j : ℕ}
    (left : replay i a b = some (e,f)) (right : replay j c d = some (e,f)) (k : ℕ) :
    Path v (a+b*k) (c+d*k) :=
  Path.physical ⟨i,j,(replay_sound _ _ _ _ _ left k).trans
    (replay_sound _ _ _ _ _ right k).symm⟩

theorem Path.label {v x y : ℕ} (p : Path v x y) (excluded : BuyerExclusion)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer v)) : P x ↔ P y := by
  induction p with
  | same x => exact Iff.rfl
  | physical h => exact h.label inv
  | registered g mem w phase small => exact funded excluded mem phase small below
  | flip p ih => exact ih.symm
  | join p q ih₁ ih₂ => exact ih₁.trans ih₂

theorem original {v : ℕ} (p : Path v (buyer v) (9*buyer v-1)) (excluded : BuyerExclusion)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer v)) : Agree P (buyer v) :=
  p.label excluded inv below

theorem at_native {v : ℕ} (p : Path v (N v) (9*N v+2)) (excluded : BuyerExclusion)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : Below old P (buyer v)) : Agree P (buyer v) :=
  (Axis36OddGate.gate35 inv v (helpers35 excluded v below)).mpr (p.label excluded inv below)

#print axioms phase_iff
#print axioms shield
#print axioms price
#print axioms funded
#print axioms named
#print axioms contact
#print axioms Path.label
#print axioms original
#print axioms at_native
end CollatzConjecture.Row314B08RegisteredNetwork
