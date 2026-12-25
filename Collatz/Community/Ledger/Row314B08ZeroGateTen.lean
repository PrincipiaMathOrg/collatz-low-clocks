import Collatz.Community.Ledger.Row314B08GateFourInterior
import Collatz.Community.Ledger.Row314B08GateFourGraphOriginal
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay

namespace CollatzConjecture.Row314B08ZeroGateTen
open Axis36OddGate (Agree B)
open Axis36ReturnPrice (buyer)
open Row314CriticalOriginal (old)
open Row314CommonRank (Below)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open ThreeHeightSixGateCertificates (Gate value)
open Row314B08GateFourInterior (caller live32)
open Row314TwoFamilyIndependentFootprints (Shield)
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def face (w : ℕ) := 5695480018 + 38654705664*w
def other (w : ℕ) := 51259320161 + 347892350976*w

private def gate : Gate := Row314FootRank.b729_521[10]'(by decide +kernel)
private theorem stored : gate ∈ Row314FootRank.b729_521 := by
  unfold gate
  exact List.getElem_mem (by decide +kernel)

private theorem value_gate (w : ℕ) : value gate.form (3+32*w) = face w := by
  change 2071601362+1207959552*(3+32*w)=face w
  unfold face
  omega

theorem shield (w : ℕ) : Shield (face w) := by
  rw [← value_gate w]
  apply Row314CarrySixShield.Shield.seed
  · apply Row314RebookedFootprints.Shield.seed
    apply Or.inl
    refine ⟨?_, Row314FootRank.b729_521, .of729_521, by decide +kernel,
      gate, stored, ?_⟩
    · rw [value_gate]
      unfold face
      omega
    · simp [value, Nat.add_mod]
  · refine Or.inr ⟨caller (3+32*w), live32 w, ?_⟩
    exact ⟨⟨5760946,3359232⟩, Row314FootRank.b729_521, Row314CarrySix.Book.b729_521,
      gate, stored, 3+32*w, rfl, rfl⟩

theorem price (w v : ℕ) (less : face w < buyer v) : old (face w) < old (buyer v) :=
  Axis36ShortReturn.cheaper (by unfold face; omega) (Axis36ReturnPrice.buyer_mod v)
    (shield w) (Row314B08GateFourGraph.unmarked (35+64*v)) less

theorem line_price (w s v d n : ℕ) (start : face w < buyer v)
    (stride : 38654705664*s ≤ 8349416423424*d) :
    face (w+s*n) < buyer (v+d*n) := by
  calc
    face (w+s*n) = face w + (38654705664*s)*n := by unfold face; ring
    _ < buyer v + (8349416423424*d)*n :=
      Nat.add_lt_add_of_lt_of_le start (Nat.mul_le_mul_right n stride)
    _ = buyer (v+d*n) := by unfold buyer B; ring

def atN (p : ℕ × ℕ) (n : ℕ) := p.1+p.2*n

theorem follow {a s t : ℕ} {p : ℕ × ℕ} (word : replay t a s = some p)
    (n : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    P (a+s*n) ↔ P (atN p n) := by
  rcases p with ⟨u,d⟩
  have eqn := replay_sound t a s u d word n
  have meet : ShortcutMeets (a+s*n) (u+d*n) := ⟨t,0,by simpa using eqn⟩
  exact meet.label inv

/-- Two complete original words convert the strict gate-10 price to a physical label edge. -/
theorem transfer {w s v d t : ℕ} {L U : ℕ × ℕ}
    (start : face w < buyer v) (stride : 38654705664*s ≤ 8349416423424*d)
    (first : replay t (face w) (38654705664*s) = some L)
    (second : replay t (other w) (347892350976*s) = some U)
    (n : ℕ) {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z))
    (below : Below old P (buyer (v+d*n))) : P (atN L n) ↔ P (atN U n) := by
  let a := face (w+s*n)
  have small := line_price w s v d n start stride
  have h : Agree P a := below a (by dsimp [a,face]; omega) (by dsimp [a,face]; omega)
    (price _ _ small)
  have e1 : a = face w + (38654705664*s)*n := by unfold a face; ring
  have e2 : 9*a-1 = other w + (347892350976*s)*n := by
    have q : 9*a-1 = other (w+s*n) := by dsimp [a,face,other]; omega
    rw [q]; unfold other; ring
  unfold Agree at h
  rw [e2, e1] at h
  exact (follow first n inv).symm.trans (h.trans (follow second n inv))

#print axioms price
#print axioms transfer
end CollatzConjecture.Row314B08ZeroGateTen
