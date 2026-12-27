import Collatz.Community.Ledger.B09ShiftCenter

/-! Discharge a whole binary progression from any finite collection of
earlier affine comparisons whose binary subtrees have no gaps. -/
namespace CollatzConjecture.B09Whole
open B09GuardTree B09ShiftCenter B09BottomDescent AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

def Clear (k : ℕ) (L : List ℕ) : Prop := ∀ t : ℕ, t%2^k ∈ L → ¬Fails t
def Good (k : ℕ) (p : ℕ × Tree) : Bool := check 0 p.2 p.1 k == some 0

theorem sound (k : ℕ) (paths : List (ℕ × Tree)) (L : List ℕ)
    (exactList : paths.map Prod.fst = L)
    (pass : paths.all (Good k) = true) : Clear k L := by
  intro t h bad
  rw [←exactList] at h
  obtain ⟨⟨a,T⟩,g,e⟩ := List.mem_map.mp h
  have ok : check 0 T a k=some 0 := beq_iff_eq.mp (List.all_eq_true.mp pass _ g)
  obtain ⟨E,s,f⟩ := verifies T ok
  have y : t=a+2^k*(t/2^k) := by change a=t%2^k at e;rw [e,Nat.mod_add_div]
  have z := f (t/2^k) (by rwa [←y])
  exact (Nat.not_le_of_lt (Finset.card_pos.mpr ⟨_,z⟩)) s

theorem append {k : ℕ} {L R : List ℕ} (l : Clear k L) (r : Clear k R) : Clear k (L++R) :=
  fun i h => (List.mem_append.mp h).elim (l i) (r i)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem plus {L : List ℕ} (f : Clear 30 L) (i : ℕ)
    (h0 : (4+32*i)%2^30 ∈ L) (paid : Paid P (h (4+32*i))) : Plus P i := by
  obtain ⟨a,b⟩ := plusCore inv i paid
  by_contra d
  exact f _ h0 ⟨P,inv,paid,fun q => d (a.mpr (b.mp q))⟩

theorem minus {L : List ℕ} (f : Clear 60 L) (i : ℕ)
    (h0 : (120+128*i)%2^60 ∈ L) (paid : Paid P (h (120+128*i))) : Minus P i := by
  obtain ⟨a,b⟩ := minusCore inv i paid
  by_contra d
  exact f _ h0 ⟨P,inv,paid,fun q => d (a.mpr (b.mp q))⟩

end CollatzConjecture.B09Whole
