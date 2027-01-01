import Collatz.Community.Ledger.OneFamilySparseSourcePrice
import Collatz.Community.Ledger.OneFamilySparse15063Direct
namespace CollatzConjecture.OneFamilySparse5130
open Function OneFamilySparseSourceTransport TriplingOneFamilySparseRequests
open private row top move from Collatz.Community.Ledger.OneFamilySparse15063Direct

def B (t : ℕ) := 157590874 + 80621568*t
def D (t : ℕ) := 147574810 + 75497472*t
def nSource (t : ℕ) := 630363495 + 322486272*t
def ySource (t : ℕ) := 590299239 + 301989888*t

private theorem walk_eq (i x : ℕ) : walk i x = shortcutStep^[i] x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih => exact ih (shortcutStep x)

theorem alternate_source (t : ℕ) (live : drops (nSource t) (Nat.size (nSource t)) (nSource t) = false) :
    drops (ySource t) (Nat.size (ySource t)) (ySource t) = false := by
  have smaller : ySource t ≤ nSource t := by unfold ySource nSource; omega
  refine retained_of_contact (p := 12) (q := 1) smaller ?_ ?_ ?_ live
  · have := Nat.size_le_size smaller
    omega
  · intro j bound
    rw [walk_eq]
    unfold ySource
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [row 590299239 301989888 0 590299239 301989888 t (by decide +kernel) (by decide +kernel)]
    · rw [row 590299239 301989888 1 885448859 452984832 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 2 1328173289 679477248 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 3 1992259934 1019215872 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 4 996129967 509607936 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 5 1494194951 764411904 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 6 2241292427 1146617856 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 7 3361938641 1719926784 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 8 5042907962 2579890176 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 9 2521453981 1289945088 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 10 3782180972 1934917632 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 11 1891090486 967458816 t (by decide +kernel) (by decide +kernel)]
      omega
    · rw [row 590299239 301989888 12 945545243 483729408 t (by decide +kernel) (by decide +kernel)]
      omega
  · rw [walk_eq, walk_eq]
    unfold ySource nSource
    exact (row 590299239 301989888 12 945545243 483729408 t (by decide +kernel) (by decide +kernel)).trans
      (row 630363495 322486272 1 945545243 483729408 t (by decide +kernel) (by decide +kernel)).symm

theorem transferred_ports {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x)) (u : ℕ) :
    let t := 106 + 16384*u
    Q P (D t) → Q P (B t) := by
  dsimp only
  intro donated
  let b := B (106+16384*u)
  let d := D (106+16384*u)
  have bb : b = 8703477082+1320903770112*u := by dsimp [b,B]; omega
  have bbU : 9*b-1 = (9*8703477082-1)+(9*1320903770112)*u := by rw [bb]; exact top _ _ (by decide) _
  have dd : d = 8150306842+1236950581248*u := by dsimp [d,D]; omega
  have ddU : 9*d-1 = (9*8150306842-1)+(9*1236950581248)*u := by rw [dd]; exact top _ _ (by decide) _
  have meet : shortcutStep^[26] (b) = shortcutStep^[37] (d) := by
    rw [bb, dd]
    exact (row 8703477082 1320903770112 26 850909 129140163 u (by decide +kernel) (by decide +kernel)).trans (row 8150306842 1236950581248 37 850909 129140163 u (by decide +kernel) (by decide +kernel)).symm
  have meetU : shortcutStep^[26] (9*b-1) = shortcutStep^[37] (9*d-1) := by
    rw [bbU, ddU]
    exact (row 78331293737 11888133931008 26 150735915326 22876792454961 u (by decide +kernel) (by decide +kernel)).trans (row 73352761577 11132555231232 37 150735915326 22876792454961 u (by decide +kernel) (by decide +kernel)).symm
  exact (move inv meet).trans (donated.trans (move inv meetU).symm)

end CollatzConjecture.OneFamilySparse5130
#print axioms CollatzConjecture.OneFamilySparse5130.alternate_source
#print axioms CollatzConjecture.OneFamilySparse5130.transferred_ports
