import Collatz.Community.Ledger.Row314PositiveFloor
import Collatz.Community.Ledger.AffineHelperChain

namespace CollatzConjecture.Row314MergeForest

open Row314CriticalTransfer (Inv)
open Row314PositiveFloor (line)
open ThreeHeightSixGateCertificates (Form value endpoint upper)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open ThreeLowPairRank (Q)
set_option maxRecDepth 60000
set_option maxHeartbeats 48000000
set_option exponentiation.threshold 8192

abbrev View := ℕ → Form
abbrev Key := ℕ → ℕ
abbrev Merge := ℕ × ℕ
abbrev Tape := List (List Merge)

variable {P : ℕ → Prop} {n i j b r h : ℕ} {v : View} {k g : Key} {t s : Tape}

/-- Only a sufficient partition is needed. Disconnected components
may be retained before either target has met one of their vertices. -/
def Correct (P : ℕ → Prop) (n : ℕ) (v : View) (k : Key) : Prop :=
  ∀ i j, k i=k j → (P (value (v i) n) ↔ P (value (v j) n))

def fuse (k : Key) (i j : ℕ) : Key := fun a => if k a=k i then k j else k a

theorem join (ok : Correct P n v k) (eq : v i=v j) : Correct P n v (fuse k i j) := by
  have same : P (value (v i) n) ↔ P (value (v j) n) := by rw [eq]
  intro x y hit
  unfold fuse at hit
  by_cases a : k x=k i
  · rw [if_pos a] at hit
    by_cases c : k y=k i
    · exact ok _ _ (a.trans c.symm)
    rw [if_neg c] at hit
    exact ((ok _ _ a).trans same).trans (ok _ _ hit)
  rw [if_neg a] at hit
  by_cases c : k y=k i
  · rw [if_pos c] at hit
    exact ((ok _ _ hit).trans same.symm).trans (ok _ _ c.symm)
  rw [if_neg c] at hit
  exact ok _ _ hit

/-- Verify only the links needed for the selected connected components.
At each link both affine coefficients must be identical. -/
def combine (v : View) : Key → List Merge → Option Key
  | k, [] => some k
  | k, e::es =>
    if v e.1=v e.2 then combine v (fuse k e.1 e.2) es else none

theorem combine_sound (ok : Correct P n v k) {es : List Merge}
    (run : combine v k es=some g) : Correct P n v g := by
  induction es generalizing k with
  | nil =>
    rw [combine] at run
    exact (Option.some.inj run) ▸ ok
  | cons e es ih =>
    rw [combine] at run
    split at run
    next eq => exact ih (join ok eq) run
    next => cases run

def nextForm (b : ℕ) (f : Form) : Form :=
  endpoint ⟨f.constant+f.slope*b,2*f.slope⟩ 1
def nextView (b : ℕ) (v : View) : View := fun i => nextForm b (v i)

theorem advance (inv : Inv P) (f : Form) (addr : n=b+2*r) :
    P (value f n) ↔ P (value (nextForm b f) r) := by
  let x : Form := ⟨f.constant+f.slope*b,2*f.slope⟩
  have eq : value f n=value x r := by rw [addr];simp only [value,x];ring
  have e := line inv 1 (value x r)
  rw [endpoint_value x 1 r (by change 2^1 ∣ 2*f.slope;exact dvd_mul_right _ _)] at e
  rw [eq]
  exact e

theorem child (inv : Inv P) (ok : Correct P n v k) (addr : n=b+2*r) :
    Correct P r (nextView b v) k := by
  intro x y hit
  exact ((advance inv (v x) addr).symm.trans (ok x y hit)).trans (advance inv (v y) addr)

/-- Preorder list. The fuel bounds the height including the root.
A leaf is determined by the two target keys, never by a flag. -/
def visit : ℕ → View → Key → Tape → Option Tape
  | 0, _, _, _ => none
  | _d+1, _, _, [] => none
  | d+1, v, k, ms::tail =>
    (combine v k ms).bind fun g =>
      if g 0=g 1 then some tail else
        (visit d (nextView 0 v) g tail).bind (visit d (nextView 1 v) g)

private theorem success {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (q : x.bind f=some y) : ∃ z, x=some z ∧ f z=some y := by
  cases x with
  | none => cases q
  | some z => exact ⟨z,rfl,q⟩

theorem sound (inv : Inv P) (ok : Correct P n v k) (run : visit h v k t=some s) :
    P (value (v 0) n) ↔ P (value (v 1) n) := by
  induction h generalizing v k t s n with
  | zero => rw [visit] at run; cases run
  | succ h ih =>
    cases t with
    | nil => rw [visit] at run; cases run
    | cons m tail =>
      rw [visit] at run
      obtain ⟨a,checked,rest⟩ := success run
      have hit := combine_sound ok checked
      by_cases yes : a 0=a 1
      · exact hit _ _ yes
      rw [if_neg yes] at rest
      obtain ⟨u,left,right⟩ := success rest
      have useChild (b : ℕ) (pos : n=b+2*(n/2)) (start stop : Tape)
          (result : visit h (nextView b v) a start=some stop) :
          P (value (v 0) n) ↔ P (value (v 1) n) :=
        ((advance inv (v 0) pos).trans (ih (child inv hit pos) result)).trans
          (advance inv (v 1) pos).symm
      by_cases e : n%2=0
      · exact useChild 0 (by omega) _ _ left
      exact useChild 1 (by omega) _ _ right

abbrev Offer := Form × ℕ

def low (x : Offer) : Form := endpoint x.1 x.2
def high (x : Offer) : Form := endpoint (upper x.1) x.2

def view (root : Offer) (gs : ℕ → Offer) : View
  | 0 => low root
  | 1 => high root
  | i+2 => if i%2=0 then low (gs (i/2)) else high (gs (i/2))

def key : Key
  | 0 => 0
  | 1 => 1
  | i+2 => i/2+2

def Ready (P : ℕ → Prop) (n : ℕ) (x : Offer) :=
  P (value (low x) n) ↔ P (value (high x) n)

variable {root : Offer} {gs : ℕ → Offer}

theorem lifted (inv : Inv P) (x : Offer) (p : 0 < x.1.constant)
    (d : 2^x.2 ∣ x.1.slope) : Q P (value x.1 n) ↔ Ready P n x := by
  have l := line inv x.2 (value x.1 n)
  have r := line inv x.2 (value (upper x.1) n)
  rw [endpoint_value _ _ _ d] at l
  rw [endpoint_value (upper x.1) _ _ (dvd_mul_of_dvd_right d 9),upper_value _ _ p] at r
  exact iff_congr l r

theorem seed (root : Offer) (ok : ∀ i, Ready P n (gs i)) :
    Correct P n (view root gs) key := by
  have pin (i : ℕ) : P (value (view root gs (i+2)) n) ↔ P (value (low (gs (i/2))) n) := by
    rw [view]
    split
    · exact Iff.rfl
    · exact (ok (i/2)).symm
  intro a b eq
  rcases a with _|(_|i) <;> rcases b with _|(_|j)
  · exact Iff.rfl
  · simp only [key] at eq <;> omega
  · simp only [key] at eq <;> omega
  · simp only [key] at eq <;> omega
  · exact Iff.rfl
  · simp only [key] at eq <;> omega
  · simp only [key] at eq <;> omega
  · simp only [key] at eq <;> omega
  have addr : i/2=j/2 := by simp only [key] at eq;omega
  have e := pin i
  rw [addr] at e
  exact e.trans (pin j).symm

theorem payment (inv : Inv P) (pos : 0 < root.1.constant) (div : 2^root.2 ∣ root.1.slope)
    (run : visit h (view root gs) key t=some s) (paid : ∀ i, Ready P n (gs i)) :
    Q P (value root.1 n) :=
  (lifted inv root pos div).mpr (sound inv (seed root paid) run)

#print axioms join
#print axioms combine_sound
#print axioms advance
#print axioms child
#print axioms sound
#print axioms lifted
#print axioms seed
#print axioms payment
end CollatzConjecture.Row314MergeForest
