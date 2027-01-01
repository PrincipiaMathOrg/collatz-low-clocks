import Collatz.Community.Ledger.B09DescentClock

/-! Common affine natural-number rank for the comparison types.
A reduction to the boundary. The special gap-three row remembers a
ternary residue. Some comparisons split into smaller adjacent ones. -/
namespace CollatzConjecture.B09Grammar
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

/-- First coordinate, second coordinate, rank. -/
inductive Node : ℕ → ℕ → ℕ → Prop
  | adj (x : ℕ) : Node (x) (1*(x)+1) (127*(x)+113)
  | gap2 (x : ℕ) : Node (x) (1*(x)+2) (193*(x)+197)
  | gap3 (x : ℕ) : Node (x) (1*(x)+3) (128*(x)+250)
  | gap4 (x : ℕ) : Node (x) (1*(x)+4) (98*(x)+107)
  | node1plus6 (x : ℕ) : Node (x) (1*(x)+6) (65*(x)+133)
  | node1plus9 (x : ℕ) : Node (x) (1*(x)+9) (43*(x)+99)
  | gap3star (x : ℕ) (res : x%3=2) : Node (x) (1*(x)+3) (112*(x)+276)
  | node3minus11 (x : ℕ) : Node (x) (3*(x)-11) (98*(x)+0)
  | j (x : ℕ) : Node (x) (3*(x)-7) (148*(x)+0)
  | l (x : ℕ) : Node (x) (3*(x)-4) (223*(x)+0)
  | d (x : ℕ) : Node (x) (3*(x)-2) (335*(x)+53)
  | node3minus1 (x : ℕ) : Node (x) (3*(x)-1) (252*(x)+104)
  | node3plus1 (x : ℕ) : Node (x) (3*(x)+1) (378*(x)+297)
  | triple (x : ℕ) : Node (x) (3*(x)+2) (190*(x)+180)
  | node3plus5 (x : ℕ) : Node (x) (3*(x)+5) (290*(x)+235)
  | node3plus7 (x : ℕ) : Node (x) (3*(x)+7) (169*(x)+215)
  | node3plus14 (x : ℕ) : Node (x) (3*(x)+14) (85*(x)+157)
  | node9minus19 (x : ℕ) : Node (x) (9*(x)-19) (148*(x)+0)
  | k (x : ℕ) : Node (x) (9*(x)-10) (223*(x)+0)
  | node9minus8 (x : ℕ) : Node (x) (9*(x)-8) (168*(x)+0)
  | m (x : ℕ) : Node (x) (9*(x)-5) (335*(x)+53)
  | node9minus4 (x : ℕ) : Node (x) (9*(x)-4) (335*(x)+53)
  | nine (x : ℕ) : Node (x) (9*(x)-1) (503*(x)+162)
  | node9plus1 (x : ℕ) : Node (x) (9*(x)+1) (379*(x)+113)
  | n (x : ℕ) : Node (x) (9*(x)+2) (755*(x)+355)
  | node9plus4 (x : ℕ) : Node (x) (9*(x)+4) (1133*(x)+674)
  | node9plus8 (x : ℕ) : Node (x) (9*(x)+8) (571*(x)+443)
  | node27minus7 (x : ℕ) : Node (x) (27*(x)-7) (253*(x)+0)
  | node27minus1 (x : ℕ) : Node (x) (27*(x)-1) (503*(x)+162)

/-- Boundary in source coordinates, before following the next bit. -/
inductive Boundary : ℕ → ℕ → ℕ → Prop
  | node1plus9 (x : ℕ) (bit : x%2=1) : Boundary (x) (1*(x)+9) (43*(x)+99)
  | node3minus11 (x : ℕ) (bit : x%2=0) : Boundary (x) (3*(x)-11) (98*(x)+0)
  | node3plus7 (x : ℕ) (bit : x%2=0) : Boundary (x) (3*(x)+7) (169*(x)+215)
  | node3plus14 (x : ℕ) (bit : x%2=1) : Boundary (x) (3*(x)+14) (85*(x)+157)
  | node9minus19 (x : ℕ) (bit : x%2=0) : Boundary (x) (9*(x)-19) (148*(x)+0)
  | node9minus8 (x : ℕ) (bit : x%2=1) : Boundary (x) (9*(x)-8) (168*(x)+0)
  | node9minus4 (x : ℕ) (bit : x%2=0) : Boundary (x) (9*(x)-4) (335*(x)+53)
  | node9plus1 (x : ℕ) (bit : x%2=0) : Boundary (x) (9*(x)+1) (379*(x)+113)
  | node27minus7 (x : ℕ) (bit : x%2=0) : Boundary (x) (27*(x)-7) (253*(x)+0)
  | node27minus1 (x : ℕ) (bit : x%2=0) : Boundary (x) (27*(x)-1) (503*(x)+162)
  | triple (x : ℕ) (bit : x%2=1) (res : x%3≠2) : Boundary (x) (3*(x)+2) (190*(x)+180)

variable {P : ℕ → Prop}
def Earlier (P : ℕ → Prop) (r : ℕ) :=
  ∀ {x y n}, Node x y n → 0<x → 0<y → n<r → (P x ↔ P y)
def Done (P : ℕ → Prop) (r : ℕ) :=
  ∀ {x y}, Boundary x y r → 118≤x → (P x ↔ P y)

private theorem telescope {r a b : ℕ} (ih : Earlier P r) (pa : 0<a) (ab : a≤b)
    (le : 127*(b-1)+113<r) : P a ↔ P b := by
  induction b,ab using Nat.le_induction with
  | base => rfl
  | succ b hb q =>
    have k := ih (Node.adj b) (by omega) (by omega) (by omega)
    rw [show 1*b+1=b+1 by omega] at k
    exact (q (by omega)).trans k

variable (inv : ∀ t, P t ↔ P (shortcutStep t))
include inv
private theorem even {x z : ℕ} (e : x=2*z) : P x ↔ P z := by rw [e,double_label inv]

private theorem row_adj (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (127*(x)+113)) (_done : Done P (127*(x)+113)) :
    P x ↔ P (1*(x)+1) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        odd_label inv (x:=1*(x)+1) (y:=3*(1*(x/2)+0)+2) (by omega) (by omega)]
    exact (ih (Node.triple (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(1*(x/2)+1)-1) (by omega) (by omega),
        even inv (x:=1*(x)+1) (z:=1*(x/2)+1) (by omega)]
    exact (ih (Node.node3minus1 (1*(x/2)+1)) (by omega) (by omega) (by omega)).symm
private theorem row_gap2 (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (193*(x)+197)) (_done : Done P (193*(x)+197)) :
    P x ↔ P (1*(x)+2) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=1*(x)+2) (z:=1*(1*(x/2)+0)+1) (by omega)]
    exact (ih (Node.adj (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        odd_label inv (x:=1*(x)+2) (y:=1*(3*(x/2)+2)+3) (by omega) (by omega)]
    exact (ih (Node.gap3 (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_gap3 (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (128*(x)+250)) (_done : Done P (128*(x)+250)) :
    P x ↔ P (1*(x)+3) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · exact telescope ih (by omega) (by omega) (by omega)
  · rw [odd_label inv (x:=x) (y:=3*(1*(x/2)+2)-4) (by omega) (by omega),
        even inv (x:=1*(x)+3) (z:=1*(x/2)+2) (by omega)]
    exact (ih (Node.l (1*(x/2)+2)) (by omega) (by omega) (by omega)).symm
private theorem row_gap4 (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (98*(x)+107)) (_done : Done P (98*(x)+107)) :
    P x ↔ P (1*(x)+4) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=1*(x)+4) (z:=1*(1*(x/2)+0)+2) (by omega)]
    exact (ih (Node.gap2 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        odd_label inv (x:=1*(x)+4) (y:=1*(3*(x/2)+2)+6) (by omega) (by omega)]
    exact (ih (Node.node1plus6 (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_node1plus6 (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (65*(x)+133)) (_done : Done P (65*(x)+133)) :
    P x ↔ P (1*(x)+6) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=1*(x)+6) (z:=1*(1*(x/2)+0)+3) (by omega)]
    exact (ih (Node.gap3 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        odd_label inv (x:=1*(x)+6) (y:=1*(3*(x/2)+2)+9) (by omega) (by omega)]
    exact (ih (Node.node1plus9 (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_node1plus9 (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (43*(x)+99)) (done : Done P (43*(x)+99)) :
    P x ↔ P (1*(x)+9) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        odd_label inv (x:=1*(x)+9) (y:=3*(1*(x/2)+0)+14) (by omega) (by omega)]
    exact (ih (Node.node3plus14 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · exact done (Boundary.node1plus9 x bit) hx
private theorem row_gap3star (x : ℕ) (_hx : 118≤x)  (res : x%3=2)
    (ih : Earlier P (112*(x)+276)) (_done : Done P (112*(x)+276)) :
    P x ↔ P (1*(x)+3) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · obtain ⟨z,oz,ez⟩ : ∃ z, z%2=1 ∧ 2*(1*x+3)=3*z+1 :=
      ⟨(2*x+5)/3,by omega,by omega⟩
    rw [even inv (x:=x) (z:=x/2) (by omega),← odd_label inv oz ez]
    exact telescope ih (by omega) (by omega) (by omega)
  · rw [odd_label inv (x:=x) (y:=3*(1*(x/2)+2)-4) (by omega) (by omega),
        even inv (x:=1*(x)+3) (z:=1*(x/2)+2) (by omega)]
    exact (ih (Node.l (1*(x/2)+2)) (by omega) (by omega) (by omega)).symm
private theorem row_node3minus11 (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (98*(x)+0)) (done : Done P (98*(x)+0)) :
    P x ↔ P (3*(x)-11) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · exact done (Boundary.node3minus11 x bit) hx
  · rw [odd_label inv (x:=x) (y:=1*(3*(x/2)-4)+6) (by omega) (by omega),
        even inv (x:=3*(x)-11) (z:=3*(x/2)-4) (by omega)]
    exact (ih (Node.node1plus6 (3*(x/2)-4)) (by omega) (by omega) (by omega)).symm
private theorem row_j (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (148*(x)+0)) (_done : Done P (148*(x)+0)) :
    P x ↔ P (3*(x)-7) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        odd_label inv (x:=3*(x)-7) (y:=9*(1*(x/2)+0)-10) (by omega) (by omega)]
    exact (ih (Node.k (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=1*(3*(x/2)-2)+4) (by omega) (by omega),
        even inv (x:=3*(x)-7) (z:=3*(x/2)-2) (by omega)]
    exact (ih (Node.gap4 (3*(x/2)-2)) (by omega) (by omega) (by omega)).symm
private theorem row_l (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (223*(x)+0)) (_done : Done P (223*(x)+0)) :
    P x ↔ P (3*(x)-4) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=3*(x)-4) (z:=3*(1*(x/2)+0)-2) (by omega)]
    exact (ih (Node.d (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        odd_label inv (x:=3*(x)-4) (y:=3*(3*(x/2)+2)-7) (by omega) (by omega)]
    exact (ih (Node.j (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_d (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (335*(x)+53)) (_done : Done P (335*(x)+53)) :
    P x ↔ P (3*(x)-2) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=3*(x)-2) (z:=3*(1*(x/2)+0)-1) (by omega)]
    exact (ih (Node.node3minus1 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        odd_label inv (x:=3*(x)-2) (y:=3*(3*(x/2)+2)-4) (by omega) (by omega)]
    exact (ih (Node.l (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_node3minus1 (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (252*(x)+104)) (_done : Done P (252*(x)+104)) :
    P x ↔ P (3*(x)-1) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        odd_label inv (x:=3*(x)-1) (y:=9*(1*(x/2)+0)-1) (by omega) (by omega)]
    exact (ih (Node.nine (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=1*(3*(x/2)+1)+1) (by omega) (by omega),
        even inv (x:=3*(x)-1) (z:=3*(x/2)+1) (by omega)]
    exact (ih (Node.adj (3*(x/2)+1)) (by omega) (by omega) (by omega)).symm
private theorem row_node3plus1 (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (378*(x)+297)) (_done : Done P (378*(x)+297)) :
    P x ↔ P (3*(x)+1) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        odd_label inv (x:=3*(x)+1) (y:=9*(1*(x/2)+0)+2) (by omega) (by omega)]
    exact (ih (Node.n (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        even inv (x:=3*(x)+1) (z:=3*(x/2)+2) (by omega)]
private theorem row_triple (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (190*(x)+180)) (done : Done P (190*(x)+180)) :
    P x ↔ P (3*(x)+2) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=3*(x)+2) (z:=3*(1*(x/2)+0)+1) (by omega)]
    exact (ih (Node.node3plus1 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · by_cases res : x%3=2
    · obtain ⟨z,oz,ez⟩ : ∃ z, z%2=1 ∧ 2*(2*x+1)=3*z+1 :=
        ⟨(4*x+1)/3,by omega,by omega⟩
      rw [← odd_label inv (x:=2*x+1) (y:=3*x+2) (by omega) (by omega),
          ← odd_label inv oz ez]
      exact telescope ih (by omega) (by omega) (by omega)
    exact done (Boundary.triple x bit res) hx
private theorem row_node3plus5 (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (290*(x)+235)) (_done : Done P (290*(x)+235)) :
    P x ↔ P (3*(x)+5) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        odd_label inv (x:=3*(x)+5) (y:=9*(1*(x/2)+0)+8) (by omega) (by omega)]
    exact (ih (Node.node9plus8 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        even inv (x:=3*(x)+5) (z:=1*(3*(x/2)+2)+2) (by omega)]
    exact (ih (Node.gap2 (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_node3plus7 (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (169*(x)+215)) (done : Done P (169*(x)+215)) :
    P x ↔ P (3*(x)+7) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · exact done (Boundary.node3plus7 x bit) hx
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        even inv (x:=3*(x)+7) (z:=1*(3*(x/2)+2)+3) (by omega)]
    exact (ih (Node.gap3star (3*(x/2)+2) (by omega)) (by omega) (by omega) (by omega))
private theorem row_node3plus14 (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (85*(x)+157)) (done : Done P (85*(x)+157)) :
    P x ↔ P (3*(x)+14) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=3*(x)+14) (z:=3*(1*(x/2)+0)+7) (by omega)]
    exact (ih (Node.node3plus7 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · exact done (Boundary.node3plus14 x bit) hx
private theorem row_node9minus19 (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (148*(x)+0)) (done : Done P (148*(x)+0)) :
    P x ↔ P (9*(x)-19) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · exact done (Boundary.node9minus19 x bit) hx
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        even inv (x:=9*(x)-19) (z:=3*(3*(x/2)+2)-11) (by omega)]
    exact (ih (Node.node3minus11 (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_k (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (223*(x)+0)) (_done : Done P (223*(x)+0)) :
    P x ↔ P (9*(x)-10) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=9*(x)-10) (z:=9*(1*(x/2)+0)-5) (by omega)]
    exact (ih (Node.m (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        odd_label inv (x:=9*(x)-10) (y:=9*(3*(x/2)+2)-19) (by omega) (by omega)]
    exact (ih (Node.node9minus19 (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_node9minus8 (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (168*(x)+0)) (done : Done P (168*(x)+0)) :
    P x ↔ P (9*(x)-8) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=9*(x)-8) (z:=9*(1*(x/2)+0)-4) (by omega)]
    exact (ih (Node.node9minus4 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · exact done (Boundary.node9minus8 x bit) hx
private theorem row_m (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (335*(x)+53)) (_done : Done P (335*(x)+53)) :
    P x ↔ P (9*(x)-5) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        odd_label inv (x:=9*(x)-5) (y:=27*(1*(x/2)+0)-7) (by omega) (by omega)]
    exact (ih (Node.node27minus7 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        even inv (x:=9*(x)-5) (z:=3*(3*(x/2)+2)-4) (by omega)]
    exact (ih (Node.l (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_node9minus4 (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (335*(x)+53)) (done : Done P (335*(x)+53)) :
    P x ↔ P (9*(x)-4) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · exact done (Boundary.node9minus4 x bit) hx
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        odd_label inv (x:=9*(x)-4) (y:=9*(3*(x/2)+2)-10) (by omega) (by omega)]
    exact (ih (Node.k (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_nine (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (503*(x)+162)) (_done : Done P (503*(x)+162)) :
    P x ↔ P (9*(x)-1) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        odd_label inv (x:=9*(x)-1) (y:=27*(1*(x/2)+0)-1) (by omega) (by omega)]
    exact (ih (Node.node27minus1 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        even inv (x:=9*(x)-1) (z:=3*(3*(x/2)+2)-2) (by omega)]
    exact (ih (Node.d (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_node9plus1 (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (379*(x)+113)) (done : Done P (379*(x)+113)) :
    P x ↔ P (9*(x)+1) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · exact done (Boundary.node9plus1 x bit) hx
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        even inv (x:=9*(x)+1) (z:=3*(3*(x/2)+2)-1) (by omega)]
    exact (ih (Node.node3minus1 (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_n (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (755*(x)+355)) (_done : Done P (755*(x)+355)) :
    P x ↔ P (9*(x)+2) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=9*(x)+2) (z:=9*(1*(x/2)+0)+1) (by omega)]
    exact (ih (Node.node9plus1 (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        odd_label inv (x:=9*(x)+2) (y:=9*(3*(x/2)+2)-1) (by omega) (by omega)]
    exact (ih (Node.nine (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_node9plus4 (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (1133*(x)+674)) (_done : Done P (1133*(x)+674)) :
    P x ↔ P (9*(x)+4) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · rw [even inv (x:=x) (z:=1*(x/2)+0) (by omega),
        even inv (x:=9*(x)+4) (z:=9*(1*(x/2)+0)+2) (by omega)]
    exact (ih (Node.n (1*(x/2)+0)) (by omega) (by omega) (by omega))
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        odd_label inv (x:=9*(x)+4) (y:=9*(3*(x/2)+2)+2) (by omega) (by omega)]
    exact (ih (Node.n (3*(x/2)+2)) (by omega) (by omega) (by omega))
omit inv in
private theorem row_node9plus8 (x : ℕ) (_hx : 118≤x) 
    (ih : Earlier P (571*(x)+443)) (_done : Done P (571*(x)+443)) :
    P x ↔ P (9*(x)+8) := by
  have f := ih (Node.triple x) (by omega) (by omega) (by omega)
  have g := ih (Node.triple (3*x+2)) (by omega) (by omega) (by omega)
  rw [show 9*x+8=3*(3*x+2)+2 by omega]
  exact f.trans g
private theorem row_node27minus7 (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (253*(x)+0)) (done : Done P (253*(x)+0)) :
    P x ↔ P (27*(x)-7) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · exact done (Boundary.node27minus7 x bit) hx
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        even inv (x:=27*(x)-7) (z:=9*(3*(x/2)+2)-8) (by omega)]
    exact (ih (Node.node9minus8 (3*(x/2)+2)) (by omega) (by omega) (by omega))
private theorem row_node27minus1 (x : ℕ) (hx : 118≤x) 
    (ih : Earlier P (503*(x)+162)) (done : Done P (503*(x)+162)) :
    P x ↔ P (27*(x)-1) := by
  rcases show x%2=0 ∨ x%2=1 by omega with bit|bit
  · exact done (Boundary.node27minus1 x bit) hx
  · rw [odd_label inv (x:=x) (y:=3*(x/2)+2) (by omega) (by omega),
        even inv (x:=27*(x)-1) (z:=9*(3*(x/2)+2)-5) (by omega)]
    exact (ih (Node.m (3*(x/2)+2)) (by omega) (by omega) (by omega))

theorem descend {x y r : ℕ} (h : Node x y r) (hx : 118≤x)
    (ih : Earlier P r) (done : Done P r) : P x ↔ P y := by
  cases h with
  | adj => exact row_adj inv x hx ih done
  | gap2 => exact row_gap2 inv x hx ih done
  | gap3 => exact row_gap3 inv x hx ih done
  | gap4 => exact row_gap4 inv x hx ih done
  | node1plus6 => exact row_node1plus6 inv x hx ih done
  | node1plus9 => exact row_node1plus9 inv x hx ih done
  | gap3star res => exact row_gap3star inv x hx res ih done
  | node3minus11 => exact row_node3minus11 inv x hx ih done
  | j => exact row_j inv x hx ih done
  | l => exact row_l inv x hx ih done
  | d => exact row_d inv x hx ih done
  | node3minus1 => exact row_node3minus1 inv x hx ih done
  | node3plus1 => exact row_node3plus1 inv x hx ih done
  | triple => exact row_triple inv x hx ih done
  | node3plus5 => exact row_node3plus5 inv x hx ih done
  | node3plus7 => exact row_node3plus7 inv x hx ih done
  | node3plus14 => exact row_node3plus14 inv x hx ih done
  | node9minus19 => exact row_node9minus19 inv x hx ih done
  | k => exact row_k inv x hx ih done
  | node9minus8 => exact row_node9minus8 inv x hx ih done
  | m => exact row_m inv x hx ih done
  | node9minus4 => exact row_node9minus4 inv x hx ih done
  | nine => exact row_nine inv x hx ih done
  | node9plus1 => exact row_node9plus1 inv x hx ih done
  | n => exact row_n inv x hx ih done
  | node9plus4 => exact row_node9plus4 inv x hx ih done
  | node9plus8 => exact row_node9plus8 x hx ih done
  | node27minus7 => exact row_node27minus7 inv x hx ih done
  | node27minus1 => exact row_node27minus1 inv x hx ih done

omit inv in
theorem little {x y r : ℕ} (h : Node x y r) (hx : x<118) : y≤3173 := by
  cases h <;> omega

/-- A finite bound on rank alone suffices, even with branching. -/
theorem bounded {H L : ℕ} (paid : Paid P H) (base : 2048*3173<H)
    (leaves : ∀ r, r≤L → Done P r) {x y r : ℕ}
    (state : Node x y r) (px : 0<x) (py : 0<y) (lim : r≤L) : P x ↔ P y := by
  induction r using Nat.strong_induction_on generalizing x y with
  | ind r ih =>
    by_cases h : 118≤x
    · exact descend inv state h (fun witness a b lt => ih _ lt witness a b (le_trans lt.le lim)) (leaves _ lim)
    have sm := little state (by omega)
    exact (interval inv paid px (by omega)).trans (interval inv paid py (by omega)).symm

theorem adjacent_start {j : ℕ} (paid : Paid P (b9 j)) (large : 22≤j)
    (leaves : ∀ r, r ≤ 127*(48340+59049*j)+113 → Done P r) : Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  have p := bounded inv paid (by unfold b9;omega) leaves
    (Node.adj (48340+59049*j)) (by omega) (by omega) (by omega)
  rw [show 1+(48339+59049*j)=48340+59049*j by omega,
    show 2+(48339+59049*j)=1*(48340+59049*j)+1 by omega]
  exact p

#print axioms bounded
#print axioms adjacent_start

/-- An earlier gap-nine comparison provides nine simultaneous induction chains. -/
private theorem anchor {H r : ℕ} (paid : Paid P H) (base : 2048*9<H)
    (ih : Earlier P r) (n : ℕ) (pos : 0<n) (cost : 43*n<r+288) : P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | ind n prev =>
    by_cases sm : n≤9
    · exact interval inv paid pos (by omega)
    have k := ih (Node.node1plus9 (n-9)) (by omega) (by omega) (by omega)
    rw [show 1*(n-9)+9=n by omega] at k
    exact k.symm.trans (prev (n-9) (by omega) (by omega) (by omega))

/-- The five boundary tests left after applying the gap-nine chains. -/
inductive Core : ℕ → ℕ → ℕ → Prop
  | u (x : ℕ) (res : x%4=2) (trit : x%3≠1) : Core x (3*x-11) (98*x)
  | v (x : ℕ) (res : x%2=1) (trit : x%3=0) : Core x (3*x+14) (85*x+157)
  | a (x : ℕ) (res : x%2=0) (trit : x%3=0) : Core x (9*x-19) (148*x)
  | b (x : ℕ) (res : x%2=1) : Core x (9*x-8) (168*x)
  | c (x : ℕ) (res : x%2=0) : Core x (27*x-7) (253*x)

private theorem border {H r : ℕ} (paid : Paid P H) (base : 2048*9<H)
    (ih : Earlier P r) (leaf : ∀ {x y}, Core x y r → 118≤x → (P y ↔ P 1)) :
    Done P r := by
  intro x y edge hx
  have pa := anchor inv paid base ih
  have u : P x ↔ P 1 := pa x (by omega) (by cases edge <;> omega)
  refine u.trans (Iff.symm ?_)
  cases edge with
  | node1plus9 bit =>
    rw [even inv (z:=(x+9)/2) (by omega)]
    exact pa _ (by omega) (by omega)
  | node3minus11 bit =>
    by_cases h : x%4=2
    · by_cases r : x%3=1
      · obtain ⟨t,ht⟩ : ∃ t, x=3*t+1 := ⟨x/3,by omega⟩
        have f := ih (Node.node9minus8 t) (by omega) (by omega) (by omega)
        rw [show 3*x-11=9*t-8 by omega]
        exact f.symm.trans (pa _ (by omega) (by omega))
      exact leaf (Core.u x h r) hx
    obtain ⟨z,hz⟩ : ∃ z, x=4*z := ⟨x/4,by omega⟩
    rw [odd_label inv (x:=3*x-11) (y:=18*z-16) (by omega) (by omega),
        even inv (x:=18*z-16) (z:=9*z-8) (by omega)]
    exact pa _ (by omega) (by omega)
  | node3plus7 bit => exact pa _ (by omega) (by omega)
  | node3plus14 bit =>
    by_cases r : x%3=0
    · exact leaf (Core.v x bit r) hx
    rw [←odd_label inv (x:=2*x+9) (y:=3*x+14) (by omega) (by omega)]
    rcases show x%3=1 ∨ x%3=2 by omega with s|s
    · obtain ⟨t,ht⟩ : ∃ t, x=3*t+1 := ⟨x/3,by omega⟩
      rw [←odd_label inv (x:=4*t+7) (y:=2*x+9) (by omega) (by omega)]
      exact pa _ (by omega) (by omega)
    · obtain ⟨t,ht⟩ : ∃ t, x=3*t+2 := ⟨x/3,by omega⟩
      have f := ih (Node.node3minus11 (2*t+8)) (by omega) (by omega) (by omega)
      rw [show 2*x+9=3*(2*t+8)-11 by omega]
      exact f.symm.trans (pa _ (by omega) (by omega))
  | node9minus19 bit =>
    by_cases r : x%3=0
    · exact leaf (Core.a x bit r) hx
    rw [←odd_label inv (x:=6*x-13) (y:=9*x-19) (by omega) (by omega),
      ←odd_label inv (x:=4*x-9) (y:=6*x-13) (by omega) (by omega)]
    rcases show x%3=1 ∨ x%3=2 by omega with s|s
    · obtain ⟨t,ht⟩ : ∃ t, x=3*t+1 := ⟨x/3,by omega⟩
      have f := ih (Node.node3minus11 (4*t+2)) (by omega) (by omega) (by omega)
      rw [show 4*x-9=3*(4*t+2)-11 by omega]
      exact f.symm.trans (pa _ (by omega) (by omega))
    · obtain ⟨t,ht⟩ : ∃ t, x=3*t+2 := ⟨x/3,by omega⟩
      rw [←odd_label inv (x:=8*t-1) (y:=4*x-9) (by omega) (by omega)]
      exact pa _ (by omega) (by omega)
  | node9minus8 bit => exact leaf (Core.b x bit) hx
  | node9minus4 bit =>
    rw [even inv (z:=(9*x-4)/2) (by omega)]
    exact pa _ (by omega) (by omega)
  | node9plus1 bit =>
    have h := ih (Node.node9minus8 (x+1)) (by omega) (by omega) (by omega)
    rw [show 9*(x+1)-8=9*x+1 by omega] at h
    exact h.symm.trans (pa _ (by omega) (by omega))
  | node27minus7 bit => exact leaf (Core.c x bit) hx
  | node27minus1 bit =>
    rw [←odd_label inv (x:=18*x-1) (y:=27*x-1) (by omega) (by omega),
        ←odd_label inv (x:=12*x-1) (y:=18*x-1) (by omega) (by omega),
        ←odd_label inv (x:=8*x-1) (y:=12*x-1) (by omega) (by omega)]
    exact pa _ (by omega) (by omega)
  | triple bit res => exact pa _ (by omega) (by omega)

def Test (P : ℕ → Prop) (L : ℕ) :=
  ∀ {x y r}, Core x y r → 118≤x → r≤L → (P y ↔ P 1)

theorem induction_bound {H L : ℕ} (paid : Paid P H) (base : 2048*3173<H)
    (tests : Test P L) {x y r : ℕ} (state : Node x y r)
    (px : 0<x) (py : 0<y) (lim : r≤L) : P x ↔ P y := by
  induction r using Nat.strong_induction_on generalizing x y with
  | ind r ih =>
    by_cases h : 118≤x
    · have earlier : Earlier P r := fun e a b lt => ih _ lt e a b (le_trans lt.le lim)
      exact descend inv state h earlier
        (border inv paid (by omega) earlier (fun e p => tests e p lim))
    have sm := little state (by omega)
    exact (interval inv paid px (by omega)).trans (interval inv paid py (by omega)).symm

theorem one_mod_nine {H L x : ℕ} (paid : Paid P H) (base : 2048*3173<H)
    (tests : Test P L) (pos : 0<x) (le : 168*x≤L) : P (9*x-8) ↔ P 1 := by
  have f := induction_bound inv paid base tests (Node.node9minus8 x) pos (by omega) (by omega)
  have ih : Earlier P (168*x) := fun e a b lt => induction_bound inv paid base tests e a b (by omega)
  exact f.symm.trans (anchor inv paid (by omega) ih x pos (by omega))

theorem b09_even {j : ℕ} (paid : Paid P (b9 j)) (large : 22≤j) (odd : j%2=1)
    (tests : Test P (168*(5372+6561*j))) : Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  have hb : 2048*3173 < b9 j := by unfold b9;omega
  obtain ⟨t,ht⟩ : ∃ t, j=2*t+1 := ⟨j/2,by omega⟩
  rw [show 1+(48339+59049*j)=9*(5372+6561*j)-8 by omega,
    show 2+(48339+59049*j)=2*(9*(5967+6561*t)-8) by omega,double_label inv]
  exact (one_mod_nine inv paid hb tests (by omega) (by omega)).trans
    (one_mod_nine inv paid hb tests (by omega) (by omega)).symm

#print axioms b09_even

/-- Any failure forces a core test failing at a first rank. -/
theorem first_core {H L : ℕ} (paid : Paid P H) (base : 2048*3173<H)
    (failure : ¬ Test P L) :
    ∃ x y r, Core x y r ∧ 118≤x ∧ r≤L ∧ Earlier P r ∧ ¬(P y ↔ P 1) := by
  classical
  let Bad := fun r => ∃ x y, Core x y r ∧ 118≤x ∧ r≤L ∧ ¬(P y ↔ P 1)
  have ex : ∃ r, Bad r := by
    by_contra z
    apply failure
    intro x y r e hx hr
    by_contra f
    exact z ⟨r,x,y,e,hx,hr,f⟩
  have spec : Bad (Nat.find ex) := Nat.find_spec ex
  obtain ⟨x,y,e,hx,hr,f⟩ := spec
  refine ⟨x,y,Nat.find ex,e,hx,hr,?_,f⟩
  intro u v n node pu pv lt
  apply induction_bound inv paid base (L:=n) _ node pu pv le_rfl
  intro a b m s high mn
  by_contra fail
  exact Nat.find_min ex (lt_of_le_of_lt mn lt) ⟨a,b,s,high,by omega,fail⟩

theorem all_indices {j : ℕ} (paid : Paid P (b9 j)) (large : 22≤j)
    (tests : Test P (43*(48341+59049*j)-287)) : Q P (b9 j) := by
  have hb : 2048*3173 < b9 j := by unfold b9;omega
  have ih : Earlier P (43*(48341+59049*j)-286) :=
    fun e a b lt => induction_bound inv paid hb tests e a b (by omega)
  rw [nine inv]
  unfold Near
  exact (anchor inv paid (by omega) ih _ (by omega) (by omega)).trans
    (anchor inv paid (by omega) ih _ (by omega) (by omega)).symm

#print axioms first_core
#print axioms all_indices
end CollatzConjecture.B09Grammar
