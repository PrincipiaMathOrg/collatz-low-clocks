import Collatz.Community.Ledger.Row314OriginalTernaryCover

namespace CollatzConjecture.Row314OrderedTernaryShape
open Row314OriginalTernaryCover (Cover Grant Applies)

/-- Each branch stores the offsets of its middle and last children within the
    ordered table. The same shape can be shared at many different offsets. -/
inductive Shape where
  | leaf
  | branch (oneOffset twoOffset : Nat) (zero one two : Shape)

def Shape.tree : Shape → Nat → Cover
  | .leaf, i => .leaf i
  | .branch r s x y z, i =>
    .split (x.tree i) (y.tree (i+r)) (z.tree (i+s))

/-- Checking the actual ticket lookup at each offset also checks any proposed
    permutation of the priced ticket catalogue. -/
def Shape.check (lookup : Nat → Option Grant) (sign : Nat) : Shape → Nat → Nat → Nat → Bool
  | .leaf, i, base, stride => (Cover.leaf i).check lookup sign base stride
  | .branch r s x y z, i, base, stride =>
    x.check lookup sign i base (3*stride) &&
    y.check lookup sign (i+r) (base+stride) (3*stride) &&
    z.check lookup sign (i+s) (base+stride+stride) (3*stride)

theorem Shape.tree_check (q : Shape) (lookup : Nat → Option Grant) (sign : Nat) :
    ∀ i b d, (q.tree i).check lookup sign b d = q.check lookup sign i b d := by
  induction q with
  | leaf => intro i b d; rfl
  | branch r s x y z hx hy hz =>
    intro i b d
    simp only [Shape.tree, Shape.check, Cover.check, hx, hy, hz]

theorem Shape.use_priced (q : Shape) {lookup : Nat → Option Grant} {sign i b d : Nat}
    {paid : Nat → Prop} (checked : q.check lookup sign i b d = true)
    (priced : ∀ id grant t, lookup id = some grant → Applies grant sign t → paid t)
    (n : Nat) : paid (b+d*n) := by
  rw [← q.tree_check lookup sign i b d] at checked
  exact (q.tree i).useTickets checked priced n

/-- An ordered catalogue number can be recovered without building a tree of
    identifiers. Its low-order ternary digits select the successive children. -/
def Shape.slot : Shape → Nat → Nat → Nat
  | .leaf, i, _ => i
  | .branch r s x y z, i, n =>
    match n%3 with
    | 0 => x.slot i (n/3)
    | 1 => y.slot (i+r) (n/3)
    | _ => z.slot (i+s) (n/3)

theorem Shape.slot_eq (q : Shape) : ∀ i n, (q.tree i).choose n = q.slot i n := by
  induction q with
  | leaf => intro i n; rfl
  | branch r s x y z hx hy hz =>
    intro i n
    have bound := Nat.mod_lt n (by decide : 0 < 3)
    have digits : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases digits with h | h | h <;> simp [Shape.tree, Cover.choose, Shape.slot, h, hx, hy, hz]

structure ShapeNode where
  zero : Nat
  one : Nat
  two : Nat

structure Layout where
  shape : Shape
  leaves : Nat

def addNode (prior : Array Layout) (node : ShapeNode) : Option (Array Layout) := do
  let x ← prior[node.zero]?
  let y ← prior[node.one]?
  let z ← prior[node.two]?
  return prior.push ⟨.branch x.leaves (x.leaves+y.leaves) x.shape y.shape z.shape,
    x.leaves+y.leaves+z.leaves⟩

/-- Node 0 is the single leaf. Each subsequent record names three older
    children in order. An out-of-range child makes the decoder fail. -/
def decode (nodes : List ShapeNode) (root : Nat) : Option Layout := do
  let layouts ← nodes.foldlM addNode #[⟨.leaf,1⟩]
  layouts[root]?

def checkedRoot (nodes : List ShapeNode) (root : Nat) (lookup : Nat → Option Grant)
    (sign i b d : Nat) : Bool :=
  match decode nodes root with
  | none => false
  | some l => l.shape.check lookup sign i b d

theorem decoded_ticket {nodes : List ShapeNode} {root : Nat}
    {lookup : Nat → Option Grant} {sign i b d : Nat}
    (checked : checkedRoot nodes root lookup sign i b d = true) (n : Nat) :
    ∃ l g, decode nodes root = some l ∧
      lookup (l.shape.slot i n) = some g ∧ Applies g sign (b+d*n) := by
  cases got : decode nodes root with
  | none => simp [checkedRoot,got] at checked
  | some l =>
    have h : l.shape.check lookup sign i b d = true := by
      simpa only [checkedRoot,got] using checked
    rw [← l.shape.tree_check lookup sign i b d] at h
    obtain ⟨g,found,app⟩ := (l.shape.tree i).sound h n
    exact ⟨l,g,rfl,by simpa only [l.shape.slot_eq] using found,app⟩

#print axioms decoded_ticket
#print axioms Shape.tree_check
#print axioms Shape.use_priced
end CollatzConjecture.Row314OrderedTernaryShape
