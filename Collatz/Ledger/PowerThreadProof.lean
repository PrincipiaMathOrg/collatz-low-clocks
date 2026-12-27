import Collatz.Ledger.PowerThreadNeighbours
/-!
# A ternary cover with a shared book of eligible helpers

Numbers only select candidate routes. The kernel checks each selected route
at its actual outer buyer and on the entire parameter progression.
-/
namespace CollatzConjecture.PowerThreadProof
open ThreeHeightSixGateCertificates (Form value)
open PowerThreadTernary (Token sub sub_value Covered Route)
open PowerThreadNeighbours (Good Holds split leaf)

set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

abbrev Book := ℕ → Token

/-- Use the same parameter for a gate and its owner. -/
def useAt (t : Token) (w : Form) (back : Bool) (k : ℕ) : Token := by
  refine ⟨⟨sub t.hop.form w,back,k,k⟩,?_⟩
  intro n
  change Row314StratifiedPrice.Floor _ (value (sub _ _) n)
  rw [sub_value]
  exact t.duty _

def item (book : Book) (w : ℕ) : Token :=
  let id:=w%16384
  let k:=(w/2^14)%128
  let rev:=(w/2^21)%2
  let f:=(w/2^22)%128
  let g:=(w/2^29)%64
  let u:=w/2^35
  useAt (book id) ⟨u,2^f*3^g⟩ (rev==1) k

def unpack (book : Book) : ℕ → ℕ → List Token
  | 0, _ => []
  | n+1, y => if y=0 then [] else item book (y%2^116) :: unpack book n (y/2^116)

inductive Tree where
  | path (code : ℕ)
  | three (x y z : Tree)

def check (book : Book) (b : Form) (k limit : ℕ) : ℕ → ℕ → Tree → Bool
  | r,m,.path y =>
      let source:=sub b ⟨r,m⟩
      decide (0< source.slope ∧ Route source k k (unpack book limit y))
  | r,m,.three x y z =>
      check book b k limit r (3*m) x &&
      check book b k limit (r+m) (3*m) y &&
      check book b k limit (r+2*m) (3*m) z

variable {f : Form} {book : Book} {k limit r m : ℕ}

theorem checked (good : Good f) (tree : Tree)
    (ok : check book f k limit r m tree=true) : Holds f r m := by
  induction tree generalizing r m with
  | path code =>
    simp only [check,decide_eq_true_eq] at ok
    exact leaf good ok.1 ok.2
  | three x y z xh yh zh =>
    simp only [check,Bool.and_eq_true] at ok
    exact split (xh ok.1.1) (yh ok.1.2) (zh ok.2)

/-- The range test is separated so each chunk can be checked once. -/
theorem part (good : Good f) (book : Book) (tree : Tree)
    (ok : check book f 32 64 r m tree=true) :
    Holds f r m := checked good tree ok


/-- The checked predicate can be used below any coarser branch. -/
theorem refineLine (h : Holds f r m) (i s : ℕ) :
    Holds f (r+m*i) (m*s) := by
  intro n
  rw [show r+m*i+m*s*n=r+m*(i+s*n) by ring]
  exact h _

/-- All representatives of a checked progression are joined at the
original price. -/
theorem paid (good : Good f) (tree : Tree)
    (ok : check book f k limit r m tree=true) (u : ℕ)
    {P : ℕ → Prop} (inv : ∀ z, P z ↔ P (shortcutStep z)) :
    Row314CommonRank.Below Row314ResidualBuyerRank.rank P (value f (r+m*u)) →
      ThreeLowPairRank.Q P (value f (r+m*u)) :=
  PowerThreadTernary.use_covered (checked good tree ok u) inv

#print axioms checked
#print axioms part
#print axioms refineLine
#print axioms paid
end CollatzConjecture.PowerThreadProof
