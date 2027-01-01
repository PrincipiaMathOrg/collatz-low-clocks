import Collatz.Community.Ledger.WalletNestedGrowth
namespace CollatzConjecture.WalletRawOwnerShapes
open Row314CheckedSegments (Segment)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Edge Claim)
open ThreeHeightSixGateCertificates (value Form)
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

structure Line where
  index : ℕ
  a : ℕ
  s : ℕ
  b : ℕ
  m : ℕ
  deriving DecidableEq

def remaining : List Line := [⟨196,942130,1119744,992530,1179648⟩,
⟨398,11317042,80621568,2514898,17915904⟩,
⟨409,132249394,161243136,29388754,35831808⟩,
⟨1106,297010,995328,352018,1179648⟩,
⟨1958,409906,746496,161938,294912⟩,
⟨1958,409906,746496,91090,165888⟩,
⟨1972,1343026,4478976,530578,1769472⟩,
⟨1972,1343026,4478976,298450,995328⟩,
⟨1974,2836018,4478976,1120402,1769472⟩,
⟨1974,2836018,4478976,630226,995328⟩,
⟨3183,7651378,35831808,4030354,18874368⟩,
⟨3185,34525234,53747712,18186130,28311552⟩,
⟨4273,1502002,2239488,1582354,2359296⟩,
⟨4864,33529906,35831808,37721170,40310784⟩]
def solved : List Line := [⟨5,382258,2239488,402706,2359296⟩,
⟨1015,30023218,35831808,31629394,37748736⟩,
⟨1195,7628338,17915904,8036434,18874368⟩,
⟨1667,16586290,161243136,17473618,169869312⟩,
⟨3307,102193714,322486272,121118482,382205952⟩,
⟨4289,18586162,322486272,22028050,382205952⟩,
⟨4731,106165810,161243136,111845458,169869312⟩]
def shapes : List Line := remaining++solved

def raw (i : ℕ) (n : Node) (e : Edge) : Line :=
  ⟨i,n.claim.form.constant,n.claim.form.slope,e.gate.form.constant,e.gate.form.slope⟩

def ok (i : ℕ) (n : Node) (e : Edge) : Bool :=
  if e.prior.isSome then true else
  let w:=raw i n e
  decide (81*w.a<64*w.b+18 ∧ 81*w.s≤64*w.m) ||
  decide (w.a%2304≠2098 ∧ w.s%2304=0) || decide (w∈shapes)

def node (header : Header) (i : ℕ) (n : Node) :=
  WalletNestedGrowth.node header i n && n.edges.all (ok i n)
def batch (header : Header) : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => node header i n && batch header (i+1) ns

def Checks {header : Header} {start count : ℕ} (book : Segment header start count) :=
  ∀ i n,book.get i=some n → node header (start+i) n=true

theorem base {header start count} {book : Segment header start count} (h : Checks book) :
    WalletNestedGrowth.Checks book :=fun i n hn=> (Bool.and_eq_true_iff.mp (h i n hn)).1
private theorem scan {header : Header} {i k : ℕ} {ns : List Node} {n : Node} (ok : batch header i ns=true) (at' : ns[k]?=some n) :
    node header (i+k) n=true := by
  induction ns generalizing i k with
  | nil => simp at at'
  | cons a ns ih =>
    obtain ⟨first,tail⟩:=Bool.and_eq_true_iff.mp ok
    cases k with
    | zero => simp at at';subst n;simpa using first
    | succ k => exact (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih tail at')

theorem leaf {header : Header} {start : ℕ} {nodes : List Node}
    (checked : Row314EnvelopeFootprintBatch.check header start nodes=true)
    (ok : batch header start nodes=true) : Checks (Row314CheckedSegments.ofList checked) := by
  intro i n found
  exact scan ok found

theorem join {header : Header} {start a b : ℕ} {l : Segment header start a}
    {r : Segment header (start+a) b} (left : Checks l) (right : Checks r) : Checks (Row314CheckedSegments.append l r) := by
  intro i n at'
  change (if i<a then l.get i else r.get (i-a))=some n at at'
  split at at'
  · exact left _ _ at'
  · have z:=right _ _ at'
    convert z using 2 <;> omega




theorem classify {header : Header} {length : ℕ} {book : Segment header 0 length}
    {i u c : ℕ} {r : Claim} (cert : Checks book) (hd : header i=some r)
    (direct : WalletNestedGrowth.Direct book i u c) (row : value r.form u%2304=2098)
    (cost : 64*c+18≤81*value r.form u) :
    ∃ w∈shapes,w.index=i ∧ value r.form u=w.a+w.s*u ∧ c=w.b+w.m*u :=by
  obtain ⟨n,e,atN,member,prim,rfl⟩:=direct
  have valid:=book.valid i n atN
  simp only [Nat.zero_add] at valid
  obtain rfl:=matches_eq valid.1 hd
  have pass:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp (cert i n atN)).2 e member
  simp only [Nat.zero_add,ok,prim,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Bool.or_eq_true,
    decide_eq_true_eq,raw] at pass
  rcases pass with ((⟨small,slope⟩|⟨moda,mods⟩)|inside)
  · have scaled:=Nat.mul_le_mul_right u slope
    simp only [value,Nat.mul_add,←Nat.mul_assoc] at cost
    omega
  · simp only [value,Nat.add_mod,Nat.mul_mod,mods,Nat.zero_mul,Nat.add_zero,Nat.mod_mod] at row
    exact False.elim (moda (by simpa using row))
  · exact ⟨_,inside,rfl,rfl,rfl⟩
#print axioms classify
end CollatzConjecture.WalletRawOwnerShapes
