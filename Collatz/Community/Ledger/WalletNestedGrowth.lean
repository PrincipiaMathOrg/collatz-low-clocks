import Collatz.Community.Ledger.WalletMonotoneTerminal
namespace CollatzConjecture.WalletNestedGrowth
open Row314CheckedSegments (Segment)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Edge Claim)
open ThreeHeightSixGateCertificates (value Form)
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths
open private offset stride rebase_at from Collatz.Community.Ledger.Row224HeightThreeDAG
set_option maxRecDepth 12000
def weight (i : ℕ) : ℕ := min 9216 (if i<1826 then (if i<122 then (if i<92 then (if i<30 then (if i<15 then (if i<7 then (if i=5 then 103 else 54) else (if i<11 then (if i=7 then 324 else 54) else (if i=11 then 86 else 54))) else (if i<18 then (if i<17 then (if i=15 then 86 else 54) else (if i=17 then 86 else 54)) else (if i<26 then (if i=18 then 108 else 54) else (if i=26 then 108 else 54)))) else (if i<73 then (if i<55 then (if i=30 then 61 else 54) else (if i<70 then (if i=55 then 192 else 54) else (if i=70 then 108 else 54))) else (if i<90 then (if i<87 then (if i=73 then 512 else 54) else (if i=87 then 365 else 54)) else (if i<91 then (if i=90 then 108 else 54) else (if i=91 then 144 else 54))))) else (if i<103 then (if i<97 then (if i<94 then (if i=92 then 108 else 54) else (if i<95 then (if i=94 then 183 else 54) else (if i=95 then 108 else 54))) else (if i<99 then (if i<98 then (if i=97 then 365 else 54) else (if i=98 then 108 else 54)) else (if i<100 then (if i=99 then 512 else 54) else (if i=100 then 73 else 54)))) else (if i<115 then (if i<105 then (if i=103 then 216 else 54) else (if i<114 then (if i=105 then 512 else 54) else (if i=114 then 512 else 54))) else (if i<119 then (if i<117 then (if i=115 then 144 else 54) else (if i=117 then 144 else 54)) else (if i<121 then (if i=119 then 512 else 54) else (if i=121 then 512 else 54)))))) else (if i<793 then (if i<166 then (if i<131 then (if i<123 then (if i=122 then 144 else 54) else (if i<127 then (if i=123 then 108 else 54) else (if i=127 then 86 else 54))) else (if i<141 then (if i<134 then (if i=131 then 73 else 54) else (if i=134 then 144 else 54)) else (if i<157 then (if i=141 then 103 else 54) else (if i=157 then 92 else 54)))) else (if i<188 then (if i<175 then (if i=166 then 108 else 54) else (if i<183 then (if i=175 then 512 else 54) else (if i=183 then 61 else 54))) else (if i<236 then (if i<227 then (if i=188 then 61 else 54) else (if i=227 then 547 else 54)) else (if i<792 then (if i=236 then 547 else 54) else (if i=792 then 103 else 54))))) else (if i<1104 then (if i<921 then (if i<899 then (if i=793 then 103 else 54) else (if i<920 then (if i=899 then 243 else 54) else (if i=920 then 243 else 54))) else (if i<1052 then (if i<1046 then (if i=921 then 243 else 54) else (if i=1046 then 82 else 54)) else (if i<1056 then (if i=1052 then 61 else 54) else (if i=1056 then 163 else 54)))) else (if i<1206 then (if i<1126 then (if i<1124 then (if i=1104 then 547 else 54) else (if i=1124 then 163 else 54)) else (if i<1205 then (if i=1126 then 163 else 54) else (if i=1205 then 81 else 54))) else (if i<1756 then (if i<1732 then (if i=1206 then 92 else 54) else (if i=1732 then 73 else 54)) else (if i<1784 then (if i=1756 then 512 else 54) else (if i=1784 then 61 else 54))))))) else (if i<2542 then (if i<2093 then (if i<2058 then (if i<2001 then (if i<1951 then (if i=1826 then 103 else 54) else (if i<1952 then (if i=1951 then 365 else 54) else (if i=1952 then 108 else 54))) else (if i<2010 then (if i<2007 then (if i=2001 then 72 else 54) else (if i=2007 then 152 else 54)) else (if i<2055 then (if i=2010 then 162 else 54) else (if i=2055 then 486 else 54)))) else (if i<2086 then (if i<2068 then (if i=2058 then 108 else 54) else (if i<2073 then (if i=2068 then 86 else 54) else (if i=2073 then 61 else 54))) else (if i<2091 then (if i<2088 then (if i=2086 then 304 else 54) else (if i=2088 then 108 else 54)) else (if i<2092 then (if i=2091 then 547 else 54) else (if i=2092 then 1944 else 54))))) else (if i<2113 then (if i<2100 then (if i<2095 then (if i=2093 then 547 else 54) else (if i<2096 then (if i=2095 then 547 else 54) else (if i=2096 then 547 else 54))) else (if i<2109 then (if i<2107 then (if i=2100 then 81 else 54) else (if i=2107 then 144 else 54)) else (if i<2111 then (if i=2109 then 1366 else 54) else (if i=2111 then 90 else 54)))) else (if i<2130 then (if i<2118 then (if i<2115 then (if i=2113 then 256 else 54) else (if i=2115 then 103 else 54)) else (if i<2121 then (if i=2118 then 607 else 54) else (if i=2121 then 108 else 54))) else (if i<2161 then (if i<2156 then (if i=2130 then 512 else 54) else (if i=2156 then 61 else 54)) else (if i<2178 then (if i=2161 then 512 else 54) else (if i=2178 then 243 else 54)))))) else (if i<3405 then (if i<3273 then (if i<2610 then (if i<2543 then (if i=2542 then 61 else 54) else (if i<2609 then (if i=2543 then 61 else 54) else (if i=2609 then 103 else 54))) else (if i<3250 then (if i<3053 then (if i=2610 then 103 else 54) else (if i=3053 then 256 else 54)) else (if i<3256 then (if i=3250 then 61 else 54) else (if i=3256 then 103 else 54)))) else (if i<3388 then (if i<3276 then (if i=3273 then 103 else 54) else (if i<3376 then (if i=3276 then 163 else 54) else (if i=3376 then 86 else 54))) else (if i<3396 then (if i<3391 then (if i=3388 then 512 else 54) else (if i=3391 then 547 else 54)) else (if i<3402 then (if i=3396 then 324 else 54) else (if i=3402 then 512 else 54))))) else (if i<4210 then (if i<3419 then (if i<3406 then (if i=3405 then 512 else 54) else (if i<3414 then (if i=3406 then 512 else 54) else (if i=3414 then 108 else 54))) else (if i<3461 then (if i<3453 then (if i=3419 then 86 else 54) else (if i=3453 then 108 else 54)) else (if i<3485 then (if i=3461 then 86 else 54) else (if i=3485 then 144 else 54)))) else (if i<4353 then (if i<4263 then (if i<4230 then (if i=4210 then 81 else 54) else (if i=4230 then 103 else 54)) else (if i<4264 then (if i=4263 then 103 else 54) else (if i=4264 then 103 else 54))) else (if i<4691 then (if i<4354 then (if i=4353 then 512 else 54) else (if i=4354 then 108 else 54)) else (if i<4757 then (if i=4691 then 256 else 54) else (if i=4757 then 86 else 54))))))))
private theorem weight_le (i : ℕ) : weight i≤9216 :=by
  exact Nat.min_le_left _ _

def edge (header : Header) (i : ℕ) (n : Node) (e : Edge) : Bool :=
  match e.prior with
  | none => decide (weight i*n.claim.form.constant≤243*e.gate.form.constant+54 ∧
      weight i*n.claim.form.slope≤243*e.gate.form.slope)
  | some k => match (n.claims header)[k]? with
    | none => false
    | some d => n.deps.all fun j => match header j with
      | none => true
      | some c => if c.form=d.form ∧ c.fee=d.fee then
          decide (9216*n.claim.form.constant≤weight j*e.gate.form.constant ∧
            9216*n.claim.form.slope≤weight j*e.gate.form.slope)
        else true

def node (header : Header) (i : ℕ) (n : Node) :=
  WalletMonotoneTerminal.node i n && n.edges.all (edge header i n)
def batch (header : Header) : ℕ → List Node → Bool
  | _,[] => true
  | i,n::ns => node header i n && batch header (i+1) ns

def Checks {header : Header} {start count : ℕ} (book : Segment header start count) :=
  ∀ i n,book.get i=some n → node header (start+i) n=true

theorem base {header start count} {book : Segment header start count} (h : Checks book) :
    WalletMonotoneTerminal.Checks book :=fun i n hn=> (Bool.and_eq_true_iff.mp (h i n hn)).1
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



/-- A direct use means exactly a primitive leaf of the current native node,
without recursing to a dependency. -/
def Direct {header length} (book : Segment header 0 length) (i u c : ℕ) : Prop :=
  ∃ n e, book.get i=some n ∧ e∈n.edges ∧ e.prior=none ∧ c=value e.gate.form u

theorem statement {header : Header} {length : ℕ} {book : Segment header 0 length} (cert : Checks book)
    {i u c : ℕ} (used : Row314AffineTerminals.Terminal book.get header i u c) :
    ∀ r, header i=some r →
       weight i*value r.form u≤243*c+54 ∧
       (Direct book i u c ∨ 9216*value r.form u≤243*c+54) :=by
  induction used with
  | @primitive i u n e found mem bare =>
    intro r has
    have sound:=book.valid i n found
    simp only [Nat.zero_add] at sound
    obtain rfl:=matches_eq sound.1 has
    have tested:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp (cert i n found)).2 e mem
    simp only [Nat.zero_add,edge,bare,decide_eq_true_eq] at tested
    obtain ⟨a,b⟩:=tested
    have t:=Nat.mul_le_mul_right u b
    refine ⟨?_,Or.inl ⟨n,e,found,mem,bare,rfl⟩⟩
    simp only [value,Nat.mul_add,←Nat.mul_assoc];omega
  | @via i u n e k d j c found mem ref dep member index used ih =>
    intro r has
    have sound:=book.valid i n found
    simp only [Nat.zero_add] at sound
    obtain rfl:=matches_eq sound.1 has
    have tested:=List.all_eq_true.mp (Bool.and_eq_true_iff.mp (cert i n found)).2 e mem
    simp only [Nat.zero_add,edge,ref,dep] at tested
    have cond:=List.all_eq_true.mp tested j member
    simp [index] at cond
    have t:=Nat.mul_le_mul_right u cond.2
    have enter : 9216*value n.claim.form u≤weight j*value e.gate.form u :=by
      simp only [value,Nat.mul_add,←Nat.mul_assoc];omega
    obtain ⟨_,_,_,_,verified,_⟩:=sound
    obtain ⟨_,_,cost⟩ : ValidEdge n.claim (n.claims header) e :=of_decide_eq_true (List.all_eq_true.mp verified e mem)
    simp only [Cost,ref,dep] at cost
    obtain ⟨reb,_,_⟩:=cost
    have previous:=(ih d index).1
    rw [rebase_at reb u] at previous
    have full:=enter.trans previous
    exact ⟨(Nat.mul_le_mul_right _ (weight_le i)).trans full,Or.inr full⟩
#print axioms statement
end CollatzConjecture.WalletNestedGrowth
