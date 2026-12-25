import Collatz.Community.Ledger.Row314EnvelopeFootprint

namespace CollatzConjecture.Row314EnvelopeFootprintBatch

open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprint (FormMem PaidAt PaidList primitiveForms footprint_of_forms)
open ThreeHeightSixGateCertificates (Form value)

abbrev Header := ℕ → Option Claim

def headerOf (claims : Array Claim) : Header := fun i => claims[i]?

structure Node where
  claim : Claim
  clock : ℕ
  deps : List ℕ
  edges : List Edge

def Node.claims (n : Node) (header : Header) : List Claim :=
  n.deps.filterMap header

private def Matches (header : Header) (i : ℕ) (n : Claim) : Prop :=
  match header i with
  | none => False
  | some claim => claim.form = n.form ∧ claim.fee = n.fee

private instance (header : Header) (i : ℕ) (n : Claim) : Decidable (Matches header i n) := by
  unfold Matches
  split <;> infer_instance

private theorem matches_eq {header : Header} {i : ℕ} {n c : Claim}
    (matchHeader : Matches header i n) (hit : header i = some c) : c = n := by
  have eq : c.form = n.form ∧ c.fee = n.fee := by simpa [Matches,hit] using matchHeader
  cases c
  cases n
  obtain ⟨rfl,rfl⟩ := eq
  rfl

def Node.Valid (n : Node) (header : Header) (i : ℕ) : Prop :=
  Matches header i n.claim ∧
  n.deps.all (fun k => decide (k < i) && (header k).isSome) = true ∧
  Row314EnvelopePaths.Valid n.claim n.clock (n.claims header) n.edges

instance (n : Node) (header : Header) (i : ℕ) : Decidable (n.Valid header i) := by
  unfold Node.Valid
  infer_instance

/-- Check consecutive nodes on one shared random-access header table. The
table may also contain later headers, which cannot be used by an edge. -/
def check (header : Header) : ℕ → List Node → Bool
  | _, [] => true
  | start, n::ns => decide (n.Valid header start) && check header (start+1) ns

def forms (ns : List Node) : List Form :=
  ns.flatMap (fun n => primitiveForms n.edges)

abbrev PaidBefore (cheap P : ℕ → Prop) (header : Header) (start : ℕ) : Prop :=
  ∀ i, i < start → ∀ n, header i = some n → PaidAt cheap P n

abbrev PaidPrefix (cheap P : ℕ → Prop) (claims : Array Claim) : Prop :=
  ∀ (i : ℕ) (n : Claim), claims[i]? = some n → PaidAt cheap P n

theorem paidPrefix_of_before {cheap P : ℕ → Prop} {claims : Array Claim}
    (paid : PaidBefore cheap P (headerOf claims) claims.size) : PaidPrefix cheap P claims := by
  intro i n hit
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp hit
  exact paid i lt n hit

theorem paidBefore_zero {cheap P : ℕ → Prop} {header : Header} :
    PaidBefore cheap P header 0 := by
  intro i below
  omega

private theorem dep_paid {cheap P : ℕ → Prop} {header : Header} {start : ℕ} {n : Node}
    (indices : n.deps.all (fun i => decide (i < start) && (header i).isSome) = true)
    (paid : PaidBefore cheap P header start) : PaidList cheap P (n.claims header) := by
  intro d mem
  change d ∈ n.deps.filterMap header at mem
  obtain ⟨i,mem,hit⟩ := List.mem_filterMap.mp mem
  have valid := List.all_eq_true.mp indices i mem
  exact paid i (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1) d hit

private theorem extend {cheap P : ℕ → Prop} {header : Header} {start : ℕ} {n : Claim}
    (matchHeader : Matches header start n)
    (old : PaidBefore cheap P header start) (new : PaidAt cheap P n) :
    PaidBefore cheap P header (start+1) := by
  intro i lt d hit
  by_cases prev : i < start
  · exact old i prev d hit
  · have eq : i = start := by omega
    subst i
    exact (matches_eq matchHeader hit).symm ▸ new

/-- Advance a symbolic paid prefix once a single closed page check has
succeeded. The payment predicate can be chosen after the page is verified
provided it contains the page's primitive affine forms. -/
theorem pay {cheap P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {header : Header} {start : ℕ} {nodes : List Node}
    (checked : check header start nodes = true)
    (ready : PaidBefore cheap P header start)
    (supplied : ∀ c, FormMem (forms nodes) c → cheap c) :
    PaidBefore cheap P header (start+nodes.length) := by
  induction nodes generalizing start with
  | nil => simpa using ready
  | cons n ns ih =>
    have pair : (decide (n.Valid header start) && check header (start+1) ns) = true := checked
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp pair
    obtain ⟨same,indices,valid⟩ : n.Valid header start := of_decide_eq_true first
    have localFoot := footprint_of_forms (es := n.edges) (forms := forms (n::ns))
      (fun f mem => by
        change f ∈ primitiveForms n.edges ++ forms ns
        exact List.mem_append.mpr (Or.inl mem)) supplied
    have new := Row314EnvelopeFootprint.certify inv valid (dep_paid indices ready) localFoot
    have next := extend same ready new
    have tailSupplied : ∀ c, FormMem (forms ns) c → cheap c := by
      intro c hc
      obtain ⟨f,mem,u,eq⟩ := hc
      apply supplied c
      refine ⟨f,?_,u,eq⟩
      change f ∈ primitiveForms n.edges ++ forms ns
      exact List.mem_append.mpr (Or.inr mem)
    have final := ih rest next tailSupplied
    have len : start+(n::ns).length = start+1+ns.length := by
      simp only [List.length_cons]
      omega
    rw [len]
    exact final

/-- Use one finite form union shared by arbitrary numbers of checked pages. -/
theorem pay_of_forms {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {header : Header} {start : ℕ} {nodes : List Node} {shared : List Form}
    (checked : check header start nodes = true)
    (ready : PaidBefore (FormMem shared) P header start)
    (subset : ∀ f ∈ forms nodes, f ∈ shared) :
    PaidBefore (FormMem shared) P header (start+nodes.length) := by
  apply pay inv checked ready
  intro c mem
  obtain ⟨f,occurs,u,eq⟩ := mem
  exact ⟨f,subset f occurs,u,eq⟩

#print axioms paidPrefix_of_before
#print axioms pay
#print axioms pay_of_forms
end CollatzConjecture.Row314EnvelopeFootprintBatch
