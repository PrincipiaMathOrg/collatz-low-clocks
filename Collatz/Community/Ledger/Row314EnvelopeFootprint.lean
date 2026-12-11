import Collatz.Community.Ledger.Row314EnvelopePaths

namespace CollatzConjecture.Row314EnvelopeFootprint

open Row314EnvelopePaths (Claim Edge Valid)
open ThreeHeightSixGateCertificates (Form Gate upper value endpoint connects)
open private endpoints_labels mod_val avoids_at from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private rebase_at offset stride cost_at from
  Collatz.Community.Ledger.Row224HeightThreeDAG
open private Cost ValidEdge from Collatz.Community.Ledger.Row314EnvelopePaths

abbrev Buyer (cheap P : ℕ → Prop) (budget : ℕ) : Prop :=
  ∀ c, cheap c → c % 576 = 82 → c % 147456 ≠ 65170 → c ≤ budget →
    (P c ↔ P (9*c-1))

def PaidAt (cheap P : ℕ → Prop) (n : Claim) : Prop :=
  ∀ u, Buyer cheap P (n.fee*value n.form u) →
    (P (value n.form u) ↔ P (9*value n.form u-1))

abbrev PaidList (cheap P : ℕ → Prop) (cs : List Claim) : Prop :=
  ∀ n ∈ cs, PaidAt cheap P n

theorem paidNil {cheap P : ℕ → Prop} : PaidList cheap P [] := by simp [PaidList]

theorem paidCons {cheap P : ℕ → Prop} {n : Claim} {ns : List Claim}
    (head : PaidAt cheap P n) (tail : PaidList cheap P ns) : PaidList cheap P (n::ns) := by
  intro m mem
  rcases List.mem_cons.mp mem with eq | rest
  · exact eq ▸ head
  · exact tail m rest

def primitiveForm (e : Edge) : Option Form :=
  match e.prior with
  | none => some e.gate.form
  | some _ => none

def primitiveForms (es : List Edge) : List Form :=
  es.filterMap primitiveForm

def FormMem (forms : List Form) (c : ℕ) : Prop :=
  ∃ f ∈ forms, ∃ u, c = value f u

def Footprint (cheap : ℕ → Prop) (es : List Edge) : Prop :=
  ∀ e ∈ es, e.prior = none → ∀ u, cheap (value e.gate.form u)

theorem footprint_of_forms {cheap : ℕ → Prop} {es : List Edge} {forms : List Form}
    (inc : ∀ f ∈ primitiveForms es, f ∈ forms)
    (allowed : ∀ c, FormMem forms c → cheap c) : Footprint cheap es := by
  intro e mem bare u
  have hit : e.gate.form ∈ primitiveForms es := by
    apply List.mem_filterMap.mpr
    exact ⟨e,mem,by simp [primitiveForm,bare]⟩
  exact allowed _ ⟨e.gate.form,inc _ hit,u,rfl⟩

private theorem edge_sound {cheap P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a))
    {n : Claim} {deps : List Claim} {e : Edge}
    (ok : ValidEdge n deps e) (paid : PaidList cheap P deps)
    (u : ℕ) (foot : e.prior = none → cheap (value e.gate.form u))
    (buy : Buyer cheap P (n.fee*value n.form u)) :
    P (value e.gate.entry u) ↔ P (value e.gate.exit u) := by
  obtain ⟨pos,precise,cost⟩ := ok
  have payment : P (value e.gate.form u) ↔ P (9*value e.gate.form u-1) := by
    cases ref : e.prior with
    | none =>
      simp only [Cost,ref] at cost
      obtain ⟨row,fixed,protect,base,step⟩ := cost
      have eligible := foot (by first | exact ref | rfl)
      apply buy _ eligible (mod_val _ u _ _ row fixed) (avoids_at protect u)
      simpa using cost_at (f := n.form) (g := e.gate.form) (fee := n.fee) (cost := 1) u
        (by simpa using base) (by simpa using step)
    | some i =>
      cases hit : deps[i]? with
      | none => simp [Cost,ref,hit] at cost
      | some d =>
        simp only [Cost,ref,hit] at cost
        obtain ⟨rebase,base,step⟩ := cost
        have mem : d ∈ deps := List.mem_of_getElem? hit
        have earlier := paid d mem (offset d.form e.gate.form + stride d.form e.gate.form*u)
        rw [rebase_at rebase u] at earlier
        exact earlier (fun c eligible row protect size =>
          buy c eligible row protect (size.trans (cost_at u base step)))
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k := u) pos precise
  have eq := lo.symm.trans (payment.trans hi)
  cases rev : e.gate.backwards
  · simpa [Gate.entry,Gate.exit,rev] using eq
  · simpa [Gate.entry,Gate.exit,rev] using eq.symm

private theorem chain {cheap P : ℕ → Prop}
    (inv : ∀ a, P a ↔ P (shortcutStep a))
    {n : Claim} {deps : List Claim} {es : List Edge} {a b : Form}
    (ok : es.all (fun e => decide (ValidEdge n deps e)) = true)
    (walk : connects a (es.map Edge.gate) b = true)
    (paid : PaidList cheap P deps) (foot : Footprint cheap es)
    (u : ℕ) (buy : Buyer cheap P (n.fee*value n.form u)) :
    P (value a u) ↔ P (value b u) := by
  induction es generalizing a with
  | nil => rw [show a = b from of_decide_eq_true walk]
  | cons e tail ih =>
    have ⟨v,rest⟩ := Bool.and_eq_true_iff.mp ok
    have ⟨first,next⟩ := Bool.and_eq_true_iff.mp walk
    rw [show a = e.gate.entry from of_decide_eq_true first]
    have head : e.prior = none → cheap (value e.gate.form u) :=
      fun bare => foot e List.mem_cons_self bare u
    have tailFoot : Footprint cheap tail :=
      fun g mem => foot g (List.mem_cons_of_mem e mem)
    exact (edge_sound inv (of_decide_eq_true v) paid u head buy).trans (ih rest next tailFoot)

/-- Every primitive comparison is eligible under the same predicate and
satisfies the original protected-cut check. Referenced claims keep their
eligibility predicate when their budget is increased. -/
theorem certify {cheap P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {n : Claim} {j : ℕ} {deps : List Claim} {es : List Edge}
    (ok : Valid n j deps es) (paid : PaidList cheap P deps)
    (foot : Footprint cheap es) : PaidAt cheap P n := by
  intro u buy
  obtain ⟨pos,precise,safe,walk⟩ := ok
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k := u) pos precise
  exact lo.trans ((chain inv safe walk paid foot u buy).trans hi.symm)

#print axioms footprint_of_forms
#print axioms certify
end CollatzConjecture.Row314EnvelopeFootprint
