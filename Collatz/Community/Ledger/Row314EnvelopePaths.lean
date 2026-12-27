import Collatz.Community.Ledger.Row224HeightThreeDAG

namespace CollatzConjecture.Row314EnvelopePaths

open ThreeHeightSixGateCertificates (Form Gate Avoids upper value endpoint connects)
open private endpoints_labels mod_val avoids_at from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private Rebases rebase_at offset stride cost_at from
  Collatz.Community.Ledger.Row224HeightThreeDAG

/-- An affine comparison with the maximum charge for each terminal helper. -/
structure Claim where
  form : Form
  fee : ℕ

abbrev Buyer (P : ℕ → Prop) (budget : ℕ) :=
  ∀ c, c%576=82 → c%147456≠65170 → c≤budget → (P c ↔ P (9*c-1))

def Claim.Paid (P : ℕ → Prop) (n : Claim) : Prop :=
  ∀ u, Buyer P (n.fee * value n.form u) →
    (P (value n.form u) ↔ P (9*value n.form u-1))

abbrev PaidList (P : ℕ → Prop) (l : List Claim) := ∀ n ∈ l, n.Paid P

theorem paidNil {P : ℕ → Prop} : PaidList P [] := by simp [PaidList]

theorem paidCons {P : ℕ → Prop} {n : Claim} {ns : List Claim}
    (h : n.Paid P) (hs : PaidList P ns) : PaidList P (n::ns) := by
  intro m mem
  rcases List.mem_cons.mp mem with e | rest
  · exact e ▸ h
  · exact hs m rest

structure Edge where
  gate : Gate
  prior : Option ℕ

private def Cost (n : Claim) (deps : List Claim) (e : Edge) : Prop :=
  let g := e.gate.form
  match e.prior with
  | none => g.constant%576=82 ∧ g.slope%576=0 ∧ Avoids g.constant g.slope 147456 65170 ∧
            g.constant≤n.fee*n.form.constant ∧ g.slope≤n.fee*n.form.slope
  | some i => match deps[i]? with
    | none => False
    | some d => Rebases d.form g ∧ d.fee*g.constant≤n.fee*n.form.constant ∧
                 d.fee*g.slope≤n.fee*n.form.slope

private instance (n : Claim) (deps : List Claim) (e : Edge) : Decidable (Cost n deps e) := by
  unfold Cost
  split
  · infer_instance
  · split <;> infer_instance

private def ValidEdge (n : Claim) (deps : List Claim) (e : Edge) : Prop :=
  0<e.gate.form.constant ∧ 2^e.gate.clocks ∣ e.gate.form.slope ∧ Cost n deps e
private instance (n : Claim) (deps : List Claim) (e : Edge) : Decidable (ValidEdge n deps e) := by
  unfold ValidEdge
  infer_instance

private theorem edge_sound {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {n : Claim} {deps : List Claim} {e : Edge} (ok : ValidEdge n deps e) (paid : PaidList P deps)
    (u : ℕ) (buy : Buyer P (n.fee*value n.form u)) :
    P (value e.gate.entry u) ↔ P (value e.gate.exit u) := by
  obtain ⟨pos,precise,cost⟩ := ok
  have payment : P (value e.gate.form u) ↔ P (9*value e.gate.form u-1) := by
    cases ref : e.prior with
    | none =>
      simp only [Cost,ref] at cost
      obtain ⟨row,fixed,protect,base,step⟩ := cost
      apply buy _ (mod_val _ u _ _ row fixed) (avoids_at protect u)
      simpa using cost_at (f:=n.form) (g:=e.gate.form) (fee:=n.fee) (cost:=1) u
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
        exact earlier (fun c row protect size => buy c row protect (size.trans (cost_at u base step)))
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=u) pos precise
  have eq := lo.symm.trans (payment.trans hi)
  cases rev : e.gate.backwards
  · simpa [Gate.entry,Gate.exit,rev] using eq
  · simpa [Gate.entry,Gate.exit,rev] using eq.symm

private theorem chain {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {n : Claim} {deps : List Claim} {es : List Edge} {a b : Form}
    (ok : es.all (fun e => decide (ValidEdge n deps e)) = true)
    (walk : connects a (es.map Edge.gate) b = true)
    (paid : PaidList P deps) (u : ℕ) (buy : Buyer P (n.fee*value n.form u)) :
    P (value a u) ↔ P (value b u) := by
  induction es generalizing a with
  | nil => rw [show a=b from of_decide_eq_true walk]
  | cons e tail ih =>
    have ⟨v,rest⟩ := Bool.and_eq_true_iff.mp ok
    have ⟨first,next⟩ := Bool.and_eq_true_iff.mp walk
    rw [show a=e.gate.entry from of_decide_eq_true first]
    exact (edge_sound inv (of_decide_eq_true v) paid u buy).trans (ih rest next)

def Valid (n : Claim) (j : ℕ) (deps : List Claim) (es : List Edge) : Prop :=
  0<n.form.constant ∧ 2^j ∣ n.form.slope ∧
  es.all (fun e => decide (ValidEdge n deps e)) = true ∧
  connects (endpoint n.form j) (es.map Edge.gate) (endpoint (upper n.form) j) = true

instance (n : Claim) (j : ℕ) (deps : List Claim) (es : List Edge) : Decidable (Valid n j deps es) := by
  unfold Valid
  infer_instance

/-- Earlier claims are ordinary Lean arguments. Each data page only pays
for the affine claims it actually cites. -/
theorem certify {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {n : Claim} {j : ℕ} {deps : List Claim} {es : List Edge}
    (ok : Valid n j deps es) (paid : PaidList P deps) : n.Paid P := by
  intro u buy
  obtain ⟨pos,precise,safe,walk⟩ := ok
  obtain ⟨lo,hi⟩ := endpoints_labels inv (k:=u) pos precise
  exact lo.trans ((chain inv safe walk paid u buy).trans hi.symm)

#print axioms certify
end CollatzConjecture.Row314EnvelopePaths
