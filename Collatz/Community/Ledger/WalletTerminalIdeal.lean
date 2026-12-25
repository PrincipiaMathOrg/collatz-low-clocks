import Collatz.Community.Ledger.Row314AffineTerminals
namespace CollatzConjecture.WalletTerminalIdeal
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Edge)
open Row314AffineTerminals (Terminal)
open ThreeHeightSixGateCertificates (value)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG
abbrev Pred := ℕ → Prop
/-- The closure properties used by the exact terminal graph. -/
structure SmallFamily (Small : Pred → Prop) : Prop where
  subset : ∀ {E F}, Small E → (∀ x,F x → E x) → Small F
  empty : Small (fun _=>False)
  union : ∀ {E F},Small E → Small F → Small (fun x=>E x ∨ F x)
  image : ∀ {E},Small E → ∀ a b : ℕ, Small (fun x=>∃ u,E u ∧ x=a+b*u)

theorem SmallFamily.finite {Small} (I : SmallFamily Small) {α : Type*} (l : List α) (E : α → Pred)
    (h : ∀ k ∈ l,Small (E k)) : Small (fun x=>∃ k ∈ l,E k x) :=by
  induction l with
  | nil => simpa using I.empty
  | cons a l ih =>
    apply I.subset (I.union (h _ List.mem_cons_self) (ih (fun k hk=>h k (List.mem_cons_of_mem a hk))))
    simp

theorem terminal {Small} (I : SmallFamily Small) {g : ℕ → Option Node} {header : Header}
    (valid : ∀ i n,g i=some n → n.Valid header i)
    (i : ℕ) : ∀ E, Small E → Small (fun c=>∃ u,E u ∧ Terminal g header i u c) :=by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro E estate
    cases gn : g i with
    | none =>
      apply I.subset I.empty
      rintro c ⟨u,_,term⟩
      cases term with
      | primitive hit _ _ => simp_all
      | via hit _ _ _ _ _ _ => simp_all
    | some n =>
      let branch (e : Edge) (j : ℕ) : Pred := fun c => ∃ d,header j=some d ∧
        ∃ w,(∃ u,E u ∧ w=offset d.form e.gate.form+stride d.form e.gate.form*u) ∧ Terminal g header j w c
      let prim (e : Edge) : Pred :=fun c=>∃ u,E u ∧ c=value e.gate.form u
      let step (e : Edge) : Pred :=fun c=>∃ j ∈ n.deps,branch e j c
      have each (e : Edge) : Small (fun c=>prim e c ∨ step e c) :=by
        apply I.union (I.image estate e.gate.form.constant e.gate.form.slope)
        apply I.finite n.deps (branch e)
        intro j jm
        have lt : j < i := of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (valid i n gn).2.1 j jm)).1
        cases hj : header j with
        | none =>
          apply I.subset I.empty
          rintro c ⟨d,hd,_⟩;simp_all
        | some d =>
          apply I.subset (ih j lt _ (I.image estate (offset d.form e.gate.form) (stride d.form e.gate.form)))
          rintro c ⟨d',hd',run⟩
          obtain rfl : d'=d := Option.some.inj (hd'.symm.trans hj)
          exact run
      apply I.subset (I.finite n.edges (fun e c=>prim e c ∨ step e c) (fun e _=>each e))
      rintro c ⟨u,eu,term⟩
      cases term with
      | primitive hit mem bare =>
        obtain rfl := Option.some.inj (hit.symm.trans gn)
        exact ⟨_,mem,Or.inl ⟨_,eu,rfl⟩⟩
      | via hit mem ref dep member index below =>
        obtain rfl := Option.some.inj (hit.symm.trans gn)
        exact ⟨_,mem,Or.inr ⟨_,member,_,index,_,⟨_,eu,rfl⟩,below⟩⟩

#print axioms terminal
end CollatzConjecture.WalletTerminalIdeal
