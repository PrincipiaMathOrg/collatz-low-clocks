import Collatz.Community.Ledger.Row314CostedPointed
namespace CollatzConjecture.WalletTerminalMultiplicity
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopePaths (Edge)
open Row314AffineTerminals (Terminal)
open ThreeHeightSixGateCertificates (value)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

def FiniteMenu (P : ℕ → ℕ → Prop) : Prop := ∃ fs : List (ℕ → ℕ),∀ u c,P u c → ∃ f∈fs,c=f u

private theorem merge {α : Type*} (ks : List α) (P : α → ℕ → ℕ → Prop)
    (finite : ∀ k∈ks,FiniteMenu (P k)) : FiniteMenu (fun u c=>∃ k∈ks,P k u c) :=by
  induction ks with
  | nil => exact ⟨[],by simp⟩
  | cons a ks ih =>
    obtain ⟨fs,head⟩:=finite a List.mem_cons_self
    obtain ⟨gs,tail⟩:=ih (fun k hk=>finite k (List.mem_cons_of_mem a hk))
    refine ⟨fs++gs,?_⟩
    rintro u c ⟨k,mem,pk⟩
    rcases List.mem_cons.mp mem with rfl|old
    · obtain ⟨f,m,eq⟩:=head u c pk
      exact ⟨f,List.mem_append_left _ m,eq⟩
    · obtain ⟨f,m,eq⟩:=tail u c ⟨k,old,pk⟩
      exact ⟨f,List.mem_append_right _ m,eq⟩

theorem finite {g : ℕ → Option Node} {header : Header} (valid : ∀ i n,g i=some n → n.Valid header i)
    (i : ℕ) : FiniteMenu (Terminal g header i) :=by
  classical
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases gn : g i with
    | none =>
      refine ⟨[],?_⟩
      intro u c term
      cases term <;> simp_all
    | some n =>
      let B (e : Edge) (j u c : ℕ) : Prop := ∃ d,header j=some d ∧
        Terminal g header j (offset d.form e.gate.form+stride d.form e.gate.form*u) c
      let E (e : Edge) (u c : ℕ) : Prop := c=value e.gate.form u ∨ ∃ j∈n.deps,B e j u c
      have each (e : Edge) : FiniteMenu (E e) :=by
        have branch (j : ℕ) (jm : j∈n.deps) : FiniteMenu (B e j) :=by
          have lt : j < i :=of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (valid i n gn).2.1 j jm)).1
          cases hd : header j with
          | none => exact ⟨[],by rintro u c ⟨_,bad,_⟩;simp [hd] at bad⟩
          | some d =>
            obtain ⟨fs,rec⟩:=ih j lt
            let rebase := fun u=>offset d.form e.gate.form+stride d.form e.gate.form*u
            refine ⟨fs.map (fun f=>f ∘ rebase),?_⟩
            rintro u c ⟨v,hv,term⟩
            obtain rfl:=Option.some.inj (hv.symm.trans hd)
            obtain ⟨f,mem,eq⟩:=rec _ c term
            exact ⟨_,List.mem_map.mpr ⟨f,mem,rfl⟩,eq⟩
        obtain ⟨fs,sub⟩:=merge n.deps (B e) branch
        refine ⟨value e.gate.form::fs,?_⟩
        rintro u c (eq|prior)
        · exact ⟨_,List.mem_cons_self,eq⟩
        · obtain ⟨f,mem,eq⟩:=sub u c prior
          exact ⟨f,List.mem_cons_of_mem _ mem,eq⟩
      obtain ⟨fs,all⟩:=merge n.edges E (fun e _=>each e)
      refine ⟨fs,?_⟩
      intro u c term
      apply all
      cases term with
      | primitive found mem bare =>
        obtain rfl:=Option.some.inj (found.symm.trans gn)
        exact ⟨_,mem,Or.inl rfl⟩
      | via found mem prior ref member idx child =>
        obtain rfl:=Option.some.inj (found.symm.trans gn)
        exact ⟨_,mem,Or.inr ⟨_,member,_,idx,child⟩⟩

theorem uniform : ∃ N,∀ h,∃ cs : Finset ℕ,cs.card ≤ N ∧ ∀ c,Row314CostedPointed.terminal h c → c∈cs :=by
  classical
  let book:=Row314CompFiveGraph.book
  have valid (i n) (hit : book.get i=some n) : n.Valid Row314CompFiveData.header i :=by
    simpa using book.valid i n hit
  choose fs hit using (fun i=>finite valid i)
  let all := (List.range 4865).flatMap fs
  refine ⟨all.length,?_⟩
  intro h
  obtain ⟨z,picked,head,_,_⟩:=Row314CompFiveLocate.pick_spec (h/8)
  let cs:=all.map (fun f=>f z.parameter)
  refine ⟨cs.toFinset,?_ ,?_⟩
  · exact cs.toFinset_card_le.trans_eq (List.length_map ..)
  · rintro c ⟨v,pv,used,_⟩
    obtain rfl:=Option.some.inj (pv.symm.trans picked)
    obtain ⟨f,mem,eq⟩:=hit _ _ _ used
    have allowed : f∈all :=List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (Row314CompFiveData.header_bound head),mem⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,allowed,eq.symm⟩)
#print axioms finite
#print axioms uniform
end CollatzConjecture.WalletTerminalMultiplicity
