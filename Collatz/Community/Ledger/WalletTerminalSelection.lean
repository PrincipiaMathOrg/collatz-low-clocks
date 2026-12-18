import Collatz.Community.Ledger.WalletTerminalIdeal
import Collatz.Community.Ledger.Row314CheckedSegments
import Collatz.Community.Ledger.Row314EnvelopeLocate
namespace CollatzConjecture.WalletTerminalSelection
open WalletTerminalIdeal (SmallFamily Pred)
open Row314EnvelopeFootprintBatch (Node Header)
open Row314EnvelopeLocate (Contact)
open Row314EnvelopePaths (Claim)
open Row314AffineTerminals (Terminal)
open Row314CheckedSegments (Segment)
open ThreeHeightSixGateCertificates (value)
open private matches_eq from Collatz.Community.Ledger.Row314EnvelopeFootprintBatch

def Active (sel : ℕ → Option Contact) (owner : ℕ → ℕ) (bad : Pred) (i u : ℕ) : Prop :=
  ∃ t z,sel t=some z ∧ z.index=i ∧ z.parameter=u ∧ bad (owner t)

/-- The complete selected terminal image is small for any original finite checked
book and any injective physical owner line. Even a constant root contributes at
most one selected parameter, since the selector is a function. -/
theorem selected {Small} (I : SmallFamily Small)
    (single : ∀ a : ℕ,Small (fun x=>x=a))
    {bad : Pred} (roots : ∀ a b : ℕ,0<a → 0<b → Small (fun u=>bad (a+b*u)))
    {header : Header} {count : ℕ} (book : Segment header 0 count)
    (bounded : ∀ i d, header i=some d → i < count)
    (sel : ℕ → Option Contact) (owner : ℕ → ℕ) (inj : Function.Injective owner)
    (spec : ∀ t z,sel t=some z → header z.index=some z.claim ∧ value z.claim.form z.parameter=owner t) :
    Small (fun c=>∃ t z,sel t=some z ∧ bad (owner t) ∧ Terminal book.get header z.index z.parameter c) :=by
  have valid (i n) (hn : book.get i=some n) : n.Valid header i :=by
    simpa only [Nat.zero_add] using book.valid i n hn
  let E := Active sel owner bad
  have cells (i : ℕ) : Small (E i) :=by
    cases hi : header i with
    | none =>
      apply I.subset I.empty
      rintro u ⟨t,z,hz,rfl,rfl,b⟩
      have impossible := hi.symm.trans (spec t z hz).1;contradiction
    | some d =>
      have aligns {u} (hit : E i u) : ∃ t z, sel t=some z ∧ z.index=i ∧ z.parameter=u ∧
          value d.form u=owner t ∧ bad (owner t) :=by
        obtain ⟨t,z,hz,zi,zu,b⟩ :=hit
        have hs := spec t z hz
        rw [zi,hi] at hs
        obtain rfl : d=z.claim := Option.some.inj hs.1
        exact ⟨t,z,hz,zi,zu,zu ▸ hs.2,b⟩
      by_cases nz : d.form.slope=0
      · by_cases someHit : ∃ u,E i u
        · obtain ⟨s,hs⟩ := someHit
          obtain ⟨t,z,zsel,zi,zs,ah,_⟩ := aligns hs
          apply I.subset (single s)
          intro u hu
          obtain ⟨t',z',zsel',_,zu,ah',_⟩ := aligns hu
          simp only [value,nz,Nat.zero_mul,Nat.add_zero] at ah ah'
          obtain rfl : t'=t := inj (ah'.symm.trans ah)
          obtain rfl : z'=z := Option.some.inj (zsel'.symm.trans zsel)
          exact zu.symm.trans zs
        · exact I.subset I.empty (fun u h=>someHit ⟨u,h⟩)
      · obtain ⟨n,hn⟩ := book.present i (bounded i d hi)
        have eq := matches_eq (valid i n hn).1 hi
        have pos := (valid i n hn).2.2.1
        rw [←eq] at pos
        apply I.subset (roots d.form.constant d.form.slope pos (Nat.pos_of_ne_zero nz))
        intro u hu
        obtain ⟨t,_,_,_,_,agree,b⟩ := aligns hu
        change bad (value d.form u);rw [agree];exact b
  apply I.subset (I.finite (List.range count) (fun i c=>∃ u,E i u ∧ Terminal book.get header i u c)
    (fun i _=>WalletTerminalIdeal.terminal I valid i _ (cells i)))
  rintro c ⟨t,z,hz,b,term⟩
  exact ⟨z.index,List.mem_range.mpr (bounded _ _ (spec t z hz).1),z.parameter,⟨t,z,hz,rfl,rfl,b⟩,term⟩

#print axioms selected
end CollatzConjecture.WalletTerminalSelection
