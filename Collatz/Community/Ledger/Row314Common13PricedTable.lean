import Collatz.Community.Ledger.Row314Common13NativePorts
import Collatz.Community.Ledger.Row314OriginalTernaryCover

namespace CollatzConjecture.Row314Common13PricedTable
open Row314OriginalTernaryCover (Grant Cover Applies)
open Row314RunOneSourceOriginalClient (Witness)
open Row314SmallerTransfers (Meets)
open Row314RunOneSourceOriginal (stock)
open Row314Common13Original (issuer Span SignedRow rows)
open Row314Common13Phases (rawBuyer runIndex modulus)

structure Ticket where
  grant : Grant
  first : ℕ
  stride : ℕ
  donorBase : ℕ
  donorStep : ℕ
  fee : ℕ
  crossed : Bool

abbrev Ticket.input (q : Ticket) (k : ℕ) := q.first+q.stride*k
abbrev Ticket.donor (q : Ticket) (k : ℕ) := q.donorBase+q.donorStep*k
abbrev source (a b n : ℕ) := a+b*n

/-- The authentic registration estimate and two affine price coefficients are
independent of the sign or the selected path. -/
structure Wallet (a b : ℕ) (q : Ticket) : Prop where
  positive : 0 < q.donorBase
  unitBase : q.donorBase%9=1
  unitStep : q.donorStep%9=0
  registered : ∀ k, stock (q.donor k) ≤ q.fee*q.donor k
  firstLt : q.fee*q.donorBase < 2^65*(a+b*q.first)
  slopeLe : q.fee*q.donorStep ≤ 2^65*(b*q.stride)

def Contacts (crossed : Bool) (s d : ℕ) : Prop :=
  if crossed then Meets s (9*d-1) ∧ Meets (9*s-1) d
  else Meets s d ∧ Meets (9*s-1) (9*d-1)

theorem funded {a b : ℕ} {q : Ticket} (wallet : Wallet a b q) (k : ℕ)
    (paths : Contacts q.crossed (source a b (q.input k)) (q.donor k)) :
    Witness (source a b (q.input k)) := by
  refine ⟨q.donor k, ?_, ?_, ?_, ?_⟩
  · have pos := wallet.positive
    unfold Ticket.donor
    omega
  · simp [Ticket.donor,Nat.add_mod,Nat.mul_mod,wallet.unitBase,wallet.unitStep]
  · apply lt_of_le_of_lt (wallet.registered k)
    calc
      q.fee*q.donor k = q.fee*q.donorBase+(q.fee*q.donorStep)*k := by unfold Ticket.donor; ring
      _ < 2^65*(a+b*q.first)+(2^65*(b*q.stride))*k :=
        by
        have start := wallet.firstLt
        have step := Nat.mul_le_mul_right k wallet.slopeLe
        omega
      _ = 2^65*source a b (q.input k) := by unfold source Ticket.input; ring
  · cases side : q.crossed
    · exact Or.inl (by simpa [Contacts,side] using paths)
    · exact Or.inr (by simpa [Contacts,side] using paths)

/-- The same original price/physical client for a selector with shared trie
nodes, compressed bit masks, or an already checked single ticket. -/
theorem funded_of_selected {a b n : ℕ} {ticket : ℕ → Option Ticket}
    {physicalSign : ℕ → ℕ}
    (wallet : ∀ i q, ticket i = some q → Wallet a b q)
    (lift : ∀ i q t, ticket i = some q → Applies q.grant (physicalSign t) t →
      ∃ k, t=q.input k)
    (paths : ∀ i q k, ticket i = some q →
      q.grant.allows (physicalSign (q.input k)) = true →
      Contacts q.crossed (source a b (q.input k)) (q.donor k))
    (selected : ∃ i q, ticket i = some q ∧ Applies q.grant (physicalSign n) n) :
    Witness (source a b n) := by
  obtain ⟨i,q,entry,applies⟩ := selected
  obtain ⟨k,hk⟩ := lift i q n entry applies
  have sign := applies.2.1
  rw [hk] at sign ⊢
  exact funded (wallet i q entry) k (paths i q k entry sign)

/-- One original receipt per table entry. The finite sign map and ternary
tree select the same entry whose wallet and physical faces are checked. -/
structure Book (a b start : ℕ) (signs : ℕ) where
  ticket : ℕ → Option Ticket
  physicalSign : ℕ → Fin signs
  tree : Fin signs → Cover
  checked : ∀ s, (tree s).check (fun i => (ticket i).map Ticket.grant) s.val start 81 = true
  wallet : ∀ i q, ticket i = some q → Wallet a b q
  lift : ∀ i q n, ticket i = some q → Applies q.grant (physicalSign n).val n →
    ∃ k, n=q.input k
  paths : ∀ i q k, ticket i = some q →
    q.grant.allows (physicalSign (q.input k)).val = true →
    Contacts q.crossed (source a b (q.input k)) (q.donor k)

theorem Book.use {a b start signs : ℕ} (book : Book a b start signs) (j : ℕ) :
    Witness (source a b (start+81*j)) := by
  let s := book.physicalSign (start+81*j)
  obtain ⟨g,found,admitted⟩ := (book.tree s).sound (book.checked s) j
  let i := (book.tree s).choose j
  change (book.ticket i).map Ticket.grant = some g at found
  cases h : book.ticket i with
  | none => simp [h] at found
  | some q =>
    simp [h] at found
    subst g
    obtain ⟨k,hk⟩ := book.lift i q _ h admitted
    have hg := admitted.2.1
    change q.grant.allows (book.physicalSign (start+81*j)).val = true at hg
    rw [hk] at hg ⊢
    exact funded (book.wallet i q h) k (book.paths i q k h hg)

/-- The input batches share only the actual original source interface. -/
structure Inputs where
  e29 : Book 39920627478251314 129850124217090048 47 104
  e30 : Book 234695813803886386 259700248434180096 43 2
  e31 : Book 364545938020976434 519400496868360192 1 2
  e32 : Book 104845689586796338 1038800993736720384 21 2
  e33 : Book 1663047180191876914 2077601987473440768 30 1
  e34 : Book 624246186455156530 2077601987473440768 71 1

theorem span (fs : Inputs) : Span 13 81 := by
  apply Row314Common13NativePorts.span
  · intro j
    have e : issuer (2*(47+81*j)) = source 39920627478251314 129850124217090048 (47+81*j) := by
      unfold issuer source
      ring
    rw [e]
    exact fs.e29.use j
  · intro j
    have e : issuer (3+4*(43+81*j)) = source 234695813803886386 259700248434180096 (43+81*j) := by
      unfold issuer source
      ring
    rw [e]
    exact fs.e30.use j
  · exact fs.e31.use
  · exact fs.e32.use
  · exact fs.e33.use
  · exact fs.e34.use

/-- All 37 signed rows, for the original guard and price, including the
off-issuer branch. At a true marking address only the specified cofactor
residue is required. -/
theorem original (fs : Inputs) (a : SignedRow) (ha : a ∈ rows) (k : ℕ)
    (sector : k%modulus=a.first →
      (a.offset+a.stride*(k/modulus))%81=13)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) := by
  apply Row314Common13Phases.raw a ha k _ inv prior
  intro hk
  let v := a.offset+a.stride*(k/modulus)
  have hv : v=13+81*(v/81) := by
    rw [←sector hk]
    exact (Nat.mod_add_div v 81).symm
  change Witness (issuer v)
  exact (congrArg (fun n => Witness (issuer n)) hv).mpr (span fs (v/81))

#print axioms funded
#print axioms funded_of_selected
#print axioms Book.use
#print axioms span
#print axioms original
end CollatzConjecture.Row314Common13PricedTable
