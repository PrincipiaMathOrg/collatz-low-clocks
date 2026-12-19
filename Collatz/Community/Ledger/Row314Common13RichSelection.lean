import Collatz.Community.Ledger.Row314Common13TicketData

namespace CollatzConjecture.Row314Common13RichSelection
open Row314Common13TicketData (Entry)
open Row314Common13PricedTable (Contacts Wallet)
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13Original (Span SignedRow rows issuer)
open Row314Common13Phases (rawBuyer modulus)

/-- The lookup, natural lift and sign belong to the very same archive entry. -/
theorem funded_of_rich_selection {a b n : ℕ} {entry : ℕ → Option Entry} {physical : ℕ → ℕ}
    (wallet : ∀ id e, entry id = some e → Wallet a b e.toTicket)
    (paths : ∀ id e k, entry id = some e →
      e.signs.testBit (physical (e.first+e.stride*k)) = true →
      Contacts e.crossed (a+b*(e.first+e.stride*k)) (e.donorBase+e.donorStep*k))
    (picked : ∃ id e k, entry id = some e ∧ n=e.first+e.stride*k ∧
      e.signs.testBit (physical n) = true) : Witness (a+b*n) := by
  obtain ⟨id,e,k,he,hn,bit⟩ := picked
  subst n
  exact Row314Common13PricedTable.funded (wallet id e he) k (paths id e k he bit)

/-- Independent, composable data obligations for a named physical tape. -/
structure PhaseCore (Selected : (ℕ → ℕ) → Prop) (Wallets : Prop)
    (Paths : (ℕ → ℕ) → Prop) where
  physical : ℕ → ℕ
  selected : Selected physical
  wallet : Wallets
  paths : Paths physical

private abbrev selectedAt (start : ℕ) (entry : ℕ → Option Entry) (physical : ℕ → ℕ) : Prop :=
  ∀ j, ∃ id e k, entry id = some e ∧
    start+81*j=e.first+e.stride*k ∧ e.signs.testBit (physical (start+81*j)) = true

private abbrev walletAt (a b : ℕ) (entry : ℕ → Option Entry) : Prop :=
  ∀ id e, entry id = some e → Wallet a b e.toTicket

private abbrev pathsAt (a b : ℕ) (entry : ℕ → Option Entry) (physical : ℕ → ℕ) : Prop :=
  ∀ id e k, entry id = some e →
    e.signs.testBit (physical (e.first+e.stride*k)) = true →
    Contacts e.crossed (a+b*(e.first+e.stride*k)) (e.donorBase+e.donorStep*k)

abbrev Phase (a b start : ℕ) (entry : ℕ → Option Entry) :=
  PhaseCore (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)

namespace Phase
variable {a b start : ℕ} {entry : ℕ → Option Entry}
abbrev mk := @PhaseCore.mk (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
abbrev physical (self : Phase a b start entry) := @PhaseCore.physical (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry) self
abbrev selected (self : Phase a b start entry) :
    ∀ j, ∃ id e k, entry id = some e ∧
    start+81*j=e.first+e.stride*k ∧ e.signs.testBit (Phase.physical self (start+81*j)) = true := @PhaseCore.selected (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry) self
abbrev wallet (self : Phase a b start entry) :
    ∀ id e, entry id = some e → Wallet a b e.toTicket := @PhaseCore.wallet (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry) self
abbrev paths (self : Phase a b start entry) :
    ∀ id e k, entry id = some e →
    e.signs.testBit (Phase.physical self (e.first+e.stride*k)) = true →
    Contacts e.crossed (a+b*(e.first+e.stride*k)) (e.donorBase+e.donorStep*k) := @PhaseCore.paths (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry) self
@[elab_as_elim] noncomputable abbrev «rec» := @PhaseCore.rec (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
@[elab_as_elim] noncomputable abbrev recOn := @PhaseCore.recOn (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
@[elab_as_elim] noncomputable abbrev casesOn := @PhaseCore.casesOn (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
abbrev mk.inj := @PhaseCore.mk.inj (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
abbrev mk.injEq := @PhaseCore.mk.injEq (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
abbrev mk.sizeOf_spec := @PhaseCore.mk.sizeOf_spec (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
    (fun _ => instSizeOfDefault _) (instSizeOfDefault _) (fun _ => instSizeOfDefault _)
abbrev ctorIdx := @PhaseCore.ctorIdx (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
abbrev mk._flat_ctor := @PhaseCore.mk (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
abbrev mk.noConfusion := @PhaseCore.mk.noConfusion (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
noncomputable abbrev _sizeOf_1 := @PhaseCore._sizeOf_1 (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
    (fun _ => instSizeOfDefault _) (instSizeOfDefault _) (fun _ => instSizeOfDefault _)
noncomputable abbrev _sizeOf_inst (a b start : ℕ) (entry : ℕ → Option Entry) :=
  @PhaseCore._sizeOf_inst (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry)
    (fun _ => instSizeOfDefault _) (instSizeOfDefault _) (fun _ => instSizeOfDefault _)

universe u

abbrev noConfusionType (P : Sort u) {a b start : ℕ} {entry : ℕ → Option Entry}
    (t : Phase a b start entry) {a' b' start' : ℕ} {entry' : ℕ → Option Entry}
    (t' : Phase a' b' start' entry') :=
  @PhaseCore.noConfusionType P (selectedAt start entry) (walletAt a b entry) (pathsAt a b entry) t
    (selectedAt start' entry') (walletAt a' b' entry') (pathsAt a' b' entry') t'

noncomputable abbrev noConfusion {P : Sort u} {a b start : ℕ} {entry : ℕ → Option Entry}
    {t : Phase a b start entry} {a' b' start' : ℕ} {entry' : ℕ → Option Entry}
    {t' : Phase a' b' start' entry'} (eq_1 : a = a') (eq_2 : b = b')
    (eq_3 : start = start') (eq_4 : entry = entry') (eq_5 : HEq t t') :
    @noConfusionType P a b start entry t a' b' start' entry' t' := by
  cases eq_1
  cases eq_2
  cases eq_3
  cases eq_4
  exact @PhaseCore.noConfusion P _ _ _ t _ _ _ t' rfl rfl rfl eq_5
end Phase

theorem Phase.funded {a b start : ℕ} {entry : ℕ → Option Entry}
    (p : Phase a b start entry) (j : ℕ) : Witness (a+b*(start+81*j)) :=
  funded_of_rich_selection p.wallet p.paths (p.selected j)

theorem join {z29 z30 z31 z32 z33 z34 : ℕ → Option Entry}
    (r29 : Phase 39920627478251314 129850124217090048 47 z29)
    (r30 : Phase 234695813803886386 259700248434180096 43 z30)
    (r31 : Phase 364545938020976434 519400496868360192 1 z31)
    (r32 : Phase 104845689586796338 1038800993736720384 21 z32)
    (r33 : Phase 1663047180191876914 2077601987473440768 30 z33)
    (r34 : Phase 624246186455156530 2077601987473440768 71 z34) : Span 13 81 := by
  apply Row314Common13NativePorts.span
  · intro j
    have address : issuer (2*(47+81*j)) = 39920627478251314+129850124217090048*(47+81*j) := by
      unfold issuer; ring
    exact address.symm ▸ r29.funded j
  · intro j
    have address : issuer (3+4*(43+81*j))=234695813803886386+259700248434180096*(43+81*j) := by
      unfold issuer; ring
    exact address.symm ▸ r30.funded j
  · exact r31.funded
  · exact r32.funded
  · exact r33.funded
  · exact r34.funded

theorem raw_of_join (paid : Span 13 81) (row : SignedRow) (mem : row ∈ rows) (k : ℕ)
    (sector : k%modulus=row.first → (row.offset+row.stride*(k/modulus))%81=13)
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer row k)) :
    ThreeLowPairRank.Q P (rawBuyer row k) := by
  apply Row314Common13Phases.raw row mem k _ inv prior
  intro on
  let v := row.offset+row.stride*(k/modulus)
  have addr : 13+81*(v/81)=v := by rw [←sector on];exact Nat.mod_add_div _ _
  exact (congrArg (fun n => Witness (issuer n)) addr).mp (paid (v/81))

#print axioms funded_of_rich_selection
#print axioms join
#print axioms raw_of_join
end CollatzConjecture.Row314Common13RichSelection
