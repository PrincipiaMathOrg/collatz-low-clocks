import Collatz.Community.Ledger.Row314CommonFourModNine

namespace CollatzConjecture.Row314FourPhaseParent
open Row314Common13Original (issuer SignedRow rows)
open Row314Common13Phases (rawBuyer modulus)
open Row314RunOneSourceOriginalClient (Witness)

inductive Phase
  | even | three | five | one
  deriving DecidableEq

def start : Phase → Nat
  | .even => 0 | .three => 3 | .five => 5 | .one => 1

def stride : Phase → Nat
  | .even => 2 | .three => 4 | .five => 8 | .one => 8

def source : Phase → Nat → Nat
  | .even => Row314CommonFourModNine.native29
  | .three => Row314Exact30OriginalClient.source
  | .five => Row314Common13NativePorts.exact31
  | .one => Row314Shared32Original.source

theorem split_source (v : Nat) :
    ∃ phase n, v = start phase + stride phase * n ∧ issuer v = source phase n := by
  by_cases even : v % 2 = 0
  · refine ⟨.even,v/2,?_,?_⟩
    · change v = 0+2*(v/2)
      omega
    · change issuer v = Row314CommonFourModNine.native29 (v/2)
      unfold issuer Row314CommonFourModNine.native29
      omega
  by_cases three : v % 4 = 3
  · refine ⟨.three,v/4,?_,?_⟩
    · change v = 3+4*(v/4)
      omega
    · change issuer v = Row314Exact30OriginalClient.source (v/4)
      unfold issuer Row314Exact30OriginalClient.source
      omega
  by_cases five : v % 8 = 5
  · refine ⟨.five,v/8,?_,?_⟩
    · change v = 5+8*(v/8)
      omega
    · change issuer v = Row314Common13NativePorts.exact31 (v/8)
      unfold issuer Row314Common13NativePorts.exact31
      omega
  · refine ⟨.one,v/8,?_,?_⟩
    · change v = 1+8*(v/8)
      omega
    · change issuer v = Row314Shared32Original.source (v/8)
      unfold issuer Row314Shared32Original.source
      omega

structure Parent where
  word : Nat
  period : Nat
  zeroWord : Nat
  threeWord : Nat
  fiveWord : Nat
  oneWord : Nat

def Parent.native (p : Parent) : Phase → Nat
  | .even => p.zeroWord | .three => p.threeWord
  | .five => p.fiveWord | .one => p.oneWord

def Parent.correct (p : Parent) (phase : Phase) : Prop :=
  ∀ k : Fin p.period, (start phase + stride phase * k.val) % p.period = p.word →
    k.val = p.native phase

instance (p : Parent) (phase : Phase) : Decidable (p.correct phase) := by
  unfold Parent.correct
  infer_instance

structure Funded (p : Parent) : Prop where
  witness : ∀ phase n, Witness (source phase (p.native phase + p.period*n))

theorem on_issuer (p : Parent) (period : 0 < p.period)
    (correct : ∀ phase, p.correct phase) (funded : Funded p)
    (v : Nat) (hit : v % p.period = p.word) : Witness (issuer v) := by
  obtain ⟨phase,n,split,port⟩ := split_source v
  have hr : (start phase + stride phase * (n % p.period)) % p.period = p.word := by
    calc
      _ = (start phase + stride phase * n) % p.period := by simp [Nat.add_mod,Nat.mul_mod]
      _ = p.word := split ▸ hit
  have rest : n % p.period = p.native phase :=
    correct phase ⟨n % p.period,Nat.mod_lt _ period⟩ hr
  have rep : p.native phase+p.period*(n/p.period)=n := by
    rw [←rest]; exact Nat.mod_add_div _ _
  rw [port,←rep]
  exact funded.witness phase (n/p.period)

abbrev four81 : Parent := ⟨4,81,2,61,10,51⟩

theorem four81_chart (phase : Phase) : four81.correct phase := by
  cases phase <;> decide +kernel

/-- Each of the four original funding predicates is needed only on its native
    residue modulo 81, including the first natural lift. -/
theorem four81_original (funded : Funded four81) (a : SignedRow) (row : a ∈ rows) (k : Nat)
    (selected : k % modulus = a.first → (a.offset+a.stride*(k/modulus)) % 81 = 4)
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (low : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) :=
  Row314Common13Phases.raw a row k
    (fun h => on_issuer four81 (by decide) four81_chart funded _ (selected h)) inv low

#print axioms split_source
#print axioms on_issuer
#print axioms four81_chart
#print axioms four81_original
end CollatzConjecture.Row314FourPhaseParent
