import Collatz.Community.Ledger.Row314Common13NativePorts
import Collatz.Community.Ledger.Row314Exact30OriginalClient
import Collatz.Community.Ledger.Row314Shared32Original

namespace CollatzConjecture.Row314CommonFourModNine
open Row314RunOneSourceOriginalClient (Witness)
open Row314Common13Original (SignedRow rows issuer)
open Row314Common13Phases (rawBuyer modulus)
open Row314Common13NativePorts (exact31)

abbrev native29 (t : Nat) := 39920627478251314 + 129850124217090048*t

/-- These three original source tables are common to every ternary subfamily
inside the residue four modulo nine. Only the even table varies with the subfamily. -/
structure OddSources : Prop where
  run30 : ∀ t, Witness (Row314Exact30OriginalClient.source t)
  run31 : ∀ k, Witness (exact31 (1+9*k))
  upper : ∀ t, Witness (Row314Shared32Original.source t)

private theorem at_one (n : Nat) (h : (5+8*n)%9=4) : n%9=1 := by
  have finite : ∀ j : Fin 9, (5+8*j.val)%9=4 → j.val=1 := by decide +kernel
  apply finite ⟨n%9,Nat.mod_lt _ (by decide)⟩
  calc
    (5+8*(n%9))%9 = (5+8*n)%9 := by simp [Nat.add_mod,Nat.mul_mod]
    _ = 4 := h

theorem issuer_at (odd : OddSources) (v : Nat) (phase : v%9=4)
    (even : v%2=0 → Witness (native29 (v/2))) : Witness (issuer v) := by
  by_cases lo : v%2=0
  · have addr : issuer v = native29 (v/2) := by unfold issuer native29; omega
    rw [addr]
    exact even lo
  by_cases thirty : v%4=3
  · have addr : issuer v = Row314Exact30OriginalClient.source (v/4) := by
      unfold issuer Row314Exact30OriginalClient.source
      omega
    rw [addr]
    exact odd.run30 _
  by_cases nextPort : v%8=5
  · let t := v/8
    have eqv : v=5+8*t := by dsimp [t]; omega
    have pick : t%9=1 := at_one t (eqv ▸ phase)
    have addr : issuer v=exact31 (1+9*(t/9)) := by
      have rep : 1+9*(t/9)=t := by rw [←pick]; exact Nat.mod_add_div _ _
      rw [rep,eqv]
      unfold issuer exact31
      ring
    rw [addr]
    exact odd.run31 _
  · have addr : issuer v=Row314Shared32Original.source (v/8) := by
      unfold issuer Row314Shared32Original.source
      omega
    rw [addr]
    exact odd.upper _

structure Parent where
  residue : Nat
  period : Nat
  evenResidue : Nat
  deriving DecidableEq

def Fits (p : Parent) : Prop :=
  9 ∣ p.period ∧ p.residue%9=4 ∧ Nat.Coprime p.period 2 ∧
  (2*p.evenResidue)%p.period=p.residue ∧ p.evenResidue < p.period

instance (p : Parent) : Decidable (Fits p) := by unfold Fits; infer_instance

theorem on_parent (p : Parent) (valid : Fits p) (odd : OddSources)
    (even : ∀ n, Witness (native29 (p.evenResidue+p.period*n)))
    (v : Nat) (hit : v%p.period=p.residue) : Witness (issuer v) := by
  obtain ⟨dvd,phase,coprime,doubled,small⟩ := valid
  apply issuer_at odd v
  · rw [←Nat.mod_mod_of_dvd v dvd,hit,phase]
  · intro lo
    have exactDouble : 2*(v/2)=v := by omega
    have h : Nat.ModEq p.period (2*(v/2)) (2*p.evenResidue) := by
      change (2*(v/2))%p.period=(2*p.evenResidue)%p.period
      rw [exactDouble,hit,doubled]
    have r := Nat.ModEq.cancel_left_of_coprime coprime h
    change (v/2)%p.period=p.evenResidue%p.period at r
    rw [Nat.mod_eq_of_lt small] at r
    have eqn : p.evenResidue+p.period*((v/2)/p.period)=v/2 := by
      rw [←r]
      exact Nat.mod_add_div _ _
    simpa only [eqn] using even ((v/2)/p.period)

/-- A marked cofactor test on any of the 37 original signed rows. The earlier
comparison uses exactly the strict price of the same raw buyer. -/
theorem original (p : Parent) (valid : Fits p) (odd : OddSources)
    (even : ∀ n, Witness (native29 (p.evenResidue+p.period*n)))
    (a : SignedRow) (mem : a ∈ rows) (k : Nat)
    (selected : k%modulus=a.first → (a.offset+a.stride*(k/modulus))%p.period=p.residue)
    {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) :=
  Row314Common13Phases.raw a mem k (fun h => on_parent p valid odd even _ (selected h)) inv prior

def parents : List Parent := [⟨13,81,47⟩,⟨409,729,569⟩,⟨490,729,245⟩,⟨895,2187,1541⟩]

theorem registered (p : Parent) (mem : p ∈ parents) : Fits p := by
  have all : parents.all (fun x => decide (Fits x)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p mem)

#print axioms issuer_at
#print axioms on_parent
#print axioms original
#print axioms registered
end CollatzConjecture.Row314CommonFourModNine
