import Collatz.Community.Ledger.Row314Common13Original

namespace CollatzConjecture.Row314Common13Phases
open Row314Common13Original (Span issuer rows SignedRow markedBuyer)
open Row314RunOneSourceOriginalClient (Witness)

/-- The four native parameter progressions in raw v ≡ 13 modulo 81. -/
theorem join
    (even29 : ∀ j, Witness (issuer (2*(47+81*j))))
    (odd30 : ∀ j, Witness (issuer (3+4*(43+81*j))))
    (odd31 : ∀ j, Witness (issuer (5+8*(1+81*j))))
    (odd32 : ∀ j, Witness (issuer (1+8*(42+81*j)))) : Span 13 81 := by
  intro n
  by_cases h : n%2=1
  · have req : 13+81*n=2*(47+81*(n/2)) := by omega
    rw [req]; exact even29 _
  by_cases h₂ : n%4=2
  · have req : 13+81*n=3+4*(43+81*(n/4)) := by omega
    rw [req]; exact odd30 _
  by_cases h₃ : n%8=0
  · have req : 13+81*n=5+8*(1+81*(n/8)) := by omega
    rw [req]; exact odd31 _
  · have req : 13+81*n=1+8*(42+81*(n/8)) := by omega
    rw [req]; exact odd32 _

abbrev modulus := 1162261467
abbrev runIndex (a : SignedRow) (k : ℕ) := a.u0/16384+(a.du/16384)*k
abbrev rawBuyer (a : SignedRow) (k : ℕ) := 82+576*(a.u0+a.du*k)

def phaseData (a : SignedRow) : Prop :=
  a.u0 = 14923 + 16384*(a.u0/16384) ∧ a.du = 16384*(a.du/16384) ∧
  a.first < modulus ∧ Nat.Coprime modulus (a.du/16384) ∧
  runIndex a a.first % modulus = 321148848

instance (a : SignedRow) : Decidable (phaseData a) := by unfold phaseData; infer_instance

private theorem rowData (a : SignedRow) (ha : a ∈ rows) : phaseData a := by
  have yes : rows.all (fun row => decide (phaseData row)) = true := by
    unfold phaseData; decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp yes a ha)

theorem raw_address (a : SignedRow) (ha : a ∈ rows) (k : ℕ) :
    rawBuyer a k = 82+576*(14923+16384*runIndex a k) := by
  obtain ⟨h0,hs,_⟩ := rowData a ha
  conv_lhs => unfold rawBuyer; rw [h0,hs]
  unfold runIndex; ring

theorem original_phase (a : SignedRow) (ha : a ∈ rows) (k : ℕ)
    (hit : runIndex a k % modulus = 321148848) : k % modulus = a.first := by
  obtain ⟨_,_,small,unit,atFirst⟩ := rowData a ha
  have modEq : Nat.ModEq modulus (runIndex a k) (runIndex a a.first) :=
    hit.trans atFirst.symm
  have linear := Nat.ModEq.add_left_cancel' (a.u0/16384) modEq
  have same : Nat.ModEq modulus k a.first := Nat.ModEq.cancel_left_of_coprime unit linear
  change k%modulus=a.first%modulus at same
  simpa only [Nat.mod_eq_of_lt small] using same

/-- The genuine raw buyer passes off its sole possible issuer.
On the issuer its parameter is reconstructed from the original row index. -/
theorem raw (a : SignedRow) (ha : a ∈ rows) (k : ℕ)
    (selected : k % modulus = a.first →
      Witness (issuer (a.offset + a.stride*(k/modulus))))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (rawBuyer a k)) :
    ThreeLowPairRank.Q P (rawBuyer a k) := by
  by_cases hit : runIndex a k % modulus = 321148848
  · have hk := original_phase a ha k hit
    have rewriteK : a.first + modulus*(k/modulus) = k := by
      rw [←hk]; exact Nat.mod_add_div k modulus
    have buyerEq : rawBuyer a k = Row314Common13Original.buyer (a.offset+a.stride*(k/modulus)) := by
      calc
        rawBuyer a k = markedBuyer a (k/modulus) := by change 82+576*(a.u0+a.du*k) = 82+576*(a.u0+a.du*(a.first+modulus*(k/modulus))); rw [rewriteK]
        _ = _ := Row314Common13Original.address a ha _
    rw [buyerEq] at prior ⊢
    exact Row314Common13Original.original_of_witness _ (selected hk) inv prior
  · rw [raw_address a ha k] at prior ⊢
    exact Row314RunOneSourceOriginalClient.off_phase (runIndex a k) hit inv prior

#print axioms original_phase
#print axioms raw
#print axioms join
end CollatzConjecture.Row314Common13Phases
