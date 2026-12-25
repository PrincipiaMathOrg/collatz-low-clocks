import Collatz.Community.Ledger.Row314RunFour36Origins
import Collatz.Community.Ledger.Row314RunFour36AllKeep
import Collatz.Community.Ledger.Row314TwoFamilyIndependentPointed

namespace CollatzConjecture.Row314RunFour36Unmarked

/-- A selected companion-five source of this buyer cannot satisfy the retained-source guard. -/
theorem no_discount (extra : ℕ → Prop) (w : ℕ) :
    ¬Row314CostedPointed.Discounted Row314FootRank.high
      Row314TwoFamilyIndependentPointed.fee Row314TwoFamilyIndependentFootprints.Shield
      Row314TwoFamilyIndependentPointed.Keep extra (15474608094610+39582418599936*w) := by
  rintro ⟨_,h,_,residual,five,terminal,_⟩
  obtain ⟨p,mem,k,address⟩ := Row314RunFour36Origins.source_candidates five terminal
  rcases residual.1 with ⟨even,_⟩ | ⟨_,kept⟩
  · omega
  · change Row314TwoFamilyIndependentPointed.Keep (Row314CommonRank.parent h) at kept
    rw [address] at kept
    rcases p with ⟨a,d⟩
    simp only [Prod.fst,Prod.snd] at address kept
    have phase : (a+d*k)%2304=2098 := by
      have fp : Row314CommonRank.parent h%2304=2098 := by unfold Row314CommonRank.parent; omega
      rw [← address]; exact fp
    have ok : Row314RunFour36Origins.sourceRays.all (fun p =>
        decide (p.2%2304=0 ∧ (p.1%2304=2098 → (⟨p.1,p.2⟩ : ThreeHeightSixGateCertificates.Form) ∈ Row314RunFour36AllKeep.sources)))=true :=
      by decide +kernel
    obtain ⟨step,imp⟩ := of_decide_eq_true (List.all_eq_true.mp ok (a,d) mem)
    have zero : d%2304=0 := step
    have remainder : a%2304=2098 := by simpa [Nat.add_mod,Nat.mul_mod,zero] using phase
    exact Row314RunFour36AllKeep.no_keep (imp remainder) k kept

#print axioms no_discount
end CollatzConjecture.Row314RunFour36Unmarked
