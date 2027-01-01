import Collatz.Community.Ledger.Row314RunFour46Branches
import Collatz.Community.Ledger.Row314GraphModularAvoid
import Collatz.Community.Ledger.Row314CrossBranch3247Payment

namespace CollatzConjecture.Row314RunFour46OriginalClient
open Row314CriticalOriginal (old L)
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open ThreeLowPairRank (Q)
open Row314GraphModularAvoid (In pull pull_sound)
open Row314TwoFamilyIndependentFootprints (Shield)
open private Extra Discounted from Collatz.Community.Ledger.Row314CrossedFloorBatchCriterion
open private unmarked_unshielded from Collatz.Community.Ledger.Row314CrossBranch3247Payment

def original36 (j : ℕ) := 15474608094610+39582418599936*j
def buyer (n : ℕ) := 82+576*(37066663599757+1125899906842624*n)

def Guards : Prop :=
  ∀ j, ¬Discounted (original36 j) ∧
    (Shield (original36 j) → j%19683=5751 ∨ j%19683=10125)

private theorem narrow (n seed residue : ℕ) (phase : (539+16384*n)%19683=seed)
    (ok : pull 539 16384 (seed,19683) [(residue,19683)]=true) (small : residue<19683) :
    n%19683=residue := by
  have hs : seed<19683 := by rw [←phase]; exact Nat.mod_lt _ (by decide)
  have on : In (seed,19683) (539+16384*n) := phase.trans (Nat.mod_eq_of_lt hs).symm
  obtain ⟨v,mem,hit⟩ := pull_sound ok on
  have hv : v=(residue,19683) := List.mem_singleton.mp mem
  rw [hv] at hit
  exact hit.trans (Nat.mod_eq_of_lt small)

/-- All members of the original pure 46 tube once its two 36-bit guard claims are supplied. -/
theorem raw (guards : Guards) {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (buyer n)) : Q P (buyer n) := by
  have site : buyer n=original36 (539+16384*n) := by unfold buyer original36; omega
  obtain ⟨nd,ph⟩ := guards (539+16384*n)
  rw [←site] at nd ph
  have one : Row314OwnTwoLift.OwnOne (buyer n) := by constructor <;> unfold buyer <;> omega
  by_cases held : Shield (buyer n)
  · have funds : L*buyer n ≤ old (buyer n) := (Row314CriticalOriginal.at_shield one.1 held nd).ge
    rcases ph held with left | right
    · have hu := narrow n 5751 18160 left (by decide +kernel) (by decide +kernel)
      have eqn := Nat.mod_add_div n 19683
      rw [hu] at eqn
      have at_phase : buyer n=(82+576*(37066663599757+1125899906842624*18160))+(576*1125899906842624*19683)*(n/19683) := by unfold buyer; omega
      rw [at_phase] at low funds ⊢
      exact Row314RunFour46Branches.phase5751 inv (n/19683) low funds
    · have hu := narrow n 10125 9412 right (by decide +kernel) (by decide +kernel)
      have eqn := Nat.mod_add_div n 19683
      rw [hu] at eqn
      have at_phase : buyer n=(82+576*(37066663599757+1125899906842624*9412))+(576*1125899906842624*19683)*(n/19683) := by unfold buyer; omega
      rw [at_phase] at low funds ⊢
      exact Row314RunFour46Branches.phase10125 inv (n/19683) low funds
  · exact unmarked_unshielded (extra:=Extra) inv one held nd low

theorem run_46 (guards : Guards) {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (82+576*(1162966570442381+2251799813685248*n))) : Q P (82+576*(1162966570442381+2251799813685248*n)) := by
  have site : buyer (1+2*n)=(82+576*(1162966570442381+2251799813685248*n)) := by unfold buyer; omega
  rw [←site] at low ⊢
  exact raw guards inv (1+2*n) low

theorem run_47 (guards : Guards) {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (82+576*(2288866477285005+4503599627370496*n))) : Q P (82+576*(2288866477285005+4503599627370496*n)) := by
  have site : buyer (2+4*n)=(82+576*(2288866477285005+4503599627370496*n)) := by unfold buyer; omega
  rw [←site] at low ⊢
  exact raw guards inv (2+4*n) low

theorem run_48 (guards : Guards) {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (82+576*(4540666290970253+9007199254740992*n))) : Q P (82+576*(4540666290970253+9007199254740992*n)) := by
  have site : buyer (4+8*n)=(82+576*(4540666290970253+9007199254740992*n)) := by unfold buyer; omega
  rw [←site] at low ⊢
  exact raw guards inv (4+8*n) low

theorem run_49 (guards : Guards) {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (82+576*(37066663599757+18014398509481984*n))) : Q P (82+576*(37066663599757+18014398509481984*n)) := by
  have site : buyer (0+16*n)=(82+576*(37066663599757+18014398509481984*n)) := by unfold buyer; omega
  rw [←site] at low ⊢
  exact raw guards inv (0+16*n) low

theorem run_50 (guards : Guards) {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (82+576*(27058664427822733+36028797018963968*n))) : Q P (82+576*(27058664427822733+36028797018963968*n)) := by
  have site : buyer (24+32*n)=(82+576*(27058664427822733+36028797018963968*n)) := by unfold buyer; omega
  rw [←site] at low ⊢
  exact raw guards inv (24+32*n) low

theorem run_51 (guards : Guards) {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (82+576*(9044265918340749+72057594037927936*n))) : Q P (82+576*(9044265918340749+72057594037927936*n)) := by
  have site : buyer (8+64*n)=(82+576*(9044265918340749+72057594037927936*n)) := by unfold buyer; omega
  rw [←site] at low ⊢
  exact raw guards inv (8+64*n) low

theorem run_52 (guards : Guards) {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (82+576*(117130656975232653+144115188075855872*n))) : Q P (82+576*(117130656975232653+144115188075855872*n)) := by
  have site : buyer (104+128*n)=(82+576*(117130656975232653+144115188075855872*n)) := by unfold buyer; omega
  rw [←site] at low ⊢
  exact raw guards inv (104+128*n) low

theorem run_53 (guards : Guards) {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (82+576*(189188251013160589+288230376151711744*n))) : Q P (82+576*(189188251013160589+288230376151711744*n)) := by
  have site : buyer (168+256*n)=(82+576*(189188251013160589+288230376151711744*n)) := by unfold buyer; omega
  rw [←site] at low ⊢
  exact raw guards inv (168+256*n) low

theorem run_54 (guards : Guards) {P : ℕ → Prop} (inv : Inv P) (n : ℕ)
    (low : Below old P (82+576*(333303439089016461+576460752303423488*n))) : Q P (82+576*(333303439089016461+576460752303423488*n)) := by
  have site : buyer (296+512*n)=(82+576*(333303439089016461+576460752303423488*n)) := by unfold buyer; omega
  rw [←site] at low ⊢
  exact raw guards inv (296+512*n) low

#print axioms raw
end CollatzConjecture.Row314RunFour46OriginalClient
