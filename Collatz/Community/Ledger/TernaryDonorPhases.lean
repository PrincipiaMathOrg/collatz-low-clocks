import Collatz.Community.Ledger.TernaryDonorWords
import Collatz.Community.Ledger.ReverseParentMinimum
import Collatz.Community.Ledger.ReverseParentWords
import Collatz.Community.Ledger.PredecessorMixedPhase
namespace CollatzConjecture.TernaryDonorPhases
open Function TernaryDonorWords MixedNamedEvenHelper
open private cases_strip from Collatz.Community.Ledger.TernaryDonorWords
open private upper cases_word from Collatz.Community.Ledger.ReverseParentWords
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 22000

private theorem data {s : Strip} (mem : s∈strips) :
    (2:ℕ)^(770+6*s.phase) ≡ s.base+12 [MOD 9*s.modulus] ∧
      (2:ℕ)^(6*s.modulus) ≡ 1 [MOD 9*s.modulus] := by
  rcases cases_strip mem with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- Read the proven arithmetic strips directly on the physical mixed family. -/
theorem mixed {s : Strip} (mem : s∈strips) {t : ℕ} (phase : t%s.modulus=s.phase)
    (row : B t%288=244) : ∃ i,B t=source s i := by
  have exactT:=Nat.mod_add_div t s.modulus
  rw [phase] at exactT
  obtain ⟨base,period⟩:=data mem
  have e : a t=(770+6*s.phase)+(6*s.modulus)*(t/s.modulus) := by
    unfold a;rw [Nat.mul_assoc];omega
  have congr : (2:ℕ)^(a t) ≡ s.base+12 [MOD 9*s.modulus] := by
    rw [e,pow_add,pow_mul]
    simpa using base.mul (period.pow (t/s.modulus))
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 32≤a t by unfold a;omega)
  show ∃ i,B t=source s i
  refine ⟨(B t)/s.span,?_⟩
  change 2^(a t)%(9*s.modulus)=(s.base+12)%(9*s.modulus) at congr
  rcases cases_strip mem with rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold source B at * <;> dsimp only at * <;> omega

theorem missing_words {t : ℕ} (phase : t%27=25) :
    ReverseParentWords.best ReverseParentWords.words (shortcutStep^[4] (9*B t-1))=shortcutStep^[4] (9*B t-1) := by
  let x:=shortcutStep^[4] (9*B t-1)
  have tt : t=25+27*(t/27) := by omega
  have modexp : (2:ℕ)^(766+6*t) ≡ 2^916 [MOD 243] := by
    rw [show 766+6*t=916+162*(t/27) by omega,pow_add,pow_mul]
    have cycle : (2:ℕ)^162 ≡ 1 [MOD 243] := by decide +kernel
    simpa only [one_pow,Nat.mul_one] using (cycle.pow (t/27)).mul_left (2^916)
  have vv : (2:ℕ)^(766+6*t)%243=2^916%243 := modexp
  have p:=Nat.two_pow_pos (766+6*t)
  have h : x%19683=18002 := by change (shortcutStep^[4] (9*B t-1))%19683=18002;rw [upper];omega
  have miss {w : ReverseParentWords.Word} (mem : w∈ReverseParentWords.words) :
      ReverseParentWords.option w x=x := by
    unfold ReverseParentWords.option
    apply ite_eq_right
    intro hit
    rcases cases_word mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only at hit <;> omega
  suffices ∀ ws : List ReverseParentWords.Word, ws⊆ReverseParentWords.words → ReverseParentWords.best ws x=x by
    exact this _ (by intro w hw;exact hw)
  intro ws
  induction ws with
  | nil => intro _;rfl
  | cons w ws ih =>
    intro sub
    rw [ReverseParentWords.best,miss (sub (by simp)),ih (fun _ h => sub (List.mem_cons_of_mem _ h)),min_self]

theorem missing_ternary {t : ℕ} (phase : t%27=25) : ¬3^171 ∣ 32*B t-5 := by
  have tt : t=25+27*(t/27) := by omega
  have h : (2:ℕ)^(775+6*t) ≡ 20 [MOD 27] := by
    rw [show 775+6*t=925+162*(t/27) by omega,pow_add,pow_mul]
    have cycle : (2:ℕ)^162 ≡ 1 [MOD 27] := by decide +kernel
    have base : (2:ℕ)^925 ≡ 20 [MOD 27] := by decide +kernel
    simpa using base.mul (cycle.pow (t/27))
  rw [show 775+6*t=5+a t by unfold a;omega,pow_add] at h
  have rem : (32*2^(a t))%27=20 := h
  have p:=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 16≤a t by unfold a;omega)
  intro big
  obtain ⟨w,h⟩:=(by decide +kernel : (27:ℕ)∣3^171).trans big
  unfold B at h;omega

#print axioms mixed
#print axioms missing_words
#print axioms missing_ternary
end CollatzConjecture.TernaryDonorPhases
