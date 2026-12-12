import Collatz.Community.Ledger.Row314OppositeAnchorCatalogue
import Collatz.Community.Ledger.Row314FootData

/-! # Foot, LowDonors and FiveDonor on the opposite-anchor rays

Part lean-3ee93c838f28, claim of note n-3c039b3943. Caller ray
`B w = 23840394310450 + 9*2^160*w`, receiver ray `R w = 23840394310450 + 2^134*3^15*w`.

* `foot_caller_iff`: `Row314FootRank.Foot (B w) ↔ w % 6561 = 941`. Of the 787 companion books
  (10542 gates), only `b243_39[9] = ⟨143814030130, 123834728448⟩` meets the caller ray. That is one
  `decide +kernel` pass (`footTest`), and the gate meets it exactly on `w ≡ 941 (mod 3^8)`.
* `foot_receiver`: `Foot (R w)` never holds.
* `lowDonors_empty`: `¬ Row314LocalizedFootprints.LowDonors` on both rays. No `JointCheap.Known`
  gate and no `JointInterior.PathData` receipt meets either ray (`cheapTest`, `pathTest`).
* `fiveDonor_empty`: `¬ Row314MiddleOwnOne.FiveDonor` on both rays. No `Used` ticket meets
  either ray (`ticketsTest`).
-/

namespace CollatzConjecture.Row314OppositeAnchorEmptiness
open ThreeHeightSixGateCertificates
open RebookedCrossedCuts (separated excludes)
open Row314FootRank (Foot CompanionBook)
open Row314LocalizedFootprints (LowDonors lowDonors_subset)
open Row314OppositeAnchorCatalogue

set_option maxRecDepth 100000

/-! ## LowDonors and FiveDonor -/

theorem noTarget {g : Form} (ok : TargetsClear g = true) {b t : ℕ}
    (eq : b = g.constant+g.slope*t) (mem : Target b) : False := by
  obtain ⟨x,y⟩ := of_decide_eq_true ok
  rcases mem with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · exact miss x q t eq
  · exact miss y q t eq

theorem congTarget {g : Form} (ok : TargetsClear g = true) {b : ℕ} (mem : Target b) :
    b % g.slope ≠ g.constant % g.slope := by
  obtain ⟨x,y⟩ := of_decide_eq_true ok
  rcases mem with ⟨q,rfl⟩ | ⟨q,rfl⟩
  · exact excludes x q
  · exact excludes y q

theorem offLow {b : ℕ} (mem : Target b) : ¬ LowDonors b := by
  intro low
  rcases lowDonors_subset low with ⟨gs,known,g,hg,hit⟩ | ⟨rs,path,r,hr,hit⟩
  · exact congTarget (List.all_eq_true.mp (cheapTest known) g hg) mem hit
  · exact congTarget (List.all_eq_true.mp (pathTest path) r hr) mem hit

theorem noFive {b : ℕ} (mem : Target b) : ¬Row314MiddleOwnOne.FiveDonor b := by
  rintro ⟨_,rs,used,r,hr,t,eq⟩
  exact noTarget (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (ticketsTest used) r hr)).2 eq mem

theorem hB_eq : (9*2^160 : ℕ) = hB := by decide +kernel
theorem hR_eq : (2^134*3^15 : ℕ) = hR := by decide +kernel

theorem lowDonors_empty (w : ℕ) :
    ¬ LowDonors (23840394310450+9*2^160*w) ∧ ¬ LowDonors (23840394310450+2^134*3^15*w) := by
  rw [hB_eq, hR_eq]
  exact ⟨offLow (Or.inl ⟨w,rfl⟩), offLow (Or.inr ⟨w,rfl⟩)⟩

theorem fiveDonor_empty (w : ℕ) :
    ¬ Row314MiddleOwnOne.FiveDonor (23840394310450+9*2^160*w) ∧
      ¬ Row314MiddleOwnOne.FiveDonor (23840394310450+2^134*3^15*w) := by
  rw [hB_eq, hR_eq]
  exact ⟨noFive (Or.inl ⟨w,rfl⟩), noFive (Or.inr ⟨w,rfl⟩)⟩

/-! ## Foot -/

abbrev C0 : ℕ := 143814030130
abbrev S0 : ℕ := 123834728448

/-- Every companion gate other than `⟨C0,S0⟩` misses the caller ray, and every gate misses the receiver ray. -/
def footOK (g : Form) : Bool :=
  ((g.constant == C0 && g.slope == S0) || decide (separated aB hB g.constant g.slope)) &&
    decide (separated aB hR g.constant g.slope)

theorem footTest {gs : List Gate} (book : CompanionBook gs) :
    gs.all (fun g => footOK g.form) = true := by
  cases book <;> decide +kernel

theorem special_mem : ∃ g ∈ Row314FootRank.b243_39, g.form = ⟨C0, S0⟩ :=
  ⟨Row314FootRank.b243_39[9]'(by decide), List.getElem_mem .., rfl⟩

theorem base_hit : (aB+hB*941) % S0 = C0 % S0 := by decide +kernel
theorem step_div : S0 / S0.gcd hB = 6561 := by decide +kernel
theorem period : S0 ∣ hB*6561 := by decide +kernel

theorem special_forward {w : ℕ} (h : (aB+hB*w) % S0 = C0 % S0) : w % 6561 = 941 := by
  have e : aB+hB*w ≡ aB+hB*941 [MOD S0] := h.trans base_hit.symm
  have r := (Nat.ModEq.add_left_cancel' aB e).cancel_left_div_gcd (by decide)
  rw [step_div] at r
  have r2 : w % 6561 = 941 % 6561 := r
  omega

theorem special_backward {w : ℕ} (h : w % 6561 = 941) : (aB+hB*w) % S0 = C0 % S0 := by
  obtain ⟨k, hk⟩ := period
  have hw : w = 941 + 6561*(w/6561) := by
    have := Nat.mod_add_div w 6561
    omega
  rw [hw, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  exact base_hit

theorem foot_caller_iff (w : ℕ) : Foot (23840394310450+9*2^160*w) ↔ w % 6561 = 941 := by
  rw [hB_eq]
  constructor
  · rintro ⟨gs, book, g, mem, hit⟩
    have ok := List.all_eq_true.mp (footTest book) g mem
    simp only [footOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    rcases ok.1 with ⟨hc, hs⟩ | sep
    · rw [hc, hs] at hit
      exact special_forward hit
    · exact (excludes sep w hit).elim
  · intro h
    obtain ⟨g, mem, hg⟩ := special_mem
    refine ⟨_, Row314FootRank.CompanionBook.of243_39, g, mem, ?_⟩
    rw [hg]
    exact special_backward h

theorem foot_receiver (w : ℕ) : ¬ Foot (23840394310450+2^134*3^15*w) := by
  rw [hR_eq]
  rintro ⟨gs, book, g, mem, hit⟩
  have ok := List.all_eq_true.mp (footTest book) g mem
  simp only [footOK, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact excludes ok.2 w hit

#print axioms foot_caller_iff
#print axioms foot_receiver
#print axioms lowDonors_empty
#print axioms fiveDonor_empty
end CollatzConjecture.Row314OppositeAnchorEmptiness
