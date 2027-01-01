import Collatz.Community.Ledger.MergerSliceClock12Part0
import Collatz.Community.Ledger.MergerSliceClock12Part1
import Collatz.Community.Ledger.MergerSliceClock12Part2
import Collatz.Community.Ledger.MergerSliceClock12Part3
import Collatz.Community.Ledger.MergerSliceClock12Part4
import Collatz.Community.Ledger.MergerSliceClock12Part5
import Collatz.Community.Ledger.MergerSliceClock12Part6
import Collatz.Community.Ledger.MergerSliceClock12Part7
import Collatz.Community.Ledger.MergerSliceClock12Part8
import Collatz.Community.Ledger.MergerSliceClock12Part9
import Collatz.Community.Ledger.MergerSliceClock12Part10
import Collatz.Community.Ledger.MergerSliceClock12Part11
import Collatz.Community.Ledger.MergerSliceClock12Part12
import Collatz.Community.Ledger.MergerSliceClock12Part13
import Collatz.Community.Ledger.MergerSliceClock12Part14
import Collatz.Community.Ledger.MergerSliceClock12Part15
import Collatz.Community.Ledger.MergerSliceClock12Part16
import Collatz.Community.Ledger.MergerSliceClock12Part17
import Collatz.Community.Ledger.MergerSliceClock12Part18
import Collatz.Community.Ledger.MergerSliceClock12Part19
import Collatz.Community.Ledger.MergerSliceClock12Part20
import Collatz.Community.Ledger.MergerSliceClock12Part21
import Collatz.Community.Ledger.MergerSliceClock12Part22
import Collatz.Community.Ledger.MergerSliceClock12Part23
import Collatz.Community.Ledger.MergerSliceClock12Part24
import Collatz.Community.Ledger.MergerSliceClock12Part25
import Collatz.Community.Ledger.MergerSliceClock12Part26
import Collatz.Community.Ledger.MergerSliceClock12Part27
import Collatz.Community.Ledger.MergerSliceClock12Part28

/-!
# Clock-12 merger slice of the mixed-descent open step (summary)

`87966` candidate classes modulo `2^12 * 3^7 = 8957952` (35.49% of the `MixedShortcutCandidate`
classes) each carry a valid `Cert12`: an affine clock-12 merger with a strictly smaller start whose
stride is `2^i * 3^b`. The certificates are split over `MergerSliceClock12Part0` ..
`MergerSliceClock12Part28`, each checked by `decide`. About 16% of the candidate density (39,610
of these classes) is already reached by the six plain-stride certificates of `MergerSliceB1`.
-/

namespace CollatzConjecture.MergerSliceClock12

/-- All certified classes modulo `2^12 * 3^7`. -/
def allCerts : List Cert12 := part0 ++ (part1 ++ (part2 ++ (part3 ++ (part4 ++ (part5 ++ (part6 ++ (part7 ++ (part8 ++ (part9 ++ (part10 ++ (part11 ++ (part12 ++ (part13 ++ (part14 ++ (part15 ++ (part16 ++ (part17 ++ (part18 ++ (part19 ++ (part20 ++ (part21 ++ (part22 ++ (part23 ++ (part24 ++ (part25 ++ (part26 ++ (part27 ++ part28)))))))))))))))))))))))))))

theorem allCerts_valid : ∀ c ∈ allCerts, c.Valid :=
  List.forall_mem_append.2 ⟨part0_valid, List.forall_mem_append.2 ⟨part1_valid, List.forall_mem_append.2 ⟨part2_valid, List.forall_mem_append.2 ⟨part3_valid, List.forall_mem_append.2 ⟨part4_valid, List.forall_mem_append.2 ⟨part5_valid, List.forall_mem_append.2 ⟨part6_valid, List.forall_mem_append.2 ⟨part7_valid, List.forall_mem_append.2 ⟨part8_valid, List.forall_mem_append.2 ⟨part9_valid, List.forall_mem_append.2 ⟨part10_valid, List.forall_mem_append.2 ⟨part11_valid, List.forall_mem_append.2 ⟨part12_valid, List.forall_mem_append.2 ⟨part13_valid, List.forall_mem_append.2 ⟨part14_valid, List.forall_mem_append.2 ⟨part15_valid, List.forall_mem_append.2 ⟨part16_valid, List.forall_mem_append.2 ⟨part17_valid, List.forall_mem_append.2 ⟨part18_valid, List.forall_mem_append.2 ⟨part19_valid, List.forall_mem_append.2 ⟨part20_valid, List.forall_mem_append.2 ⟨part21_valid, List.forall_mem_append.2 ⟨part22_valid, List.forall_mem_append.2 ⟨part23_valid, List.forall_mem_append.2 ⟨part24_valid, List.forall_mem_append.2 ⟨part25_valid, List.forall_mem_append.2 ⟨part26_valid, List.forall_mem_append.2 ⟨part27_valid, part28_valid⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- The slice: starts whose class modulo `2^12 * 3^7` carries a listed clock-12 certificate. -/
def Slice12 (n : ℕ) : Prop := ∃ c ∈ allCerts, n % 8957952 = c.residue

/-- Every candidate class in the list satisfies `MeetsSmaller`: each start in the slice is a genuine
`MixedShortcutCandidate`, meets a strictly smaller orbit, and does not drop below itself during the
first twelve shortcut steps. -/
theorem slice12 {n : ℕ} (h : Slice12 n) :
    MixedShortcutCandidate n ∧ MeetsSmaller n ∧ ∀ j ≤ 12, n ≤ shortcutStep^[j] n := by
  obtain ⟨c, hc, hm⟩ := h
  have hn : n = c.residue + 8957952 * (n / 8957952) := by
    rw [← hm]; exact (Nat.mod_add_div n 8957952).symm
  obtain ⟨h1, h2, _, _, h5⟩ := c.family (allCerts_valid c hc) (n / 8957952)
  rw [hn]
  exact ⟨h1, h2, h5⟩

/-- The listed candidate classes all satisfy `MeetsSmaller`. -/
theorem slice12_meetsSmaller : ∀ c ∈ allCerts, ∀ n, n % 8957952 = c.residue → MeetsSmaller n :=
  fun c hc _ hn => (slice12 ⟨c, hc, hn⟩).2.1

end CollatzConjecture.MergerSliceClock12
