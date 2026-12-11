import Mathlib
import Collatz.Community.Ledger.DeepSliceSmallWitnesses

/-!
# Integer witness for the deep slice D_7 (n-fa68bd283a)

`z = 2059` lies on the shortcut orbit of none of the 14,642 slice members
`m ≡ 67 (mod 243)`, `m ≡ -1 (mod 2^9)`, `2 m < 9 · 196609 · 2059`. Split off from
`DeepSliceSmallWitnesses` because of its kernel cost (about 2.56 million shortcut steps,
checked in chunks of 600 members).
-/

namespace CollatzConjecture.DeepSliceWitnessA7

open DeepSliceWitnessCore DeepSliceSmallWitnesses

theorem scan_cons {z m₀ p s a b : ℕ} (h1 : scan z m₀ p s a = true)
    (h2 : scan z m₀ p (s + a) b = true) : scan z m₀ p s (a + b) = true := by
  induction a generalizing s with
  | zero => simpa using h2
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [scan, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih h1.2 (by rw [show s + 1 + a = s + (a + 1) by omega]; exact h2)⟩

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk0 : scan 2059 20479 124416 0 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk1 : scan 2059 20479 124416 600 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk2 : scan 2059 20479 124416 1200 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk3 : scan 2059 20479 124416 1800 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk4 : scan 2059 20479 124416 2400 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk5 : scan 2059 20479 124416 3000 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk6 : scan 2059 20479 124416 3600 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk7 : scan 2059 20479 124416 4200 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk8 : scan 2059 20479 124416 4800 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk9 : scan 2059 20479 124416 5400 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk10 : scan 2059 20479 124416 6000 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk11 : scan 2059 20479 124416 6600 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk12 : scan 2059 20479 124416 7200 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk13 : scan 2059 20479 124416 7800 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk14 : scan 2059 20479 124416 8400 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk15 : scan 2059 20479 124416 9000 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk16 : scan 2059 20479 124416 9600 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk17 : scan 2059 20479 124416 10200 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk18 : scan 2059 20479 124416 10800 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk19 : scan 2059 20479 124416 11400 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk20 : scan 2059 20479 124416 12000 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk21 : scan 2059 20479 124416 12600 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk22 : scan 2059 20479 124416 13200 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk23 : scan 2059 20479 124416 13800 600 = true := by decide +kernel

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 100000 in
theorem chunk24 : scan 2059 20479 124416 14400 242 = true := by decide +kernel

theorem tail24 : scan 2059 20479 124416 14400 242 = true := chunk24

theorem tail23 : scan 2059 20479 124416 13800 842 = true :=
  scan_cons (a := 600) (b := 242) chunk23 tail24

theorem tail22 : scan 2059 20479 124416 13200 1442 = true :=
  scan_cons (a := 600) (b := 842) chunk22 tail23

theorem tail21 : scan 2059 20479 124416 12600 2042 = true :=
  scan_cons (a := 600) (b := 1442) chunk21 tail22

theorem tail20 : scan 2059 20479 124416 12000 2642 = true :=
  scan_cons (a := 600) (b := 2042) chunk20 tail21

theorem tail19 : scan 2059 20479 124416 11400 3242 = true :=
  scan_cons (a := 600) (b := 2642) chunk19 tail20

theorem tail18 : scan 2059 20479 124416 10800 3842 = true :=
  scan_cons (a := 600) (b := 3242) chunk18 tail19

theorem tail17 : scan 2059 20479 124416 10200 4442 = true :=
  scan_cons (a := 600) (b := 3842) chunk17 tail18

theorem tail16 : scan 2059 20479 124416 9600 5042 = true :=
  scan_cons (a := 600) (b := 4442) chunk16 tail17

theorem tail15 : scan 2059 20479 124416 9000 5642 = true :=
  scan_cons (a := 600) (b := 5042) chunk15 tail16

theorem tail14 : scan 2059 20479 124416 8400 6242 = true :=
  scan_cons (a := 600) (b := 5642) chunk14 tail15

theorem tail13 : scan 2059 20479 124416 7800 6842 = true :=
  scan_cons (a := 600) (b := 6242) chunk13 tail14

theorem tail12 : scan 2059 20479 124416 7200 7442 = true :=
  scan_cons (a := 600) (b := 6842) chunk12 tail13

theorem tail11 : scan 2059 20479 124416 6600 8042 = true :=
  scan_cons (a := 600) (b := 7442) chunk11 tail12

theorem tail10 : scan 2059 20479 124416 6000 8642 = true :=
  scan_cons (a := 600) (b := 8042) chunk10 tail11

theorem tail9 : scan 2059 20479 124416 5400 9242 = true :=
  scan_cons (a := 600) (b := 8642) chunk9 tail10

theorem tail8 : scan 2059 20479 124416 4800 9842 = true :=
  scan_cons (a := 600) (b := 9242) chunk8 tail9

theorem tail7 : scan 2059 20479 124416 4200 10442 = true :=
  scan_cons (a := 600) (b := 9842) chunk7 tail8

theorem tail6 : scan 2059 20479 124416 3600 11042 = true :=
  scan_cons (a := 600) (b := 10442) chunk6 tail7

theorem tail5 : scan 2059 20479 124416 3000 11642 = true :=
  scan_cons (a := 600) (b := 11042) chunk5 tail6

theorem tail4 : scan 2059 20479 124416 2400 12242 = true :=
  scan_cons (a := 600) (b := 11642) chunk4 tail5

theorem tail3 : scan 2059 20479 124416 1800 12842 = true :=
  scan_cons (a := 600) (b := 12242) chunk3 tail4

theorem tail2 : scan 2059 20479 124416 1200 13442 = true :=
  scan_cons (a := 600) (b := 12842) chunk2 tail3

theorem tail1 : scan 2059 20479 124416 600 14042 = true :=
  scan_cons (a := 600) (b := 13442) chunk1 tail2

theorem tail0 : scan 2059 20479 124416 0 14642 = true :=
  scan_cons (a := 600) (b := 14042) chunk0 tail1

theorem scan_all : scan 2059 20479 124416 0 14642 = true := tail0

/-- Slice `A = 7`: `2059` is on the shortcut orbit of no `m ≡ 67 (mod 243)`,
`m ≡ -1 (mod 2^9)` with `2 m < 9 · 196609 · 2059` (14642 members). -/
theorem witness_A7 (m : ℕ) (h3 : m % 243 = 67) (h2 : (m + 1) % 512 = 0)
    (hcap : 2 * m < 9 * 196609 * 2059) (i : ℕ) : shortcutStep^[i] m ≠ 2059 := by
  obtain ⟨q, rfl, hq⟩ : ∃ q, m = 20479 + 124416 * q ∧ q < 14642 :=
    ⟨m / 124416, by omega, by omega⟩
  have hs := scan_sound 2059 20479 124416 14642 0 scan_all q hq
  rw [Nat.zero_add] at hs
  rw [shortcutStep_eq_T]
  exact avoid_sound 2059 (by norm_num) (by norm_num) 700 _ hs i

end CollatzConjecture.DeepSliceWitnessA7
