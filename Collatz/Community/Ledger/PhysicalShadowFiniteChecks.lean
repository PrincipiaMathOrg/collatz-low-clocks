import Collatz.Community.Ledger.PhysicalClockBoundaryCertificate

/-! # Finite boundary checks for the three negative fixed-point charts -/

namespace CollatzConjecture.PhysicalShadowFiniteChecks

open Function

def firstU (e t r inv9 inv3 h : ℕ) : ℕ :=
  9 * ((inv9 * r % 2^t) * Nat.powMod inv3 (h+e) (2^t) % 2^t)

def parentSlope (J t h : ℕ) : ℕ := 9 * 2^(J+h+t)

def parentBase (J b h u0 : ℕ) : ℕ := 2^(J+h)*u0-b

def endSlope (e t r h : ℕ) : ℕ := shortcutSlope t (r-1) * (3^(h+e)*9)

def endBase (e t r h u0 : ℕ) : ℕ :=
  shortcutStep^[t] (r-1) + shortcutSlope t (r-1) * (3^(h+e)*u0/2^t)

/-- For a fixed shell the chart is a full progression in the cofactor.
The checker first tries the terminal size test with no early comparisons.
Otherwise it checks the first `J+t` values on each arm. -/
def checkShell (J b e t r inv9 inv3 h : ℕ) : Bool :=
  let u0 := firstU e t r inv9 inv3 h
  let D := endBase e t r h u0
  decide (0 < u0) && decide (u0 < 9*2^t) && ((3^(h+e)*u0) % 2^t == r) &&
    (decide (8^(J+h+t) < D^2) ||
      (decide (8^h < D^2) &&
        PhysicalClockBoundaryCertificate.check (J+t) (parentSlope J t h)
          (parentBase J b h u0) (endSlope e t r h) D))

theorem checkShell_spec {J b e t r inv9 inv3 h : ℕ}
    (checked : checkShell J b e t r inv9 inv3 h = true) :
    let u0 := firstU e t r inv9 inv3 h
    let D := endBase e t r h u0
    0 < u0 ∧ u0 < 9*2^t ∧ 9 ∣ u0 ∧ (3^(h+e)*u0) % 2^t = r ∧
      ∃ K, 8^(J+h+t-K) < D^2 ∧
        PhysicalClockBoundaryCertificate.check K (parentSlope J t h)
          (parentBase J b h u0) (endSlope e t r h) D = true := by
  simp only [checkShell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at checked
  obtain ⟨⟨⟨pos, bound⟩, phase⟩, large | ⟨small, early⟩⟩ := checked
  · exact ⟨pos, bound, ⟨_, rfl⟩, phase, 0, by simpa only [Nat.sub_zero] using large, rfl⟩
  · exact ⟨pos, bound, ⟨_, rfl⟩, phase, J+t,
      by simpa only [show J+h+t-(J+t) = h by omega] using small, early⟩

def row224Check := checkShell 51 908 26 32 818748825 954437177 2863311531

def row303Check := checkShell 58 485 31 18 7971 233017 174763

def row314Check := checkShell 82 5102 44 54 5054203067273963
  16012798675095097 12009599006321323

private def checkRange (f : ℕ → Bool) (start count : ℕ) : Bool :=
  (List.range count).all (fun i => f (start + i))

private theorem checkRange_spec {f : ℕ → Bool} {start count h : ℕ}
    (verified : checkRange f start count = true) (lo : start ≤ h) (hi : h < start+count) :
    f h = true := by
  have member : h-start ∈ List.range count := List.mem_range.mpr (by omega)
  have pass := List.all_eq_true.mp verified _ member
  simpa only [Nat.add_sub_of_le lo] using pass


set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem row224_checked {h : ℕ} (bound : h < 1357) : row224Check h = true := by
  by_cases below128 : h < 128
  · exact checkRange_spec (by decide +kernel : checkRange row224Check 0 128 = true)
      (by omega) below128
  by_cases below256 : h < 256
  · exact checkRange_spec (by decide +kernel : checkRange row224Check 128 128 = true)
      (by omega) below256
  by_cases below384 : h < 384
  · exact checkRange_spec (by decide +kernel : checkRange row224Check 256 128 = true)
      (by omega) below384
  by_cases below512 : h < 512
  · exact checkRange_spec (by decide +kernel : checkRange row224Check 384 128 = true)
      (by omega) below512
  by_cases below640 : h < 640
  · exact checkRange_spec (by decide +kernel : checkRange row224Check 512 128 = true)
      (by omega) below640
  by_cases below768 : h < 768
  · exact checkRange_spec (by decide +kernel : checkRange row224Check 640 128 = true)
      (by omega) below768
  by_cases below896 : h < 896
  · exact checkRange_spec (by decide +kernel : checkRange row224Check 768 128 = true)
      (by omega) below896
  by_cases below1024 : h < 1024
  · exact checkRange_spec (by decide +kernel : checkRange row224Check 896 128 = true)
      (by omega) below1024
  by_cases below1152 : h < 1152
  · exact checkRange_spec (by decide +kernel : checkRange row224Check 1024 128 = true)
      (by omega) below1152
  by_cases below1280 : h < 1280
  · exact checkRange_spec (by decide +kernel : checkRange row224Check 1152 128 = true)
      (by omega) below1280
  exact checkRange_spec (by decide +kernel : checkRange row224Check 1280 77 = true)
    (by omega) bound

theorem row303_checked {h : ℕ} (bound : h < 976) : row303Check h = true := by
  by_cases below128 : h < 128
  · exact checkRange_spec (by decide +kernel : checkRange row303Check 0 128 = true)
      (by omega) below128
  by_cases below256 : h < 256
  · exact checkRange_spec (by decide +kernel : checkRange row303Check 128 128 = true)
      (by omega) below256
  by_cases below384 : h < 384
  · exact checkRange_spec (by decide +kernel : checkRange row303Check 256 128 = true)
      (by omega) below384
  by_cases below512 : h < 512
  · exact checkRange_spec (by decide +kernel : checkRange row303Check 384 128 = true)
      (by omega) below512
  by_cases below640 : h < 640
  · exact checkRange_spec (by decide +kernel : checkRange row303Check 512 128 = true)
      (by omega) below640
  by_cases below768 : h < 768
  · exact checkRange_spec (by decide +kernel : checkRange row303Check 640 128 = true)
      (by omega) below768
  by_cases below896 : h < 896
  · exact checkRange_spec (by decide +kernel : checkRange row303Check 768 128 = true)
      (by omega) below896
  exact checkRange_spec (by decide +kernel : checkRange row303Check 896 80 = true)
    (by omega) bound

theorem row314_checked {h : ℕ} (bound : h < 2216) : row314Check h = true := by
  by_cases below128 : h < 128
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 0 128 = true)
      (by omega) below128
  by_cases below256 : h < 256
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 128 128 = true)
      (by omega) below256
  by_cases below384 : h < 384
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 256 128 = true)
      (by omega) below384
  by_cases below512 : h < 512
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 384 128 = true)
      (by omega) below512
  by_cases below640 : h < 640
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 512 128 = true)
      (by omega) below640
  by_cases below768 : h < 768
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 640 128 = true)
      (by omega) below768
  by_cases below896 : h < 896
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 768 128 = true)
      (by omega) below896
  by_cases below1024 : h < 1024
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 896 128 = true)
      (by omega) below1024
  by_cases below1152 : h < 1152
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 1024 128 = true)
      (by omega) below1152
  by_cases below1280 : h < 1280
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 1152 128 = true)
      (by omega) below1280
  by_cases below1408 : h < 1408
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 1280 128 = true)
      (by omega) below1408
  by_cases below1536 : h < 1536
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 1408 128 = true)
      (by omega) below1536
  by_cases below1664 : h < 1664
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 1536 128 = true)
      (by omega) below1664
  by_cases below1792 : h < 1792
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 1664 128 = true)
      (by omega) below1792
  by_cases below1920 : h < 1920
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 1792 128 = true)
      (by omega) below1920
  by_cases below2048 : h < 2048
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 1920 128 = true)
      (by omega) below2048
  by_cases below2176 : h < 2176
  · exact checkRange_spec (by decide +kernel : checkRange row314Check 2048 128 = true)
      (by omega) below2176
  exact checkRange_spec (by decide +kernel : checkRange row314Check 2176 40 = true)
    (by omega) bound

#print axioms row224_checked
#print axioms row303_checked
#print axioms row314_checked
#print axioms checkShell_spec


end CollatzConjecture.PhysicalShadowFiniteChecks
