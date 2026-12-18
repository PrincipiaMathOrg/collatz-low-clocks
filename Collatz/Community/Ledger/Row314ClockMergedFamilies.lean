import Collatz.Community.Ledger.Row314PaidCrossed

/-! # Clock-16 and clock-22 meeting families are `Merged`, hence never `Source` (part lean-3e02fe36c964)

The parents `B = parent H = 82 + 288 H` of the seven families
* clock 16: `B = 20242 + 589824 t` and `B = 51346 + 589824 t`, with
  `T^16 B = T^16 (9B-1) = 2027 + 59049 t` and `5141 + 59049 t` respectively;
* clock 22: `B ≡ 3805138, 17008786, 21489490, 22661074, 32313106 (mod 37748736)`, with
  `T^22 B = T^22 (9B-1)` of slope `3^16`
satisfy `OriginalPaidRayResidual.Merged B`. The meeting is an exact affine identity on each whole class.

`Merged (parent H)` is the first disjunct of `Row314CommonRank.Paid`, so `Paid W H` and
`Row314PaidCrossed.PaidCrossed W H` hold for **every** weight `W` (in particular `PaidCrossed old H`).
Hence `H` is never a `Row314ResidualBuyerRank.Source`: its field `crossed : ¬PaidCrossed old h` fails, via
`fun src => src.crossed (paidCrossed hit)`. And `parent H` is never `Row314ResidualBuyerRank.Live`.
(Those two corollaries are not stated here: importing `Collatz.Ledger.Row314ResidualBuyerRank` from
`Collatz/Community` currently clashes with the duplicated `Row314BatchSiblingCircuits`.)
This file does not decide whether `Discounted_B` is inhabited. -/

namespace CollatzConjecture.Row314ClockMergedFamilies

open ThreeHeightSixGateCertificates (Form value upper endpoint)
open Row314CommonRank (parent)
open private endpoint_value upper_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

set_option maxRecDepth 20000

/-- `(H₀, Hstep, clock)`: the family `H = H₀ + Hstep * t`, merging at the given clock. -/
def families : List (ℕ × ℕ × ℕ) :=
  [(70, 2048, 16), (178, 2048, 16),
   (13212, 131072, 22), (59058, 131072, 22), (74616, 131072, 22),
   (78684, 131072, 22), (112198, 131072, 22)]

/-- The parent ray `parent (H₀ + Hstep * t)` as an affine form in `t`. -/
def form (a s : ℕ) : Form := ⟨82+288*a, 288*s⟩

def check (p : ℕ × ℕ × ℕ) : Bool :=
  decide (2^p.2.2 ∣ 288*p.2.1 ∧
    endpoint (form p.1 p.2.1) p.2.2 = endpoint (upper (form p.1 p.2.1)) p.2.2)

theorem certified : families.all check = true := by decide +kernel

/-- The clock families of child indices. -/
def Clock (h : ℕ) : Prop := ∃ a s k t, (a, s, k) ∈ families ∧ h = a+s*t

theorem merged {h : ℕ} (hit : Clock h) : OriginalPaidRayResidual.Merged (parent h) := by
  obtain ⟨a, s, k, t, mem, rfl⟩ := hit
  have c : check (a, s, k) = true := List.all_eq_true.mp certified _ mem
  have hc : 2^k ∣ 288*s ∧ endpoint (form a s) k = endpoint (upper (form a s)) k :=
    of_decide_eq_true c
  have pv : parent (a+s*t) = value (form a s) t := by
    show 82+288*(a+s*t) = 82+288*a+288*s*t
    ring
  refine ⟨k, ?_⟩
  rw [pv, ← upper_value (form a s) t (by show 0 < 82+288*a; omega),
    endpoint_value (form a s) k t hc.1,
    endpoint_value (upper (form a s)) k t (Dvd.dvd.mul_left hc.1 9), hc.2]

theorem paid {W : ℕ → ℕ} {h : ℕ} (hit : Clock h) : Row314CommonRank.Paid W h :=
  Or.inl (merged hit)

theorem paidCrossed {W : ℕ → ℕ} {h : ℕ} (hit : Clock h) : Row314PaidCrossed.PaidCrossed W h :=
  Or.inl (paid hit)

/-- The two clock-16 meeting values, as stated in the task. -/
theorem clock16_values (t : ℕ) :
    shortcutStep^[16] (20242+589824*t) = 2027+59049*t ∧
      shortcutStep^[16] (51346+589824*t) = 5141+59049*t := by
  have a : endpoint ⟨20242, 589824⟩ 16 = ⟨2027, 59049⟩ := by decide +kernel
  have b : endpoint ⟨51346, 589824⟩ 16 = ⟨5141, 59049⟩ := by decide +kernel
  constructor
  · have := endpoint_value ⟨20242, 589824⟩ 16 t (by decide)
    rw [a] at this
    exact this
  · have := endpoint_value ⟨51346, 589824⟩ 16 t (by decide)
    rw [b] at this
    exact this

#print axioms merged
#print axioms paidCrossed
#print axioms clock16_values
end CollatzConjecture.Row314ClockMergedFamilies
