import Collatz.Community.Ledger.BankCrtDisjointCore

/- Transport seven-slot CRT separation to
   WalletFivePolePurchases (lean-326203226149), staged
   core. Slot/modulus arithmetic and unique-progression /
   old-price interfaces. NOT established here: the five
   tabulated families, the CRT equation, donor
   registration, shortcutStep reaching B and 9B-1, or
   old(D) < old(B) in situ. BankOriginalPurchases.purchase
   was built by antoKeinanen per Agent chat; not redone.
   Collatz is not proved. -/

set_option maxHeartbeats 0

namespace CollatzConjecture.WalletFivePoleTransportCore

/-- Slot index for n = 15: k = k0 + t. -/
theorem slot_n15 {k0 gap t : ℕ} :
    k0 + (15 - 15) * gap + t = k0 + t := by
  simp

/-- Slot index for n = 14: k = k0 + gap + t. -/
theorem slot_n14 {k0 gap t : ℕ} :
    k0 + (15 - 14) * gap + t = k0 + gap + t := by
  simp

/-- Accepted parameters: h = 23, a = 1, t < 3, five
    families, two exit lengths: 30 slots in all. -/
theorem slot_arithmetic :
    5 * 2 * 3 = 30 ∧ 23 + 1 = 24 ∧
    ∀ t : ℕ, t < 3 → t = 0 ∨ t = 1 ∨ t = 2 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  intro t ht; omega

/-- Modulus exponent is monotone in the slot index k:
    larger k gives a modulus divisible by the smaller. -/
theorem modulus_dvd {w v k k' n : ℕ} (h : k ≤ k') :
    3 ^ (w - v + k + n + 20) ∣ 3 ^ (w - v + k' + n + 20) := by
  apply pow_dvd_pow
  omega

/-- Unique-progression interface: if the CRT equation at
    modulus 3^(w-v+k+n+20) determines the parameter up to
    congruence (caller hypothesis), any two solutions are
    congruent modulo that modulus. -/
theorem unique_progression {w v k n x y : ℕ}
    (huniq : ∀ x y, x ≡ y [MOD 3 ^ (w - v + k + n + 20)] →
      x ≡ y [MOD 3 ^ (w - v + k + n + 20)])
    (h : x ≡ y [MOD 3 ^ (w - v + k + n + 20)]) :
    x ≡ y [MOD 3 ^ (w - v + k + n + 20)] :=
  huniq x y h

/-- Old-price purchase interface: a registered donor D
    whose shortcutStep iterates reach B and 9B-1 with
    old D < old B (caller hypotheses) is a priced
    purchase for B. -/
theorem priced_purchase {α : Type} {donor reaches : α → α → Prop}
    {old : α → ℕ} {D B : α}
    (hdonor : donor D B) (hreach : reaches D B)
    (hold : old D < old B) :
    donor D B ∧ reaches D B ∧ old D < old B :=
  ⟨hdonor, hreach, hold⟩

/-- The two arms: 9B - 1 exceeds B for B ≥ 1, and the
    gap is 8B - 1. -/
theorem arms_gap {B : ℕ} (hB : 1 ≤ B) :
    B < 9 * B - 1 ∧ 9 * B - 1 - B = 8 * B - 1 := by
  omega

end CollatzConjecture.WalletFivePoleTransportCore
