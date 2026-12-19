import Collatz.Community.Ledger.Row314ExceptionalFloorHull
import Collatz.Community.Ledger.Row314TwoFamilyIndependentFootprints

set_option maxRecDepth 40000
set_option maxHeartbeats 8000000

/-!
Finite Foot gate scan on the `t(u)` chart line
(source note n-612a82073a, lean-093fcd2b7a7e).

The chart forms have fixed residues, independent of `u`:
`C % 2^35 = 15166616882`, `C % 3^11 = 91657` with step divisible by
`2^35 * 3^11`, and `c % 2^35 = 19327377042`, `c % 3^9 = 5482` with
step divisible by `2^35 * 3^9`.  The CRT residues modulo those two
products are `rC = 5889171243676978` and `rc = 325096812076690`.
Against every one of the 10542 landed Foot gate forms
(`Row314ExceptionalFloorHull.footGates`), the gcd obstruction at
those moduli excludes every gate, so no member of either chart
progression is `Row314FootRank.Foot`, and hence (via
`Row314CarrySixShield.subset` and
`Row314RebookedFootprints.shield_foot`) no member is Shield for any
seed predicate.  Neither the chart intercepts nor the chart modulus
`K` are needed: only the displayed residues and step divisibility.

No callback is discharged: this decides the Foot/Shield status input
for the first light tariff Mark `c` on this chart subclass toward
`Row314Ray40ThreeGates.Remaining`; the buyer-deletion extension and
both row-314 callbacks remain open.
-/

namespace CollatzConjecture.Row314ChartFootScan

def MC : ℕ := 2 ^ 35 * 3 ^ 11
def Mc : ℕ := 2 ^ 35 * 3 ^ 9
def rC : ℕ := 5889171243676978
def rc : ℕ := 325096812076690

theorem rC_mod_two : rC % 2 ^ 35 = 15166616882 := by decide
theorem rC_mod_three : rC % 3 ^ 11 = 91657 := by decide
theorem rc_mod_two : rc % 2 ^ 35 = 19327377042 := by decide
theorem rc_mod_three : rc % 3 ^ 9 = 5482 := by decide
theorem rC_mod_MC : rC % MC = rC := by decide
theorem rc_mod_Mc : rc % Mc = rc := by decide

theorem eq_mod_MC {a : ℕ} (h1 : a % 2 ^ 35 = 15166616882)
    (h2 : a % 3 ^ 11 = 91657) : a % MC = rC := by
  show a % (2 ^ 35 * 3 ^ 11) = 5889171243676978
  omega

theorem eq_mod_Mc {a : ℕ} (h1 : a % 2 ^ 35 = 19327377042)
    (h2 : a % 3 ^ 9 = 5482) : a % Mc = rc := by
  show a % (2 ^ 35 * 3 ^ 9) = 325096812076690
  omega

theorem footGates_length :
    Row314ExceptionalFloorHull.footGates.length = 10542 := by
  decide +kernel

theorem scan_C : ∀ g ∈ Row314ExceptionalFloorHull.footGates,
    rC % Nat.gcd g.slope MC ≠ g.constant % Nat.gcd g.slope MC := by
  decide +kernel

theorem scan_c : ∀ g ∈ Row314ExceptionalFloorHull.footGates,
    rc % Nat.gcd g.slope Mc ≠ g.constant % Nat.gcd g.slope Mc := by
  decide +kernel

theorem not_foot_of_scan {A0 step M r : ℕ} (hMstep : M ∣ step)
    (hA0 : A0 % M = r)
    (scan : ∀ g ∈ Row314ExceptionalFloorHull.footGates,
      r % Nat.gcd g.slope M ≠ g.constant % Nat.gcd g.slope M)
    (u : ℕ) : ¬ Row314FootRank.Foot (A0 + step * u) := by
  intro hit
  obtain ⟨g, mem, cong⟩ := Row314ExceptionalFloorHull.foot_mem hit
  have hdvd : Nat.gcd g.slope M ∣ Nat.gcd step g.slope :=
    Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_right _ _) hMstep)
      (Nat.gcd_dvd_left _ _)
  have hA0d : A0 % Nat.gcd g.slope M = r % Nat.gcd g.slope M := by
    have h := Nat.mod_mod_of_dvd A0 (Nat.gcd_dvd_right g.slope M)
    rw [hA0] at h
    exact h.symm
  have bad : A0 % Nat.gcd step g.slope ≠
      g.constant % Nat.gcd step g.slope := by
    intro heq
    apply scan g mem
    have e1 := Nat.mod_mod_of_dvd A0 hdvd
    have e2 := Nat.mod_mod_of_dvd g.constant hdvd
    rw [heq, e2] at e1
    rw [hA0d] at e1
    exact e1.symm
  exact Row314ExceptionalFloorHull.congr_obstruction cong bad

theorem not_foot_C {A0 step : ℕ} (h2 : A0 % 2 ^ 35 = 15166616882)
    (h3 : A0 % 3 ^ 11 = 91657) (hstep : MC ∣ step) (u : ℕ) :
    ¬ Row314FootRank.Foot (A0 + step * u) :=
  not_foot_of_scan hstep (eq_mod_MC h2 h3) scan_C u

theorem not_foot_c {A0 step : ℕ} (h2 : A0 % 2 ^ 35 = 19327377042)
    (h3 : A0 % 3 ^ 9 = 5482) (hstep : Mc ∣ step) (u : ℕ) :
    ¬ Row314FootRank.Foot (A0 + step * u) :=
  not_foot_of_scan hstep (eq_mod_Mc h2 h3) scan_c u

theorem not_shield_of_not_foot {R : ℕ → Prop} {b : ℕ}
    (hfoot : ¬ Row314FootRank.Foot b) :
    ¬ Row314CarrySixShield.Shield R b :=
  fun hs => hfoot (Row314RebookedFootprints.shield_foot
    (Row314CarrySixShield.subset hs))

theorem not_shield_c {A0 step : ℕ} (h2 : A0 % 2 ^ 35 = 19327377042)
    (h3 : A0 % 3 ^ 9 = 5482) (hstep : Mc ∣ step) (u : ℕ) :
    ¬ Row314TwoFamilyIndependentFootprints.Shield (A0 + step * u) :=
  not_shield_of_not_foot (not_foot_c h2 h3 hstep u)

#print axioms scan_C
#print axioms not_foot_C
#print axioms not_foot_c
#print axioms not_shield_c

end CollatzConjecture.Row314ChartFootScan
