import Collatz.Community.Ledger.BankDigitOwners
import Collatz.Community.Ledger.BankDigitScan

namespace CollatzConjecture.BankDigitObstruction
open BankShellAlgebra BankShellTest BankOriginalPurchases BankRayCoordinate BankRayDensity
open BankDigitOwners BankRayDigitObstructionCore
set_option maxHeartbeats 4000000

theorem excluded {i : Fin 5} {r z u : ℕ} (hu : ¬ 3 ∣ u)
    (hy : Y (families i) z = 3^depth i r*u)
    (bad : normalized i r u % 27 = 4 ∨ normalized i r u % 27 = 10 ∨
      normalized i r u % 27 = 13) : ¬ U i z := by
  intro hit
  obtain ⟨n,a,ha,_,h⟩ := (membership hu hy).mp hit
  obtain ⟨he,hc⟩ := BankDigitScan.digits ha
  have dv : 27 ∣ 3^BankShellScan.e n a :=
    pow_dvd_pow 3 (show 3 ≤ BankShellScan.e n a by omega)
  unfold matchesCode at h
  have eq : normalized i r u % 27 = BankShellScan.code n a % 27 := h.of_dvd dv
  rw [eq] at bad
  exact forbidden_not_code bad hc

theorem three (i : Fin 5) (r z : ℕ) :
    z % modulus i r ∈ classes i r holes ↔
      z % modulus i r = root i r 4 ∨ z % modulus i r = root i r 10 ∨
      z % modulus i r = root i r 13 := by
  simp [classes,holes]

theorem unpaid_by_bank {i : Fin 5} {r z : ℕ}
    (h : z % modulus i r ∈ classes i r holes) : ¬ U i z := by
  obtain ⟨u,hu,hy,bad⟩ := (owners i r z hole_unit).mp h
  exact excluded hu hy (by simpa only [holes,Finset.mem_insert,Finset.mem_singleton] using bad)

theorem one_sixth (i : Fin 5) (r : ℕ) :
    (classes i r holes).card = 3 ∧ (classes i r digits).card = 18 ∧
    ((classes i r holes).card : ℚ) / (classes i r digits).card = 1/6 ∧
    classes i r holes ⊆ classes i r digits ∧
    ∀ z, z % modulus i r ∈ classes i r holes → ¬ U i z := by
  obtain ⟨a,b,c⟩ := BankDigitOwners.fraction i r
  exact ⟨a,b,c,Finset.image_mono (root i r) hole_unit,fun _ h => unpaid_by_bank h⟩

#print axioms excluded
#print axioms three
#print axioms one_sixth
end CollatzConjecture.BankDigitObstruction
