import Collatz.Community.Ledger.EPeakDcThresholdsExt316

namespace SignedCentreWindowCore

/-- Exact row-314 form of the signed-centre owner progression. -/
theorem owner_mod_576 (u : ℕ) :
    (227283517234 + 21134460321792 * u) % 576 = 370 := by
  have h : 227283517234 + 21134460321792 * u
      = 370 + 576 * (394589439 + 36691771392 * u) := by ring
  rw [h]
  omega

theorem owner_mod_288 (u : ℕ) :
    (227283517234 + 21134460321792 * u) % 288 = 82 := by
  have h : 227283517234 + 21134460321792 * u
      = 82 + 288 * (789178879 + 73383542784 * u) := by ring
  rw [h]
  omega

theorem centre_mod_576 (u : ℕ) :
    (50507448274 + 4696546738176 * u) % 576 = 82 := by
  have h : 50507448274 + 4696546738176 * u
      = 82 + 576 * (87686542 + 8153726976 * u) := by ring
  rw [h]
  omega

theorem z_count : 13401 - 7 + 1 = 13395 := by norm_num

theorem nine_owner (u : ℕ) :
    9 * (227283517234 + 21134460321792 * u)
      = 2045551655106 + 190210142896128 * u := by ring

/-- Conditional interface: the packed proof / donor books / clock
identification are explicit hypotheses, not established here. -/
theorem window_interface {PackedProof Conclusion : Prop}
    (h : PackedProof → Conclusion) (hp : PackedProof) : Conclusion :=
  h hp

end SignedCentreWindowCore
