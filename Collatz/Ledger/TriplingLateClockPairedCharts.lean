import Collatz.Ledger.TriplingAffineCofactorCharts

namespace CollatzConjecture

private def pairedClockFamily : TriplingAffineCofactorFamily :=
  ⟨6561, 2009, 2 ^ 26, 3, 11, 9, 8⟩

private def pairedClockCharts : List TriplingAffineCofactorChart := [
  ⟨2, 1, [⟨975492, 12, 0, 2, true, 2, 12, true⟩, ⟨60985, 8, 0, 0, true, 12, 8, true⟩, ⟨1951560, 13, 0, 3, true, 7, 12, true⟩, ⟨3810, 4, 0, 1, false, 11, 2, true⟩, ⟨60949, 8, 0, 0, false, 4, 8, true⟩, ⟨121897, 9, 0, 0, false, 2, 3, true⟩], (9, 2)⟩,
  ⟨3, 3, [⟨2468484, 13, 0, 2, true, 3, 13, true⟩, ⟨77121, 8, 0, 2, true, 13, 8, true⟩, ⟨4936329, 14, 0, 3, false, 5, 11, true⟩, ⟨617041, 11, 0, 0, false, 3, 0, true⟩, ⟨925561, 10, 1, 0, false, 3, 2, true⟩], (10, 3)⟩,
  ⟨4, 15, [⟨267805, 7, 1, 0, false, 4, 7, true⟩, ⟨535609, 8, 1, 0, false, 2, 3, true⟩, ⟨22852233, 15, 0, 3, false, 8, 15, true⟩, ⟨2856529, 12, 0, 0, false, 3, 0, true⟩, ⟨4284793, 11, 1, 0, false, 3, 2, true⟩], (11, 4)⟩,
  ⟨5, 23, [⟨101944, 6, 1, 0, true, 5, 6, true⟩, ⟨543681, 10, 0, 2, true, 3, 7, true⟩, ⟨34796169, 16, 0, 3, false, 5, 11, true⟩, ⟨4349521, 13, 0, 0, false, 3, 0, true⟩, ⟨6524281, 12, 1, 0, false, 3, 2, true⟩], (12, 5)⟩,
  ⟨6, 39, [⟨171928, 7, 1, 0, true, 6, 7, true⟩, ⟨916929, 11, 0, 2, true, 3, 7, true⟩, ⟨1833877, 12, 0, 0, false, 5, 6, true⟩, ⟨217594, 1, 5, 0, true, 11, 0, true⟩], (1, 6)⟩,
  ⟨7, 7, [⟨31960, 8, 1, 0, true, 7, 8, true⟩, ⟨170433, 12, 0, 2, true, 3, 7, true⟩, ⟨85222, 11, 0, 0, false, 6, 5, true⟩, ⟨26965, 3, 4, 0, false, 8, 0, true⟩], (3, 7)⟩
]

private theorem pairedClockCharts_checked : pairedClockCharts.all (·.checked pairedClockFamily) = true := by
  decide

private theorem pairedClockCharts_find : ∀ i : Fin 128, (2009 + 6561 * i.val) % 2 = 0 → (2009 + 6561 * i.val) % 128 ≠ 0 →
    (pairedClockCharts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 128)) = true := by
  decide

/-- Exact affine comparisons at clock 84 for binary valuations one through six. The stronger ternary modulus is forced by the late profiles. -/
theorem triplingLateClockPairedCharts_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hr : w % 6561 = 2009) (he : w % 2 = 0) (h128 : w % 128 ≠ 0)
    (hprice : 2 ^ 26 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 * w + 11) ↔ P (9 * w + 8) := by
  let n := w / 6561
  let i : Fin 128 := ⟨n % 128, Nat.mod_lt _ (by decide)⟩
  have hw : w = 2009 + 6561 * n := by dsimp only [n]; have := Nat.mod_add_div w 6561; omega
  have hmod128 : (2009 + 6561 * i.val) % 128 = w % 128 := by
    have hs := Nat.mod_add_div n 128
    change (2009 + 6561 * (n % 128)) % 128 = w % 128
    omega
  have hmod2 : (2009 + 6561 * i.val) % 2 = w % 2 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 128), hmod128,
      Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 128)]
  obtain ⟨r, hmem, hfind⟩ := List.any_eq_true.mp (pairedClockCharts_find i (by rwa [hmod2]) (by rwa [hmod128]))
  obtain ⟨hidx, hdvd⟩ := of_decide_eq_true hfind
  have hidx' : r.index = n % 2 ^ r.precision := by
    rw [hidx]
    exact Nat.mod_mod_of_dvd n hdvd
  exact triplingAgreement_of_affineCofactorChart hp hW ((List.all_eq_true.mp pairedClockCharts_checked) _ hmem)
    hr hidx' hprice hbelow

#print axioms triplingLateClockPairedCharts_cofactor

end CollatzConjecture
