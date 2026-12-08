import Collatz.Ledger.TriplingAffineCofactorCharts

namespace CollatzConjecture

private def offsetClockFamily : TriplingAffineCofactorFamily :=
  ⟨6561, 2645, 2 ^ 27, 3, 5, 9, 2⟩

private def offsetClockCharts : List TriplingAffineCofactorChart := [
  ⟨2, 0, [⟨10587, 4, 2, 1, true, 2, 4, true⟩, ⟨5295, 3, 2, 1, true, 3, 2, true⟩, ⟨42363, 6, 2, 4, true, 0, 3, true⟩, ⟨21222, 5, 2, 4, true, 6, 5, true⟩, ⟨84645, 7, 2, 4, false, 5, 7, true⟩, ⟨338589, 9, 2, 2, false, 3, 5, true⟩, ⟨677169, 10, 2, 2, false, 2, 3, true⟩], (10, 2)⟩,
  ⟨3, 6, [⟨42013, 3, 2, 0, true, 3, 3, true⟩, ⟨84027, 4, 2, 1, true, 3, 4, true⟩, ⟨672219, 7, 2, 4, true, 0, 3, true⟩, ⟨336150, 6, 2, 4, true, 5, 4, true⟩, ⟨336321, 6, 2, 2, true, 6, 6, true⟩, ⟨168165, 5, 2, 2, true, 3, 2, true⟩, ⟨336339, 6, 2, 3, true, 3, 4, true⟩, ⟨168183, 5, 2, 3, true, 3, 2, true⟩, ⟨1344357, 8, 2, 4, false, 5, 8, true⟩, ⟨5377437, 10, 2, 2, false, 3, 5, true⟩, ⟨10754865, 11, 2, 2, false, 2, 3, true⟩], (11, 3)⟩,
  ⟨3, 2, [⟨15769, 3, 2, 0, true, 3, 3, true⟩, ⟨10513, 4, 1, 0, true, 2, 3, true⟩, ⟨28035, 7, 0, 2, true, 0, 3, true⟩, ⟨14351904, 16, 0, 4, false, 0, 9, true⟩, ⟨1793964, 13, 0, 1, false, 14, 11, true⟩, ⟨1513657, 8, 3, 0, false, 5, 0, true⟩], (8, 3)⟩,
  ⟨3, 5, [⟨9075654, 11, 2, 2, true, 3, 11, true⟩, ⟨2268918, 9, 2, 3, true, 2, 0, true⟩, ⟨567243, 7, 2, 4, true, 3, 1, true⟩, ⟨283662, 6, 2, 4, true, 4, 3, true⟩, ⟨1134405, 8, 2, 4, false, 6, 8, true⟩, ⟨13294, 0, 3, 0, false, 8, 0, true⟩], (0, 3)⟩,
  ⟨3, 1, [⟨73659, 6, 2, 1, false, 3, 6, true⟩, ⟨147315, 7, 2, 1, false, 4, 5, true⟩, ⟨73657, 6, 2, 0, false, 3, 2, true⟩, ⟨1178397, 10, 2, 2, false, 6, 10, true⟩, ⟨2356785, 11, 2, 2, false, 2, 3, true⟩], (11, 3)⟩,
  ⟨3, 7, [⟨388587, 6, 2, 1, false, 2, 5, true⟩, ⟨3108537, 9, 2, 4, true, 6, 9, true⟩, ⟨6217245, 10, 2, 2, false, 4, 5, true⟩, ⟨12434481, 11, 2, 2, false, 2, 3, true⟩], (10, 2)⟩,
  ⟨4, 3, [⟨89319, 6, 2, 1, true, 3, 5, true⟩, ⟨1428921, 10, 2, 4, true, 6, 10, true⟩, ⟨714504, 9, 2, 1, false, 4, 3, true⟩, ⟨75358, 1, 5, 0, true, 8, 0, true⟩], (1, 4)⟩,
  ⟨5, 27, [⟨2876691, 9, 2, 1, false, 5, 9, true⟩, ⟨1438345, 8, 2, 0, false, 3, 2, true⟩, ⟨5753358, 10, 2, 2, false, 7, 9, true⟩, ⟨404533, 3, 4, 0, false, 7, 0, true⟩], (2, 4)⟩,
  ⟨6, 43, [⟨4556307, 10, 2, 1, false, 5, 9, true⟩, ⟨2278153, 9, 2, 0, false, 3, 2, true⟩, ⟨320365, 3, 4, 0, false, 9, 3, true⟩, ⟨640729, 4, 4, 0, false, 2, 3, true⟩], (4, 6)⟩
]

private theorem offsetClockCharts_checked : offsetClockCharts.all (·.checked offsetClockFamily) = true := by
  decide

private theorem offsetClockCharts_find : ∀ i : Fin 64, (2645 + 6561 * i.val) % 64 ≠ 0 →
    (offsetClockCharts.any fun r => decide (r.index = i.val % 2 ^ r.precision ∧ 2 ^ r.precision ∣ 64)) = true := by
  decide

/-- Exact affine comparisons for every clock-85 cofactor with fewer than six
binary factors. The stronger ternary modulus is forced by the late profiles. -/
theorem triplingLateClockOffsetCharts_cofactor {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    {b w : ℕ} (hr : w % 6561 = 2645) (h64 : w % 64 ≠ 0)
    (hprice : 2 ^ 27 * w ≤ b) (hbelow : TriplingAgreementBelowWith W P b) :
    P (3 * w + 5) ↔ P (9 * w + 2) := by
  let n := w / 6561
  let i : Fin 64 := ⟨n % 64, Nat.mod_lt _ (by decide)⟩
  have hw : w = 2645 + 6561 * n := by dsimp only [n]; have := Nat.mod_add_div w 6561; omega
  have hmod64 : (2645 + 6561 * i.val) % 64 = w % 64 := by
    have hs := Nat.mod_add_div n 64
    change (2645 + 6561 * (n % 64)) % 64 = w % 64
    omega
  obtain ⟨r, hmem, hfind⟩ := List.any_eq_true.mp (offsetClockCharts_find i (by rwa [hmod64]))
  obtain ⟨hidx, hdvd⟩ := of_decide_eq_true hfind
  have hidx' : r.index = n % 2 ^ r.precision := by
    rw [hidx]
    exact Nat.mod_mod_of_dvd n hdvd
  exact triplingAgreement_of_affineCofactorChart hp hW ((List.all_eq_true.mp offsetClockCharts_checked) _ hmem)
    hr hidx' hprice hbelow

#print axioms triplingLateClockOffsetCharts_cofactor

end CollatzConjecture
