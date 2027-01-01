import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314B17SignedCentres
open Row314DirectAffineCoupons
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem price118 (n : ℕ) : stock (2101782525986482381421779863066233570124106751691058 + 2696881568211015200531543302720743625864473772818432 * n) = 2101782525986482381421779863066233570124106751691058 + 2696881568211015200531543302720743625864473772818432 * n := by
  have addr : 2101782525986482381421779863066233570124106751691058 + 2696881568211015200531543302720743625864473772818432 * n = 454445362 + 603979776 * (3479888912681874933212631051848718805651046 + 4465185218736554517566401598719662470725632*n) := by omega
  rw [addr]
  exact Row314Shared54Coupons.wallet0 _

theorem price128 (n : ℕ) : stock (2634536396363405120451083314 + 28201821519970069387545673728*n) = 2634536396363405120451083314 + 28201821519970069387545673728*n := by
  apply Row314Shared54Coupons.priced (by omega) (by unfold Row314OwnThreeFourFive.Raised; omega)
  apply Or.inl
  apply Or.inl
  refine ⟨⟨546706,419904⟩, Row314JointCheap.book729_220, .of729_220,
    Row314JointCheap.book729_220[0]'(by decide +kernel), List.getElem_mem (by decide +kernel),
    279165521872139519632+2988372539940947361792*n, ?_, ?_⟩
  · refine ⟨Row314FootRank.b729_659, .of729_659, Row314FootRank.b729_659[0]'(by decide +kernel),
      List.getElem_mem (by decide +kernel), ?_⟩
    change (546706+419904*(279165521872139519632+2988372539940947361792*n)) % 905969664 = 1725201298 % 905969664
    omega
  · change 2634536396363405120451083314+28201821519970069387545673728*n = 12287026+9437184*(279165521872139519632+2988372539940947361792*n)
    omega

abbrev source118 : Form := (253970349011247477225236278220059428972550450, 325879554450609732426911228763223042113404928)
abbrev donor118 : Form := (2101782525986482381421779863066233570124106751691058, 2696881568211015200531543302720743625864473772818432)

theorem bought118 (k : ℕ) : Bought (val source118 k) := by
  apply grant (s := source118) (d := donor118) (hs := 113) (hd := 155) (fee := 1) (cross := true)
  · intro n
    simp only [val, donor118, Nat.one_mul, price118, Nat.le_refl]
  · decide +kernel

theorem issuer118 {h : ℕ} (k : ℕ)
    (address : Row314CommonRank.parent h = val source118 k)
    (middle : stock (val source118 k) = 2^65 * val source118 k) :
    Row314CommonRank.Paid stock h ∨ Row314PaidCrossed.Crossed stock h :=
  funded address middle (bought118 k)

abbrev source128 : Form := (6601223327370879405021490, 70663864180791861451948032)
abbrev donor128 : Form := (2634536396363405120451083314, 28201821519970069387545673728)

theorem bought128 (k : ℕ) : Bought (val source128 k) := by
  apply grant (s := source128) (d := donor128) (hs := 51) (hd := 85) (fee := 1) (cross := true)
  · intro n
    simp only [val, donor128, Nat.one_mul, price128, Nat.le_refl]
  · decide +kernel

theorem issuer128 {h : ℕ} (k : ℕ)
    (address : Row314CommonRank.parent h = val source128 k)
    (middle : stock (val source128 k) = 2^65 * val source128 k) :
    Row314CommonRank.Paid stock h ∨ Row314PaidCrossed.Crossed stock h :=
  funded address middle (bought128 k)

#print axioms issuer118
#print axioms issuer128
end CollatzConjecture.Row314B17SignedCentres
