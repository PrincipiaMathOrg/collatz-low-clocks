import Collatz.Community.Ledger.Row314Exact30ThetaPorts
import Collatz.Community.Ledger.Row314BatchFloorDoubling

namespace CollatzConjecture.Row314Exact30Theta2946
open Row314Exact30OriginalClient (source buyer)
open Row314RunOneSourceOriginal (stock)
open Row314Exact30ThetaPorts (lower upper)
open Row314CommonRank (parent Paid Below)
open Row314JacobiTwoPort (Coupon)
open Row314AffineWordReplay (sound)
open private stock_floor from Collatz.Community.Ledger.Row314BatchFloorDoubling
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

abbrev parameter (j : ℕ) := 2946 + 6561*j

abbrev contracted (j : ℕ) := 640542569797327702654402578226 + 1426106925256758076683791106048 * j

theorem contracted_wallet (j : ℕ) : stock (contracted j) = contracted j := by
  apply stock_floor (by dsimp [contracted]; omega)
    (by unfold Row314OwnThreeFourFive.Raised; dsimp [contracted]; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b41472_40420, .b41472_40420Path, Row314JointInterior.b41472_40420[0]'(by decide +kernel),
    List.getElem_mem (by decide +kernel), ?_⟩
  change (640542569797327702654402578226+1426106925256758076683791106048*j) % 38654705664 = 76329142066 % 38654705664
  omega

theorem contracted_coupon {h : ℕ} (j : ℕ) (hit : parent h = source (parameter j)) (left : Bool) :
    Coupon stock h (lower (parameter j)) (upper (parameter j)) (left = true) (false = true) := by
  refine ⟨contracted j, by dsimp [contracted]; omega, by dsimp [contracted]; omega, ?_,
    lower (parameter j), 49146048758094454733+109418989131512359209*j, Or.inl rfl, Or.inr (Or.inr ⟨by decide, by unfold upper parameter; omega⟩), Or.inl ⟨?_, ?_⟩⟩
  · rw [hit, Row314Exact30OriginalClient.stock, contracted_wallet]
    dsimp [source,parameter,contracted]
    omega
  · refine ⟨0,97,?_⟩
    have ident : lower (parameter j) = 202247114230841380+450283905890997363*j := by dsimp [lower,parameter]; omega
    change lower (parameter j) = _
    rw [ident]
    exact (sound 97 640542569797327702654402578226 1426106925256758076683791106048 202247114230841380 450283905890997363 (by decide +kernel) j).symm
  · refine ⟨0,97,?_⟩
    have ident : 9*contracted j-1 = 5764883128175949323889623204033 + 12834962327310822690154119954432*j := by dsimp [contracted]; omega
    rw [ident]
    exact (sound 97 5764883128175949323889623204033 12834962327310822690154119954432 49146048758094454733 109418989131512359209 (by decide +kernel) j).symm

abbrev expanded (j : ℕ) := 1311831182944927135066615617774898 + 2920666982925840541048404185186304 * j

theorem expanded_wallet (j : ℕ) : stock (expanded j) = expanded j := by
  apply stock_floor (by dsimp [expanded]; omega)
    (by unfold Row314OwnThreeFourFive.Raised; dsimp [expanded]; omega)
  apply Or.inl
  apply Or.inr
  apply Or.inl
  refine ⟨Row314JointInterior.b124416_77490, .b124416_77490Path, Row314JointInterior.b124416_77490[1]'(by decide +kernel),
    List.getElem_mem (by decide +kernel), ?_⟩
  change (1311831182944927135066615617774898+2920666982925840541048404185186304*j) % 154618822656 = 405539218738 % 154618822656
  omega

theorem expanded_coupon {h : ℕ} (j : ℕ) (hit : parent h = source (parameter j)) (left : Bool) :
    Coupon stock h (lower (parameter j)) (upper (parameter j)) (left = true) (true = true) := by
  refine ⟨expanded j, by dsimp [expanded]; omega, by dsimp [expanded]; omega, ?_,
    lower (parameter j), 442314438822850092605+984770902183611232881*j, Or.inl rfl, Or.inr (Or.inl ⟨rfl, by unfold upper parameter; omega⟩), Or.inl ⟨?_, ?_⟩⟩
  · rw [hit, Row314Exact30OriginalClient.stock, expanded_wallet]
    dsimp [source,parameter,expanded]
    omega
  · refine ⟨0,108,?_⟩
    have ident : lower (parameter j) = 202247114230841380+450283905890997363*j := by dsimp [lower,parameter]; omega
    change lower (parameter j) = _
    rw [ident]
    exact (sound 108 1311831182944927135066615617774898 2920666982925840541048404185186304 202247114230841380 450283905890997363 (by decide +kernel) j).symm
  · refine ⟨0,108,?_⟩
    have ident : 9*expanded j-1 = 11806480646504344215599540559974081 + 26286002846332564869435637666676736*j := by dsimp [expanded]; omega
    rw [ident]
    exact (sound 108 11806480646504344215599540559974081 26286002846332564869435637666676736 442314438822850092605 984770902183611232881 (by decide +kernel) j).symm

theorem paid {h : ℕ} (j : ℕ) (hit : parent h = source (parameter j)) :
    Paid stock h ∨ Row314PaidCrossed.Crossed stock h := by
  apply Row314Exact30ThetaPorts.funded hit
  intro a b
  cases b
  · exact contracted_coupon j hit a
  · exact expanded_coupon j hit a

/-- Original marked buyer progression, with all funding hypotheses discharged. -/
theorem original (j : ℕ) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Below Row314CriticalOriginal.old P (buyer (1050356718+1162261467*parameter j))) :
    ThreeLowPairRank.Q P (buyer (1050356718+1162261467*parameter j)) := by
  let s := 236904+262144*parameter j
  let ix := 321148848+1162261467*s
  have id : buyer (1050356718+1162261467*parameter j) = 82+576*(14923+16384*ix) := by
    dsimp [ix,s,buyer,parameter]
    omega
  rw [id] at prior ⊢
  apply Row314RunOneSourceOriginalClient.consume ix _ inv prior
  intro h t addr mark
  have eq : t=s := by dsimp [ix] at mark; omega
  apply paid j
  rw [eq] at addr
  dsimp [s] at addr
  unfold source
  omega

#print axioms paid
#print axioms original
end CollatzConjecture.Row314Exact30Theta2946
