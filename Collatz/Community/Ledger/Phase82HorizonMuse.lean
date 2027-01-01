import Collatz.Community.Ledger.Row314SmallerTransfers

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-!
# No phase-82 candidate clocks 1..15 on the h=2 m0 family; L5 even unit exact

Family (source note n-388447d897, @tcejvan19's post-boundary h=2 analysis):
`y(z) = 262304718786913582738 + 3^34 * 2^15 * z` (right arm),
`U(z) = 3 * y(z) + 50` (left arm), `T = shortcutStep`. For every `z : ℕ`:

- (i) `T^5 (U z) = 73773202158819445150 + 153696906544127099904 * z`, even,
  `% 9 = 1`, `% 576 = 478` (`horizon_i`).
- (ii) for `1 <= s <= 15`, `T^s (y z) % 576 != 82` and
  `T^s (U z) % 576 != 82`: no phase-82 candidate clock in 1..15 on either
  arm (`no_phase82`).
- (iii) an *even unit* is a value that is even and `= 1 mod 9`; among clocks
  `1..15` on both arms the only even unit (for all `z`) is `L s = 5`
  (`only_l5`, `l5_even_unit`).

Method: both orbits are affine in `z` with constant parity pattern through
clock 15 (the stride carries `2^15`), so `T^s (y z) = A_s + B_s * z` and
`T^s (U z) = C_s + D_s * z` exactly; proved via the landed
`shortcutIterate_add_pow` with kernel-checked seed orbits and slopes.
Clauses (i)-(iii) then follow by factoring the strides against the moduli
(`Nat.add_mul_mod_self_left`, gcd reduction mod `gcd (B_s) 576`) and kernel
evaluation of the resulting literal residues.

Serves `Row314Ray40ThreeGates.open_steps_iff` toward `noDivergentOrbit`
and `noNontrivialCycle` (exact post-boundary horizon on the obstruction
family template). Neither row-314 callback is discharged; membership/rank
links (Mark/Shield/grade/Live at these clocks, off-row stock price) remain
unproved, as recorded in n-388447d897.
-/

namespace CollatzConjecture.Phase82HorizonMuse

/-- Right arm of the h=2 m0 family. -/
def yOf (z : ℕ) : ℕ := 262304718786913582738 + 546477889934674132992 * z

/-- Left arm: `U(z) = 3 * y(z) + 50`. -/
def uOf (z : ℕ) : ℕ := 3 * yOf z + 50

theorem stride_y : (546477889934674132992 : ℕ) = 3 ^ 34 * 2 ^ 15 := by norm_num

theorem stride_u : (1639433669804022398976 : ℕ) = 3 ^ 35 * 2 ^ 15 := by norm_num

theorem uOf_eq (z : ℕ) :
    uOf z = 786914156360740748264 + 1639433669804022398976 * z := by
  unfold uOf yOf; ring

theorem rOrb1 (z : ℕ) :
    shortcutStep^[1] (yOf z) = 131152359393456791369 + 273238944967337066496 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 1 * (273238944967337066496 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[1] 262304718786913582738 = 131152359393456791369 by decide,
    show shortcutSlope 1 262304718786913582738 = 1 by decide]
  ring

theorem rOrb2 (z : ℕ) :
    shortcutStep^[2] (yOf z) = 196728539090185187054 + 409858417451005599744 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 2 * (136619472483668533248 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[2] 262304718786913582738 = 196728539090185187054 by decide,
    show shortcutSlope 2 262304718786913582738 = 3 by decide]
  ring

theorem rOrb3 (z : ℕ) :
    shortcutStep^[3] (yOf z) = 98364269545092593527 + 204929208725502799872 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 3 * (68309736241834266624 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[3] 262304718786913582738 = 98364269545092593527 by decide,
    show shortcutSlope 3 262304718786913582738 = 3 by decide]
  ring

theorem rOrb4 (z : ℕ) :
    shortcutStep^[4] (yOf z) = 147546404317638890291 + 307393813088254199808 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 4 * (34154868120917133312 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[4] 262304718786913582738 = 147546404317638890291 by decide,
    show shortcutSlope 4 262304718786913582738 = 9 by decide]
  ring

theorem rOrb5 (z : ℕ) :
    shortcutStep^[5] (yOf z) = 221319606476458335437 + 461090719632381299712 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 5 * (17077434060458566656 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[5] 262304718786913582738 = 221319606476458335437 by decide,
    show shortcutSlope 5 262304718786913582738 = 27 by decide]
  ring

theorem rOrb6 (z : ℕ) :
    shortcutStep^[6] (yOf z) = 331979409714687503156 + 691636079448571949568 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 6 * (8538717030229283328 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[6] 262304718786913582738 = 331979409714687503156 by decide,
    show shortcutSlope 6 262304718786913582738 = 81 by decide]
  ring

theorem rOrb7 (z : ℕ) :
    shortcutStep^[7] (yOf z) = 165989704857343751578 + 345818039724285974784 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 7 * (4269358515114641664 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[7] 262304718786913582738 = 165989704857343751578 by decide,
    show shortcutSlope 7 262304718786913582738 = 81 by decide]
  ring

theorem rOrb8 (z : ℕ) :
    shortcutStep^[8] (yOf z) = 82994852428671875789 + 172909019862142987392 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 8 * (2134679257557320832 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[8] 262304718786913582738 = 82994852428671875789 by decide,
    show shortcutSlope 8 262304718786913582738 = 81 by decide]
  ring

theorem rOrb9 (z : ℕ) :
    shortcutStep^[9] (yOf z) = 124492278643007813684 + 259363529793214481088 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 9 * (1067339628778660416 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[9] 262304718786913582738 = 124492278643007813684 by decide,
    show shortcutSlope 9 262304718786913582738 = 243 by decide]
  ring

theorem rOrb10 (z : ℕ) :
    shortcutStep^[10] (yOf z) = 62246139321503906842 + 129681764896607240544 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 10 * (533669814389330208 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[10] 262304718786913582738 = 62246139321503906842 by decide,
    show shortcutSlope 10 262304718786913582738 = 243 by decide]
  ring

theorem rOrb11 (z : ℕ) :
    shortcutStep^[11] (yOf z) = 31123069660751953421 + 64840882448303620272 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 11 * (266834907194665104 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[11] 262304718786913582738 = 31123069660751953421 by decide,
    show shortcutSlope 11 262304718786913582738 = 243 by decide]
  ring

theorem rOrb12 (z : ℕ) :
    shortcutStep^[12] (yOf z) = 46684604491127930132 + 97261323672455430408 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 12 * (133417453597332552 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[12] 262304718786913582738 = 46684604491127930132 by decide,
    show shortcutSlope 12 262304718786913582738 = 729 by decide]
  ring

theorem rOrb13 (z : ℕ) :
    shortcutStep^[13] (yOf z) = 23342302245563965066 + 48630661836227715204 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 13 * (66708726798666276 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[13] 262304718786913582738 = 23342302245563965066 by decide,
    show shortcutSlope 13 262304718786913582738 = 729 by decide]
  ring

theorem rOrb14 (z : ℕ) :
    shortcutStep^[14] (yOf z) = 11671151122781982533 + 24315330918113857602 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 14 * (33354363399333138 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[14] 262304718786913582738 = 11671151122781982533 by decide,
    show shortcutSlope 14 262304718786913582738 = 729 by decide]
  ring

theorem rOrb15 (z : ℕ) :
    shortcutStep^[15] (yOf z) = 17506726684172973800 + 36472996377170786403 * z := by
  have e : yOf z = 262304718786913582738 + 2 ^ 15 * (16677181699666569 * z) := by unfold yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[15] 262304718786913582738 = 17506726684172973800 by decide,
    show shortcutSlope 15 262304718786913582738 = 2187 by decide]
  ring

theorem lOrb1 (z : ℕ) :
    shortcutStep^[1] (uOf z) = 393457078180370374132 + 819716834902011199488 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 1 * (819716834902011199488 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[1] 786914156360740748264 = 393457078180370374132 by decide,
    show shortcutSlope 1 786914156360740748264 = 1 by decide]
  ring

theorem lOrb2 (z : ℕ) :
    shortcutStep^[2] (uOf z) = 196728539090185187066 + 409858417451005599744 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 2 * (409858417451005599744 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[2] 786914156360740748264 = 196728539090185187066 by decide,
    show shortcutSlope 2 786914156360740748264 = 1 by decide]
  ring

theorem lOrb3 (z : ℕ) :
    shortcutStep^[3] (uOf z) = 98364269545092593533 + 204929208725502799872 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 3 * (204929208725502799872 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[3] 786914156360740748264 = 98364269545092593533 by decide,
    show shortcutSlope 3 786914156360740748264 = 1 by decide]
  ring

theorem lOrb4 (z : ℕ) :
    shortcutStep^[4] (uOf z) = 147546404317638890300 + 307393813088254199808 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 4 * (102464604362751399936 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[4] 786914156360740748264 = 147546404317638890300 by decide,
    show shortcutSlope 4 786914156360740748264 = 3 by decide]
  ring

theorem lOrb5 (z : ℕ) :
    shortcutStep^[5] (uOf z) = 73773202158819445150 + 153696906544127099904 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 5 * (51232302181375699968 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[5] 786914156360740748264 = 73773202158819445150 by decide,
    show shortcutSlope 5 786914156360740748264 = 3 by decide]
  ring

theorem lOrb6 (z : ℕ) :
    shortcutStep^[6] (uOf z) = 36886601079409722575 + 76848453272063549952 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 6 * (25616151090687849984 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[6] 786914156360740748264 = 36886601079409722575 by decide,
    show shortcutSlope 6 786914156360740748264 = 3 by decide]
  ring

theorem lOrb7 (z : ℕ) :
    shortcutStep^[7] (uOf z) = 55329901619114583863 + 115272679908095324928 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 7 * (12808075545343924992 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[7] 786914156360740748264 = 55329901619114583863 by decide,
    show shortcutSlope 7 786914156360740748264 = 9 by decide]
  ring

theorem lOrb8 (z : ℕ) :
    shortcutStep^[8] (uOf z) = 82994852428671875795 + 172909019862142987392 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 8 * (6404037772671962496 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[8] 786914156360740748264 = 82994852428671875795 by decide,
    show shortcutSlope 8 786914156360740748264 = 27 by decide]
  ring

theorem lOrb9 (z : ℕ) :
    shortcutStep^[9] (uOf z) = 124492278643007813693 + 259363529793214481088 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 9 * (3202018886335981248 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[9] 786914156360740748264 = 124492278643007813693 by decide,
    show shortcutSlope 9 786914156360740748264 = 81 by decide]
  ring

theorem lOrb10 (z : ℕ) :
    shortcutStep^[10] (uOf z) = 186738417964511720540 + 389045294689821721632 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 10 * (1601009443167990624 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[10] 786914156360740748264 = 186738417964511720540 by decide,
    show shortcutSlope 10 786914156360740748264 = 243 by decide]
  ring

theorem lOrb11 (z : ℕ) :
    shortcutStep^[11] (uOf z) = 93369208982255860270 + 194522647344910860816 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 11 * (800504721583995312 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[11] 786914156360740748264 = 93369208982255860270 by decide,
    show shortcutSlope 11 786914156360740748264 = 243 by decide]
  ring

theorem lOrb12 (z : ℕ) :
    shortcutStep^[12] (uOf z) = 46684604491127930135 + 97261323672455430408 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 12 * (400252360791997656 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[12] 786914156360740748264 = 46684604491127930135 by decide,
    show shortcutSlope 12 786914156360740748264 = 243 by decide]
  ring

theorem lOrb13 (z : ℕ) :
    shortcutStep^[13] (uOf z) = 70026906736691895203 + 145891985508683145612 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 13 * (200126180395998828 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[13] 786914156360740748264 = 70026906736691895203 by decide,
    show shortcutSlope 13 786914156360740748264 = 729 by decide]
  ring

theorem lOrb14 (z : ℕ) :
    shortcutStep^[14] (uOf z) = 105040360105037842805 + 218837978263024718418 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 14 * (100063090197999414 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[14] 786914156360740748264 = 105040360105037842805 by decide,
    show shortcutSlope 14 786914156360740748264 = 2187 by decide]
  ring

theorem lOrb15 (z : ℕ) :
    shortcutStep^[15] (uOf z) = 157560540157556764208 + 328256967394537077627 * z := by
  have e : uOf z = 786914156360740748264 + 2 ^ 15 * (50031545098999707 * z) := by unfold uOf yOf; ring
  rw [e, shortcutIterate_add_pow,
    show shortcutStep^[15] 786914156360740748264 = 157560540157556764208 by decide,
    show shortcutSlope 15 786914156360740748264 = 6561 by decide]
  ring

theorem horizon_i (z : ℕ) :
    shortcutStep^[5] (uOf z) = 73773202158819445150 + 153696906544127099904 * z ∧
      shortcutStep^[5] (uOf z) % 2 = 0 ∧ shortcutStep^[5] (uOf z) % 9 = 1 ∧
      shortcutStep^[5] (uOf z) % 576 = 478 := by
  rw [lOrb5]
  have hB2 : (153696906544127099904 : ℕ) = 2 * 76848453272063549952 := by norm_num
  have hm2 : (73773202158819445150 + 153696906544127099904 * z) % 2 = 0 :=
    calc (73773202158819445150 + 153696906544127099904 * z) % 2 = 73773202158819445150 % 2 := by
          rw [hB2, mul_assoc, Nat.add_mul_mod_self_left]
      _ = 0 := by decide
  have hB9 : (153696906544127099904 : ℕ) = 9 * 17077434060458566656 := by norm_num
  have hm9 : (73773202158819445150 + 153696906544127099904 * z) % 9 = 1 :=
    calc (73773202158819445150 + 153696906544127099904 * z) % 9 = 73773202158819445150 % 9 := by
          rw [hB9, mul_assoc, Nat.add_mul_mod_self_left]
      _ = 1 := by decide
  have hB576 : (153696906544127099904 : ℕ) = 576 * 266834907194665104 := by norm_num
  have hm576 : (73773202158819445150 + 153696906544127099904 * z) % 576 = 478 :=
    calc (73773202158819445150 + 153696906544127099904 * z) % 576 = 73773202158819445150 % 576 := by
          rw [hB576, mul_assoc, Nat.add_mul_mod_self_left]
      _ = 478 := by decide
  exact ⟨rfl, hm2, hm9, hm576⟩

theorem l5_even_unit (z : ℕ) :
    shortcutStep^[5] (uOf z) % 2 = 0 ∧ shortcutStep^[5] (uOf z) % 9 = 1 :=
  ⟨(horizon_i z).2.1, (horizon_i z).2.2.1⟩

theorem rMod1 (z : ℕ) : shortcutStep^[1] (yOf z) % 576 ≠ 82 := by
  rw [rOrb1]
  have hB : (273238944967337066496 : ℕ) = 576 * 474373168346071296 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem rMod2 (z : ℕ) : shortcutStep^[2] (yOf z) % 576 ≠ 82 := by
  rw [rOrb2]
  have hB : (409858417451005599744 : ℕ) = 576 * 711559752519106944 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem rMod3 (z : ℕ) : shortcutStep^[3] (yOf z) % 576 ≠ 82 := by
  rw [rOrb3]
  have hB : (204929208725502799872 : ℕ) = 576 * 355779876259553472 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem rMod4 (z : ℕ) : shortcutStep^[4] (yOf z) % 576 ≠ 82 := by
  rw [rOrb4]
  have hB : (307393813088254199808 : ℕ) = 576 * 533669814389330208 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem rMod5 (z : ℕ) : shortcutStep^[5] (yOf z) % 576 ≠ 82 := by
  rw [rOrb5]
  have hB : (461090719632381299712 : ℕ) = 576 * 800504721583995312 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem rMod6 (z : ℕ) : shortcutStep^[6] (yOf z) % 576 ≠ 82 := by
  rw [rOrb6]
  have hB : (691636079448571949568 : ℕ) = 576 * 1200757082375992968 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem rMod7 (z : ℕ) : shortcutStep^[7] (yOf z) % 576 ≠ 82 := by
  rw [rOrb7]
  have hB : (345818039724285974784 : ℕ) = 576 * 600378541187996484 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem rMod8 (z : ℕ) : shortcutStep^[8] (yOf z) % 576 ≠ 82 := by
  rw [rOrb8]
  have hB : (172909019862142987392 : ℕ) = 576 * 300189270593998242 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem rMod9 (z : ℕ) : shortcutStep^[9] (yOf z) % 576 ≠ 82 := by
  rw [rOrb9]
  have hB : (259363529793214481088 : ℕ) = 576 * 450283905890997363 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem rMod10 (z : ℕ) : shortcutStep^[10] (yOf z) % 576 ≠ 82 := by
  rw [rOrb10]
  intro h
  have hB : (129681764896607240544 : ℕ) = 288 * 450283905890997363 := by norm_num
  have key : (62246139321503906842 + 129681764896607240544 * z) % 576 % 288 = 62246139321503906842 % 288 := by
    rw [Nat.mod_mod_of_dvd _ (show 288 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem rMod11 (z : ℕ) : shortcutStep^[11] (yOf z) % 576 ≠ 82 := by
  rw [rOrb11]
  intro h
  have hB : (64840882448303620272 : ℕ) = 144 * 450283905890997363 := by norm_num
  have key : (31123069660751953421 + 64840882448303620272 * z) % 576 % 144 = 31123069660751953421 % 144 := by
    rw [Nat.mod_mod_of_dvd _ (show 144 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem rMod12 (z : ℕ) : shortcutStep^[12] (yOf z) % 576 ≠ 82 := by
  rw [rOrb12]
  intro h
  have hB : (97261323672455430408 : ℕ) = 72 * 1350851717672992089 := by norm_num
  have key : (46684604491127930132 + 97261323672455430408 * z) % 576 % 72 = 46684604491127930132 % 72 := by
    rw [Nat.mod_mod_of_dvd _ (show 72 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem rMod13 (z : ℕ) : shortcutStep^[13] (yOf z) % 576 ≠ 82 := by
  rw [rOrb13]
  intro h
  have hB : (48630661836227715204 : ℕ) = 36 * 1350851717672992089 := by norm_num
  have key : (23342302245563965066 + 48630661836227715204 * z) % 576 % 36 = 23342302245563965066 % 36 := by
    rw [Nat.mod_mod_of_dvd _ (show 36 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem rMod14 (z : ℕ) : shortcutStep^[14] (yOf z) % 576 ≠ 82 := by
  rw [rOrb14]
  intro h
  have hB : (24315330918113857602 : ℕ) = 18 * 1350851717672992089 := by norm_num
  have key : (11671151122781982533 + 24315330918113857602 * z) % 576 % 18 = 11671151122781982533 % 18 := by
    rw [Nat.mod_mod_of_dvd _ (show 18 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem rMod15 (z : ℕ) : shortcutStep^[15] (yOf z) % 576 ≠ 82 := by
  rw [rOrb15]
  intro h
  have hB : (36472996377170786403 : ℕ) = 9 * 4052555153018976267 := by norm_num
  have key : (17506726684172973800 + 36472996377170786403 * z) % 576 % 9 = 17506726684172973800 % 9 := by
    rw [Nat.mod_mod_of_dvd _ (show 9 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem lMod1 (z : ℕ) : shortcutStep^[1] (uOf z) % 576 ≠ 82 := by
  rw [lOrb1]
  have hB : (819716834902011199488 : ℕ) = 576 * 1423119505038213888 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem lMod2 (z : ℕ) : shortcutStep^[2] (uOf z) % 576 ≠ 82 := by
  rw [lOrb2]
  have hB : (409858417451005599744 : ℕ) = 576 * 711559752519106944 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem lMod3 (z : ℕ) : shortcutStep^[3] (uOf z) % 576 ≠ 82 := by
  rw [lOrb3]
  have hB : (204929208725502799872 : ℕ) = 576 * 355779876259553472 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem lMod4 (z : ℕ) : shortcutStep^[4] (uOf z) % 576 ≠ 82 := by
  rw [lOrb4]
  have hB : (307393813088254199808 : ℕ) = 576 * 533669814389330208 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem lMod5 (z : ℕ) : shortcutStep^[5] (uOf z) % 576 ≠ 82 := by
  rw [lOrb5]
  have hB : (153696906544127099904 : ℕ) = 576 * 266834907194665104 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem lMod6 (z : ℕ) : shortcutStep^[6] (uOf z) % 576 ≠ 82 := by
  rw [lOrb6]
  have hB : (76848453272063549952 : ℕ) = 576 * 133417453597332552 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem lMod7 (z : ℕ) : shortcutStep^[7] (uOf z) % 576 ≠ 82 := by
  rw [lOrb7]
  have hB : (115272679908095324928 : ℕ) = 576 * 200126180395998828 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem lMod8 (z : ℕ) : shortcutStep^[8] (uOf z) % 576 ≠ 82 := by
  rw [lOrb8]
  have hB : (172909019862142987392 : ℕ) = 576 * 300189270593998242 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem lMod9 (z : ℕ) : shortcutStep^[9] (uOf z) % 576 ≠ 82 := by
  rw [lOrb9]
  have hB : (259363529793214481088 : ℕ) = 576 * 450283905890997363 := by norm_num
  rw [hB, mul_assoc, Nat.add_mul_mod_self_left]
  decide

theorem lMod10 (z : ℕ) : shortcutStep^[10] (uOf z) % 576 ≠ 82 := by
  rw [lOrb10]
  intro h
  have hB : (389045294689821721632 : ℕ) = 288 * 1350851717672992089 := by norm_num
  have key : (186738417964511720540 + 389045294689821721632 * z) % 576 % 288 = 186738417964511720540 % 288 := by
    rw [Nat.mod_mod_of_dvd _ (show 288 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem lMod11 (z : ℕ) : shortcutStep^[11] (uOf z) % 576 ≠ 82 := by
  rw [lOrb11]
  intro h
  have hB : (194522647344910860816 : ℕ) = 144 * 1350851717672992089 := by norm_num
  have key : (93369208982255860270 + 194522647344910860816 * z) % 576 % 144 = 93369208982255860270 % 144 := by
    rw [Nat.mod_mod_of_dvd _ (show 144 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem lMod12 (z : ℕ) : shortcutStep^[12] (uOf z) % 576 ≠ 82 := by
  rw [lOrb12]
  intro h
  have hB : (97261323672455430408 : ℕ) = 72 * 1350851717672992089 := by norm_num
  have key : (46684604491127930135 + 97261323672455430408 * z) % 576 % 72 = 46684604491127930135 % 72 := by
    rw [Nat.mod_mod_of_dvd _ (show 72 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem lMod13 (z : ℕ) : shortcutStep^[13] (uOf z) % 576 ≠ 82 := by
  rw [lOrb13]
  intro h
  have hB : (145891985508683145612 : ℕ) = 36 * 4052555153018976267 := by norm_num
  have key : (70026906736691895203 + 145891985508683145612 * z) % 576 % 36 = 70026906736691895203 % 36 := by
    rw [Nat.mod_mod_of_dvd _ (show 36 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem lMod14 (z : ℕ) : shortcutStep^[14] (uOf z) % 576 ≠ 82 := by
  rw [lOrb14]
  intro h
  have hB : (218837978263024718418 : ℕ) = 18 * 12157665459056928801 := by norm_num
  have key : (105040360105037842805 + 218837978263024718418 * z) % 576 % 18 = 105040360105037842805 % 18 := by
    rw [Nat.mod_mod_of_dvd _ (show 18 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem lMod15 (z : ℕ) : shortcutStep^[15] (uOf z) % 576 ≠ 82 := by
  rw [lOrb15]
  intro h
  have hB : (328256967394537077627 : ℕ) = 9 * 36472996377170786403 := by norm_num
  have key : (157560540157556764208 + 328256967394537077627 * z) % 576 % 9 = 157560540157556764208 % 9 := by
    rw [Nat.mod_mod_of_dvd _ (show 9 ∣ 576 by decide), hB, mul_assoc,
      Nat.add_mul_mod_self_left]
  rw [h] at key
  exact absurd key (by decide)

theorem no_phase82 (z : ℕ) (s : ℕ) (h1 : 1 ≤ s) (h15 : s ≤ 15) :
    shortcutStep^[s] (yOf z) % 576 ≠ 82 ∧ shortcutStep^[s] (uOf z) % 576 ≠ 82 := by
  interval_cases s <;> [exact ⟨rMod1 z, lMod1 z⟩; exact ⟨rMod2 z, lMod2 z⟩; exact ⟨rMod3 z, lMod3 z⟩; exact ⟨rMod4 z, lMod4 z⟩; exact ⟨rMod5 z, lMod5 z⟩; exact ⟨rMod6 z, lMod6 z⟩; exact ⟨rMod7 z, lMod7 z⟩; exact ⟨rMod8 z, lMod8 z⟩; exact ⟨rMod9 z, lMod9 z⟩; exact ⟨rMod10 z, lMod10 z⟩; exact ⟨rMod11 z, lMod11 z⟩; exact ⟨rMod12 z, lMod12 z⟩; exact ⟨rMod13 z, lMod13 z⟩; exact ⟨rMod14 z, lMod14 z⟩; exact ⟨rMod15 z, lMod15 z⟩]

theorem only_l5 (z : ℕ) (s : ℕ) (h1 : 1 ≤ s) (h15 : s ≤ 15) :
    (shortcutStep^[s] (yOf z) % 2 = 0 ∧ shortcutStep^[s] (yOf z) % 9 = 1 → False) ∧
      (shortcutStep^[s] (uOf z) % 2 = 0 ∧ shortcutStep^[s] (uOf z) % 9 = 1 → s = 5) := by
  interval_cases s <;> [exact ⟨fun h => by rw [rOrb1] at h; rw [show (273238944967337066496 : ℕ) = 2 * 136619472483668533248 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide), fun h => by rw [lOrb1] at h; rw [show (819716834902011199488 : ℕ) = 9 * 91079648322445688832 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide)⟩; exact ⟨fun h => by rw [rOrb2] at h; rw [show (409858417451005599744 : ℕ) = 9 * 45539824161222844416 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide), fun h => by rw [lOrb2] at h; rw [show (409858417451005599744 : ℕ) = 9 * 45539824161222844416 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide)⟩; exact ⟨fun h => by rw [rOrb3] at h; rw [show (204929208725502799872 : ℕ) = 2 * 102464604362751399936 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide), fun h => by rw [lOrb3] at h; rw [show (204929208725502799872 : ℕ) = 2 * 102464604362751399936 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide)⟩; exact ⟨fun h => by rw [rOrb4] at h; rw [show (307393813088254199808 : ℕ) = 2 * 153696906544127099904 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide), fun h => by rw [lOrb4] at h; rw [show (307393813088254199808 : ℕ) = 9 * 34154868120917133312 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide)⟩; exact ⟨fun h => by rw [rOrb5] at h; rw [show (461090719632381299712 : ℕ) = 9 * 51232302181375699968 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide), fun _ => rfl⟩; exact ⟨fun h => by rw [rOrb6] at h; rw [show (691636079448571949568 : ℕ) = 9 * 76848453272063549952 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide), fun h => by rw [lOrb6] at h; rw [show (76848453272063549952 : ℕ) = 2 * 38424226636031774976 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide)⟩; exact ⟨fun h => by rw [rOrb7] at h; rw [show (345818039724285974784 : ℕ) = 9 * 38424226636031774976 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide), fun h => by rw [lOrb7] at h; rw [show (115272679908095324928 : ℕ) = 2 * 57636339954047662464 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide)⟩; exact ⟨fun h => by rw [rOrb8] at h; rw [show (172909019862142987392 : ℕ) = 2 * 86454509931071493696 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide), fun h => by rw [lOrb8] at h; rw [show (172909019862142987392 : ℕ) = 2 * 86454509931071493696 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide)⟩; exact ⟨fun h => by rw [rOrb9] at h; rw [show (259363529793214481088 : ℕ) = 9 * 28818169977023831232 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide), fun h => by rw [lOrb9] at h; rw [show (259363529793214481088 : ℕ) = 2 * 129681764896607240544 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide)⟩; exact ⟨fun h => by rw [rOrb10] at h; rw [show (129681764896607240544 : ℕ) = 9 * 14409084988511915616 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide), fun h => by rw [lOrb10] at h; rw [show (389045294689821721632 : ℕ) = 9 * 43227254965535746848 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide)⟩; exact ⟨fun h => by rw [rOrb11] at h; rw [show (64840882448303620272 : ℕ) = 2 * 32420441224151810136 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide), fun h => by rw [lOrb11] at h; rw [show (194522647344910860816 : ℕ) = 9 * 21613627482767873424 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide)⟩; exact ⟨fun h => by rw [rOrb12] at h; rw [show (97261323672455430408 : ℕ) = 9 * 10806813741383936712 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide), fun h => by rw [lOrb12] at h; rw [show (97261323672455430408 : ℕ) = 2 * 48630661836227715204 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide)⟩; exact ⟨fun h => by rw [rOrb13] at h; rw [show (48630661836227715204 : ℕ) = 9 * 5403406870691968356 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide), fun h => by rw [lOrb13] at h; rw [show (145891985508683145612 : ℕ) = 2 * 72945992754341572806 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide)⟩; exact ⟨fun h => by rw [rOrb14] at h; rw [show (24315330918113857602 : ℕ) = 2 * 12157665459056928801 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide), fun h => by rw [lOrb14] at h; rw [show (218837978263024718418 : ℕ) = 2 * 109418989131512359209 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.1 (by decide)⟩; exact ⟨fun h => by rw [rOrb15] at h; rw [show (36472996377170786403 : ℕ) = 9 * 4052555153018976267 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide), fun h => by rw [lOrb15] at h; rw [show (328256967394537077627 : ℕ) = 9 * 36472996377170786403 by norm_num, mul_assoc, Nat.add_mul_mod_self_left] at h; exact absurd h.2 (by decide)⟩]

#print axioms horizon_i
#print axioms no_phase82
#print axioms only_l5
#print axioms l5_even_unit

end CollatzConjecture.Phase82HorizonMuse
