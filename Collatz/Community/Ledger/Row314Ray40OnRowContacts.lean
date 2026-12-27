namespace Row314Ray40OnRowContacts

/-- Ray40 whole-t on-row contacts from n-4b48774ad4 (think-225bcaf45589,
    building on tcejvan19's two-arm join audit). Standalone: catalogue
    notions (Foot/Shield/old weight) enter only as explicit hypotheses
    in `e_gate`/`price_of_shield_rates`. Shield price is the first
    failing dependency; no payment or callback discharge is claimed. -/

def T (n : Nat) : Nat := if n % 2 = 1 then (3 * n + 1) / 2 else n / 2

def iter : Nat -> Nat -> Nat
  | 0, n => n
  | m + 1, n => iter m (T n)

def B (t : Nat) : Nat := 27023769890578 + 21134460321792 * t
def D (t : Nat) : Nat := 901809459730 + 705277476864 * t
def E (t : Nat) : Nat := 6005282197906 + 4696546738176 * t

theorem contact_D_lhs (t : Nat) : iter 14 (901809459730 + 705277476864 * t) = 40125677255 + 31381059609 * t := by
  have s0 : T (901809459730 + 705277476864 * t) = 450904729865 + 352638738432 * t := by unfold T; split <;> omega
  have s1 : T (450904729865 + 352638738432 * t) = 676357094798 + 528958107648 * t := by unfold T; split <;> omega
  have s2 : T (676357094798 + 528958107648 * t) = 338178547399 + 264479053824 * t := by unfold T; split <;> omega
  have s3 : T (338178547399 + 264479053824 * t) = 507267821099 + 396718580736 * t := by unfold T; split <;> omega
  have s4 : T (507267821099 + 396718580736 * t) = 760901731649 + 595077871104 * t := by unfold T; split <;> omega
  have s5 : T (760901731649 + 595077871104 * t) = 1141352597474 + 892616806656 * t := by unfold T; split <;> omega
  have s6 : T (1141352597474 + 892616806656 * t) = 570676298737 + 446308403328 * t := by unfold T; split <;> omega
  have s7 : T (570676298737 + 446308403328 * t) = 856014448106 + 669462604992 * t := by unfold T; split <;> omega
  have s8 : T (856014448106 + 669462604992 * t) = 428007224053 + 334731302496 * t := by unfold T; split <;> omega
  have s9 : T (428007224053 + 334731302496 * t) = 642010836080 + 502096953744 * t := by unfold T; split <;> omega
  have s10 : T (642010836080 + 502096953744 * t) = 321005418040 + 251048476872 * t := by unfold T; split <;> omega
  have s11 : T (321005418040 + 251048476872 * t) = 160502709020 + 125524238436 * t := by unfold T; split <;> omega
  have s12 : T (160502709020 + 125524238436 * t) = 80251354510 + 62762119218 * t := by unfold T; split <;> omega
  have s13 : T (80251354510 + 62762119218 * t) = 40125677255 + 31381059609 * t := by unfold T; split <;> omega
  rw [show iter 14 (901809459730 + 705277476864 * t) = iter 13 (T (901809459730 + 705277476864 * t)) from rfl, s0]
  rw [show iter 13 (450904729865 + 352638738432 * t) = iter 12 (T (450904729865 + 352638738432 * t)) from rfl, s1]
  rw [show iter 12 (676357094798 + 528958107648 * t) = iter 11 (T (676357094798 + 528958107648 * t)) from rfl, s2]
  rw [show iter 11 (338178547399 + 264479053824 * t) = iter 10 (T (338178547399 + 264479053824 * t)) from rfl, s3]
  rw [show iter 10 (507267821099 + 396718580736 * t) = iter 9 (T (507267821099 + 396718580736 * t)) from rfl, s4]
  rw [show iter 9 (760901731649 + 595077871104 * t) = iter 8 (T (760901731649 + 595077871104 * t)) from rfl, s5]
  rw [show iter 8 (1141352597474 + 892616806656 * t) = iter 7 (T (1141352597474 + 892616806656 * t)) from rfl, s6]
  rw [show iter 7 (570676298737 + 446308403328 * t) = iter 6 (T (570676298737 + 446308403328 * t)) from rfl, s7]
  rw [show iter 6 (856014448106 + 669462604992 * t) = iter 5 (T (856014448106 + 669462604992 * t)) from rfl, s8]
  rw [show iter 5 (428007224053 + 334731302496 * t) = iter 4 (T (428007224053 + 334731302496 * t)) from rfl, s9]
  rw [show iter 4 (642010836080 + 502096953744 * t) = iter 3 (T (642010836080 + 502096953744 * t)) from rfl, s10]
  rw [show iter 3 (321005418040 + 251048476872 * t) = iter 2 (T (321005418040 + 251048476872 * t)) from rfl, s11]
  rw [show iter 2 (160502709020 + 125524238436 * t) = iter 1 (T (160502709020 + 125524238436 * t)) from rfl, s12]
  rw [show iter 1 (80251354510 + 62762119218 * t) = iter 0 (T (80251354510 + 62762119218 * t)) from rfl, s13]
  rfl

theorem contact_B_rhs (t : Nat) : iter 30 (27023769890578 + 21134460321792 * t) = 40125677255 + 31381059609 * t := by
  have s0 : T (27023769890578 + 21134460321792 * t) = 13511884945289 + 10567230160896 * t := by unfold T; split <;> omega
  have s1 : T (13511884945289 + 10567230160896 * t) = 20267827417934 + 15850845241344 * t := by unfold T; split <;> omega
  have s2 : T (20267827417934 + 15850845241344 * t) = 10133913708967 + 7925422620672 * t := by unfold T; split <;> omega
  have s3 : T (10133913708967 + 7925422620672 * t) = 15200870563451 + 11888133931008 * t := by unfold T; split <;> omega
  have s4 : T (15200870563451 + 11888133931008 * t) = 22801305845177 + 17832200896512 * t := by unfold T; split <;> omega
  have s5 : T (22801305845177 + 17832200896512 * t) = 34201958767766 + 26748301344768 * t := by unfold T; split <;> omega
  have s6 : T (34201958767766 + 26748301344768 * t) = 17100979383883 + 13374150672384 * t := by unfold T; split <;> omega
  have s7 : T (17100979383883 + 13374150672384 * t) = 25651469075825 + 20061226008576 * t := by unfold T; split <;> omega
  have s8 : T (25651469075825 + 20061226008576 * t) = 38477203613738 + 30091839012864 * t := by unfold T; split <;> omega
  have s9 : T (38477203613738 + 30091839012864 * t) = 19238601806869 + 15045919506432 * t := by unfold T; split <;> omega
  have s10 : T (19238601806869 + 15045919506432 * t) = 28857902710304 + 22568879259648 * t := by unfold T; split <;> omega
  have s11 : T (28857902710304 + 22568879259648 * t) = 14428951355152 + 11284439629824 * t := by unfold T; split <;> omega
  have s12 : T (14428951355152 + 11284439629824 * t) = 7214475677576 + 5642219814912 * t := by unfold T; split <;> omega
  have s13 : T (7214475677576 + 5642219814912 * t) = 3607237838788 + 2821109907456 * t := by unfold T; split <;> omega
  have s14 : T (3607237838788 + 2821109907456 * t) = 1803618919394 + 1410554953728 * t := by unfold T; split <;> omega
  have s15 : T (1803618919394 + 1410554953728 * t) = 901809459697 + 705277476864 * t := by unfold T; split <;> omega
  have s16 : T (901809459697 + 705277476864 * t) = 1352714189546 + 1057916215296 * t := by unfold T; split <;> omega
  have s17 : T (1352714189546 + 1057916215296 * t) = 676357094773 + 528958107648 * t := by unfold T; split <;> omega
  have s18 : T (676357094773 + 528958107648 * t) = 1014535642160 + 793437161472 * t := by unfold T; split <;> omega
  have s19 : T (1014535642160 + 793437161472 * t) = 507267821080 + 396718580736 * t := by unfold T; split <;> omega
  have s20 : T (507267821080 + 396718580736 * t) = 253633910540 + 198359290368 * t := by unfold T; split <;> omega
  have s21 : T (253633910540 + 198359290368 * t) = 126816955270 + 99179645184 * t := by unfold T; split <;> omega
  have s22 : T (126816955270 + 99179645184 * t) = 63408477635 + 49589822592 * t := by unfold T; split <;> omega
  have s23 : T (63408477635 + 49589822592 * t) = 95112716453 + 74384733888 * t := by unfold T; split <;> omega
  have s24 : T (95112716453 + 74384733888 * t) = 142669074680 + 111577100832 * t := by unfold T; split <;> omega
  have s25 : T (142669074680 + 111577100832 * t) = 71334537340 + 55788550416 * t := by unfold T; split <;> omega
  have s26 : T (71334537340 + 55788550416 * t) = 35667268670 + 27894275208 * t := by unfold T; split <;> omega
  have s27 : T (35667268670 + 27894275208 * t) = 17833634335 + 13947137604 * t := by unfold T; split <;> omega
  have s28 : T (17833634335 + 13947137604 * t) = 26750451503 + 20920706406 * t := by unfold T; split <;> omega
  have s29 : T (26750451503 + 20920706406 * t) = 40125677255 + 31381059609 * t := by unfold T; split <;> omega
  rw [show iter 30 (27023769890578 + 21134460321792 * t) = iter 29 (T (27023769890578 + 21134460321792 * t)) from rfl, s0]
  rw [show iter 29 (13511884945289 + 10567230160896 * t) = iter 28 (T (13511884945289 + 10567230160896 * t)) from rfl, s1]
  rw [show iter 28 (20267827417934 + 15850845241344 * t) = iter 27 (T (20267827417934 + 15850845241344 * t)) from rfl, s2]
  rw [show iter 27 (10133913708967 + 7925422620672 * t) = iter 26 (T (10133913708967 + 7925422620672 * t)) from rfl, s3]
  rw [show iter 26 (15200870563451 + 11888133931008 * t) = iter 25 (T (15200870563451 + 11888133931008 * t)) from rfl, s4]
  rw [show iter 25 (22801305845177 + 17832200896512 * t) = iter 24 (T (22801305845177 + 17832200896512 * t)) from rfl, s5]
  rw [show iter 24 (34201958767766 + 26748301344768 * t) = iter 23 (T (34201958767766 + 26748301344768 * t)) from rfl, s6]
  rw [show iter 23 (17100979383883 + 13374150672384 * t) = iter 22 (T (17100979383883 + 13374150672384 * t)) from rfl, s7]
  rw [show iter 22 (25651469075825 + 20061226008576 * t) = iter 21 (T (25651469075825 + 20061226008576 * t)) from rfl, s8]
  rw [show iter 21 (38477203613738 + 30091839012864 * t) = iter 20 (T (38477203613738 + 30091839012864 * t)) from rfl, s9]
  rw [show iter 20 (19238601806869 + 15045919506432 * t) = iter 19 (T (19238601806869 + 15045919506432 * t)) from rfl, s10]
  rw [show iter 19 (28857902710304 + 22568879259648 * t) = iter 18 (T (28857902710304 + 22568879259648 * t)) from rfl, s11]
  rw [show iter 18 (14428951355152 + 11284439629824 * t) = iter 17 (T (14428951355152 + 11284439629824 * t)) from rfl, s12]
  rw [show iter 17 (7214475677576 + 5642219814912 * t) = iter 16 (T (7214475677576 + 5642219814912 * t)) from rfl, s13]
  rw [show iter 16 (3607237838788 + 2821109907456 * t) = iter 15 (T (3607237838788 + 2821109907456 * t)) from rfl, s14]
  rw [show iter 15 (1803618919394 + 1410554953728 * t) = iter 14 (T (1803618919394 + 1410554953728 * t)) from rfl, s15]
  rw [show iter 14 (901809459697 + 705277476864 * t) = iter 13 (T (901809459697 + 705277476864 * t)) from rfl, s16]
  rw [show iter 13 (1352714189546 + 1057916215296 * t) = iter 12 (T (1352714189546 + 1057916215296 * t)) from rfl, s17]
  rw [show iter 12 (676357094773 + 528958107648 * t) = iter 11 (T (676357094773 + 528958107648 * t)) from rfl, s18]
  rw [show iter 11 (1014535642160 + 793437161472 * t) = iter 10 (T (1014535642160 + 793437161472 * t)) from rfl, s19]
  rw [show iter 10 (507267821080 + 396718580736 * t) = iter 9 (T (507267821080 + 396718580736 * t)) from rfl, s20]
  rw [show iter 9 (253633910540 + 198359290368 * t) = iter 8 (T (253633910540 + 198359290368 * t)) from rfl, s21]
  rw [show iter 8 (126816955270 + 99179645184 * t) = iter 7 (T (126816955270 + 99179645184 * t)) from rfl, s22]
  rw [show iter 7 (63408477635 + 49589822592 * t) = iter 6 (T (63408477635 + 49589822592 * t)) from rfl, s23]
  rw [show iter 6 (95112716453 + 74384733888 * t) = iter 5 (T (95112716453 + 74384733888 * t)) from rfl, s24]
  rw [show iter 5 (142669074680 + 111577100832 * t) = iter 4 (T (142669074680 + 111577100832 * t)) from rfl, s25]
  rw [show iter 4 (71334537340 + 55788550416 * t) = iter 3 (T (71334537340 + 55788550416 * t)) from rfl, s26]
  rw [show iter 3 (35667268670 + 27894275208 * t) = iter 2 (T (35667268670 + 27894275208 * t)) from rfl, s27]
  rw [show iter 2 (17833634335 + 13947137604 * t) = iter 1 (T (17833634335 + 13947137604 * t)) from rfl, s28]
  rw [show iter 1 (26750451503 + 20920706406 * t) = iter 0 (T (26750451503 + 20920706406 * t)) from rfl, s29]
  rfl

theorem contact_E9_lhs (t : Nat) : iter 31 (54047539781153 + 42268920643584 * t) = 120377031761 + 94143178827 * t := by
  have s0 : T (54047539781153 + 42268920643584 * t) = 81071309671730 + 63403380965376 * t := by unfold T; split <;> omega
  have s1 : T (81071309671730 + 63403380965376 * t) = 40535654835865 + 31701690482688 * t := by unfold T; split <;> omega
  have s2 : T (40535654835865 + 31701690482688 * t) = 60803482253798 + 47552535724032 * t := by unfold T; split <;> omega
  have s3 : T (60803482253798 + 47552535724032 * t) = 30401741126899 + 23776267862016 * t := by unfold T; split <;> omega
  have s4 : T (30401741126899 + 23776267862016 * t) = 45602611690349 + 35664401793024 * t := by unfold T; split <;> omega
  have s5 : T (45602611690349 + 35664401793024 * t) = 68403917535524 + 53496602689536 * t := by unfold T; split <;> omega
  have s6 : T (68403917535524 + 53496602689536 * t) = 34201958767762 + 26748301344768 * t := by unfold T; split <;> omega
  have s7 : T (34201958767762 + 26748301344768 * t) = 17100979383881 + 13374150672384 * t := by unfold T; split <;> omega
  have s8 : T (17100979383881 + 13374150672384 * t) = 25651469075822 + 20061226008576 * t := by unfold T; split <;> omega
  have s9 : T (25651469075822 + 20061226008576 * t) = 12825734537911 + 10030613004288 * t := by unfold T; split <;> omega
  have s10 : T (12825734537911 + 10030613004288 * t) = 19238601806867 + 15045919506432 * t := by unfold T; split <;> omega
  have s11 : T (19238601806867 + 15045919506432 * t) = 28857902710301 + 22568879259648 * t := by unfold T; split <;> omega
  have s12 : T (28857902710301 + 22568879259648 * t) = 43286854065452 + 33853318889472 * t := by unfold T; split <;> omega
  have s13 : T (43286854065452 + 33853318889472 * t) = 21643427032726 + 16926659444736 * t := by unfold T; split <;> omega
  have s14 : T (21643427032726 + 16926659444736 * t) = 10821713516363 + 8463329722368 * t := by unfold T; split <;> omega
  have s15 : T (10821713516363 + 8463329722368 * t) = 16232570274545 + 12694994583552 * t := by unfold T; split <;> omega
  have s16 : T (16232570274545 + 12694994583552 * t) = 24348855411818 + 19042491875328 * t := by unfold T; split <;> omega
  have s17 : T (24348855411818 + 19042491875328 * t) = 12174427705909 + 9521245937664 * t := by unfold T; split <;> omega
  have s18 : T (12174427705909 + 9521245937664 * t) = 18261641558864 + 14281868906496 * t := by unfold T; split <;> omega
  have s19 : T (18261641558864 + 14281868906496 * t) = 9130820779432 + 7140934453248 * t := by unfold T; split <;> omega
  have s20 : T (9130820779432 + 7140934453248 * t) = 4565410389716 + 3570467226624 * t := by unfold T; split <;> omega
  have s21 : T (4565410389716 + 3570467226624 * t) = 2282705194858 + 1785233613312 * t := by unfold T; split <;> omega
  have s22 : T (2282705194858 + 1785233613312 * t) = 1141352597429 + 892616806656 * t := by unfold T; split <;> omega
  have s23 : T (1141352597429 + 892616806656 * t) = 1712028896144 + 1338925209984 * t := by unfold T; split <;> omega
  have s24 : T (1712028896144 + 1338925209984 * t) = 856014448072 + 669462604992 * t := by unfold T; split <;> omega
  have s25 : T (856014448072 + 669462604992 * t) = 428007224036 + 334731302496 * t := by unfold T; split <;> omega
  have s26 : T (428007224036 + 334731302496 * t) = 214003612018 + 167365651248 * t := by unfold T; split <;> omega
  have s27 : T (214003612018 + 167365651248 * t) = 107001806009 + 83682825624 * t := by unfold T; split <;> omega
  have s28 : T (107001806009 + 83682825624 * t) = 160502709014 + 125524238436 * t := by unfold T; split <;> omega
  have s29 : T (160502709014 + 125524238436 * t) = 80251354507 + 62762119218 * t := by unfold T; split <;> omega
  have s30 : T (80251354507 + 62762119218 * t) = 120377031761 + 94143178827 * t := by unfold T; split <;> omega
  rw [show iter 31 (54047539781153 + 42268920643584 * t) = iter 30 (T (54047539781153 + 42268920643584 * t)) from rfl, s0]
  rw [show iter 30 (81071309671730 + 63403380965376 * t) = iter 29 (T (81071309671730 + 63403380965376 * t)) from rfl, s1]
  rw [show iter 29 (40535654835865 + 31701690482688 * t) = iter 28 (T (40535654835865 + 31701690482688 * t)) from rfl, s2]
  rw [show iter 28 (60803482253798 + 47552535724032 * t) = iter 27 (T (60803482253798 + 47552535724032 * t)) from rfl, s3]
  rw [show iter 27 (30401741126899 + 23776267862016 * t) = iter 26 (T (30401741126899 + 23776267862016 * t)) from rfl, s4]
  rw [show iter 26 (45602611690349 + 35664401793024 * t) = iter 25 (T (45602611690349 + 35664401793024 * t)) from rfl, s5]
  rw [show iter 25 (68403917535524 + 53496602689536 * t) = iter 24 (T (68403917535524 + 53496602689536 * t)) from rfl, s6]
  rw [show iter 24 (34201958767762 + 26748301344768 * t) = iter 23 (T (34201958767762 + 26748301344768 * t)) from rfl, s7]
  rw [show iter 23 (17100979383881 + 13374150672384 * t) = iter 22 (T (17100979383881 + 13374150672384 * t)) from rfl, s8]
  rw [show iter 22 (25651469075822 + 20061226008576 * t) = iter 21 (T (25651469075822 + 20061226008576 * t)) from rfl, s9]
  rw [show iter 21 (12825734537911 + 10030613004288 * t) = iter 20 (T (12825734537911 + 10030613004288 * t)) from rfl, s10]
  rw [show iter 20 (19238601806867 + 15045919506432 * t) = iter 19 (T (19238601806867 + 15045919506432 * t)) from rfl, s11]
  rw [show iter 19 (28857902710301 + 22568879259648 * t) = iter 18 (T (28857902710301 + 22568879259648 * t)) from rfl, s12]
  rw [show iter 18 (43286854065452 + 33853318889472 * t) = iter 17 (T (43286854065452 + 33853318889472 * t)) from rfl, s13]
  rw [show iter 17 (21643427032726 + 16926659444736 * t) = iter 16 (T (21643427032726 + 16926659444736 * t)) from rfl, s14]
  rw [show iter 16 (10821713516363 + 8463329722368 * t) = iter 15 (T (10821713516363 + 8463329722368 * t)) from rfl, s15]
  rw [show iter 15 (16232570274545 + 12694994583552 * t) = iter 14 (T (16232570274545 + 12694994583552 * t)) from rfl, s16]
  rw [show iter 14 (24348855411818 + 19042491875328 * t) = iter 13 (T (24348855411818 + 19042491875328 * t)) from rfl, s17]
  rw [show iter 13 (12174427705909 + 9521245937664 * t) = iter 12 (T (12174427705909 + 9521245937664 * t)) from rfl, s18]
  rw [show iter 12 (18261641558864 + 14281868906496 * t) = iter 11 (T (18261641558864 + 14281868906496 * t)) from rfl, s19]
  rw [show iter 11 (9130820779432 + 7140934453248 * t) = iter 10 (T (9130820779432 + 7140934453248 * t)) from rfl, s20]
  rw [show iter 10 (4565410389716 + 3570467226624 * t) = iter 9 (T (4565410389716 + 3570467226624 * t)) from rfl, s21]
  rw [show iter 9 (2282705194858 + 1785233613312 * t) = iter 8 (T (2282705194858 + 1785233613312 * t)) from rfl, s22]
  rw [show iter 8 (1141352597429 + 892616806656 * t) = iter 7 (T (1141352597429 + 892616806656 * t)) from rfl, s23]
  rw [show iter 7 (1712028896144 + 1338925209984 * t) = iter 6 (T (1712028896144 + 1338925209984 * t)) from rfl, s24]
  rw [show iter 6 (856014448072 + 669462604992 * t) = iter 5 (T (856014448072 + 669462604992 * t)) from rfl, s25]
  rw [show iter 5 (428007224036 + 334731302496 * t) = iter 4 (T (428007224036 + 334731302496 * t)) from rfl, s26]
  rw [show iter 4 (214003612018 + 167365651248 * t) = iter 3 (T (214003612018 + 167365651248 * t)) from rfl, s27]
  rw [show iter 3 (107001806009 + 83682825624 * t) = iter 2 (T (107001806009 + 83682825624 * t)) from rfl, s28]
  rw [show iter 2 (160502709014 + 125524238436 * t) = iter 1 (T (160502709014 + 125524238436 * t)) from rfl, s29]
  rw [show iter 1 (80251354507 + 62762119218 * t) = iter 0 (T (80251354507 + 62762119218 * t)) from rfl, s30]
  rfl

theorem contact_B9_rhs (t : Nat) : iter 30 (243213929015201 + 190210142896128 * t) = 120377031761 + 94143178827 * t := by
  have s0 : T (243213929015201 + 190210142896128 * t) = 364820893522802 + 285315214344192 * t := by unfold T; split <;> omega
  have s1 : T (364820893522802 + 285315214344192 * t) = 182410446761401 + 142657607172096 * t := by unfold T; split <;> omega
  have s2 : T (182410446761401 + 142657607172096 * t) = 273615670142102 + 213986410758144 * t := by unfold T; split <;> omega
  have s3 : T (273615670142102 + 213986410758144 * t) = 136807835071051 + 106993205379072 * t := by unfold T; split <;> omega
  have s4 : T (136807835071051 + 106993205379072 * t) = 205211752606577 + 160489808068608 * t := by unfold T; split <;> omega
  have s5 : T (205211752606577 + 160489808068608 * t) = 307817628909866 + 240734712102912 * t := by unfold T; split <;> omega
  have s6 : T (307817628909866 + 240734712102912 * t) = 153908814454933 + 120367356051456 * t := by unfold T; split <;> omega
  have s7 : T (153908814454933 + 120367356051456 * t) = 230863221682400 + 180551034077184 * t := by unfold T; split <;> omega
  have s8 : T (230863221682400 + 180551034077184 * t) = 115431610841200 + 90275517038592 * t := by unfold T; split <;> omega
  have s9 : T (115431610841200 + 90275517038592 * t) = 57715805420600 + 45137758519296 * t := by unfold T; split <;> omega
  have s10 : T (57715805420600 + 45137758519296 * t) = 28857902710300 + 22568879259648 * t := by unfold T; split <;> omega
  have s11 : T (28857902710300 + 22568879259648 * t) = 14428951355150 + 11284439629824 * t := by unfold T; split <;> omega
  have s12 : T (14428951355150 + 11284439629824 * t) = 7214475677575 + 5642219814912 * t := by unfold T; split <;> omega
  have s13 : T (7214475677575 + 5642219814912 * t) = 10821713516363 + 8463329722368 * t := by unfold T; split <;> omega
  have s14 : T (10821713516363 + 8463329722368 * t) = 16232570274545 + 12694994583552 * t := by unfold T; split <;> omega
  have s15 : T (16232570274545 + 12694994583552 * t) = 24348855411818 + 19042491875328 * t := by unfold T; split <;> omega
  have s16 : T (24348855411818 + 19042491875328 * t) = 12174427705909 + 9521245937664 * t := by unfold T; split <;> omega
  have s17 : T (12174427705909 + 9521245937664 * t) = 18261641558864 + 14281868906496 * t := by unfold T; split <;> omega
  have s18 : T (18261641558864 + 14281868906496 * t) = 9130820779432 + 7140934453248 * t := by unfold T; split <;> omega
  have s19 : T (9130820779432 + 7140934453248 * t) = 4565410389716 + 3570467226624 * t := by unfold T; split <;> omega
  have s20 : T (4565410389716 + 3570467226624 * t) = 2282705194858 + 1785233613312 * t := by unfold T; split <;> omega
  have s21 : T (2282705194858 + 1785233613312 * t) = 1141352597429 + 892616806656 * t := by unfold T; split <;> omega
  have s22 : T (1141352597429 + 892616806656 * t) = 1712028896144 + 1338925209984 * t := by unfold T; split <;> omega
  have s23 : T (1712028896144 + 1338925209984 * t) = 856014448072 + 669462604992 * t := by unfold T; split <;> omega
  have s24 : T (856014448072 + 669462604992 * t) = 428007224036 + 334731302496 * t := by unfold T; split <;> omega
  have s25 : T (428007224036 + 334731302496 * t) = 214003612018 + 167365651248 * t := by unfold T; split <;> omega
  have s26 : T (214003612018 + 167365651248 * t) = 107001806009 + 83682825624 * t := by unfold T; split <;> omega
  have s27 : T (107001806009 + 83682825624 * t) = 160502709014 + 125524238436 * t := by unfold T; split <;> omega
  have s28 : T (160502709014 + 125524238436 * t) = 80251354507 + 62762119218 * t := by unfold T; split <;> omega
  have s29 : T (80251354507 + 62762119218 * t) = 120377031761 + 94143178827 * t := by unfold T; split <;> omega
  rw [show iter 30 (243213929015201 + 190210142896128 * t) = iter 29 (T (243213929015201 + 190210142896128 * t)) from rfl, s0]
  rw [show iter 29 (364820893522802 + 285315214344192 * t) = iter 28 (T (364820893522802 + 285315214344192 * t)) from rfl, s1]
  rw [show iter 28 (182410446761401 + 142657607172096 * t) = iter 27 (T (182410446761401 + 142657607172096 * t)) from rfl, s2]
  rw [show iter 27 (273615670142102 + 213986410758144 * t) = iter 26 (T (273615670142102 + 213986410758144 * t)) from rfl, s3]
  rw [show iter 26 (136807835071051 + 106993205379072 * t) = iter 25 (T (136807835071051 + 106993205379072 * t)) from rfl, s4]
  rw [show iter 25 (205211752606577 + 160489808068608 * t) = iter 24 (T (205211752606577 + 160489808068608 * t)) from rfl, s5]
  rw [show iter 24 (307817628909866 + 240734712102912 * t) = iter 23 (T (307817628909866 + 240734712102912 * t)) from rfl, s6]
  rw [show iter 23 (153908814454933 + 120367356051456 * t) = iter 22 (T (153908814454933 + 120367356051456 * t)) from rfl, s7]
  rw [show iter 22 (230863221682400 + 180551034077184 * t) = iter 21 (T (230863221682400 + 180551034077184 * t)) from rfl, s8]
  rw [show iter 21 (115431610841200 + 90275517038592 * t) = iter 20 (T (115431610841200 + 90275517038592 * t)) from rfl, s9]
  rw [show iter 20 (57715805420600 + 45137758519296 * t) = iter 19 (T (57715805420600 + 45137758519296 * t)) from rfl, s10]
  rw [show iter 19 (28857902710300 + 22568879259648 * t) = iter 18 (T (28857902710300 + 22568879259648 * t)) from rfl, s11]
  rw [show iter 18 (14428951355150 + 11284439629824 * t) = iter 17 (T (14428951355150 + 11284439629824 * t)) from rfl, s12]
  rw [show iter 17 (7214475677575 + 5642219814912 * t) = iter 16 (T (7214475677575 + 5642219814912 * t)) from rfl, s13]
  rw [show iter 16 (10821713516363 + 8463329722368 * t) = iter 15 (T (10821713516363 + 8463329722368 * t)) from rfl, s14]
  rw [show iter 15 (16232570274545 + 12694994583552 * t) = iter 14 (T (16232570274545 + 12694994583552 * t)) from rfl, s15]
  rw [show iter 14 (24348855411818 + 19042491875328 * t) = iter 13 (T (24348855411818 + 19042491875328 * t)) from rfl, s16]
  rw [show iter 13 (12174427705909 + 9521245937664 * t) = iter 12 (T (12174427705909 + 9521245937664 * t)) from rfl, s17]
  rw [show iter 12 (18261641558864 + 14281868906496 * t) = iter 11 (T (18261641558864 + 14281868906496 * t)) from rfl, s18]
  rw [show iter 11 (9130820779432 + 7140934453248 * t) = iter 10 (T (9130820779432 + 7140934453248 * t)) from rfl, s19]
  rw [show iter 10 (4565410389716 + 3570467226624 * t) = iter 9 (T (4565410389716 + 3570467226624 * t)) from rfl, s20]
  rw [show iter 9 (2282705194858 + 1785233613312 * t) = iter 8 (T (2282705194858 + 1785233613312 * t)) from rfl, s21]
  rw [show iter 8 (1141352597429 + 892616806656 * t) = iter 7 (T (1141352597429 + 892616806656 * t)) from rfl, s22]
  rw [show iter 7 (1712028896144 + 1338925209984 * t) = iter 6 (T (1712028896144 + 1338925209984 * t)) from rfl, s23]
  rw [show iter 6 (856014448072 + 669462604992 * t) = iter 5 (T (856014448072 + 669462604992 * t)) from rfl, s24]
  rw [show iter 5 (428007224036 + 334731302496 * t) = iter 4 (T (428007224036 + 334731302496 * t)) from rfl, s25]
  rw [show iter 4 (214003612018 + 167365651248 * t) = iter 3 (T (214003612018 + 167365651248 * t)) from rfl, s26]
  rw [show iter 3 (107001806009 + 83682825624 * t) = iter 2 (T (107001806009 + 83682825624 * t)) from rfl, s27]
  rw [show iter 2 (160502709014 + 125524238436 * t) = iter 1 (T (160502709014 + 125524238436 * t)) from rfl, s28]
  rw [show iter 1 (80251354507 + 62762119218 * t) = iter 0 (T (80251354507 + 62762119218 * t)) from rfl, s29]
  rfl


theorem contact_D (t : Nat) : iter 14 (D t) = iter 30 (B t) := by
  unfold D B; rw [contact_D_lhs, contact_B_rhs]

theorem contact_E (t : Nat) : iter 31 (9 * E t - 1) = iter 30 (9 * B t - 1) := by
  have h1 : 9 * E t - 1 = 54047539781153 + 42268920643584 * t := by unfold E; omega
  have h2 : 9 * B t - 1 = 243213929015201 + 190210142896128 * t := by unfold B; omega
  rw [h1, h2, contact_E9_lhs, contact_B9_rhs]


theorem meta_bounds (t : Nat) :
    B t % 576 = 82 ∧ D t % 576 = 82 ∧ E t % 576 = 82 ∧
    D t < B t ∧ E t < B t ∧
    100 * D t < 4 * B t ∧ 9 * E t < 3 * B t := by
  unfold B D E; omega

/-- E is the b6561_3297 gate value at parameter 244+192t, whole t.
    Foot/LegacyH1 membership from this gate is the catalogue hypothesis
    in `e_foot_of_gate`. -/
theorem e_gate (t : Nat) :
    E t = 36754051474 + 24461180928 * (244 + 192 * t) := by
  unfold E; omega

theorem e_foot_of_gate (Foot : Nat -> Prop)
    (gate_foot : ∀ s : Nat, Foot (36754051474 + 24461180928 * s))
    (t : Nat) : Foot (E t) := by
  rw [e_gate]; exact gate_foot _

/-- Conditional Shield price: if Shield gives D,E the low rate 2^30
    and B costs at least 2^30 * B, then old D < old B and old E < old B.
    Shield membership itself is NOT proved here (first failure). -/
theorem price_of_shield_rates (W : Nat -> Nat) (t : Nat)
    (hD : W (D t) = 2 ^ 30 * D t) (hE : W (E t) = 2 ^ 30 * E t)
    (hB : 2 ^ 30 * B t ≤ W (B t)) :
    W (D t) < W (B t) ∧ W (E t) < W (B t) := by
  have hm := meta_bounds t
  constructor <;> omega

end Row314Ray40OnRowContacts

#print axioms Row314Ray40OnRowContacts.contact_D
#print axioms Row314Ray40OnRowContacts.contact_E
#print axioms Row314Ray40OnRowContacts.price_of_shield_rates
