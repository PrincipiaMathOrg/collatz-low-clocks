import Collatz.Community.Ledger.ThreeRow314Height41FarShell

/-! # Row 314 at the original Three wallet, height 41: near half-shells with `V ≡ 1 (mod 3)`, two `-5` joins

Parent `B = 82 + 288k`, `46 + 162k = 2^41 n`, shell `3^22 n + 1 = 2^V w`, `V = 3j + 10`,
`Y = 2^(3j+3) w`, `Z = 3^(2j+8) w`. Fixed helpers (V-independent):
`X1 = 283 + 2^40 3 n`, `X2 = (2^35 n - 460)/9`, `X3 = 2^16 3^16 n - 44`, `X4 = (2^41 n + 65)/3`,
`X5 = 82 + 2^35 3^4 n`, `G = 82 + 2^10 3^20 n`, `K = 82 + 2^29 3^8 n`, and `h5` of the far-shell file.
* chain E (`Z ≡ 23 mod 32`): `B = X1 -X1- (3Y+2) = 9X2 -X2- (2187Y-17) = X3 -X3- (729Y-7) ~ (6561Y-14) = 9G ...`;
* chain D (`Z ≡ 31 mod 32`): `B = X1 -X1- (3Y+2) = X4 -X4- (59049Y-5) = X5 -X5- (19683Y-5) ~ (6561Y-14) ...`;
tail `9G -G- 9K -K- h5 -h5- U` as in the `V ≡ 2 (mod 6)` file. The `~` joins: `j` laps of the `-5`
cycle to `Z - 7`, `36Z - 7` and `4Z - 7`, then a fixed meeting given `Z mod 32`.
On the near half this closes, for `V ≡ 4 (mod 6)`, the residues `3^V w ≡ 3^(j+2)·{23, 31} (mod 32)`. 
Credits: @mali (shell ladder, n-85d3e588c8; ThreeRow314Height22FarShell) and @erichou (n-5ad072a4e1). -/

namespace CollatzConjecture.ThreeRow314Height41NearV4
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices
open CollatzConjecture.ThreeRow314Height22FarShell (step_half)
open CollatzConjecture.ThreeRow314Height41FarShell (dB dU dH5 dU5 coords)

/-! Decided centre runs. -/
theorem dX1 : shortcutStep^[47] 22242020718280987 = 44634899167769 ∧
    oddc 47 22242020718280987 = 24 := by decide +kernel
theorem dX1u : shortcutStep^[47] 200178186464528882 = 4959433240865 ∧
    oddc 47 200178186464528882 = 20 := by decide +kernel
theorem dX2 : shortcutStep^[42] 25743079534996 = 3615426832589110 ∧
    oddc 42 25743079534996 = 31 := by decide +kernel
theorem dX2u : shortcutStep^[42] 231687715814963 = 4959433240865 ∧
    oddc 42 231687715814963 = 23 := by decide +kernel
theorem dX3 : shortcutStep^[23] 19022744105975764 = 3615426832589110 ∧
    oddc 23 19022744105975764 = 13 := by decide +kernel
theorem dX3u : shortcutStep^[23] 171204696953781875 = 1205142277529702 ∧
    oddc 23 171204696953781875 = 10 := by decide +kernel
theorem dX4 : shortcutStep^[48] 4942671270729067 = 4959433240865 ∧
    oddc 48 4942671270729067 = 24 := by decide +kernel
theorem dX4u : shortcutStep^[48] 44484041436561602 = 97616524479906424 ∧
    oddc 48 44484041436561602 = 31 := by decide +kernel
theorem dX5 : shortcutStep^[42] 18766704981049426 = 97616524479906424 ∧
    oddc 42 18766704981049426 = 28 := by decide +kernel
theorem dX5u : shortcutStep^[42] 168900344829444833 = 32538841493302138 ∧
    oddc 42 168900344829444833 = 25 := by decide +kernel
theorem dG : shortcutStep^[17] 24075660509125714 = 32538841493302106 ∧
    oddc 17 24075660509125714 = 11 := by decide +kernel
theorem dGu : shortcutStep^[17] 216680944582131425 = 10846280497767367 ∧
    oddc 17 216680944582131425 = 8 := by decide +kernel
theorem dK : shortcutStep^[36] 23751610991640658 = 32538841493302109 ∧
    oddc 36 23751610991640658 = 23 := by decide +kernel
theorem dKu : shortcutStep^[36] 213764498924765921 = 32538841493302106 ∧
    oddc 36 213764498924765921 = 21 := by decide +kernel

theorem p32 : (3:ℕ)^32 = 1853020188851841 := by norm_num
theorem p34 : (3:ℕ)^34 = 16677181699666569 := by norm_num
theorem p35 : (3:ℕ)^35 = 50031545098999707 := by norm_num
theorem yX3 (z Y : ℕ) (h : Y = 1653144413621 + 2541865828329*z) :
    1205142277529702 + 3^32*z = 729*Y - 7 := by rw [p32]; omega
theorem yX5 (z Y : ℕ) (h : Y = 1653144413621 + 2541865828329*z) :
    32538841493302138 + 3^35*z = 19683*Y - 5 := by rw [p35]; omega
theorem yG (z Y : ℕ) (h : Y = 1653144413621 + 2541865828329*z) :
    10846280497767367 + 3^34*z = 6561*Y - 14 := by rw [p34]; omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

omit hp in
theorem eqv {x y : ℕ} (h : x = y) : P x ↔ P y := by rw [h]

theorem sodd (a : ℕ) : P (1 + 2*a) ↔ P (2 + 3*a) := by
  rw [hp (1 + 2*a), step_one_two]

theorem seven (a : ℕ) : P (2*a) ↔ P a := by
  rw [hp (2*a), step_half]

/-- One lap of the `-5` cycle: `8c - 7 ↦ 12c - 10 ↦ 6c - 5 ↦ 9c - 7`. -/
theorem lap5 (c : ℕ) (hc : 1 ≤ c) : P (8*c - 7) ↔ P (9*c - 7) :=
  calc P (8*c - 7) ↔ P (1 + 2*(4*c - 4)) := eqv (by omega)
    _ ↔ P (2 + 3*(4*c - 4)) := sodd hp _
    _ ↔ P (2*(6*c - 5)) := eqv (by omega)
    _ ↔ P (6*c - 5) := seven hp _
    _ ↔ P (1 + 2*(3*c - 3)) := eqv (by omega)
    _ ↔ P (2 + 3*(3*c - 3)) := sodd hp _
    _ ↔ P (9*c - 7) := eqv (by omega)

/-- The `-5` escalator: `m` laps, `2^(3m) c - 7 ↦ 3^(2m) c - 7`. -/
theorem esc5 (m : ℕ) : ∀ c, 1 ≤ c → (P (2^(3*m)*c - 7) ↔ P (3^(2*m)*c - 7)) := by
  induction m with
  | zero => intro c _; simp
  | succ m ih =>
    intro c hc
    have e1 : 2^(3*(m+1))*c = 2^(3*m)*(8*c) := by ring
    have e2 : 3^(2*(m+1))*c = 9*(3^(2*m)*c) := by ring
    have p : 1 ≤ 3^(2*m)*c := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (by omega))
    rw [e1, e2, ih (8*c) (by omega), show 3^(2*m)*(8*c) = 8*(3^(2*m)*c) by ring]
    exact lap5 hp _ p

/-- `U` side: `6561·2^(3j+3) w - 14 ↦ 4Z - 7`. -/
theorem uside (j w : ℕ) (w1 : 1 ≤ w) :
    P (6561*(2^(3*j+3)*w) - 14) ↔ P (4*(3^(2*j+8)*w) - 7) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 26244*w := ⟨_, rfl⟩
  have e1 : 6561*(2^(3*j+3)*w) = 2*(2^(3*j)*c) := by rw [hc]; ring
  have e2 : 4*(3^(2*j+8)*w) = 3^(2*j)*c := by rw [hc]; ring
  have p : 1 ≤ c := by omega
  have q : 7 ≤ 2^(3*j)*c := le_trans (by omega : 7 ≤ c) (Nat.le_mul_of_pos_left c (by positivity))
  rw [e1, e2]
  have r : 2*(2^(3*j)*c) - 14 = 2*(2^(3*j)*c - 7) := by
    generalize 2^(3*j)*c = X at q ⊢; omega
  rw [r, seven hp]
  exact esc5 hp _ _ p

/-- `B` side of chain E: `729·2^(3j+3) w - 7 ↦ Z - 7`. -/
theorem esideE (j w : ℕ) (w1 : 1 ≤ w) :
    P (729*(2^(3*j+3)*w) - 7) ↔ P (3^(2*j+8)*w - 7) := by
  have e1 : 729*(2^(3*j+3)*w) = 2^(3*(j+1))*(729*w) := by ring
  have e2 : 3^(2*j+8)*w = 3^(2*(j+1))*(729*w) := by ring
  rw [e1, e2]
  exact esc5 hp _ _ (by omega)

/-- One odd step and `m` laps: `2A - 5 ↦ 3^(2m) c - 7` when `3A = 2^(3m) c`. -/
theorem oddside (A c m : ℕ) (A3 : 3 ≤ A) (e3 : 3*A = 2^(3*m)*c) (p : 1 ≤ c) :
    P (2*A - 5) ↔ P (3^(2*m)*c - 7) :=
  calc P (2*A - 5) ↔ P (1 + 2*(A - 3)) := eqv (by omega)
    _ ↔ P (2 + 3*(A - 3)) := sodd hp _
    _ ↔ P (2^(3*m)*c - 7) := eqv (by rw [← e3]; omega)
    _ ↔ P (3^(2*m)*c - 7) := esc5 hp _ _ p

/-- `B` side of chain D: `19683·2^(3j+3) w - 5 ↦ 36Z - 7`. -/
theorem esideD (j w : ℕ) (w1 : 1 ≤ w) :
    P (19683*(2^(3*j+3)*w) - 5) ↔ P (36*(3^(2*j+8)*w) - 7) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 236196*w := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2^(3*j+2)*(19683*w) := ⟨_, rfl⟩
  have e1 : 19683*(2^(3*j+3)*w) = 2*A := by rw [hA]; ring
  have e2 : 36*(3^(2*j+8)*w) = 3^(2*j)*c := by rw [hc]; ring
  have e3 : 3*A = 2^(3*j)*c := by rw [hA, hc]; ring
  have p : 1 ≤ c := by omega
  have A3 : 3 ≤ A := by
    rw [hA]; exact le_trans (by omega : 3 ≤ 19683*w) (Nat.le_mul_of_pos_left _ (by positivity))
  rw [e1, e2]
  exact oddside hp A c j A3 e3 p

/-- Join E: `Z ≡ 23 (mod 32)`: `Z - 7` and `4Z - 7` meet at `2 + 3t`. -/
theorem joinE (Z : ℕ) (h : Z % 32 = 23) : P (Z - 7) ↔ P (4*Z - 7) := by
  obtain ⟨t, ht⟩ : ∃ t, Z = 23 + 32*t := ⟨Z/32, by omega⟩
  subst ht
  calc P (23 + 32*t - 7) ↔ P (2*(2*(2*(2*(1 + 2*t))))) := eqv (by omega)
    _ ↔ P (1 + 2*t) := by rw [seven hp, seven hp, seven hp, seven hp]
    _ ↔ P (2 + 3*t) := sodd hp t
    _ ↔ P (2*(2*(2*(2*(2*(2*(2 + 3*t))))))) := by
        rw [seven hp, seven hp, seven hp, seven hp, seven hp, seven hp]
    _ ↔ P (2 + 3*(42 + 64*t)) := eqv (by omega)
    _ ↔ P (1 + 2*(42 + 64*t)) := (sodd hp _).symm
    _ ↔ P (4*(23 + 32*t) - 7) := eqv (by omega)

/-- Join D: `Z ≡ 31 (mod 32)`: `36Z - 7` and `4Z - 7` meet at `26 + 27t`. -/
theorem joinD (Z : ℕ) (h : Z % 32 = 31) : P (36*Z - 7) ↔ P (4*Z - 7) := by
  obtain ⟨t, ht⟩ : ∃ t, Z = 31 + 32*t := ⟨Z/32, by omega⟩
  subst ht
  calc P (36*(31 + 32*t) - 7) ↔ P (1 + 2*(554 + 576*t)) := eqv (by omega)
    _ ↔ P (2 + 3*(554 + 576*t)) := sodd hp _
    _ ↔ P (2*(2*(2*(2*(2*(2*(26 + 27*t))))))) := eqv (by omega)
    _ ↔ P (26 + 27*t) := by rw [seven hp, seven hp, seven hp, seven hp, seven hp, seven hp]
    _ ↔ P (2 + 3*(8 + 9*t)) := eqv (by omega)
    _ ↔ P (1 + 2*(8 + 9*t)) := (sodd hp _).symm
    _ ↔ P (2 + 3*(5 + 6*t)) := eqv (by omega)
    _ ↔ P (1 + 2*(5 + 6*t)) := (sodd hp _).symm
    _ ↔ P (2*(2*(2*(2*(1 + 2*(5 + 6*t)))))) := by rw [seven hp, seven hp, seven hp, seven hp]
    _ ↔ P (2 + 3*(58 + 64*t)) := eqv (by omega)
    _ ↔ P (1 + 2*(58 + 64*t)) := (sodd hp _).symm
    _ ↔ P (4*(31 + 32*t) - 7) := eqv (by omega)

/-- The fixed arms of `X1..X5, G, K` in the coordinate `z` (the `9x - 1` arms written out). -/
theorem arms3 (z : ℕ) :
    (P (22242020718280987 + 34199209670344704*z) ↔ P (44634899167769 + 3^29*z)) ∧
    (P (200178186464528882 + 307792887033102336*z) ↔ P (4959433240865 + 3^27*z)) ∧
    (P (25743079534996 + 39582418599936*z) ↔ P (3615426832589110 + 3^33*z)) ∧
    (P (231687715814963 + 356241767399424*z) ↔ P (4959433240865 + 3^27*z)) ∧
    (P (19022744105975764 + 29249267520503808*z) ↔ P (3615426832589110 + 3^33*z)) ∧
    (P (171204696953781875 + 263243407684534272*z) ↔ P (1205142277529702 + 3^32*z)) ∧
    (P (4942671270729067 + 7599824371187712*z) ↔ P (4959433240865 + 3^27*z)) ∧
    (P (44484041436561602 + 68398419340689408*z) ↔ P (97616524479906424 + 3^36*z)) ∧
    (P (18766704981049426 + 28855583159353344*z) ↔ P (97616524479906424 + 3^36*z)) ∧
    (P (168900344829444833 + 259700248434180096*z) ↔ P (32538841493302138 + 3^35*z)) ∧
    (P (24075660509125714 + 37018604205637632*z) ↔ P (32538841493302106 + 3^35*z)) ∧
    (P (216680944582131425 + 333167437850738688*z) ↔ P (10846280497767367 + 3^34*z)) ∧
    (P (23751610991640658 + 36520347436056576*z) ↔ P (32538841493302109 + 3^35*z)) ∧
    (P (213764498924765921 + 328683126924509184*z) ↔ P (32538841493302106 + 3^35*z)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ThreeRow314Height41FarShell.run_iff hp 47 _ (3^5*z) _ _ _ _ (by ring) dX1 (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 47 _ (3^7*z) _ _ _ _ (by ring) dX1u (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 42 _ (3^2*z) _ _ _ _ (by ring) dX2 (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 42 _ (3^4*z) _ _ _ _ (by ring) dX2u (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 23 _ (3^20*z) _ _ _ _ (by ring) dX3 (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 23 _ (3^22*z) _ _ _ _ (by ring) dX3u (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 48 _ (3^3*z) _ _ _ _ (by ring) dX4 (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 48 _ (3^5*z) _ _ _ _ (by ring) dX4u (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 42 _ (3^8*z) _ _ _ _ (by ring) dX5 (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 42 _ (3^10*z) _ _ _ _ (by ring) dX5u (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 17 _ (3^24*z) _ _ _ _ (by ring) dG (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 17 _ (3^26*z) _ _ _ _ (by ring) dGu (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 36 _ (3^12*z) _ _ _ _ (by ring) dK (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 36 _ (3^14*z) _ _ _ _ (by ring) dKu (by ring)

/-- The fixed part of chains D and E, with the `V`-dependent join as a hypothesis. -/
theorem core (k z Y : ℕ) (hYz : Y = 1653144413621 + 2541865828329*z)
    (hkz : 82 + 288*k = 26360913443888242 + 40532396646334464*z)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k))
    (j : (P (729*Y - 7) ↔ P (6561*Y - 14)) ∨ (P (19683*Y - 5) ↔ P (6561*Y - 14))) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  have bB : Bottom (82 + 288*k) := by unfold Bottom; omega
  have buy : ∀ x : ℕ, Bottom x → 0 < x → x % 9 = 1 → x < 82 + 288*k → (P x ↔ P (9*x - 1)) := by
    intro x bx px mx lx
    apply below x px mx
    rw [rank_bottom _ bx, rank_bottom _ bB]
    exact lx
  have bX1 : P (22242020718280987 + 34199209670344704*z) ↔ P (200178186464528882 + 307792887033102336*z) := by
    have h := buy (22242020718280987 + 34199209670344704*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(22242020718280987 + 34199209670344704*z) - 1 = 200178186464528882 + 307792887033102336*z by omega] at h
  have bX2 : P (25743079534996 + 39582418599936*z) ↔ P (231687715814963 + 356241767399424*z) := by
    have h := buy (25743079534996 + 39582418599936*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(25743079534996 + 39582418599936*z) - 1 = 231687715814963 + 356241767399424*z by omega] at h
  have bX3 : P (19022744105975764 + 29249267520503808*z) ↔ P (171204696953781875 + 263243407684534272*z) := by
    have h := buy (19022744105975764 + 29249267520503808*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(19022744105975764 + 29249267520503808*z) - 1 = 171204696953781875 + 263243407684534272*z by omega] at h
  have bX4 : P (4942671270729067 + 7599824371187712*z) ↔ P (44484041436561602 + 68398419340689408*z) := by
    have h := buy (4942671270729067 + 7599824371187712*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(4942671270729067 + 7599824371187712*z) - 1 = 44484041436561602 + 68398419340689408*z by omega] at h
  have bX5 : P (18766704981049426 + 28855583159353344*z) ↔ P (168900344829444833 + 259700248434180096*z) := by
    have h := buy (18766704981049426 + 28855583159353344*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(18766704981049426 + 28855583159353344*z) - 1 = 168900344829444833 + 259700248434180096*z by omega] at h
  have bG : P (24075660509125714 + 37018604205637632*z) ↔ P (216680944582131425 + 333167437850738688*z) := by
    have h := buy (24075660509125714 + 37018604205637632*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(24075660509125714 + 37018604205637632*z) - 1 = 216680944582131425 + 333167437850738688*z by omega] at h
  have bK : P (23751610991640658 + 36520347436056576*z) ↔ P (213764498924765921 + 328683126924509184*z) := by
    have h := buy (23751610991640658 + 36520347436056576*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(23751610991640658 + 36520347436056576*z) - 1 = 213764498924765921 + 328683126924509184*z by omega] at h
  have bH5 : P (25363658807967835 + 38999023360671744*z) ↔ P (228272929271710514 + 350991210246045696*z) := by
    have h := buy (25363658807967835 + 38999023360671744*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(25363658807967835 + 38999023360671744*z) - 1 = 228272929271710514 + 350991210246045696*z by omega] at h
  obtain ⟨aB, aU, -, -, -, -, -, -, -, -, aH5, aU5⟩ := ThreeRow314Height41FarShell.arms hp z
  obtain ⟨aX1, aX1u, aX2, aX2u, aX3, aX3u, aX4, aX4u, aX5, aX5u, aG, aGu, aK, aKu⟩ := arms3 hp z
  have p2519 : (2:ℕ)^25*3^19 = 38999023360671744 := by norm_num
  have e5 : 9*(25363658807967835 + 2^25*3^19*z) - 1 = 228272929271710514 + 350991210246045696*z := by
    rw [p2519]; omega
  rw [e5] at aU5
  have h5c : 25363658807967835 + 2^25*3^19*z = 25363658807967835 + 38999023360671744*z := by
    rw [p2519]
  rw [h5c] at aH5
  have eX3 : P (1205142277529702 + 3^32*z) ↔ P (729*Y - 7) := eqv (yX3 z Y hYz)
  have eX5 : P (32538841493302138 + 3^35*z) ↔ P (19683*Y - 5) := eqv (yX5 z Y hYz)
  have eG : P (10846280497767367 + 3^34*z) ↔ P (6561*Y - 14) := eqv (yG z Y hYz)
  have tl : P (6561*Y - 14) ↔ P (9*(82 + 288*k) - 1) := by
    rw [hkz]
    exact eG.symm.trans (aGu.symm.trans (bG.symm.trans (aG.trans (aKu.symm.trans (bK.symm.trans
      (aK.trans (aH5.symm.trans (bH5.trans (aU5.trans aU.symm)))))))))
  have hd : P (82 + 288*k) ↔ P (4959433240865 + 3^27*z) := by
    rw [hkz]; exact aB.trans (aX1.symm.trans (bX1.trans aX1u))
  rcases j with jE | jD
  · exact hd.trans (aX2u.symm.trans (bX2.symm.trans (aX2.trans (aX3.symm.trans (bX3.trans
      (aX3u.trans (eX3.trans (jE.trans tl))))))))
  · exact hd.trans (aX4.symm.trans (bX4.trans (aX4u.trans (aX5.symm.trans (bX5.trans
      (aX5u.trans (eX5.trans (jD.trans tl))))))))

/-- **Row 314, height 41, shells `V = 3j + 10` with `3^(2j+8) w ≡ 23` or `31 (mod 32)`**. -/
theorem q314_a41_near_v4 (k n j w : ℕ) (h : 46 + 162*k = 2^41*n)
    (hs : 3^22*n + 1 = 2^(3*j+10)*w)
    (hZ : 3^(2*j+8)*w % 32 = 23 ∨ 3^(2*j+8)*w % 32 = 31)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rcases hZ with hz | hz <;> (rw [h0, Nat.mul_zero] at hz; exact absurd hz (by decide))
    · exact h0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2^(3*j+3)*w := ⟨_, rfl⟩
  have hs' : 31381059609*n + 1 = 128*Y := by
    rw [hY, show 128*(2^(3*j+3)*w) = 2^(3*j+10)*w by ring, ← hs]; norm_num
  have h' : 46 + 162*k = 2199023255552*n := by rw [h]; norm_num
  obtain ⟨z, -, hYz, hkz⟩ := coords k n Y h' hs'
  have jj : (P (729*Y - 7) ↔ P (6561*Y - 14)) ∨ (P (19683*Y - 5) ↔ P (6561*Y - 14)) := by
    have eu : P (6561*Y - 14) ↔ P (4*(3^(2*j+8)*w) - 7) := by rw [hY]; exact uside hp j w w1
    rcases hZ with h23 | h31
    · left
      have e := esideE hp j w w1
      rw [← hY] at e
      exact e.trans ((joinE hp _ h23).trans eu.symm)
    · right
      have e := esideD hp j w w1
      rw [← hY] at e
      exact e.trans ((joinD hp _ h31).trans eu.symm)
  exact core hp k z Y hYz hkz below jj


end CollatzConjecture.ThreeRow314Height41NearV4
