import Mathlib

/- Wallace/AMI/NMI/VI/pair-J-Dice-Rand/Gini finite algebra
(lean-a20636e58253, thinking-f notes n-c7f5c2478d n-14aadcc039
n-acd5affe7a n-c1914239fe n-5b24de0286). Abstract finite
arithmetic only; persistence/gamma NOT established. -/

namespace WallaceAmiViGini

/-- Wallace direction: same-same 30, row-same 60, col-same 40;
symmetric fixture 58/90; pair F1 at P=3/4, R=1/2. -/
theorem wallace_data :
    (30 : ℚ) / 60 = 1 / 2 ∧ (30 : ℚ) / 40 = 3 / 4 ∧
    (58 : ℚ) / 90 = 29 / 45 ∧
    2 * (3 / 4 : ℚ) * (1 / 2) / (3 / 4 + 1 / 2) = 3 / 5 ∧
    (1 / 2 : ℚ) < 3 / 5 ∧ (3 / 5 : ℚ) < 3 / 4 := by norm_num

/-- AMI at MI=1, E=1/4, maxH=2, meanH=3/2, minH=1; negative
fixture MI=1/8<E; NMI at MI=1 under max/mean/min. -/
theorem ami_nmi_data :
    (1 - 1 / 4 : ℚ) / (2 - 1 / 4) = 3 / 7 ∧
    (1 - 1 / 4 : ℚ) / (3 / 2 - 1 / 4) = 3 / 5 ∧
    (1 - 1 / 4 : ℚ) / (1 - 1 / 4) = 1 ∧
    (1 / 8 - 1 / 4 : ℚ) / (2 - 1 / 4) = -1 / 14 ∧
    (1 : ℚ) / 2 = 1 / 2 ∧ (1 : ℚ) / (3 / 2) = 2 / 3 ∧
    (1 : ℚ) / 1 = 1 := by norm_num

/-- VI=Hc+Hk-2I: (2,1,1) VI=1 NVI=1/2 at Hjoint=2; identical
(2,2,2) VI=0; independent (2,1,0) VI=3 NVI=1 at Hjoint=3. -/
theorem vi_data :
    (2 : ℚ) + 1 - 2 * 1 = 1 ∧ (1 : ℚ) / 2 = 1 / 2 ∧
    (2 : ℚ) + 2 - 2 * 2 = 0 ∧
    (2 : ℚ) + 1 - 2 * 0 = 3 ∧ (3 : ℚ) / 3 = 1 := by norm_num

/-- Pair TP58 FP32 FN32: J=58/122, Dice=116/180, Dice=2J/(1+J);
Rand TN=0 vs TN=68 padding. -/
theorem pair_j_dice_rand_data :
    (58 : ℚ) / 122 = 29 / 61 ∧ (116 : ℚ) / 180 = 29 / 45 ∧
    2 * (29 / 61 : ℚ) / (1 + 29 / 61) = 29 / 45 ∧
    (58 : ℚ) / 122 = 29 / 61 ∧
    ((58 : ℚ) + 68) / 190 = 63 / 95 := by norm_num

/-- Gini split 18/2, balanced binary, uniform 3-class; Simpson
concentration and inverse at 18/2. -/
theorem gini_data :
    1 - ((18 : ℚ) ^ 2 + 2 ^ 2) / 400 = 9 / 50 ∧
    1 - ((1 / 2 : ℚ) ^ 2 + (1 / 2) ^ 2) = 1 / 2 ∧
    1 - 3 * (1 / 3 : ℚ) ^ 2 = 2 / 3 ∧
    ((18 : ℚ) / 20) ^ 2 + (2 / 20) ^ 2 = 41 / 50 ∧
    1 / (41 / 50 : ℚ) = 50 / 41 ∧
    (18 : ℚ) / 20 = 9 / 10 := by norm_num

end WallaceAmiViGini
