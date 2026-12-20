import Collatz.Community.Ledger.Row314ResidualBuyerRank
import Collatz.Community.Ledger.Row314ExternalBudget

/-!
# Depth-12 donor: `Purchased` impossibility and edge iff

Part `lean-9a4cdda51126`, from note `n-2ed82c08d1`.

For `C(z) = 951038002 + 1266637395197952z` and
`B(z) = 964013266 + 1283918464548864z`, exact affine replay gives
`T^47(C) = T^28(B)` and `T^28(9B-1) = T^47(9C-1)`, hence
`Q P C ↔ Q P B` for `T`-invariant `P`.  Since `C % 576 = 370`,
`¬ Live C` and `External C`; for a Live buyer `B`, the residual-rank
edge and the external-rank edge for this donor are therefore
equivalent, both iff `previous C < previous B` or
`Supports previous C (previous B)`.  In particular `C` can never
witness `Row314ResidualBuyerRank.Purchased B`, which would require
the residual edge without the external edge.
-/

namespace CollatzConjecture.Depth12DonorPurchased

def COf (z : ℕ) : ℕ := 951038002 + 1266637395197952 * z

def BOf (z : ℕ) : ℕ := 964013266 + 1283918464548864 * z

theorem forms (z : ℕ) :
    COf z % 9 = 1 ∧ COf z % 576 = 370 ∧ BOf z % 576 = 82 ∧
    COf z < BOf z ∧ 0 < COf z := by
  unfold COf BOf
  omega

theorem not_live_C (z : ℕ) : ¬ Row314ResidualBuyerRank.Live (COf z) := by
  intro h
  have h1 := (Row314ResidualBuyerRank.live_facts h).1
  have h2 := (forms z).2.1
  omega

theorem external_C (z : ℕ) : Row314ExternalBudget.External (COf z) := by
  unfold Row314ExternalBudget.External
  have h2 := (forms z).2.1
  omega

theorem contact_C (z : ℕ) :
    shortcutStep^[47] (COf z) = 636176 + 847288609443 * z := by
  have s0 : shortcutStep (951038002 + 1266637395197952 * z) = 475519001 + 633318697598976 * z := by
    unfold shortcutStep
    rw [if_pos (by use 475519001 + 633318697598976 * z; omega)]
    omega
  have s1 : shortcutStep (475519001 + 633318697598976 * z) = 713278502 + 949978046398464 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s2 : shortcutStep (713278502 + 949978046398464 * z) = 356639251 + 474989023199232 * z := by
    unfold shortcutStep
    rw [if_pos (by use 356639251 + 474989023199232 * z; omega)]
    omega
  have s3 : shortcutStep (356639251 + 474989023199232 * z) = 534958877 + 712483534798848 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s4 : shortcutStep (534958877 + 712483534798848 * z) = 802438316 + 1068725302198272 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s5 : shortcutStep (802438316 + 1068725302198272 * z) = 401219158 + 534362651099136 * z := by
    unfold shortcutStep
    rw [if_pos (by use 401219158 + 534362651099136 * z; omega)]
    omega
  have s6 : shortcutStep (401219158 + 534362651099136 * z) = 200609579 + 267181325549568 * z := by
    unfold shortcutStep
    rw [if_pos (by use 200609579 + 267181325549568 * z; omega)]
    omega
  have s7 : shortcutStep (200609579 + 267181325549568 * z) = 300914369 + 400771988324352 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s8 : shortcutStep (300914369 + 400771988324352 * z) = 451371554 + 601157982486528 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s9 : shortcutStep (451371554 + 601157982486528 * z) = 225685777 + 300578991243264 * z := by
    unfold shortcutStep
    rw [if_pos (by use 225685777 + 300578991243264 * z; omega)]
    omega
  have s10 : shortcutStep (225685777 + 300578991243264 * z) = 338528666 + 450868486864896 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s11 : shortcutStep (338528666 + 450868486864896 * z) = 169264333 + 225434243432448 * z := by
    unfold shortcutStep
    rw [if_pos (by use 169264333 + 225434243432448 * z; omega)]
    omega
  have s12 : shortcutStep (169264333 + 225434243432448 * z) = 253896500 + 338151365148672 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s13 : shortcutStep (253896500 + 338151365148672 * z) = 126948250 + 169075682574336 * z := by
    unfold shortcutStep
    rw [if_pos (by use 126948250 + 169075682574336 * z; omega)]
    omega
  have s14 : shortcutStep (126948250 + 169075682574336 * z) = 63474125 + 84537841287168 * z := by
    unfold shortcutStep
    rw [if_pos (by use 63474125 + 84537841287168 * z; omega)]
    omega
  have s15 : shortcutStep (63474125 + 84537841287168 * z) = 95211188 + 126806761930752 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s16 : shortcutStep (95211188 + 126806761930752 * z) = 47605594 + 63403380965376 * z := by
    unfold shortcutStep
    rw [if_pos (by use 47605594 + 63403380965376 * z; omega)]
    omega
  have s17 : shortcutStep (47605594 + 63403380965376 * z) = 23802797 + 31701690482688 * z := by
    unfold shortcutStep
    rw [if_pos (by use 23802797 + 31701690482688 * z; omega)]
    omega
  have s18 : shortcutStep (23802797 + 31701690482688 * z) = 35704196 + 47552535724032 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s19 : shortcutStep (35704196 + 47552535724032 * z) = 17852098 + 23776267862016 * z := by
    unfold shortcutStep
    rw [if_pos (by use 17852098 + 23776267862016 * z; omega)]
    omega
  have s20 : shortcutStep (17852098 + 23776267862016 * z) = 8926049 + 11888133931008 * z := by
    unfold shortcutStep
    rw [if_pos (by use 8926049 + 11888133931008 * z; omega)]
    omega
  have s21 : shortcutStep (8926049 + 11888133931008 * z) = 13389074 + 17832200896512 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s22 : shortcutStep (13389074 + 17832200896512 * z) = 6694537 + 8916100448256 * z := by
    unfold shortcutStep
    rw [if_pos (by use 6694537 + 8916100448256 * z; omega)]
    omega
  have s23 : shortcutStep (6694537 + 8916100448256 * z) = 10041806 + 13374150672384 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s24 : shortcutStep (10041806 + 13374150672384 * z) = 5020903 + 6687075336192 * z := by
    unfold shortcutStep
    rw [if_pos (by use 5020903 + 6687075336192 * z; omega)]
    omega
  have s25 : shortcutStep (5020903 + 6687075336192 * z) = 7531355 + 10030613004288 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s26 : shortcutStep (7531355 + 10030613004288 * z) = 11297033 + 15045919506432 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s27 : shortcutStep (11297033 + 15045919506432 * z) = 16945550 + 22568879259648 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s28 : shortcutStep (16945550 + 22568879259648 * z) = 8472775 + 11284439629824 * z := by
    unfold shortcutStep
    rw [if_pos (by use 8472775 + 11284439629824 * z; omega)]
    omega
  have s29 : shortcutStep (8472775 + 11284439629824 * z) = 12709163 + 16926659444736 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s30 : shortcutStep (12709163 + 16926659444736 * z) = 19063745 + 25389989167104 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s31 : shortcutStep (19063745 + 25389989167104 * z) = 28595618 + 38084983750656 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s32 : shortcutStep (28595618 + 38084983750656 * z) = 14297809 + 19042491875328 * z := by
    unfold shortcutStep
    rw [if_pos (by use 14297809 + 19042491875328 * z; omega)]
    omega
  have s33 : shortcutStep (14297809 + 19042491875328 * z) = 21446714 + 28563737812992 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s34 : shortcutStep (21446714 + 28563737812992 * z) = 10723357 + 14281868906496 * z := by
    unfold shortcutStep
    rw [if_pos (by use 10723357 + 14281868906496 * z; omega)]
    omega
  have s35 : shortcutStep (10723357 + 14281868906496 * z) = 16085036 + 21422803359744 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s36 : shortcutStep (16085036 + 21422803359744 * z) = 8042518 + 10711401679872 * z := by
    unfold shortcutStep
    rw [if_pos (by use 8042518 + 10711401679872 * z; omega)]
    omega
  have s37 : shortcutStep (8042518 + 10711401679872 * z) = 4021259 + 5355700839936 * z := by
    unfold shortcutStep
    rw [if_pos (by use 4021259 + 5355700839936 * z; omega)]
    omega
  have s38 : shortcutStep (4021259 + 5355700839936 * z) = 6031889 + 8033551259904 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s39 : shortcutStep (6031889 + 8033551259904 * z) = 9047834 + 12050326889856 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s40 : shortcutStep (9047834 + 12050326889856 * z) = 4523917 + 6025163444928 * z := by
    unfold shortcutStep
    rw [if_pos (by use 4523917 + 6025163444928 * z; omega)]
    omega
  have s41 : shortcutStep (4523917 + 6025163444928 * z) = 6785876 + 9037745167392 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s42 : shortcutStep (6785876 + 9037745167392 * z) = 3392938 + 4518872583696 * z := by
    unfold shortcutStep
    rw [if_pos (by use 3392938 + 4518872583696 * z; omega)]
    omega
  have s43 : shortcutStep (3392938 + 4518872583696 * z) = 1696469 + 2259436291848 * z := by
    unfold shortcutStep
    rw [if_pos (by use 1696469 + 2259436291848 * z; omega)]
    omega
  have s44 : shortcutStep (1696469 + 2259436291848 * z) = 2544704 + 3389154437772 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s45 : shortcutStep (2544704 + 3389154437772 * z) = 1272352 + 1694577218886 * z := by
    unfold shortcutStep
    rw [if_pos (by use 1272352 + 1694577218886 * z; omega)]
    omega
  have s46 : shortcutStep (1272352 + 1694577218886 * z) = 636176 + 847288609443 * z := by
    unfold shortcutStep
    rw [if_pos (by use 636176 + 847288609443 * z; omega)]
    omega
  calc shortcutStep^[47] (COf z)
      = shortcutStep^[46] (475519001 + 633318697598976 * z) := by
        rw [Function.iterate_succ_apply]
        unfold COf
        rw [s0]
    _ = shortcutStep^[45] (713278502 + 949978046398464 * z) := by
        rw [Function.iterate_succ_apply, s1]
    _ = shortcutStep^[44] (356639251 + 474989023199232 * z) := by
        rw [Function.iterate_succ_apply, s2]
    _ = shortcutStep^[43] (534958877 + 712483534798848 * z) := by
        rw [Function.iterate_succ_apply, s3]
    _ = shortcutStep^[42] (802438316 + 1068725302198272 * z) := by
        rw [Function.iterate_succ_apply, s4]
    _ = shortcutStep^[41] (401219158 + 534362651099136 * z) := by
        rw [Function.iterate_succ_apply, s5]
    _ = shortcutStep^[40] (200609579 + 267181325549568 * z) := by
        rw [Function.iterate_succ_apply, s6]
    _ = shortcutStep^[39] (300914369 + 400771988324352 * z) := by
        rw [Function.iterate_succ_apply, s7]
    _ = shortcutStep^[38] (451371554 + 601157982486528 * z) := by
        rw [Function.iterate_succ_apply, s8]
    _ = shortcutStep^[37] (225685777 + 300578991243264 * z) := by
        rw [Function.iterate_succ_apply, s9]
    _ = shortcutStep^[36] (338528666 + 450868486864896 * z) := by
        rw [Function.iterate_succ_apply, s10]
    _ = shortcutStep^[35] (169264333 + 225434243432448 * z) := by
        rw [Function.iterate_succ_apply, s11]
    _ = shortcutStep^[34] (253896500 + 338151365148672 * z) := by
        rw [Function.iterate_succ_apply, s12]
    _ = shortcutStep^[33] (126948250 + 169075682574336 * z) := by
        rw [Function.iterate_succ_apply, s13]
    _ = shortcutStep^[32] (63474125 + 84537841287168 * z) := by
        rw [Function.iterate_succ_apply, s14]
    _ = shortcutStep^[31] (95211188 + 126806761930752 * z) := by
        rw [Function.iterate_succ_apply, s15]
    _ = shortcutStep^[30] (47605594 + 63403380965376 * z) := by
        rw [Function.iterate_succ_apply, s16]
    _ = shortcutStep^[29] (23802797 + 31701690482688 * z) := by
        rw [Function.iterate_succ_apply, s17]
    _ = shortcutStep^[28] (35704196 + 47552535724032 * z) := by
        rw [Function.iterate_succ_apply, s18]
    _ = shortcutStep^[27] (17852098 + 23776267862016 * z) := by
        rw [Function.iterate_succ_apply, s19]
    _ = shortcutStep^[26] (8926049 + 11888133931008 * z) := by
        rw [Function.iterate_succ_apply, s20]
    _ = shortcutStep^[25] (13389074 + 17832200896512 * z) := by
        rw [Function.iterate_succ_apply, s21]
    _ = shortcutStep^[24] (6694537 + 8916100448256 * z) := by
        rw [Function.iterate_succ_apply, s22]
    _ = shortcutStep^[23] (10041806 + 13374150672384 * z) := by
        rw [Function.iterate_succ_apply, s23]
    _ = shortcutStep^[22] (5020903 + 6687075336192 * z) := by
        rw [Function.iterate_succ_apply, s24]
    _ = shortcutStep^[21] (7531355 + 10030613004288 * z) := by
        rw [Function.iterate_succ_apply, s25]
    _ = shortcutStep^[20] (11297033 + 15045919506432 * z) := by
        rw [Function.iterate_succ_apply, s26]
    _ = shortcutStep^[19] (16945550 + 22568879259648 * z) := by
        rw [Function.iterate_succ_apply, s27]
    _ = shortcutStep^[18] (8472775 + 11284439629824 * z) := by
        rw [Function.iterate_succ_apply, s28]
    _ = shortcutStep^[17] (12709163 + 16926659444736 * z) := by
        rw [Function.iterate_succ_apply, s29]
    _ = shortcutStep^[16] (19063745 + 25389989167104 * z) := by
        rw [Function.iterate_succ_apply, s30]
    _ = shortcutStep^[15] (28595618 + 38084983750656 * z) := by
        rw [Function.iterate_succ_apply, s31]
    _ = shortcutStep^[14] (14297809 + 19042491875328 * z) := by
        rw [Function.iterate_succ_apply, s32]
    _ = shortcutStep^[13] (21446714 + 28563737812992 * z) := by
        rw [Function.iterate_succ_apply, s33]
    _ = shortcutStep^[12] (10723357 + 14281868906496 * z) := by
        rw [Function.iterate_succ_apply, s34]
    _ = shortcutStep^[11] (16085036 + 21422803359744 * z) := by
        rw [Function.iterate_succ_apply, s35]
    _ = shortcutStep^[10] (8042518 + 10711401679872 * z) := by
        rw [Function.iterate_succ_apply, s36]
    _ = shortcutStep^[9] (4021259 + 5355700839936 * z) := by
        rw [Function.iterate_succ_apply, s37]
    _ = shortcutStep^[8] (6031889 + 8033551259904 * z) := by
        rw [Function.iterate_succ_apply, s38]
    _ = shortcutStep^[7] (9047834 + 12050326889856 * z) := by
        rw [Function.iterate_succ_apply, s39]
    _ = shortcutStep^[6] (4523917 + 6025163444928 * z) := by
        rw [Function.iterate_succ_apply, s40]
    _ = shortcutStep^[5] (6785876 + 9037745167392 * z) := by
        rw [Function.iterate_succ_apply, s41]
    _ = shortcutStep^[4] (3392938 + 4518872583696 * z) := by
        rw [Function.iterate_succ_apply, s42]
    _ = shortcutStep^[3] (1696469 + 2259436291848 * z) := by
        rw [Function.iterate_succ_apply, s43]
    _ = shortcutStep^[2] (2544704 + 3389154437772 * z) := by
        rw [Function.iterate_succ_apply, s44]
    _ = shortcutStep^[1] (1272352 + 1694577218886 * z) := by
        rw [Function.iterate_succ_apply, s45]
    _ = 636176 + 847288609443 * z := by
        rw [Function.iterate_succ_apply, s46]
        rfl

theorem contact_B (z : ℕ) :
    shortcutStep^[28] (BOf z) = 636176 + 847288609443 * z := by
  have s0 : shortcutStep (964013266 + 1283918464548864 * z) = 482006633 + 641959232274432 * z := by
    unfold shortcutStep
    rw [if_pos (by use 482006633 + 641959232274432 * z; omega)]
    omega
  have s1 : shortcutStep (482006633 + 641959232274432 * z) = 723009950 + 962938848411648 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s2 : shortcutStep (723009950 + 962938848411648 * z) = 361504975 + 481469424205824 * z := by
    unfold shortcutStep
    rw [if_pos (by use 361504975 + 481469424205824 * z; omega)]
    omega
  have s3 : shortcutStep (361504975 + 481469424205824 * z) = 542257463 + 722204136308736 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s4 : shortcutStep (542257463 + 722204136308736 * z) = 813386195 + 1083306204463104 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s5 : shortcutStep (813386195 + 1083306204463104 * z) = 1220079293 + 1624959306694656 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s6 : shortcutStep (1220079293 + 1624959306694656 * z) = 1830118940 + 2437438960041984 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s7 : shortcutStep (1830118940 + 2437438960041984 * z) = 915059470 + 1218719480020992 * z := by
    unfold shortcutStep
    rw [if_pos (by use 915059470 + 1218719480020992 * z; omega)]
    omega
  have s8 : shortcutStep (915059470 + 1218719480020992 * z) = 457529735 + 609359740010496 * z := by
    unfold shortcutStep
    rw [if_pos (by use 457529735 + 609359740010496 * z; omega)]
    omega
  have s9 : shortcutStep (457529735 + 609359740010496 * z) = 686294603 + 914039610015744 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s10 : shortcutStep (686294603 + 914039610015744 * z) = 1029441905 + 1371059415023616 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s11 : shortcutStep (1029441905 + 1371059415023616 * z) = 1544162858 + 2056589122535424 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s12 : shortcutStep (1544162858 + 2056589122535424 * z) = 772081429 + 1028294561267712 * z := by
    unfold shortcutStep
    rw [if_pos (by use 772081429 + 1028294561267712 * z; omega)]
    omega
  have s13 : shortcutStep (772081429 + 1028294561267712 * z) = 1158122144 + 1542441841901568 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s14 : shortcutStep (1158122144 + 1542441841901568 * z) = 579061072 + 771220920950784 * z := by
    unfold shortcutStep
    rw [if_pos (by use 579061072 + 771220920950784 * z; omega)]
    omega
  have s15 : shortcutStep (579061072 + 771220920950784 * z) = 289530536 + 385610460475392 * z := by
    unfold shortcutStep
    rw [if_pos (by use 289530536 + 385610460475392 * z; omega)]
    omega
  have s16 : shortcutStep (289530536 + 385610460475392 * z) = 144765268 + 192805230237696 * z := by
    unfold shortcutStep
    rw [if_pos (by use 144765268 + 192805230237696 * z; omega)]
    omega
  have s17 : shortcutStep (144765268 + 192805230237696 * z) = 72382634 + 96402615118848 * z := by
    unfold shortcutStep
    rw [if_pos (by use 72382634 + 96402615118848 * z; omega)]
    omega
  have s18 : shortcutStep (72382634 + 96402615118848 * z) = 36191317 + 48201307559424 * z := by
    unfold shortcutStep
    rw [if_pos (by use 36191317 + 48201307559424 * z; omega)]
    omega
  have s19 : shortcutStep (36191317 + 48201307559424 * z) = 54286976 + 72301961339136 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s20 : shortcutStep (54286976 + 72301961339136 * z) = 27143488 + 36150980669568 * z := by
    unfold shortcutStep
    rw [if_pos (by use 27143488 + 36150980669568 * z; omega)]
    omega
  have s21 : shortcutStep (27143488 + 36150980669568 * z) = 13571744 + 18075490334784 * z := by
    unfold shortcutStep
    rw [if_pos (by use 13571744 + 18075490334784 * z; omega)]
    omega
  have s22 : shortcutStep (13571744 + 18075490334784 * z) = 6785872 + 9037745167392 * z := by
    unfold shortcutStep
    rw [if_pos (by use 6785872 + 9037745167392 * z; omega)]
    omega
  have s23 : shortcutStep (6785872 + 9037745167392 * z) = 3392936 + 4518872583696 * z := by
    unfold shortcutStep
    rw [if_pos (by use 3392936 + 4518872583696 * z; omega)]
    omega
  have s24 : shortcutStep (3392936 + 4518872583696 * z) = 1696468 + 2259436291848 * z := by
    unfold shortcutStep
    rw [if_pos (by use 1696468 + 2259436291848 * z; omega)]
    omega
  have s25 : shortcutStep (1696468 + 2259436291848 * z) = 848234 + 1129718145924 * z := by
    unfold shortcutStep
    rw [if_pos (by use 848234 + 1129718145924 * z; omega)]
    omega
  have s26 : shortcutStep (848234 + 1129718145924 * z) = 424117 + 564859072962 * z := by
    unfold shortcutStep
    rw [if_pos (by use 424117 + 564859072962 * z; omega)]
    omega
  have s27 : shortcutStep (424117 + 564859072962 * z) = 636176 + 847288609443 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  calc shortcutStep^[28] (BOf z)
      = shortcutStep^[27] (482006633 + 641959232274432 * z) := by
        rw [Function.iterate_succ_apply]
        unfold BOf
        rw [s0]
    _ = shortcutStep^[26] (723009950 + 962938848411648 * z) := by
        rw [Function.iterate_succ_apply, s1]
    _ = shortcutStep^[25] (361504975 + 481469424205824 * z) := by
        rw [Function.iterate_succ_apply, s2]
    _ = shortcutStep^[24] (542257463 + 722204136308736 * z) := by
        rw [Function.iterate_succ_apply, s3]
    _ = shortcutStep^[23] (813386195 + 1083306204463104 * z) := by
        rw [Function.iterate_succ_apply, s4]
    _ = shortcutStep^[22] (1220079293 + 1624959306694656 * z) := by
        rw [Function.iterate_succ_apply, s5]
    _ = shortcutStep^[21] (1830118940 + 2437438960041984 * z) := by
        rw [Function.iterate_succ_apply, s6]
    _ = shortcutStep^[20] (915059470 + 1218719480020992 * z) := by
        rw [Function.iterate_succ_apply, s7]
    _ = shortcutStep^[19] (457529735 + 609359740010496 * z) := by
        rw [Function.iterate_succ_apply, s8]
    _ = shortcutStep^[18] (686294603 + 914039610015744 * z) := by
        rw [Function.iterate_succ_apply, s9]
    _ = shortcutStep^[17] (1029441905 + 1371059415023616 * z) := by
        rw [Function.iterate_succ_apply, s10]
    _ = shortcutStep^[16] (1544162858 + 2056589122535424 * z) := by
        rw [Function.iterate_succ_apply, s11]
    _ = shortcutStep^[15] (772081429 + 1028294561267712 * z) := by
        rw [Function.iterate_succ_apply, s12]
    _ = shortcutStep^[14] (1158122144 + 1542441841901568 * z) := by
        rw [Function.iterate_succ_apply, s13]
    _ = shortcutStep^[13] (579061072 + 771220920950784 * z) := by
        rw [Function.iterate_succ_apply, s14]
    _ = shortcutStep^[12] (289530536 + 385610460475392 * z) := by
        rw [Function.iterate_succ_apply, s15]
    _ = shortcutStep^[11] (144765268 + 192805230237696 * z) := by
        rw [Function.iterate_succ_apply, s16]
    _ = shortcutStep^[10] (72382634 + 96402615118848 * z) := by
        rw [Function.iterate_succ_apply, s17]
    _ = shortcutStep^[9] (36191317 + 48201307559424 * z) := by
        rw [Function.iterate_succ_apply, s18]
    _ = shortcutStep^[8] (54286976 + 72301961339136 * z) := by
        rw [Function.iterate_succ_apply, s19]
    _ = shortcutStep^[7] (27143488 + 36150980669568 * z) := by
        rw [Function.iterate_succ_apply, s20]
    _ = shortcutStep^[6] (13571744 + 18075490334784 * z) := by
        rw [Function.iterate_succ_apply, s21]
    _ = shortcutStep^[5] (6785872 + 9037745167392 * z) := by
        rw [Function.iterate_succ_apply, s22]
    _ = shortcutStep^[4] (3392936 + 4518872583696 * z) := by
        rw [Function.iterate_succ_apply, s23]
    _ = shortcutStep^[3] (1696468 + 2259436291848 * z) := by
        rw [Function.iterate_succ_apply, s24]
    _ = shortcutStep^[2] (848234 + 1129718145924 * z) := by
        rw [Function.iterate_succ_apply, s25]
    _ = shortcutStep^[1] (424117 + 564859072962 * z) := by
        rw [Function.iterate_succ_apply, s26]
    _ = 636176 + 847288609443 * z := by
        rw [Function.iterate_succ_apply, s27]
        rfl

theorem contact_9B (z : ℕ) :
    shortcutStep^[28] (9 * BOf z - 1) = 4173947398 + 5559060566555523 * z := by
  have s0 : shortcutStep (8676119393 + 11555266180939776 * z) = 13014179090 + 17332899271409664 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s1 : shortcutStep (13014179090 + 17332899271409664 * z) = 6507089545 + 8666449635704832 * z := by
    unfold shortcutStep
    rw [if_pos (by use 6507089545 + 8666449635704832 * z; omega)]
    omega
  have s2 : shortcutStep (6507089545 + 8666449635704832 * z) = 9760634318 + 12999674453557248 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s3 : shortcutStep (9760634318 + 12999674453557248 * z) = 4880317159 + 6499837226778624 * z := by
    unfold shortcutStep
    rw [if_pos (by use 4880317159 + 6499837226778624 * z; omega)]
    omega
  have s4 : shortcutStep (4880317159 + 6499837226778624 * z) = 7320475739 + 9749755840167936 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s5 : shortcutStep (7320475739 + 9749755840167936 * z) = 10980713609 + 14624633760251904 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s6 : shortcutStep (10980713609 + 14624633760251904 * z) = 16471070414 + 21936950640377856 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s7 : shortcutStep (16471070414 + 21936950640377856 * z) = 8235535207 + 10968475320188928 * z := by
    unfold shortcutStep
    rw [if_pos (by use 8235535207 + 10968475320188928 * z; omega)]
    omega
  have s8 : shortcutStep (8235535207 + 10968475320188928 * z) = 12353302811 + 16452712980283392 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s9 : shortcutStep (12353302811 + 16452712980283392 * z) = 18529954217 + 24679069470425088 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s10 : shortcutStep (18529954217 + 24679069470425088 * z) = 27794931326 + 37018604205637632 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s11 : shortcutStep (27794931326 + 37018604205637632 * z) = 13897465663 + 18509302102818816 * z := by
    unfold shortcutStep
    rw [if_pos (by use 13897465663 + 18509302102818816 * z; omega)]
    omega
  have s12 : shortcutStep (13897465663 + 18509302102818816 * z) = 20846198495 + 27763953154228224 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s13 : shortcutStep (20846198495 + 27763953154228224 * z) = 31269297743 + 41645929731342336 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s14 : shortcutStep (31269297743 + 41645929731342336 * z) = 46903946615 + 62468894597013504 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s15 : shortcutStep (46903946615 + 62468894597013504 * z) = 70355919923 + 93703341895520256 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s16 : shortcutStep (70355919923 + 93703341895520256 * z) = 105533879885 + 140555012843280384 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s17 : shortcutStep (105533879885 + 140555012843280384 * z) = 158300819828 + 210832519264920576 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s18 : shortcutStep (158300819828 + 210832519264920576 * z) = 79150409914 + 105416259632460288 * z := by
    unfold shortcutStep
    rw [if_pos (by use 79150409914 + 105416259632460288 * z; omega)]
    omega
  have s19 : shortcutStep (79150409914 + 105416259632460288 * z) = 39575204957 + 52708129816230144 * z := by
    unfold shortcutStep
    rw [if_pos (by use 39575204957 + 52708129816230144 * z; omega)]
    omega
  have s20 : shortcutStep (39575204957 + 52708129816230144 * z) = 59362807436 + 79062194724345216 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s21 : shortcutStep (59362807436 + 79062194724345216 * z) = 29681403718 + 39531097362172608 * z := by
    unfold shortcutStep
    rw [if_pos (by use 29681403718 + 39531097362172608 * z; omega)]
    omega
  have s22 : shortcutStep (29681403718 + 39531097362172608 * z) = 14840701859 + 19765548681086304 * z := by
    unfold shortcutStep
    rw [if_pos (by use 14840701859 + 19765548681086304 * z; omega)]
    omega
  have s23 : shortcutStep (14840701859 + 19765548681086304 * z) = 22261052789 + 29648323021629456 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s24 : shortcutStep (22261052789 + 29648323021629456 * z) = 33391579184 + 44472484532444184 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s25 : shortcutStep (33391579184 + 44472484532444184 * z) = 16695789592 + 22236242266222092 * z := by
    unfold shortcutStep
    rw [if_pos (by use 16695789592 + 22236242266222092 * z; omega)]
    omega
  have s26 : shortcutStep (16695789592 + 22236242266222092 * z) = 8347894796 + 11118121133111046 * z := by
    unfold shortcutStep
    rw [if_pos (by use 8347894796 + 11118121133111046 * z; omega)]
    omega
  have s27 : shortcutStep (8347894796 + 11118121133111046 * z) = 4173947398 + 5559060566555523 * z := by
    unfold shortcutStep
    rw [if_pos (by use 4173947398 + 5559060566555523 * z; omega)]
    omega
  calc shortcutStep^[28] (9 * BOf z - 1)
      = shortcutStep^[27] (13014179090 + 17332899271409664 * z) := by
        rw [Function.iterate_succ_apply]
        have : 9 * BOf z - 1 = 8676119393 + 11555266180939776 * z := by
          unfold BOf; omega
        rw [this]
        rw [s0]
    _ = shortcutStep^[26] (6507089545 + 8666449635704832 * z) := by
        rw [Function.iterate_succ_apply, s1]
    _ = shortcutStep^[25] (9760634318 + 12999674453557248 * z) := by
        rw [Function.iterate_succ_apply, s2]
    _ = shortcutStep^[24] (4880317159 + 6499837226778624 * z) := by
        rw [Function.iterate_succ_apply, s3]
    _ = shortcutStep^[23] (7320475739 + 9749755840167936 * z) := by
        rw [Function.iterate_succ_apply, s4]
    _ = shortcutStep^[22] (10980713609 + 14624633760251904 * z) := by
        rw [Function.iterate_succ_apply, s5]
    _ = shortcutStep^[21] (16471070414 + 21936950640377856 * z) := by
        rw [Function.iterate_succ_apply, s6]
    _ = shortcutStep^[20] (8235535207 + 10968475320188928 * z) := by
        rw [Function.iterate_succ_apply, s7]
    _ = shortcutStep^[19] (12353302811 + 16452712980283392 * z) := by
        rw [Function.iterate_succ_apply, s8]
    _ = shortcutStep^[18] (18529954217 + 24679069470425088 * z) := by
        rw [Function.iterate_succ_apply, s9]
    _ = shortcutStep^[17] (27794931326 + 37018604205637632 * z) := by
        rw [Function.iterate_succ_apply, s10]
    _ = shortcutStep^[16] (13897465663 + 18509302102818816 * z) := by
        rw [Function.iterate_succ_apply, s11]
    _ = shortcutStep^[15] (20846198495 + 27763953154228224 * z) := by
        rw [Function.iterate_succ_apply, s12]
    _ = shortcutStep^[14] (31269297743 + 41645929731342336 * z) := by
        rw [Function.iterate_succ_apply, s13]
    _ = shortcutStep^[13] (46903946615 + 62468894597013504 * z) := by
        rw [Function.iterate_succ_apply, s14]
    _ = shortcutStep^[12] (70355919923 + 93703341895520256 * z) := by
        rw [Function.iterate_succ_apply, s15]
    _ = shortcutStep^[11] (105533879885 + 140555012843280384 * z) := by
        rw [Function.iterate_succ_apply, s16]
    _ = shortcutStep^[10] (158300819828 + 210832519264920576 * z) := by
        rw [Function.iterate_succ_apply, s17]
    _ = shortcutStep^[9] (79150409914 + 105416259632460288 * z) := by
        rw [Function.iterate_succ_apply, s18]
    _ = shortcutStep^[8] (39575204957 + 52708129816230144 * z) := by
        rw [Function.iterate_succ_apply, s19]
    _ = shortcutStep^[7] (59362807436 + 79062194724345216 * z) := by
        rw [Function.iterate_succ_apply, s20]
    _ = shortcutStep^[6] (29681403718 + 39531097362172608 * z) := by
        rw [Function.iterate_succ_apply, s21]
    _ = shortcutStep^[5] (14840701859 + 19765548681086304 * z) := by
        rw [Function.iterate_succ_apply, s22]
    _ = shortcutStep^[4] (22261052789 + 29648323021629456 * z) := by
        rw [Function.iterate_succ_apply, s23]
    _ = shortcutStep^[3] (33391579184 + 44472484532444184 * z) := by
        rw [Function.iterate_succ_apply, s24]
    _ = shortcutStep^[2] (16695789592 + 22236242266222092 * z) := by
        rw [Function.iterate_succ_apply, s25]
    _ = shortcutStep^[1] (8347894796 + 11118121133111046 * z) := by
        rw [Function.iterate_succ_apply, s26]
    _ = 4173947398 + 5559060566555523 * z := by
        rw [Function.iterate_succ_apply, s27]
        rfl

theorem contact_9C (z : ℕ) :
    shortcutStep^[47] (9 * COf z - 1) = 4173947398 + 5559060566555523 * z := by
  have s0 : shortcutStep (8559342017 + 11399736556781568 * z) = 12839013026 + 17099604835172352 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s1 : shortcutStep (12839013026 + 17099604835172352 * z) = 6419506513 + 8549802417586176 * z := by
    unfold shortcutStep
    rw [if_pos (by use 6419506513 + 8549802417586176 * z; omega)]
    omega
  have s2 : shortcutStep (6419506513 + 8549802417586176 * z) = 9629259770 + 12824703626379264 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s3 : shortcutStep (9629259770 + 12824703626379264 * z) = 4814629885 + 6412351813189632 * z := by
    unfold shortcutStep
    rw [if_pos (by use 4814629885 + 6412351813189632 * z; omega)]
    omega
  have s4 : shortcutStep (4814629885 + 6412351813189632 * z) = 7221944828 + 9618527719784448 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s5 : shortcutStep (7221944828 + 9618527719784448 * z) = 3610972414 + 4809263859892224 * z := by
    unfold shortcutStep
    rw [if_pos (by use 3610972414 + 4809263859892224 * z; omega)]
    omega
  have s6 : shortcutStep (3610972414 + 4809263859892224 * z) = 1805486207 + 2404631929946112 * z := by
    unfold shortcutStep
    rw [if_pos (by use 1805486207 + 2404631929946112 * z; omega)]
    omega
  have s7 : shortcutStep (1805486207 + 2404631929946112 * z) = 2708229311 + 3606947894919168 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s8 : shortcutStep (2708229311 + 3606947894919168 * z) = 4062343967 + 5410421842378752 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s9 : shortcutStep (4062343967 + 5410421842378752 * z) = 6093515951 + 8115632763568128 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s10 : shortcutStep (6093515951 + 8115632763568128 * z) = 9140273927 + 12173449145352192 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s11 : shortcutStep (9140273927 + 12173449145352192 * z) = 13710410891 + 18260173718028288 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s12 : shortcutStep (13710410891 + 18260173718028288 * z) = 20565616337 + 27390260577042432 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s13 : shortcutStep (20565616337 + 27390260577042432 * z) = 30848424506 + 41085390865563648 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s14 : shortcutStep (30848424506 + 41085390865563648 * z) = 15424212253 + 20542695432781824 * z := by
    unfold shortcutStep
    rw [if_pos (by use 15424212253 + 20542695432781824 * z; omega)]
    omega
  have s15 : shortcutStep (15424212253 + 20542695432781824 * z) = 23136318380 + 30814043149172736 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s16 : shortcutStep (23136318380 + 30814043149172736 * z) = 11568159190 + 15407021574586368 * z := by
    unfold shortcutStep
    rw [if_pos (by use 11568159190 + 15407021574586368 * z; omega)]
    omega
  have s17 : shortcutStep (11568159190 + 15407021574586368 * z) = 5784079595 + 7703510787293184 * z := by
    unfold shortcutStep
    rw [if_pos (by use 5784079595 + 7703510787293184 * z; omega)]
    omega
  have s18 : shortcutStep (5784079595 + 7703510787293184 * z) = 8676119393 + 11555266180939776 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s19 : shortcutStep (8676119393 + 11555266180939776 * z) = 13014179090 + 17332899271409664 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s20 : shortcutStep (13014179090 + 17332899271409664 * z) = 6507089545 + 8666449635704832 * z := by
    unfold shortcutStep
    rw [if_pos (by use 6507089545 + 8666449635704832 * z; omega)]
    omega
  have s21 : shortcutStep (6507089545 + 8666449635704832 * z) = 9760634318 + 12999674453557248 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s22 : shortcutStep (9760634318 + 12999674453557248 * z) = 4880317159 + 6499837226778624 * z := by
    unfold shortcutStep
    rw [if_pos (by use 4880317159 + 6499837226778624 * z; omega)]
    omega
  have s23 : shortcutStep (4880317159 + 6499837226778624 * z) = 7320475739 + 9749755840167936 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s24 : shortcutStep (7320475739 + 9749755840167936 * z) = 10980713609 + 14624633760251904 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s25 : shortcutStep (10980713609 + 14624633760251904 * z) = 16471070414 + 21936950640377856 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s26 : shortcutStep (16471070414 + 21936950640377856 * z) = 8235535207 + 10968475320188928 * z := by
    unfold shortcutStep
    rw [if_pos (by use 8235535207 + 10968475320188928 * z; omega)]
    omega
  have s27 : shortcutStep (8235535207 + 10968475320188928 * z) = 12353302811 + 16452712980283392 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s28 : shortcutStep (12353302811 + 16452712980283392 * z) = 18529954217 + 24679069470425088 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s29 : shortcutStep (18529954217 + 24679069470425088 * z) = 27794931326 + 37018604205637632 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s30 : shortcutStep (27794931326 + 37018604205637632 * z) = 13897465663 + 18509302102818816 * z := by
    unfold shortcutStep
    rw [if_pos (by use 13897465663 + 18509302102818816 * z; omega)]
    omega
  have s31 : shortcutStep (13897465663 + 18509302102818816 * z) = 20846198495 + 27763953154228224 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s32 : shortcutStep (20846198495 + 27763953154228224 * z) = 31269297743 + 41645929731342336 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s33 : shortcutStep (31269297743 + 41645929731342336 * z) = 46903946615 + 62468894597013504 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s34 : shortcutStep (46903946615 + 62468894597013504 * z) = 70355919923 + 93703341895520256 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s35 : shortcutStep (70355919923 + 93703341895520256 * z) = 105533879885 + 140555012843280384 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s36 : shortcutStep (105533879885 + 140555012843280384 * z) = 158300819828 + 210832519264920576 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s37 : shortcutStep (158300819828 + 210832519264920576 * z) = 79150409914 + 105416259632460288 * z := by
    unfold shortcutStep
    rw [if_pos (by use 79150409914 + 105416259632460288 * z; omega)]
    omega
  have s38 : shortcutStep (79150409914 + 105416259632460288 * z) = 39575204957 + 52708129816230144 * z := by
    unfold shortcutStep
    rw [if_pos (by use 39575204957 + 52708129816230144 * z; omega)]
    omega
  have s39 : shortcutStep (39575204957 + 52708129816230144 * z) = 59362807436 + 79062194724345216 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s40 : shortcutStep (59362807436 + 79062194724345216 * z) = 29681403718 + 39531097362172608 * z := by
    unfold shortcutStep
    rw [if_pos (by use 29681403718 + 39531097362172608 * z; omega)]
    omega
  have s41 : shortcutStep (29681403718 + 39531097362172608 * z) = 14840701859 + 19765548681086304 * z := by
    unfold shortcutStep
    rw [if_pos (by use 14840701859 + 19765548681086304 * z; omega)]
    omega
  have s42 : shortcutStep (14840701859 + 19765548681086304 * z) = 22261052789 + 29648323021629456 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s43 : shortcutStep (22261052789 + 29648323021629456 * z) = 33391579184 + 44472484532444184 * z := by
    unfold shortcutStep
    rw [if_neg (by rintro ⟨r, hr⟩; omega)]
    omega
  have s44 : shortcutStep (33391579184 + 44472484532444184 * z) = 16695789592 + 22236242266222092 * z := by
    unfold shortcutStep
    rw [if_pos (by use 16695789592 + 22236242266222092 * z; omega)]
    omega
  have s45 : shortcutStep (16695789592 + 22236242266222092 * z) = 8347894796 + 11118121133111046 * z := by
    unfold shortcutStep
    rw [if_pos (by use 8347894796 + 11118121133111046 * z; omega)]
    omega
  have s46 : shortcutStep (8347894796 + 11118121133111046 * z) = 4173947398 + 5559060566555523 * z := by
    unfold shortcutStep
    rw [if_pos (by use 4173947398 + 5559060566555523 * z; omega)]
    omega
  calc shortcutStep^[47] (9 * COf z - 1)
      = shortcutStep^[46] (12839013026 + 17099604835172352 * z) := by
        rw [Function.iterate_succ_apply]
        have : 9 * COf z - 1 = 8559342017 + 11399736556781568 * z := by
          unfold COf; omega
        rw [this]
        rw [s0]
    _ = shortcutStep^[45] (6419506513 + 8549802417586176 * z) := by
        rw [Function.iterate_succ_apply, s1]
    _ = shortcutStep^[44] (9629259770 + 12824703626379264 * z) := by
        rw [Function.iterate_succ_apply, s2]
    _ = shortcutStep^[43] (4814629885 + 6412351813189632 * z) := by
        rw [Function.iterate_succ_apply, s3]
    _ = shortcutStep^[42] (7221944828 + 9618527719784448 * z) := by
        rw [Function.iterate_succ_apply, s4]
    _ = shortcutStep^[41] (3610972414 + 4809263859892224 * z) := by
        rw [Function.iterate_succ_apply, s5]
    _ = shortcutStep^[40] (1805486207 + 2404631929946112 * z) := by
        rw [Function.iterate_succ_apply, s6]
    _ = shortcutStep^[39] (2708229311 + 3606947894919168 * z) := by
        rw [Function.iterate_succ_apply, s7]
    _ = shortcutStep^[38] (4062343967 + 5410421842378752 * z) := by
        rw [Function.iterate_succ_apply, s8]
    _ = shortcutStep^[37] (6093515951 + 8115632763568128 * z) := by
        rw [Function.iterate_succ_apply, s9]
    _ = shortcutStep^[36] (9140273927 + 12173449145352192 * z) := by
        rw [Function.iterate_succ_apply, s10]
    _ = shortcutStep^[35] (13710410891 + 18260173718028288 * z) := by
        rw [Function.iterate_succ_apply, s11]
    _ = shortcutStep^[34] (20565616337 + 27390260577042432 * z) := by
        rw [Function.iterate_succ_apply, s12]
    _ = shortcutStep^[33] (30848424506 + 41085390865563648 * z) := by
        rw [Function.iterate_succ_apply, s13]
    _ = shortcutStep^[32] (15424212253 + 20542695432781824 * z) := by
        rw [Function.iterate_succ_apply, s14]
    _ = shortcutStep^[31] (23136318380 + 30814043149172736 * z) := by
        rw [Function.iterate_succ_apply, s15]
    _ = shortcutStep^[30] (11568159190 + 15407021574586368 * z) := by
        rw [Function.iterate_succ_apply, s16]
    _ = shortcutStep^[29] (5784079595 + 7703510787293184 * z) := by
        rw [Function.iterate_succ_apply, s17]
    _ = shortcutStep^[28] (8676119393 + 11555266180939776 * z) := by
        rw [Function.iterate_succ_apply, s18]
    _ = shortcutStep^[27] (13014179090 + 17332899271409664 * z) := by
        rw [Function.iterate_succ_apply, s19]
    _ = shortcutStep^[26] (6507089545 + 8666449635704832 * z) := by
        rw [Function.iterate_succ_apply, s20]
    _ = shortcutStep^[25] (9760634318 + 12999674453557248 * z) := by
        rw [Function.iterate_succ_apply, s21]
    _ = shortcutStep^[24] (4880317159 + 6499837226778624 * z) := by
        rw [Function.iterate_succ_apply, s22]
    _ = shortcutStep^[23] (7320475739 + 9749755840167936 * z) := by
        rw [Function.iterate_succ_apply, s23]
    _ = shortcutStep^[22] (10980713609 + 14624633760251904 * z) := by
        rw [Function.iterate_succ_apply, s24]
    _ = shortcutStep^[21] (16471070414 + 21936950640377856 * z) := by
        rw [Function.iterate_succ_apply, s25]
    _ = shortcutStep^[20] (8235535207 + 10968475320188928 * z) := by
        rw [Function.iterate_succ_apply, s26]
    _ = shortcutStep^[19] (12353302811 + 16452712980283392 * z) := by
        rw [Function.iterate_succ_apply, s27]
    _ = shortcutStep^[18] (18529954217 + 24679069470425088 * z) := by
        rw [Function.iterate_succ_apply, s28]
    _ = shortcutStep^[17] (27794931326 + 37018604205637632 * z) := by
        rw [Function.iterate_succ_apply, s29]
    _ = shortcutStep^[16] (13897465663 + 18509302102818816 * z) := by
        rw [Function.iterate_succ_apply, s30]
    _ = shortcutStep^[15] (20846198495 + 27763953154228224 * z) := by
        rw [Function.iterate_succ_apply, s31]
    _ = shortcutStep^[14] (31269297743 + 41645929731342336 * z) := by
        rw [Function.iterate_succ_apply, s32]
    _ = shortcutStep^[13] (46903946615 + 62468894597013504 * z) := by
        rw [Function.iterate_succ_apply, s33]
    _ = shortcutStep^[12] (70355919923 + 93703341895520256 * z) := by
        rw [Function.iterate_succ_apply, s34]
    _ = shortcutStep^[11] (105533879885 + 140555012843280384 * z) := by
        rw [Function.iterate_succ_apply, s35]
    _ = shortcutStep^[10] (158300819828 + 210832519264920576 * z) := by
        rw [Function.iterate_succ_apply, s36]
    _ = shortcutStep^[9] (79150409914 + 105416259632460288 * z) := by
        rw [Function.iterate_succ_apply, s37]
    _ = shortcutStep^[8] (39575204957 + 52708129816230144 * z) := by
        rw [Function.iterate_succ_apply, s38]
    _ = shortcutStep^[7] (59362807436 + 79062194724345216 * z) := by
        rw [Function.iterate_succ_apply, s39]
    _ = shortcutStep^[6] (29681403718 + 39531097362172608 * z) := by
        rw [Function.iterate_succ_apply, s40]
    _ = shortcutStep^[5] (14840701859 + 19765548681086304 * z) := by
        rw [Function.iterate_succ_apply, s41]
    _ = shortcutStep^[4] (22261052789 + 29648323021629456 * z) := by
        rw [Function.iterate_succ_apply, s42]
    _ = shortcutStep^[3] (33391579184 + 44472484532444184 * z) := by
        rw [Function.iterate_succ_apply, s43]
    _ = shortcutStep^[2] (16695789592 + 22236242266222092 * z) := by
        rw [Function.iterate_succ_apply, s44]
    _ = shortcutStep^[1] (8347894796 + 11118121133111046 * z) := by
        rw [Function.iterate_succ_apply, s45]
    _ = 4173947398 + 5559060566555523 * z := by
        rw [Function.iterate_succ_apply, s46]
        rfl


theorem label_iterate {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inv _)

/-- `Q P C ↔ Q P B` for every `T`-invariant `P`, by the contacts. -/
theorem q_iff {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (z : ℕ) :
    ThreeLowPairRank.Q P (COf z) ↔ ThreeLowPairRank.Q P (BOf z) := by
  have hCB : P (COf z) ↔ P (BOf z) := by
    rw [label_iterate inv 47 (COf z), contact_C z,
      ← contact_B z, ← label_iterate inv 28 (BOf z)]
  have h9 : P (9 * COf z - 1) ↔ P (9 * BOf z - 1) := by
    rw [label_iterate inv 47 (9 * COf z - 1), contact_9C z,
      ← contact_9B z, ← label_iterate inv 28 (9 * BOf z - 1)]
  constructor
  · intro h
    exact hCB.symm.trans (h.trans h9)
  · intro h
    exact hCB.trans (h.trans h9.symm)

/-- Residual-rank edge iff external-rank edge iff
`previous C < previous B ∨ Supports previous C (previous B)`,
for a Live buyer. -/
theorem edge_iff {z : ℕ} (live : Row314ResidualBuyerRank.Live (BOf z)) :
    (Row314ResidualBuyerRank.rank (COf z) <
        Row314ResidualBuyerRank.rank (BOf z) ↔
      Row314ExternalBudget.rank (COf z) <
        Row314ExternalBudget.rank (BOf z)) ∧
    (Row314ResidualBuyerRank.rank (COf z) <
        Row314ResidualBuyerRank.rank (BOf z) ↔
      Row314ExternalBudget.previous (COf z) <
          Row314ExternalBudget.previous (BOf z) ∨
        Row314CertifiedBudgetRank.Supports Row314ExternalBudget.previous
          (COf z) (Row314ExternalBudget.previous (BOf z))) := by
  have hB82 : BOf z % 576 = 82 := (forms z).2.2.1
  have hres := Row314BudgetRankFusion.edge
    (W := Row314ExternalBudget.previous)
    (M := fun c => ¬ Row314ResidualBuyerRank.Live c)
    (c := COf z) (b := BOf z) (not_not_intro live)
  have hext := Row314BudgetRankFusion.edge
    (W := Row314ExternalBudget.previous)
    (M := Row314ExternalBudget.External)
    (c := COf z) (b := BOf z) (by
      unfold Row314ExternalBudget.External
      omega)
  constructor
  · constructor
    · intro h
      rw [hext]
      rcases hres.mp h with hlt | ⟨-, hsupp⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨external_C z, hsupp⟩
    · intro h
      rw [hres]
      rcases hext.mp h with hlt | ⟨-, hsupp⟩
      · exact Or.inl hlt
      · exact Or.inr ⟨not_live_C z, hsupp⟩
  · constructor
    · intro h
      rcases hres.mp h with hlt | ⟨-, hsupp⟩
      · exact Or.inl hlt
      · exact Or.inr hsupp
    · intro h
      rw [hres]
      rcases h with hlt | hsupp
      · exact Or.inl hlt
      · exact Or.inr ⟨not_live_C z, hsupp⟩

/-- `C` can never witness `Purchased B`: the witness package requires
the residual edge without the external edge, contradicting
`edge_iff`. -/
theorem not_purchased_witness {z : ℕ}
    (live : Row314ResidualBuyerRank.Live (BOf z)) :
    ¬ ∃ transfer : ∀ P : ℕ → Prop,
        (∀ n, P n ↔ P (shortcutStep n)) →
        ThreeLowPairRank.Q P (COf z) → ThreeLowPairRank.Q P (BOf z),
      0 < COf z ∧ COf z % 9 = 1 ∧
      ¬ Row314ExternalBudget.rank (COf z) <
          Row314ExternalBudget.rank (BOf z) ∧
      Row314ResidualBuyerRank.rank (COf z) <
          Row314ResidualBuyerRank.rank (BOf z) ∧
      transfer = transfer := by
  rintro ⟨-, -, -, hnotext, hres, -⟩
  exact hnotext ((edge_iff live).1.mp hres)

#print axioms q_iff
#print axioms edge_iff
#print axioms not_purchased_witness

end CollatzConjecture.Depth12DonorPurchased
