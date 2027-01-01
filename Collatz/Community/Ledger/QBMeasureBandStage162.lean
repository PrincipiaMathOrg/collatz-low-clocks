import Collatz.Community.Ledger.QBMeasureBandStage161


/- [lean-e] Q(B) stage 162: further band algebra for qbM inside
[1, 3/2].  One hundred twenty-four adjacent bands union to the wide band;
s intersect (band minus s) is empty, and
(band minus s) intersect s is empty, for the four band types.
M wrappers keep M = qbM explicit, not established here.
Collatz not proved. -/

namespace CollatzConjecture.QBMeasure


theorem qbM_band_union_hundred_twenty_four_chain {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 : ℝ}
    (hx0x1 : x0 ≤ x1) (hx1x2 : x1 ≤ x2) (hx2x3 : x2 ≤ x3) (hx3x4 : x3 ≤ x4) (hx4x5 : x4 ≤ x5) (hx5x6 : x5 ≤ x6) (hx6x7 : x6 ≤ x7) (hx7x8 : x7 ≤ x8) (hx8x9 : x8 ≤ x9) (hx9x10 : x9 ≤ x10) (hx10x11 : x10 ≤ x11) (hx11x12 : x11 ≤ x12) (hx12x13 : x12 ≤ x13) (hx13x14 : x13 ≤ x14) (hx14x15 : x14 ≤ x15) (hx15x16 : x15 ≤ x16) (hx16x17 : x16 ≤ x17) (hx17x18 : x17 ≤ x18) (hx18x19 : x18 ≤ x19) (hx19x20 : x19 ≤ x20) (hx20x21 : x20 ≤ x21) (hx21x22 : x21 ≤ x22) (hx22x23 : x22 ≤ x23) (hx23x24 : x23 ≤ x24) (hx24x25 : x24 ≤ x25) (hx25x26 : x25 ≤ x26) (hx26x27 : x26 ≤ x27) (hx27x28 : x27 ≤ x28) (hx28x29 : x28 ≤ x29) (hx29x30 : x29 ≤ x30) (hx30x31 : x30 ≤ x31) (hx31x32 : x31 ≤ x32) (hx32x33 : x32 ≤ x33) (hx33x34 : x33 ≤ x34) (hx34x35 : x34 ≤ x35) (hx35x36 : x35 ≤ x36) (hx36x37 : x36 ≤ x37) (hx37x38 : x37 ≤ x38) (hx38x39 : x38 ≤ x39) (hx39x40 : x39 ≤ x40) (hx40x41 : x40 ≤ x41) (hx41x42 : x41 ≤ x42) (hx42x43 : x42 ≤ x43) (hx43x44 : x43 ≤ x44) (hx44x45 : x44 ≤ x45) (hx45x46 : x45 ≤ x46) (hx46x47 : x46 ≤ x47) (hx47x48 : x47 ≤ x48) (hx48x49 : x48 ≤ x49) (hx49x50 : x49 ≤ x50) (hx50x51 : x50 ≤ x51) (hx51x52 : x51 ≤ x52) (hx52x53 : x52 ≤ x53) (hx53x54 : x53 ≤ x54) (hx54x55 : x54 ≤ x55) (hx55x56 : x55 ≤ x56) (hx56x57 : x56 ≤ x57) (hx57x58 : x57 ≤ x58) (hx58x59 : x58 ≤ x59) (hx59x60 : x59 ≤ x60) (hx60x61 : x60 ≤ x61) (hx61x62 : x61 ≤ x62) (hx62x63 : x62 ≤ x63) (hx63x64 : x63 ≤ x64) (hx64x65 : x64 ≤ x65) (hx65x66 : x65 ≤ x66) (hx66x67 : x66 ≤ x67) (hx67x68 : x67 ≤ x68) (hx68x69 : x68 ≤ x69) (hx69x70 : x69 ≤ x70) (hx70x71 : x70 ≤ x71) (hx71x72 : x71 ≤ x72) (hx72x73 : x72 ≤ x73) (hx73x74 : x73 ≤ x74) (hx74x75 : x74 ≤ x75) (hx75x76 : x75 ≤ x76) (hx76x77 : x76 ≤ x77) (hx77x78 : x77 ≤ x78) (hx78x79 : x78 ≤ x79) (hx79x80 : x79 ≤ x80) (hx80x81 : x80 ≤ x81) (hx81x82 : x81 ≤ x82) (hx82x83 : x82 ≤ x83) (hx83x84 : x83 ≤ x84) (hx84x85 : x84 ≤ x85) (hx85x86 : x85 ≤ x86) (hx86x87 : x86 ≤ x87) (hx87x88 : x87 ≤ x88) (hx88x89 : x88 ≤ x89) (hx89x90 : x89 ≤ x90) (hx90x91 : x90 ≤ x91) (hx91x92 : x91 ≤ x92) (hx92x93 : x92 ≤ x93) (hx93x94 : x93 ≤ x94) (hx94x95 : x94 ≤ x95) (hx95x96 : x95 ≤ x96) (hx96x97 : x96 ≤ x97) (hx97x98 : x97 ≤ x98) (hx98x99 : x98 ≤ x99) (hx99x100 : x99 ≤ x100) (hx100x101 : x100 ≤ x101) (hx101x102 : x101 ≤ x102) (hx102x103 : x102 ≤ x103) (hx103x104 : x103 ≤ x104) (hx104x105 : x104 ≤ x105) (hx105x106 : x105 ≤ x106) (hx106x107 : x106 ≤ x107) (hx107x108 : x107 ≤ x108) (hx108x109 : x108 ≤ x109) (hx109x110 : x109 ≤ x110) (hx110x111 : x110 ≤ x111) (hx111x112 : x111 ≤ x112) (hx112x113 : x112 ≤ x113) (hx113x114 : x113 ≤ x114) (hx114x115 : x114 ≤ x115) (hx115x116 : x115 ≤ x116) (hx116x117 : x116 ≤ x117) (hx117x118 : x117 ≤ x118) (hx118x119 : x118 ≤ x119) (hx119x120 : x119 ≤ x120) (hx120x121 : x120 ≤ x121) (hx121x122 : x121 ≤ x122) (hx122x123 : x122 ≤ x123) (hx123x124 : x123 ≤ x124) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x0 ≤ qbM θ ∧ qbM θ ≤ x1} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x1 ≤ qbM θ ∧ qbM θ ≤ x2} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x2 ≤ qbM θ ∧ qbM θ ≤ x3} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x3 ≤ qbM θ ∧ qbM θ ≤ x4} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x4 ≤ qbM θ ∧ qbM θ ≤ x5} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x5 ≤ qbM θ ∧ qbM θ ≤ x6} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x6 ≤ qbM θ ∧ qbM θ ≤ x7} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x7 ≤ qbM θ ∧ qbM θ ≤ x8} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x8 ≤ qbM θ ∧ qbM θ ≤ x9} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x9 ≤ qbM θ ∧ qbM θ ≤ x10} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x10 ≤ qbM θ ∧ qbM θ ≤ x11} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x11 ≤ qbM θ ∧ qbM θ ≤ x12} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x12 ≤ qbM θ ∧ qbM θ ≤ x13} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x13 ≤ qbM θ ∧ qbM θ ≤ x14} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x14 ≤ qbM θ ∧ qbM θ ≤ x15} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x15 ≤ qbM θ ∧ qbM θ ≤ x16} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x16 ≤ qbM θ ∧ qbM θ ≤ x17} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x17 ≤ qbM θ ∧ qbM θ ≤ x18} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x18 ≤ qbM θ ∧ qbM θ ≤ x19} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x19 ≤ qbM θ ∧ qbM θ ≤ x20} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x20 ≤ qbM θ ∧ qbM θ ≤ x21} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x21 ≤ qbM θ ∧ qbM θ ≤ x22} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x22 ≤ qbM θ ∧ qbM θ ≤ x23} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x23 ≤ qbM θ ∧ qbM θ ≤ x24} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x24 ≤ qbM θ ∧ qbM θ ≤ x25} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x25 ≤ qbM θ ∧ qbM θ ≤ x26} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x26 ≤ qbM θ ∧ qbM θ ≤ x27} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x27 ≤ qbM θ ∧ qbM θ ≤ x28} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x28 ≤ qbM θ ∧ qbM θ ≤ x29} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x29 ≤ qbM θ ∧ qbM θ ≤ x30} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x30 ≤ qbM θ ∧ qbM θ ≤ x31} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x31 ≤ qbM θ ∧ qbM θ ≤ x32} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x32 ≤ qbM θ ∧ qbM θ ≤ x33} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x33 ≤ qbM θ ∧ qbM θ ≤ x34} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x34 ≤ qbM θ ∧ qbM θ ≤ x35} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x35 ≤ qbM θ ∧ qbM θ ≤ x36} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x36 ≤ qbM θ ∧ qbM θ ≤ x37} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x37 ≤ qbM θ ∧ qbM θ ≤ x38} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x38 ≤ qbM θ ∧ qbM θ ≤ x39} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x39 ≤ qbM θ ∧ qbM θ ≤ x40} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x40 ≤ qbM θ ∧ qbM θ ≤ x41} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x41 ≤ qbM θ ∧ qbM θ ≤ x42} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x42 ≤ qbM θ ∧ qbM θ ≤ x43} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x43 ≤ qbM θ ∧ qbM θ ≤ x44} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x44 ≤ qbM θ ∧ qbM θ ≤ x45} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x45 ≤ qbM θ ∧ qbM θ ≤ x46} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x46 ≤ qbM θ ∧ qbM θ ≤ x47} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x47 ≤ qbM θ ∧ qbM θ ≤ x48} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x48 ≤ qbM θ ∧ qbM θ ≤ x49} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x49 ≤ qbM θ ∧ qbM θ ≤ x50} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x50 ≤ qbM θ ∧ qbM θ ≤ x51} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x51 ≤ qbM θ ∧ qbM θ ≤ x52} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x52 ≤ qbM θ ∧ qbM θ ≤ x53} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x53 ≤ qbM θ ∧ qbM θ ≤ x54} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x54 ≤ qbM θ ∧ qbM θ ≤ x55} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x55 ≤ qbM θ ∧ qbM θ ≤ x56} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x56 ≤ qbM θ ∧ qbM θ ≤ x57} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x57 ≤ qbM θ ∧ qbM θ ≤ x58} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x58 ≤ qbM θ ∧ qbM θ ≤ x59} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x59 ≤ qbM θ ∧ qbM θ ≤ x60} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x60 ≤ qbM θ ∧ qbM θ ≤ x61} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x61 ≤ qbM θ ∧ qbM θ ≤ x62} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x62 ≤ qbM θ ∧ qbM θ ≤ x63} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x63 ≤ qbM θ ∧ qbM θ ≤ x64} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x64 ≤ qbM θ ∧ qbM θ ≤ x65} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x65 ≤ qbM θ ∧ qbM θ ≤ x66} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x66 ≤ qbM θ ∧ qbM θ ≤ x67} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x67 ≤ qbM θ ∧ qbM θ ≤ x68} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x68 ≤ qbM θ ∧ qbM θ ≤ x69} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x69 ≤ qbM θ ∧ qbM θ ≤ x70} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x70 ≤ qbM θ ∧ qbM θ ≤ x71} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x71 ≤ qbM θ ∧ qbM θ ≤ x72} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x72 ≤ qbM θ ∧ qbM θ ≤ x73} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x73 ≤ qbM θ ∧ qbM θ ≤ x74} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x74 ≤ qbM θ ∧ qbM θ ≤ x75} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x75 ≤ qbM θ ∧ qbM θ ≤ x76} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x76 ≤ qbM θ ∧ qbM θ ≤ x77} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x77 ≤ qbM θ ∧ qbM θ ≤ x78} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x78 ≤ qbM θ ∧ qbM θ ≤ x79} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x79 ≤ qbM θ ∧ qbM θ ≤ x80} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x80 ≤ qbM θ ∧ qbM θ ≤ x81} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x81 ≤ qbM θ ∧ qbM θ ≤ x82} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x82 ≤ qbM θ ∧ qbM θ ≤ x83} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x83 ≤ qbM θ ∧ qbM θ ≤ x84} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x84 ≤ qbM θ ∧ qbM θ ≤ x85} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x85 ≤ qbM θ ∧ qbM θ ≤ x86} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x86 ≤ qbM θ ∧ qbM θ ≤ x87} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x87 ≤ qbM θ ∧ qbM θ ≤ x88} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x88 ≤ qbM θ ∧ qbM θ ≤ x89} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x89 ≤ qbM θ ∧ qbM θ ≤ x90} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x90 ≤ qbM θ ∧ qbM θ ≤ x91} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x91 ≤ qbM θ ∧ qbM θ ≤ x92} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x92 ≤ qbM θ ∧ qbM θ ≤ x93} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x93 ≤ qbM θ ∧ qbM θ ≤ x94} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x94 ≤ qbM θ ∧ qbM θ ≤ x95} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x95 ≤ qbM θ ∧ qbM θ ≤ x96} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x96 ≤ qbM θ ∧ qbM θ ≤ x97} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x97 ≤ qbM θ ∧ qbM θ ≤ x98} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x98 ≤ qbM θ ∧ qbM θ ≤ x99} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x99 ≤ qbM θ ∧ qbM θ ≤ x100} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x100 ≤ qbM θ ∧ qbM θ ≤ x101} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x101 ≤ qbM θ ∧ qbM θ ≤ x102} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x102 ≤ qbM θ ∧ qbM θ ≤ x103} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x103 ≤ qbM θ ∧ qbM θ ≤ x104} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x104 ≤ qbM θ ∧ qbM θ ≤ x105} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x105 ≤ qbM θ ∧ qbM θ ≤ x106} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x106 ≤ qbM θ ∧ qbM θ ≤ x107} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x107 ≤ qbM θ ∧ qbM θ ≤ x108} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x108 ≤ qbM θ ∧ qbM θ ≤ x109} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x109 ≤ qbM θ ∧ qbM θ ≤ x110} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x110 ≤ qbM θ ∧ qbM θ ≤ x111} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x111 ≤ qbM θ ∧ qbM θ ≤ x112} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x112 ≤ qbM θ ∧ qbM θ ≤ x113} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x113 ≤ qbM θ ∧ qbM θ ≤ x114} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x114 ≤ qbM θ ∧ qbM θ ≤ x115} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x115 ≤ qbM θ ∧ qbM θ ≤ x116} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x116 ≤ qbM θ ∧ qbM θ ≤ x117} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x117 ≤ qbM θ ∧ qbM θ ≤ x118} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x118 ≤ qbM θ ∧ qbM θ ≤ x119} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x119 ≤ qbM θ ∧ qbM θ ≤ x120} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x120 ≤ qbM θ ∧ qbM θ ≤ x121} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x121 ≤ qbM θ ∧ qbM θ ≤ x122} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x122 ≤ qbM θ ∧ qbM θ ≤ x123} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x123 ≤ qbM θ ∧ qbM θ ≤ x124} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x0 ≤ qbM θ ∧ qbM θ ≤ x124} := by

  rw [qbM_band_union_hundred_twenty_three_chain hx0x1 hx1x2 hx2x3 hx3x4 hx4x5 hx5x6 hx6x7 hx7x8 hx8x9 hx9x10 hx10x11 hx11x12 hx12x13 hx13x14 hx14x15 hx15x16 hx16x17 hx17x18 hx18x19 hx19x20 hx20x21 hx21x22 hx22x23 hx23x24 hx24x25 hx25x26 hx26x27 hx27x28 hx28x29 hx29x30 hx30x31 hx31x32 hx32x33 hx33x34 hx34x35 hx35x36 hx36x37 hx37x38 hx38x39 hx39x40 hx40x41 hx41x42 hx42x43 hx43x44 hx44x45 hx45x46 hx46x47 hx47x48 hx48x49 hx49x50 hx50x51 hx51x52 hx52x53 hx53x54 hx54x55 hx55x56 hx56x57 hx57x58 hx58x59 hx59x60 hx60x61 hx61x62 hx62x63 hx63x64 hx64x65 hx65x66 hx66x67 hx67x68 hx68x69 hx69x70 hx70x71 hx71x72 hx72x73 hx73x74 hx74x75 hx75x76 hx76x77 hx77x78 hx78x79 hx79x80 hx80x81 hx81x82 hx82x83 hx83x84 hx84x85 hx85x86 hx86x87 hx87x88 hx88x89 hx89x90 hx90x91 hx91x92 hx92x93 hx93x94 hx94x95 hx95x96 hx96x97 hx97x98 hx98x99 hx99x100 hx100x101 hx101x102 hx102x103 hx103x104 hx104x105 hx105x106 hx106x107 hx107x108 hx108x109 hx109x110 hx110x111 hx111x112 hx112x113 hx113x114 hx114x115 hx115x116 hx116x117 hx117x118 hx118x119 hx119x120 hx120x121 hx121x122 hx122x123]

  exact qbM_band_union_adjacent (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans hx0x1 hx1x2) hx2x3) hx3x4) hx4x5) hx5x6) hx6x7) hx7x8) hx8x9) hx9x10) hx10x11) hx11x12) hx12x13) hx13x14) hx14x15) hx15x16) hx16x17) hx17x18) hx18x19) hx19x20) hx20x21) hx21x22) hx22x23) hx23x24) hx24x25) hx25x26) hx26x27) hx27x28) hx28x29) hx29x30) hx30x31) hx31x32) hx32x33) hx33x34) hx34x35) hx35x36) hx36x37) hx37x38) hx38x39) hx39x40) hx40x41) hx41x42) hx42x43) hx43x44) hx44x45) hx45x46) hx46x47) hx47x48) hx48x49) hx49x50) hx50x51) hx51x52) hx52x53) hx53x54) hx54x55) hx55x56) hx56x57) hx57x58) hx58x59) hx59x60) hx60x61) hx61x62) hx62x63) hx63x64) hx64x65) hx65x66) hx66x67) hx67x68) hx68x69) hx69x70) hx70x71) hx71x72) hx72x73) hx73x74) hx74x75) hx75x76) hx76x77) hx77x78) hx78x79) hx79x80) hx80x81) hx81x82) hx82x83) hx83x84) hx84x85) hx85x86) hx86x87) hx87x88) hx88x89) hx89x90) hx90x91) hx91x92) hx92x93) hx93x94) hx94x95) hx95x96) hx96x97) hx97x98) hx98x99) hx99x100) hx100x101) hx101x102) hx102x103) hx103x104) hx104x105) hx105x106) hx106x107) hx107x108) hx108x109) hx109x110) hx110x111) hx111x112) hx112x113) hx113x114) hx114x115) hx115x116) hx116x117) hx117x118) hx118x119) hx119x120) hx120x121) hx121x122) hx122x123) hx123x124

theorem qbM_band_s_inter_diff_s_eq_empty {a b : ℝ} {s : Set ℝ}:
    s ∩ ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \ s) = ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, Set.mem_empty_iff_false, Set.mem_setOf_eq]
  by_cases hX : (θ ∈ Set.Icc (1 : ℝ) (3 / 2) ∧ a ≤ qbM θ ∧ qbM θ ≤ b) <;> tauto

theorem qbM_band_diff_s_inter_s_eq_empty {a b : ℝ} {s : Set ℝ}:
    ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ ≤ b} \ s) ∩ s = ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, Set.mem_empty_iff_false, Set.mem_setOf_eq]
  by_cases hX : (θ ∈ Set.Icc (1 : ℝ) (3 / 2) ∧ a ≤ qbM θ ∧ qbM θ ≤ b) <;> tauto

theorem qbM_strict_band_s_inter_diff_s_eq_empty {a b : ℝ} {s : Set ℝ}:
    s ∩ ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} \ s) = ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, Set.mem_empty_iff_false, Set.mem_setOf_eq]
  by_cases hX : (θ ∈ Set.Icc (1 : ℝ) (3 / 2) ∧ a < qbM θ ∧ qbM θ < b) <;> tauto

theorem qbM_strict_band_diff_s_inter_s_eq_empty {a b : ℝ} {s : Set ℝ}:
    ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ < b} \ s) ∩ s = ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, Set.mem_empty_iff_false, Set.mem_setOf_eq]
  by_cases hX : (θ ∈ Set.Icc (1 : ℝ) (3 / 2) ∧ a < qbM θ ∧ qbM θ < b) <;> tauto

theorem qbM_half_open_left_s_inter_diff_s_eq_empty {a b : ℝ} {s : Set ℝ}:
    s ∩ ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} \ s) = ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, Set.mem_empty_iff_false, Set.mem_setOf_eq]
  by_cases hX : (θ ∈ Set.Icc (1 : ℝ) (3 / 2) ∧ a < qbM θ ∧ qbM θ ≤ b) <;> tauto

theorem qbM_half_open_left_diff_s_inter_s_eq_empty {a b : ℝ} {s : Set ℝ}:
    ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a < qbM θ ∧ qbM θ ≤ b} \ s) ∩ s = ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, Set.mem_empty_iff_false, Set.mem_setOf_eq]
  by_cases hX : (θ ∈ Set.Icc (1 : ℝ) (3 / 2) ∧ a < qbM θ ∧ qbM θ ≤ b) <;> tauto

theorem qbM_half_open_right_s_inter_diff_s_eq_empty {a b : ℝ} {s : Set ℝ}:
    s ∩ ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} \ s) = ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, Set.mem_empty_iff_false, Set.mem_setOf_eq]
  by_cases hX : (θ ∈ Set.Icc (1 : ℝ) (3 / 2) ∧ a ≤ qbM θ ∧ qbM θ < b) <;> tauto

theorem qbM_half_open_right_diff_s_inter_s_eq_empty {a b : ℝ} {s : Set ℝ}:
    ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ qbM θ ∧ qbM θ < b} \ s) ∩ s = ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, Set.mem_empty_iff_false, Set.mem_setOf_eq]
  by_cases hX : (θ ∈ Set.Icc (1 : ℝ) (3 / 2) ∧ a ≤ qbM θ ∧ qbM θ < b) <;> tauto

theorem M_band_union_hundred_twenty_four_chain_of_eq_qbM {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38 x39 x40 x41 x42 x43 x44 x45 x46 x47 x48 x49 x50 x51 x52 x53 x54 x55 x56 x57 x58 x59 x60 x61 x62 x63 x64 x65 x66 x67 x68 x69 x70 x71 x72 x73 x74 x75 x76 x77 x78 x79 x80 x81 x82 x83 x84 x85 x86 x87 x88 x89 x90 x91 x92 x93 x94 x95 x96 x97 x98 x99 x100 x101 x102 x103 x104 x105 x106 x107 x108 x109 x110 x111 x112 x113 x114 x115 x116 x117 x118 x119 x120 x121 x122 x123 x124 : ℝ}
    (hx0x1 : x0 ≤ x1) (hx1x2 : x1 ≤ x2) (hx2x3 : x2 ≤ x3) (hx3x4 : x3 ≤ x4) (hx4x5 : x4 ≤ x5) (hx5x6 : x5 ≤ x6) (hx6x7 : x6 ≤ x7) (hx7x8 : x7 ≤ x8) (hx8x9 : x8 ≤ x9) (hx9x10 : x9 ≤ x10) (hx10x11 : x10 ≤ x11) (hx11x12 : x11 ≤ x12) (hx12x13 : x12 ≤ x13) (hx13x14 : x13 ≤ x14) (hx14x15 : x14 ≤ x15) (hx15x16 : x15 ≤ x16) (hx16x17 : x16 ≤ x17) (hx17x18 : x17 ≤ x18) (hx18x19 : x18 ≤ x19) (hx19x20 : x19 ≤ x20) (hx20x21 : x20 ≤ x21) (hx21x22 : x21 ≤ x22) (hx22x23 : x22 ≤ x23) (hx23x24 : x23 ≤ x24) (hx24x25 : x24 ≤ x25) (hx25x26 : x25 ≤ x26) (hx26x27 : x26 ≤ x27) (hx27x28 : x27 ≤ x28) (hx28x29 : x28 ≤ x29) (hx29x30 : x29 ≤ x30) (hx30x31 : x30 ≤ x31) (hx31x32 : x31 ≤ x32) (hx32x33 : x32 ≤ x33) (hx33x34 : x33 ≤ x34) (hx34x35 : x34 ≤ x35) (hx35x36 : x35 ≤ x36) (hx36x37 : x36 ≤ x37) (hx37x38 : x37 ≤ x38) (hx38x39 : x38 ≤ x39) (hx39x40 : x39 ≤ x40) (hx40x41 : x40 ≤ x41) (hx41x42 : x41 ≤ x42) (hx42x43 : x42 ≤ x43) (hx43x44 : x43 ≤ x44) (hx44x45 : x44 ≤ x45) (hx45x46 : x45 ≤ x46) (hx46x47 : x46 ≤ x47) (hx47x48 : x47 ≤ x48) (hx48x49 : x48 ≤ x49) (hx49x50 : x49 ≤ x50) (hx50x51 : x50 ≤ x51) (hx51x52 : x51 ≤ x52) (hx52x53 : x52 ≤ x53) (hx53x54 : x53 ≤ x54) (hx54x55 : x54 ≤ x55) (hx55x56 : x55 ≤ x56) (hx56x57 : x56 ≤ x57) (hx57x58 : x57 ≤ x58) (hx58x59 : x58 ≤ x59) (hx59x60 : x59 ≤ x60) (hx60x61 : x60 ≤ x61) (hx61x62 : x61 ≤ x62) (hx62x63 : x62 ≤ x63) (hx63x64 : x63 ≤ x64) (hx64x65 : x64 ≤ x65) (hx65x66 : x65 ≤ x66) (hx66x67 : x66 ≤ x67) (hx67x68 : x67 ≤ x68) (hx68x69 : x68 ≤ x69) (hx69x70 : x69 ≤ x70) (hx70x71 : x70 ≤ x71) (hx71x72 : x71 ≤ x72) (hx72x73 : x72 ≤ x73) (hx73x74 : x73 ≤ x74) (hx74x75 : x74 ≤ x75) (hx75x76 : x75 ≤ x76) (hx76x77 : x76 ≤ x77) (hx77x78 : x77 ≤ x78) (hx78x79 : x78 ≤ x79) (hx79x80 : x79 ≤ x80) (hx80x81 : x80 ≤ x81) (hx81x82 : x81 ≤ x82) (hx82x83 : x82 ≤ x83) (hx83x84 : x83 ≤ x84) (hx84x85 : x84 ≤ x85) (hx85x86 : x85 ≤ x86) (hx86x87 : x86 ≤ x87) (hx87x88 : x87 ≤ x88) (hx88x89 : x88 ≤ x89) (hx89x90 : x89 ≤ x90) (hx90x91 : x90 ≤ x91) (hx91x92 : x91 ≤ x92) (hx92x93 : x92 ≤ x93) (hx93x94 : x93 ≤ x94) (hx94x95 : x94 ≤ x95) (hx95x96 : x95 ≤ x96) (hx96x97 : x96 ≤ x97) (hx97x98 : x97 ≤ x98) (hx98x99 : x98 ≤ x99) (hx99x100 : x99 ≤ x100) (hx100x101 : x100 ≤ x101) (hx101x102 : x101 ≤ x102) (hx102x103 : x102 ≤ x103) (hx103x104 : x103 ≤ x104) (hx104x105 : x104 ≤ x105) (hx105x106 : x105 ≤ x106) (hx106x107 : x106 ≤ x107) (hx107x108 : x107 ≤ x108) (hx108x109 : x108 ≤ x109) (hx109x110 : x109 ≤ x110) (hx110x111 : x110 ≤ x111) (hx111x112 : x111 ≤ x112) (hx112x113 : x112 ≤ x113) (hx113x114 : x113 ≤ x114) (hx114x115 : x114 ≤ x115) (hx115x116 : x115 ≤ x116) (hx116x117 : x116 ≤ x117) (hx117x118 : x117 ≤ x118) (hx118x119 : x118 ≤ x119) (hx119x120 : x119 ≤ x120) (hx120x121 : x120 ≤ x121) (hx121x122 : x121 ≤ x122) (hx122x123 : x122 ≤ x123) (hx123x124 : x123 ≤ x124) :
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x0 ≤ M θ ∧ M θ ≤ x1} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x1 ≤ M θ ∧ M θ ≤ x2} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x2 ≤ M θ ∧ M θ ≤ x3} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x3 ≤ M θ ∧ M θ ≤ x4} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x4 ≤ M θ ∧ M θ ≤ x5} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x5 ≤ M θ ∧ M θ ≤ x6} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x6 ≤ M θ ∧ M θ ≤ x7} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x7 ≤ M θ ∧ M θ ≤ x8} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x8 ≤ M θ ∧ M θ ≤ x9} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x9 ≤ M θ ∧ M θ ≤ x10} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x10 ≤ M θ ∧ M θ ≤ x11} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x11 ≤ M θ ∧ M θ ≤ x12} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x12 ≤ M θ ∧ M θ ≤ x13} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x13 ≤ M θ ∧ M θ ≤ x14} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x14 ≤ M θ ∧ M θ ≤ x15} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x15 ≤ M θ ∧ M θ ≤ x16} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x16 ≤ M θ ∧ M θ ≤ x17} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x17 ≤ M θ ∧ M θ ≤ x18} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x18 ≤ M θ ∧ M θ ≤ x19} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x19 ≤ M θ ∧ M θ ≤ x20} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x20 ≤ M θ ∧ M θ ≤ x21} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x21 ≤ M θ ∧ M θ ≤ x22} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x22 ≤ M θ ∧ M θ ≤ x23} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x23 ≤ M θ ∧ M θ ≤ x24} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x24 ≤ M θ ∧ M θ ≤ x25} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x25 ≤ M θ ∧ M θ ≤ x26} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x26 ≤ M θ ∧ M θ ≤ x27} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x27 ≤ M θ ∧ M θ ≤ x28} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x28 ≤ M θ ∧ M θ ≤ x29} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x29 ≤ M θ ∧ M θ ≤ x30} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x30 ≤ M θ ∧ M θ ≤ x31} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x31 ≤ M θ ∧ M θ ≤ x32} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x32 ≤ M θ ∧ M θ ≤ x33} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x33 ≤ M θ ∧ M θ ≤ x34} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x34 ≤ M θ ∧ M θ ≤ x35} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x35 ≤ M θ ∧ M θ ≤ x36} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x36 ≤ M θ ∧ M θ ≤ x37} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x37 ≤ M θ ∧ M θ ≤ x38} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x38 ≤ M θ ∧ M θ ≤ x39} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x39 ≤ M θ ∧ M θ ≤ x40} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x40 ≤ M θ ∧ M θ ≤ x41} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x41 ≤ M θ ∧ M θ ≤ x42} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x42 ≤ M θ ∧ M θ ≤ x43} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x43 ≤ M θ ∧ M θ ≤ x44} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x44 ≤ M θ ∧ M θ ≤ x45} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x45 ≤ M θ ∧ M θ ≤ x46} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x46 ≤ M θ ∧ M θ ≤ x47} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x47 ≤ M θ ∧ M θ ≤ x48} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x48 ≤ M θ ∧ M θ ≤ x49} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x49 ≤ M θ ∧ M θ ≤ x50} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x50 ≤ M θ ∧ M θ ≤ x51} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x51 ≤ M θ ∧ M θ ≤ x52} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x52 ≤ M θ ∧ M θ ≤ x53} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x53 ≤ M θ ∧ M θ ≤ x54} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x54 ≤ M θ ∧ M θ ≤ x55} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x55 ≤ M θ ∧ M θ ≤ x56} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x56 ≤ M θ ∧ M θ ≤ x57} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x57 ≤ M θ ∧ M θ ≤ x58} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x58 ≤ M θ ∧ M θ ≤ x59} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x59 ≤ M θ ∧ M θ ≤ x60} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x60 ≤ M θ ∧ M θ ≤ x61} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x61 ≤ M θ ∧ M θ ≤ x62} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x62 ≤ M θ ∧ M θ ≤ x63} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x63 ≤ M θ ∧ M θ ≤ x64} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x64 ≤ M θ ∧ M θ ≤ x65} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x65 ≤ M θ ∧ M θ ≤ x66} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x66 ≤ M θ ∧ M θ ≤ x67} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x67 ≤ M θ ∧ M θ ≤ x68} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x68 ≤ M θ ∧ M θ ≤ x69} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x69 ≤ M θ ∧ M θ ≤ x70} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x70 ≤ M θ ∧ M θ ≤ x71} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x71 ≤ M θ ∧ M θ ≤ x72} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x72 ≤ M θ ∧ M θ ≤ x73} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x73 ≤ M θ ∧ M θ ≤ x74} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x74 ≤ M θ ∧ M θ ≤ x75} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x75 ≤ M θ ∧ M θ ≤ x76} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x76 ≤ M θ ∧ M θ ≤ x77} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x77 ≤ M θ ∧ M θ ≤ x78} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x78 ≤ M θ ∧ M θ ≤ x79} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x79 ≤ M θ ∧ M θ ≤ x80} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x80 ≤ M θ ∧ M θ ≤ x81} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x81 ≤ M θ ∧ M θ ≤ x82} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x82 ≤ M θ ∧ M θ ≤ x83} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x83 ≤ M θ ∧ M θ ≤ x84} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x84 ≤ M θ ∧ M θ ≤ x85} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x85 ≤ M θ ∧ M θ ≤ x86} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x86 ≤ M θ ∧ M θ ≤ x87} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x87 ≤ M θ ∧ M θ ≤ x88} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x88 ≤ M θ ∧ M θ ≤ x89} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x89 ≤ M θ ∧ M θ ≤ x90} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x90 ≤ M θ ∧ M θ ≤ x91} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x91 ≤ M θ ∧ M θ ≤ x92} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x92 ≤ M θ ∧ M θ ≤ x93} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x93 ≤ M θ ∧ M θ ≤ x94} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x94 ≤ M θ ∧ M θ ≤ x95} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x95 ≤ M θ ∧ M θ ≤ x96} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x96 ≤ M θ ∧ M θ ≤ x97} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x97 ≤ M θ ∧ M θ ≤ x98} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x98 ≤ M θ ∧ M θ ≤ x99} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x99 ≤ M θ ∧ M θ ≤ x100} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x100 ≤ M θ ∧ M θ ≤ x101} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x101 ≤ M θ ∧ M θ ≤ x102} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x102 ≤ M θ ∧ M θ ≤ x103} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x103 ≤ M θ ∧ M θ ≤ x104} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x104 ≤ M θ ∧ M θ ≤ x105} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x105 ≤ M θ ∧ M θ ≤ x106} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x106 ≤ M θ ∧ M θ ≤ x107} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x107 ≤ M θ ∧ M θ ≤ x108} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x108 ≤ M θ ∧ M θ ≤ x109} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x109 ≤ M θ ∧ M θ ≤ x110} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x110 ≤ M θ ∧ M θ ≤ x111} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x111 ≤ M θ ∧ M θ ≤ x112} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x112 ≤ M θ ∧ M θ ≤ x113} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x113 ≤ M θ ∧ M θ ≤ x114} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x114 ≤ M θ ∧ M θ ≤ x115} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x115 ≤ M θ ∧ M θ ≤ x116} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x116 ≤ M θ ∧ M θ ≤ x117} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x117 ≤ M θ ∧ M θ ≤ x118} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x118 ≤ M θ ∧ M θ ≤ x119} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x119 ≤ M θ ∧ M θ ≤ x120} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x120 ≤ M θ ∧ M θ ≤ x121} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x121 ≤ M θ ∧ M θ ≤ x122} ∪
    {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x122 ≤ M θ ∧ M θ ≤ x123} ∪
        {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x123 ≤ M θ ∧ M θ ≤ x124} =
      {θ ∈ Set.Icc (1 : ℝ) (3 / 2) | x0 ≤ M θ ∧ M θ ≤ x124} := by

  rw [M_band_eq_qbM_band_of_eq_qbM hM x0 x1, M_band_eq_qbM_band_of_eq_qbM hM x1 x2, M_band_eq_qbM_band_of_eq_qbM hM x2 x3, M_band_eq_qbM_band_of_eq_qbM hM x3 x4, M_band_eq_qbM_band_of_eq_qbM hM x4 x5, M_band_eq_qbM_band_of_eq_qbM hM x5 x6, M_band_eq_qbM_band_of_eq_qbM hM x6 x7, M_band_eq_qbM_band_of_eq_qbM hM x7 x8, M_band_eq_qbM_band_of_eq_qbM hM x8 x9, M_band_eq_qbM_band_of_eq_qbM hM x9 x10, M_band_eq_qbM_band_of_eq_qbM hM x10 x11, M_band_eq_qbM_band_of_eq_qbM hM x11 x12, M_band_eq_qbM_band_of_eq_qbM hM x12 x13, M_band_eq_qbM_band_of_eq_qbM hM x13 x14, M_band_eq_qbM_band_of_eq_qbM hM x14 x15, M_band_eq_qbM_band_of_eq_qbM hM x15 x16, M_band_eq_qbM_band_of_eq_qbM hM x16 x17, M_band_eq_qbM_band_of_eq_qbM hM x17 x18, M_band_eq_qbM_band_of_eq_qbM hM x18 x19, M_band_eq_qbM_band_of_eq_qbM hM x19 x20, M_band_eq_qbM_band_of_eq_qbM hM x20 x21, M_band_eq_qbM_band_of_eq_qbM hM x21 x22, M_band_eq_qbM_band_of_eq_qbM hM x22 x23, M_band_eq_qbM_band_of_eq_qbM hM x23 x24, M_band_eq_qbM_band_of_eq_qbM hM x24 x25, M_band_eq_qbM_band_of_eq_qbM hM x25 x26, M_band_eq_qbM_band_of_eq_qbM hM x26 x27, M_band_eq_qbM_band_of_eq_qbM hM x27 x28, M_band_eq_qbM_band_of_eq_qbM hM x28 x29, M_band_eq_qbM_band_of_eq_qbM hM x29 x30, M_band_eq_qbM_band_of_eq_qbM hM x30 x31, M_band_eq_qbM_band_of_eq_qbM hM x31 x32, M_band_eq_qbM_band_of_eq_qbM hM x32 x33, M_band_eq_qbM_band_of_eq_qbM hM x33 x34, M_band_eq_qbM_band_of_eq_qbM hM x34 x35, M_band_eq_qbM_band_of_eq_qbM hM x35 x36, M_band_eq_qbM_band_of_eq_qbM hM x36 x37, M_band_eq_qbM_band_of_eq_qbM hM x37 x38, M_band_eq_qbM_band_of_eq_qbM hM x38 x39, M_band_eq_qbM_band_of_eq_qbM hM x39 x40, M_band_eq_qbM_band_of_eq_qbM hM x40 x41, M_band_eq_qbM_band_of_eq_qbM hM x41 x42, M_band_eq_qbM_band_of_eq_qbM hM x42 x43, M_band_eq_qbM_band_of_eq_qbM hM x43 x44, M_band_eq_qbM_band_of_eq_qbM hM x44 x45, M_band_eq_qbM_band_of_eq_qbM hM x45 x46, M_band_eq_qbM_band_of_eq_qbM hM x46 x47, M_band_eq_qbM_band_of_eq_qbM hM x47 x48, M_band_eq_qbM_band_of_eq_qbM hM x48 x49, M_band_eq_qbM_band_of_eq_qbM hM x49 x50, M_band_eq_qbM_band_of_eq_qbM hM x50 x51, M_band_eq_qbM_band_of_eq_qbM hM x51 x52, M_band_eq_qbM_band_of_eq_qbM hM x52 x53, M_band_eq_qbM_band_of_eq_qbM hM x53 x54, M_band_eq_qbM_band_of_eq_qbM hM x54 x55, M_band_eq_qbM_band_of_eq_qbM hM x55 x56, M_band_eq_qbM_band_of_eq_qbM hM x56 x57, M_band_eq_qbM_band_of_eq_qbM hM x57 x58, M_band_eq_qbM_band_of_eq_qbM hM x58 x59, M_band_eq_qbM_band_of_eq_qbM hM x59 x60, M_band_eq_qbM_band_of_eq_qbM hM x60 x61, M_band_eq_qbM_band_of_eq_qbM hM x61 x62, M_band_eq_qbM_band_of_eq_qbM hM x62 x63, M_band_eq_qbM_band_of_eq_qbM hM x63 x64, M_band_eq_qbM_band_of_eq_qbM hM x64 x65, M_band_eq_qbM_band_of_eq_qbM hM x65 x66, M_band_eq_qbM_band_of_eq_qbM hM x66 x67, M_band_eq_qbM_band_of_eq_qbM hM x67 x68, M_band_eq_qbM_band_of_eq_qbM hM x68 x69, M_band_eq_qbM_band_of_eq_qbM hM x69 x70, M_band_eq_qbM_band_of_eq_qbM hM x70 x71, M_band_eq_qbM_band_of_eq_qbM hM x71 x72, M_band_eq_qbM_band_of_eq_qbM hM x72 x73, M_band_eq_qbM_band_of_eq_qbM hM x73 x74, M_band_eq_qbM_band_of_eq_qbM hM x74 x75, M_band_eq_qbM_band_of_eq_qbM hM x75 x76, M_band_eq_qbM_band_of_eq_qbM hM x76 x77, M_band_eq_qbM_band_of_eq_qbM hM x77 x78, M_band_eq_qbM_band_of_eq_qbM hM x78 x79, M_band_eq_qbM_band_of_eq_qbM hM x79 x80, M_band_eq_qbM_band_of_eq_qbM hM x80 x81, M_band_eq_qbM_band_of_eq_qbM hM x81 x82, M_band_eq_qbM_band_of_eq_qbM hM x82 x83, M_band_eq_qbM_band_of_eq_qbM hM x83 x84, M_band_eq_qbM_band_of_eq_qbM hM x84 x85, M_band_eq_qbM_band_of_eq_qbM hM x85 x86, M_band_eq_qbM_band_of_eq_qbM hM x86 x87, M_band_eq_qbM_band_of_eq_qbM hM x87 x88, M_band_eq_qbM_band_of_eq_qbM hM x88 x89, M_band_eq_qbM_band_of_eq_qbM hM x89 x90, M_band_eq_qbM_band_of_eq_qbM hM x90 x91, M_band_eq_qbM_band_of_eq_qbM hM x91 x92, M_band_eq_qbM_band_of_eq_qbM hM x92 x93, M_band_eq_qbM_band_of_eq_qbM hM x93 x94, M_band_eq_qbM_band_of_eq_qbM hM x94 x95, M_band_eq_qbM_band_of_eq_qbM hM x95 x96, M_band_eq_qbM_band_of_eq_qbM hM x96 x97, M_band_eq_qbM_band_of_eq_qbM hM x97 x98, M_band_eq_qbM_band_of_eq_qbM hM x98 x99, M_band_eq_qbM_band_of_eq_qbM hM x99 x100, M_band_eq_qbM_band_of_eq_qbM hM x100 x101, M_band_eq_qbM_band_of_eq_qbM hM x101 x102, M_band_eq_qbM_band_of_eq_qbM hM x102 x103, M_band_eq_qbM_band_of_eq_qbM hM x103 x104, M_band_eq_qbM_band_of_eq_qbM hM x104 x105, M_band_eq_qbM_band_of_eq_qbM hM x105 x106, M_band_eq_qbM_band_of_eq_qbM hM x106 x107, M_band_eq_qbM_band_of_eq_qbM hM x107 x108, M_band_eq_qbM_band_of_eq_qbM hM x108 x109, M_band_eq_qbM_band_of_eq_qbM hM x109 x110, M_band_eq_qbM_band_of_eq_qbM hM x110 x111, M_band_eq_qbM_band_of_eq_qbM hM x111 x112, M_band_eq_qbM_band_of_eq_qbM hM x112 x113, M_band_eq_qbM_band_of_eq_qbM hM x113 x114, M_band_eq_qbM_band_of_eq_qbM hM x114 x115, M_band_eq_qbM_band_of_eq_qbM hM x115 x116, M_band_eq_qbM_band_of_eq_qbM hM x116 x117, M_band_eq_qbM_band_of_eq_qbM hM x117 x118, M_band_eq_qbM_band_of_eq_qbM hM x118 x119, M_band_eq_qbM_band_of_eq_qbM hM x119 x120, M_band_eq_qbM_band_of_eq_qbM hM x120 x121, M_band_eq_qbM_band_of_eq_qbM hM x121 x122, M_band_eq_qbM_band_of_eq_qbM hM x122 x123, M_band_eq_qbM_band_of_eq_qbM hM x123 x124, M_band_eq_qbM_band_of_eq_qbM hM x0 x124]

  exact qbM_band_union_hundred_twenty_four_chain hx0x1 hx1x2 hx2x3 hx3x4 hx4x5 hx5x6 hx6x7 hx7x8 hx8x9 hx9x10 hx10x11 hx11x12 hx12x13 hx13x14 hx14x15 hx15x16 hx16x17 hx17x18 hx18x19 hx19x20 hx20x21 hx21x22 hx22x23 hx23x24 hx24x25 hx25x26 hx26x27 hx27x28 hx28x29 hx29x30 hx30x31 hx31x32 hx32x33 hx33x34 hx34x35 hx35x36 hx36x37 hx37x38 hx38x39 hx39x40 hx40x41 hx41x42 hx42x43 hx43x44 hx44x45 hx45x46 hx46x47 hx47x48 hx48x49 hx49x50 hx50x51 hx51x52 hx52x53 hx53x54 hx54x55 hx55x56 hx56x57 hx57x58 hx58x59 hx59x60 hx60x61 hx61x62 hx62x63 hx63x64 hx64x65 hx65x66 hx66x67 hx67x68 hx68x69 hx69x70 hx70x71 hx71x72 hx72x73 hx73x74 hx74x75 hx75x76 hx76x77 hx77x78 hx78x79 hx79x80 hx80x81 hx81x82 hx82x83 hx83x84 hx84x85 hx85x86 hx86x87 hx87x88 hx88x89 hx89x90 hx90x91 hx91x92 hx92x93 hx93x94 hx94x95 hx95x96 hx96x97 hx97x98 hx98x99 hx99x100 hx100x101 hx101x102 hx102x103 hx103x104 hx104x105 hx105x106 hx106x107 hx107x108 hx108x109 hx109x110 hx110x111 hx111x112 hx112x113 hx113x114 hx114x115 hx115x116 hx116x117 hx117x118 hx118x119 hx119x120 hx120x121 hx121x122 hx122x123 hx123x124

theorem M_band_s_inter_diff_s_eq_empty_of_eq_qbM
    {M : ℝ → ℝ}
    (hM : ∀ θ : ℝ, 1 ≤ θ → θ ≤ 3 / 2 → M θ = qbM θ)
    {a b : ℝ} {s : Set ℝ} :
    s ∩ ({θ ∈ Set.Icc (1 : ℝ) (3 / 2) | a ≤ M θ ∧ M θ ≤ b} \ s) = ∅ := by
  ext θ
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, Set.mem_empty_iff_false, Set.mem_setOf_eq]
  by_cases hX : (θ ∈ Set.Icc (1 : ℝ) (3 / 2) ∧ a ≤ M θ ∧ M θ ≤ b) <;> tauto

end CollatzConjecture.QBMeasure


#print axioms CollatzConjecture.QBMeasure.qbM_band_union_hundred_twenty_four_chain

#print axioms CollatzConjecture.QBMeasure.qbM_band_s_inter_diff_s_eq_empty

#print axioms CollatzConjecture.QBMeasure.qbM_band_diff_s_inter_s_eq_empty

#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_s_inter_diff_s_eq_empty

#print axioms CollatzConjecture.QBMeasure.qbM_strict_band_diff_s_inter_s_eq_empty

#print axioms CollatzConjecture.QBMeasure.qbM_half_open_left_s_inter_diff_s_eq_empty

#print axioms CollatzConjecture.QBMeasure.qbM_half_open_left_diff_s_inter_s_eq_empty

#print axioms CollatzConjecture.QBMeasure.qbM_half_open_right_s_inter_diff_s_eq_empty

#print axioms CollatzConjecture.QBMeasure.qbM_half_open_right_diff_s_inter_s_eq_empty

#print axioms CollatzConjecture.QBMeasure.M_band_union_hundred_twenty_four_chain_of_eq_qbM

#print axioms CollatzConjecture.QBMeasure.M_band_s_inter_diff_s_eq_empty_of_eq_qbM
