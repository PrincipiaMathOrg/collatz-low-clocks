import Collatz.Community.Ledger.WalletBottomFork

/-! # Unified row (2,9) depth 16: 270 merged classes

Row (2,9) is `B = 241426 + 294912 n` (mali's V J map n-70e7a5cbda).
Depth <= 15 merged classes were formalized separately
(UnifiedMergedRow9Depth15 and earlier batches); these are the
minimal equal-clock merged classes at depth 16, excluding largest
subclasses:
n = 341, 708, 1303, 1604, 2027, 2077, 2687, 2748, 3309, 3409, 3583, 3677, 3809, 4025, 4188, 4836, 4949, 5053, 5391, 5431, 5515, 5575, 5741, 6027, 6253, 6364, 6651, 6693, 6815, 6876, 6919, 7239, 7381, 7631, 7636, 7749, 7893, 7983, 8015, 8285, 8385, 8785, 8907, 9181, 9189, 9444, 9740, 10211, 10425, 10628, 11140, 11141, 11339, 11423, 11489, 11851, 12413, 12517, 12607, 12612, 12695, 13092, 13095, 13119, 13604, 13913, 14383, 14591, 15071, 15213, 15221, 15269, 15583, 15749, 16145, 16249, 16465, 16601, 16645, 16711, 16769, 17021, 17223, 17361, 17532, 17935, 18205, 18524, 18717, 20103, 20189, 20197, 20220, 20669, 20753, 20811, 20932, 21093, 21181, 21431, 21621, 21716, 21847, 21860, 22055, 22069, 22356, 22535, 22564, 22651, 22911, 23047, 23137, 23609, 23839, 24543, 24673, 24783, 25335, 25701, 26919, 27276, 27332, 27653, 28047, 28097, 28217, 28509, 28739, 29067, 29207, 29293, 29311, 29437, 29933, 30141, 30199, 30425, 30933, 31403, 31460, 31573, 31755, 31781, 32007, 33439, 33617, 33815, 34044, 34748, 34891, 34909, 34945, 35531, 35765, 35973, 35996, 36111, 36644, 37463, 37975, 38623, 38763, 39037, 39276, 39332, 39900, 40263, 40449, 40516, 40836, 41255, 41311, 41337, 41732, 42373, 42447, 42468, 42495, 42556, 42769, 42815, 42951, 43201, 43371, 43711, 44221, 44447, 44535, 44729, 44761, 45124, 45579, 45724, 45879, 46087, 46231, 46425, 46727, 46735, 46773, 46909, 46935, 47087, 47103, 47329, 47781, 48084, 48093, 48197, 48380, 48413, 48687, 49309, 49337, 50044, 50045, 50063, 50233, 51307, 52225, 52277, 52284, 52305, 52325, 52701, 53263, 53295, 53777, 53860, 54455, 54991, 55393, 55557, 55661, 55831, 55839, 55897, 55900, 56037, 56409, 56491, 56775, 57743, 58076, 58987, 59516, 59883, 59915, 60028, 60036, 60165, 60533, 61015, 61241, 61259, 61268, 61437, 61579, 61636, 62015, 63012, 63615, 63700, 63703, 64212, 64235, 64860, 64991, 65387 (mod 65536).
Arms `B` and `9B-1` meet at equal clock 31, no helpers, empty-hop
chain pays at Unified rank `WalletUnifiedResidual.V J` via anton's
`WalletBottomFork.path`/`face`. Together 270/65536 of row parameter,
pairwise disjoint, disjoint from depth <= 15 classes and from mali's
largest paid row-9 class `n = 2 (mod 4)` (further depth-16
minimal classes excluded as largest subclasses are listed in the note). Ternary overlap not computed, no
net coverage claimed.
Rest of row, both callbacks, Collatz remain open. -/

namespace CollatzConjecture.UnifiedMergedRow9Depth16
open WalletBottomFork
open AffineHelperChain (Chain Hop)

variable {J : ℕ → ℕ} {P : ℕ → Prop}

/-- n = 341 (mod 65536): B = 100806418 (mod 19327352832), clock 31, endpoint 673562 + 129140163 z. -/
def route0 : Chain :=
  ⟨⟨100806418, 19327352832⟩, 31, [], 31⟩

theorem line0 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 100806418 19327352832 :=
  path (face J) hinv route0 (by decide +kernel)

/-- n = 708 (mod 65536): B = 209039122 (mod 19327352832), clock 31, endpoint 4190231 + 387420489 z. -/
def route1 : Chain :=
  ⟨⟨209039122, 19327352832⟩, 31, [], 31⟩

theorem line1 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 209039122 19327352832 :=
  path (face J) hinv route1 (by decide +kernel)

/-- n = 1303 (mod 65536): B = 384511762 (mod 19327352832), clock 31, endpoint 2569205 + 129140163 z. -/
def route2 : Chain :=
  ⟨⟨384511762, 19327352832⟩, 31, [], 31⟩

theorem line2 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 384511762 19327352832 :=
  path (face J) hinv route2 (by decide +kernel)

/-- n = 1604 (mod 65536): B = 473280274 (mod 19327352832), clock 31, endpoint 3162332 + 129140163 z. -/
def route3 : Chain :=
  ⟨⟨473280274, 19327352832⟩, 31, [], 31⟩

theorem line3 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 473280274 19327352832 :=
  path (face J) hinv route3 (by decide +kernel)

/-- n = 2027 (mod 65536): B = 598028050 (mod 19327352832), clock 31, endpoint 11987588 + 387420489 z. -/
def route4 : Chain :=
  ⟨⟨598028050, 19327352832⟩, 31, [], 31⟩

theorem line4 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 598028050 19327352832 :=
  path (face J) hinv route4 (by decide +kernel)

/-- n = 2077 (mod 65536): B = 612773650 (mod 19327352832), clock 31, endpoint 12283166 + 387420489 z. -/
def route5 : Chain :=
  ⟨⟨612773650, 19327352832⟩, 31, [], 31⟩

theorem line5 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 612773650 19327352832 :=
  path (face J) hinv route5 (by decide +kernel)

/-- n = 2687 (mod 65536): B = 792669970 (mod 19327352832), clock 31, endpoint 15889223 + 387420489 z. -/
def route6 : Chain :=
  ⟨⟨792669970, 19327352832⟩, 31, [], 31⟩

theorem line6 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 792669970 19327352832 :=
  path (face J) hinv route6 (by decide +kernel)

/-- n = 2748 (mod 65536): B = 810659602 (mod 19327352832), clock 31, endpoint 1805537 + 43046721 z. -/
def route7 : Chain :=
  ⟨⟨810659602, 19327352832⟩, 31, [], 31⟩

theorem line7 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 810659602 19327352832 :=
  path (face J) hinv route7 (by decide +kernel)

/-- n = 3309 (mod 65536): B = 976105234 (mod 19327352832), clock 31, endpoint 19566218 + 387420489 z. -/
def route8 : Chain :=
  ⟨⟨976105234, 19327352832⟩, 31, [], 31⟩

theorem line8 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 976105234 19327352832 :=
  path (face J) hinv route8 (by decide +kernel)

/-- n = 3409 (mod 65536): B = 1005596434 (mod 19327352832), clock 31, endpoint 20157374 + 387420489 z. -/
def route9 : Chain :=
  ⟨⟨1005596434, 19327352832⟩, 31, [], 31⟩

theorem line9 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1005596434 19327352832 :=
  path (face J) hinv route9 (by decide +kernel)

/-- n = 3583 (mod 65536): B = 1056911122 (mod 19327352832), clock 31, endpoint 7061996 + 129140163 z. -/
def route10 : Chain :=
  ⟨⟨1056911122, 19327352832⟩, 31, [], 31⟩

theorem line10 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1056911122 19327352832 :=
  path (face J) hinv route10 (by decide +kernel)

/-- n = 3677 (mod 65536): B = 1084632850 (mod 19327352832), clock 31, endpoint 7247225 + 129140163 z. -/
def route11 : Chain :=
  ⟨⟨1084632850, 19327352832⟩, 31, [], 31⟩

theorem line11 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1084632850 19327352832 :=
  path (face J) hinv route11 (by decide +kernel)

/-- n = 3809 (mod 65536): B = 1123561234 (mod 19327352832), clock 31, endpoint 7507334 + 129140163 z. -/
def route12 : Chain :=
  ⟨⟨1123561234, 19327352832⟩, 31, [], 31⟩

theorem line12 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1123561234 19327352832 :=
  path (face J) hinv route12 (by decide +kernel)

/-- n = 4025 (mod 65536): B = 1187262226 (mod 19327352832), clock 31, endpoint 23798900 + 387420489 z. -/
def route13 : Chain :=
  ⟨⟨1187262226, 19327352832⟩, 31, [], 31⟩

theorem line13 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1187262226 19327352832 :=
  path (face J) hinv route13 (by decide +kernel)

/-- n = 4188 (mod 65536): B = 1235332882 (mod 19327352832), clock 31, endpoint 8254163 + 129140163 z. -/
def route14 : Chain :=
  ⟨⟨1235332882, 19327352832⟩, 31, [], 31⟩

theorem line14 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1235332882 19327352832 :=
  path (face J) hinv route14 (by decide +kernel)

/-- n = 4836 (mod 65536): B = 1426435858 (mod 19327352832), clock 31, endpoint 28593182 + 387420489 z. -/
def route15 : Chain :=
  ⟨⟨1426435858, 19327352832⟩, 31, [], 31⟩

theorem line15 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1426435858 19327352832 :=
  path (face J) hinv route15 (by decide +kernel)

/-- n = 4949 (mod 65536): B = 1459760914 (mod 19327352832), clock 31, endpoint 29261189 + 387420489 z. -/
def route16 : Chain :=
  ⟨⟨1459760914, 19327352832⟩, 31, [], 31⟩

theorem line16 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1459760914 19327352832 :=
  path (face J) hinv route16 (by decide +kernel)

/-- n = 5053 (mod 65536): B = 1490431762 (mod 19327352832), clock 31, endpoint 9958664 + 129140163 z. -/
def route17 : Chain :=
  ⟨⟨1490431762, 19327352832⟩, 31, [], 31⟩

theorem line17 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1490431762 19327352832 :=
  path (face J) hinv route17 (by decide +kernel)

/-- n = 5391 (mod 65536): B = 1590112018 (mod 19327352832), clock 31, endpoint 95622302 + 1162261467 z. -/
def route18 : Chain :=
  ⟨⟨1590112018, 19327352832⟩, 31, [], 31⟩

theorem line18 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1590112018 19327352832 :=
  path (face J) hinv route18 (by decide +kernel)

/-- n = 5431 (mod 65536): B = 1601908498 (mod 19327352832), clock 31, endpoint 10703522 + 129140163 z. -/
def route19 : Chain :=
  ⟨⟨1601908498, 19327352832⟩, 31, [], 31⟩

theorem line19 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1601908498 19327352832 :=
  path (face J) hinv route19 (by decide +kernel)

/-- n = 5515 (mod 65536): B = 1626681106 (mod 19327352832), clock 31, endpoint 32607137 + 387420489 z. -/
def route20 : Chain :=
  ⟨⟨1626681106, 19327352832⟩, 31, [], 31⟩

theorem line20 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1626681106 19327352832 :=
  path (face J) hinv route20 (by decide +kernel)

/-- n = 5575 (mod 65536): B = 1644375826 (mod 19327352832), clock 31, endpoint 3662426 + 43046721 z. -/
def route21 : Chain :=
  ⟨⟨1644375826, 19327352832⟩, 31, [], 31⟩

theorem line21 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1644375826 19327352832 :=
  path (face J) hinv route21 (by decide +kernel)

/-- n = 5741 (mod 65536): B = 1693331218 (mod 19327352832), clock 31, endpoint 33943151 + 387420489 z. -/
def route22 : Chain :=
  ⟨⟨1693331218, 19327352832⟩, 31, [], 31⟩

theorem line22 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1693331218 19327352832 :=
  path (face J) hinv route22 (by decide +kernel)

/-- n = 6027 (mod 65536): B = 1777676050 (mod 19327352832), clock 31, endpoint 3959318 + 43046721 z. -/
def route23 : Chain :=
  ⟨⟨1777676050, 19327352832⟩, 31, [], 31⟩

theorem line23 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1777676050 19327352832 :=
  path (face J) hinv route23 (by decide +kernel)

/-- n = 6253 (mod 65536): B = 1844326162 (mod 19327352832), clock 31, endpoint 4107764 + 43046721 z. -/
def route24 : Chain :=
  ⟨⟨1844326162, 19327352832⟩, 31, [], 31⟩

theorem line24 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1844326162 19327352832 :=
  path (face J) hinv route24 (by decide +kernel)

/-- n = 6364 (mod 65536): B = 1877061394 (mod 19327352832), clock 31, endpoint 37626059 + 387420489 z. -/
def route25 : Chain :=
  ⟨⟨1877061394, 19327352832⟩, 31, [], 31⟩

theorem line25 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1877061394 19327352832 :=
  path (face J) hinv route25 (by decide +kernel)

/-- n = 6651 (mod 65536): B = 1961701138 (mod 19327352832), clock 31, endpoint 4369187 + 43046721 z. -/
def route26 : Chain :=
  ⟨⟨1961701138, 19327352832⟩, 31, [], 31⟩

theorem line26 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1961701138 19327352832 :=
  path (face J) hinv route26 (by decide +kernel)

/-- n = 6693 (mod 65536): B = 1974087442 (mod 19327352832), clock 31, endpoint 13190321 + 129140163 z. -/
def route27 : Chain :=
  ⟨⟨1974087442, 19327352832⟩, 31, [], 31⟩

theorem line27 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 1974087442 19327352832 :=
  path (face J) hinv route27 (by decide +kernel)

/-- n = 6815 (mod 65536): B = 2010066706 (mod 19327352832), clock 31, endpoint 40292174 + 387420489 z. -/
def route28 : Chain :=
  ⟨⟨2010066706, 19327352832⟩, 31, [], 31⟩

theorem line28 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2010066706 19327352832 :=
  path (face J) hinv route28 (by decide +kernel)

/-- n = 6876 (mod 65536): B = 2028056338 (mod 19327352832), clock 31, endpoint 4516976 + 43046721 z. -/
def route29 : Chain :=
  ⟨⟨2028056338, 19327352832⟩, 31, [], 31⟩

theorem line29 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2028056338 19327352832 :=
  path (face J) hinv route29 (by decide +kernel)

/-- n = 6919 (mod 65536): B = 2040737554 (mod 19327352832), clock 31, endpoint 13635659 + 129140163 z. -/
def route30 : Chain :=
  ⟨⟨2040737554, 19327352832⟩, 31, [], 31⟩

theorem line30 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2040737554 19327352832 :=
  path (face J) hinv route30 (by decide +kernel)

/-- n = 7239 (mod 65536): B = 2135109394 (mod 19327352832), clock 31, endpoint 128396036 + 1162261467 z. -/
def route31 : Chain :=
  ⟨⟨2135109394, 19327352832⟩, 31, [], 31⟩

theorem line31 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2135109394 19327352832 :=
  path (face J) hinv route31 (by decide +kernel)

/-- n = 7381 (mod 65536): B = 2176986898 (mod 19327352832), clock 31, endpoint 43638122 + 387420489 z. -/
def route32 : Chain :=
  ⟨⟨2176986898, 19327352832⟩, 31, [], 31⟩

theorem line32 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2176986898 19327352832 :=
  path (face J) hinv route32 (by decide +kernel)

/-- n = 7631 (mod 65536): B = 2250714898 (mod 19327352832), clock 31, endpoint 45116012 + 387420489 z. -/
def route33 : Chain :=
  ⟨⟨2250714898, 19327352832⟩, 31, [], 31⟩

theorem line33 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2250714898 19327352832 :=
  path (face J) hinv route33 (by decide +kernel)

/-- n = 7636 (mod 65536): B = 2252189458 (mod 19327352832), clock 31, endpoint 15048524 + 129140163 z. -/
def route34 : Chain :=
  ⟨⟨2252189458, 19327352832⟩, 31, [], 31⟩

theorem line34 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2252189458 19327352832 :=
  path (face J) hinv route34 (by decide +kernel)

/-- n = 7749 (mod 65536): B = 2285514514 (mod 19327352832), clock 31, endpoint 15271193 + 129140163 z. -/
def route35 : Chain :=
  ⟨⟨2285514514, 19327352832⟩, 31, [], 31⟩

theorem line35 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2285514514 19327352832 :=
  path (face J) hinv route35 (by decide +kernel)

/-- n = 7893 (mod 65536): B = 2327981842 (mod 19327352832), clock 31, endpoint 5184983 + 43046721 z. -/
def route36 : Chain :=
  ⟨⟨2327981842, 19327352832⟩, 31, [], 31⟩

theorem line36 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2327981842 19327352832 :=
  path (face J) hinv route36 (by decide +kernel)

/-- n = 7983 (mod 65536): B = 2354523922 (mod 19327352832), clock 31, endpoint 47196884 + 387420489 z. -/
def route37 : Chain :=
  ⟨⟨2354523922, 19327352832⟩, 31, [], 31⟩

theorem line37 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2354523922 19327352832 :=
  path (face J) hinv route37 (by decide +kernel)

/-- n = 8015 (mod 65536): B = 2363961106 (mod 19327352832), clock 31, endpoint 142158161 + 1162261467 z. -/
def route38 : Chain :=
  ⟨⟨2363961106, 19327352832⟩, 31, [], 31⟩

theorem line38 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2363961106 19327352832 :=
  path (face J) hinv route38 (by decide +kernel)

/-- n = 8285 (mod 65536): B = 2443587346 (mod 19327352832), clock 31, endpoint 48982178 + 387420489 z. -/
def route39 : Chain :=
  ⟨⟨2443587346, 19327352832⟩, 31, [], 31⟩

theorem line39 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2443587346 19327352832 :=
  path (face J) hinv route39 (by decide +kernel)

/-- n = 8385 (mod 65536): B = 2473078546 (mod 19327352832), clock 31, endpoint 49573334 + 387420489 z. -/
def route40 : Chain :=
  ⟨⟨2473078546, 19327352832⟩, 31, [], 31⟩

theorem line40 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2473078546 19327352832 :=
  path (face J) hinv route40 (by decide +kernel)

/-- n = 8785 (mod 65536): B = 2591043346 (mod 19327352832), clock 31, endpoint 17312654 + 129140163 z. -/
def route41 : Chain :=
  ⟨⟨2591043346, 19327352832⟩, 31, [], 31⟩

theorem line41 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2591043346 19327352832 :=
  path (face J) hinv route41 (by decide +kernel)

/-- n = 8907 (mod 65536): B = 2627022610 (mod 19327352832), clock 31, endpoint 52659173 + 387420489 z. -/
def route42 : Chain :=
  ⟨⟨2627022610, 19327352832⟩, 31, [], 31⟩

theorem line42 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2627022610 19327352832 :=
  path (face J) hinv route42 (by decide +kernel)

/-- n = 9181 (mod 65536): B = 2707828498 (mod 19327352832), clock 31, endpoint 18092981 + 129140163 z. -/
def route43 : Chain :=
  ⟨⟨2707828498, 19327352832⟩, 31, [], 31⟩

theorem line43 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2707828498 19327352832 :=
  path (face J) hinv route43 (by decide +kernel)

/-- n = 9189 (mod 65536): B = 2710187794 (mod 19327352832), clock 31, endpoint 488936108 + 3486784401 z. -/
def route44 : Chain :=
  ⟨⟨2710187794, 19327352832⟩, 31, [], 31⟩

theorem line44 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2710187794 19327352832 :=
  path (face J) hinv route44 (by decide +kernel)

/-- n = 9444 (mod 65536): B = 2785390354 (mod 19327352832), clock 31, endpoint 167501054 + 1162261467 z. -/
def route45 : Chain :=
  ⟨⟨2785390354, 19327352832⟩, 31, [], 31⟩

theorem line45 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2785390354 19327352832 :=
  path (face J) hinv route45 (by decide +kernel)

/-- n = 9740 (mod 65536): B = 2872684306 (mod 19327352832), clock 31, endpoint 2132723 + 14348907 z. -/
def route46 : Chain :=
  ⟨⟨2872684306, 19327352832⟩, 31, [], 31⟩

theorem line46 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 2872684306 19327352832 :=
  path (face J) hinv route46 (by decide +kernel)

/-- n = 10211 (mod 65536): B = 3011587858 (mod 19327352832), clock 31, endpoint 6707540 + 43046721 z. -/
def route47 : Chain :=
  ⟨⟨3011587858, 19327352832⟩, 31, [], 31⟩

theorem line47 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3011587858 19327352832 :=
  path (face J) hinv route47 (by decide +kernel)

/-- n = 10425 (mod 65536): B = 3074699026 (mod 19327352832), clock 31, endpoint 20544311 + 129140163 z. -/
def route48 : Chain :=
  ⟨⟨3074699026, 19327352832⟩, 31, [], 31⟩

theorem line48 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3074699026 19327352832 :=
  path (face J) hinv route48 (by decide +kernel)

/-- n = 10628 (mod 65536): B = 3134566162 (mod 19327352832), clock 31, endpoint 62832980 + 387420489 z. -/
def route49 : Chain :=
  ⟨⟨3134566162, 19327352832⟩, 31, [], 31⟩

theorem line49 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3134566162 19327352832 :=
  path (face J) hinv route49 (by decide +kernel)

/-- n = 11140 (mod 65536): B = 3285561106 (mod 19327352832), clock 31, endpoint 197579108 + 1162261467 z. -/
def route50 : Chain :=
  ⟨⟨3285561106, 19327352832⟩, 31, [], 31⟩

theorem line50 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3285561106 19327352832 :=
  path (face J) hinv route50 (by decide +kernel)

/-- n = 11141 (mod 65536): B = 3285856018 (mod 19327352832), clock 31, endpoint 21955205 + 129140163 z. -/
def route51 : Chain :=
  ⟨⟨3285856018, 19327352832⟩, 31, [], 31⟩

theorem line51 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3285856018 19327352832 :=
  path (face J) hinv route51 (by decide +kernel)

/-- n = 11339 (mod 65536): B = 3344248594 (mod 19327352832), clock 31, endpoint 67036106 + 387420489 z. -/
def route52 : Chain :=
  ⟨⟨3344248594, 19327352832⟩, 31, [], 31⟩

theorem line52 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3344248594 19327352832 :=
  path (face J) hinv route52 (by decide +kernel)

/-- n = 11423 (mod 65536): B = 3369021202 (mod 19327352832), clock 31, endpoint 202598030 + 1162261467 z. -/
def route53 : Chain :=
  ⟨⟨3369021202, 19327352832⟩, 31, [], 31⟩

theorem line53 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3369021202 19327352832 :=
  path (face J) hinv route53 (by decide +kernel)

/-- n = 11489 (mod 65536): B = 3388485394 (mod 19327352832), clock 31, endpoint 67922840 + 387420489 z. -/
def route54 : Chain :=
  ⟨⟨3388485394, 19327352832⟩, 31, [], 31⟩

theorem line54 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3388485394 19327352832 :=
  path (face J) hinv route54 (by decide +kernel)

/-- n = 11851 (mod 65536): B = 3495243538 (mod 19327352832), clock 31, endpoint 7784759 + 43046721 z. -/
def route55 : Chain :=
  ⟨⟨3495243538, 19327352832⟩, 31, [], 31⟩

theorem line55 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3495243538 19327352832 :=
  path (face J) hinv route55 (by decide +kernel)

/-- n = 12413 (mod 65536): B = 3660984082 (mod 19327352832), clock 31, endpoint 73385129 + 387420489 z. -/
def route56 : Chain :=
  ⟨⟨3660984082, 19327352832⟩, 31, [], 31⟩

theorem line56 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3660984082 19327352832 :=
  path (face J) hinv route56 (by decide +kernel)

/-- n = 12517 (mod 65536): B = 3691654930 (mod 19327352832), clock 31, endpoint 24666644 + 129140163 z. -/
def route57 : Chain :=
  ⟨⟨3691654930, 19327352832⟩, 31, [], 31⟩

theorem line57 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3691654930 19327352832 :=
  path (face J) hinv route57 (by decide +kernel)

/-- n = 12607 (mod 65536): B = 3718197010 (mod 19327352832), clock 31, endpoint 74531972 + 387420489 z. -/
def route58 : Chain :=
  ⟨⟨3718197010, 19327352832⟩, 31, [], 31⟩

theorem line58 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3718197010 19327352832 :=
  path (face J) hinv route58 (by decide +kernel)

/-- n = 12612 (mod 65536): B = 3719671570 (mod 19327352832), clock 31, endpoint 24853844 + 129140163 z. -/
def route59 : Chain :=
  ⟨⟨3719671570, 19327352832⟩, 31, [], 31⟩

theorem line59 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3719671570 19327352832 :=
  path (face J) hinv route59 (by decide +kernel)

/-- n = 12695 (mod 65536): B = 3744149266 (mod 19327352832), clock 31, endpoint 675469712 + 3486784401 z. -/
def route60 : Chain :=
  ⟨⟨3744149266, 19327352832⟩, 31, [], 31⟩

theorem line60 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3744149266 19327352832 :=
  path (face J) hinv route60 (by decide +kernel)

/-- n = 13092 (mod 65536): B = 3861229330 (mod 19327352832), clock 31, endpoint 77399084 + 387420489 z. -/
def route61 : Chain :=
  ⟨⟨3861229330, 19327352832⟩, 31, [], 31⟩

theorem line61 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3861229330 19327352832 :=
  path (face J) hinv route61 (by decide +kernel)

/-- n = 13095 (mod 65536): B = 3862114066 (mod 19327352832), clock 31, endpoint 8601869 + 43046721 z. -/
def route62 : Chain :=
  ⟨⟨3862114066, 19327352832⟩, 31, [], 31⟩

theorem line62 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3862114066 19327352832 :=
  path (face J) hinv route62 (by decide +kernel)

/-- n = 13119 (mod 65536): B = 3869191954 (mod 19327352832), clock 31, endpoint 232676084 + 1162261467 z. -/
def route63 : Chain :=
  ⟨⟨3869191954, 19327352832⟩, 31, [], 31⟩

theorem line63 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 3869191954 19327352832 :=
  path (face J) hinv route63 (by decide +kernel)

/-- n = 13604 (mod 65536): B = 4012224274 (mod 19327352832), clock 31, endpoint 8936201 + 43046721 z. -/
def route64 : Chain :=
  ⟨⟨4012224274, 19327352832⟩, 31, [], 31⟩

theorem line64 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4012224274 19327352832 :=
  path (face J) hinv route64 (by decide +kernel)

/-- n = 13913 (mod 65536): B = 4103352082 (mod 19327352832), clock 31, endpoint 27417494 + 129140163 z. -/
def route65 : Chain :=
  ⟨⟨4103352082, 19327352832⟩, 31, [], 31⟩

theorem line65 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4103352082 19327352832 :=
  path (face J) hinv route65 (by decide +kernel)

/-- n = 14383 (mod 65536): B = 4241960722 (mod 19327352832), clock 31, endpoint 28343639 + 129140163 z. -/
def route66 : Chain :=
  ⟨⟨4241960722, 19327352832⟩, 31, [], 31⟩

theorem line66 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4241960722 19327352832 :=
  path (face J) hinv route66 (by decide +kernel)

/-- n = 14591 (mod 65536): B = 4303302418 (mod 19327352832), clock 31, endpoint 28753508 + 129140163 z. -/
def route67 : Chain :=
  ⟨⟨4303302418, 19327352832⟩, 31, [], 31⟩

theorem line67 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4303302418 19327352832 :=
  path (face J) hinv route67 (by decide +kernel)

/-- n = 15071 (mod 65536): B = 4444860178 (mod 19327352832), clock 31, endpoint 89098076 + 387420489 z. -/
def route68 : Chain :=
  ⟨⟨4444860178, 19327352832⟩, 31, [], 31⟩

theorem line68 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4444860178 19327352832 :=
  path (face J) hinv route68 (by decide +kernel)

/-- n = 15213 (mod 65536): B = 4486737682 (mod 19327352832), clock 31, endpoint 29979173 + 129140163 z. -/
def route69 : Chain :=
  ⟨⟨4486737682, 19327352832⟩, 31, [], 31⟩

theorem line69 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4486737682 19327352832 :=
  path (face J) hinv route69 (by decide +kernel)

/-- n = 15221 (mod 65536): B = 4489096978 (mod 19327352832), clock 31, endpoint 89984810 + 387420489 z. -/
def route70 : Chain :=
  ⟨⟨4489096978, 19327352832⟩, 31, [], 31⟩

theorem line70 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4489096978 19327352832 :=
  path (face J) hinv route70 (by decide +kernel)

/-- n = 15269 (mod 65536): B = 4503252754 (mod 19327352832), clock 31, endpoint 30089522 + 129140163 z. -/
def route71 : Chain :=
  ⟨⟨4503252754, 19327352832⟩, 31, [], 31⟩

theorem line71 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4503252754 19327352832 :=
  path (face J) hinv route71 (by decide +kernel)

/-- n = 15583 (mod 65536): B = 4595855122 (mod 19327352832), clock 31, endpoint 10236089 + 43046721 z. -/
def route72 : Chain :=
  ⟨⟨4595855122, 19327352832⟩, 31, [], 31⟩

theorem line72 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4595855122 19327352832 :=
  path (face J) hinv route72 (by decide +kernel)

/-- n = 15749 (mod 65536): B = 4644810514 (mod 19327352832), clock 31, endpoint 93106118 + 387420489 z. -/
def route73 : Chain :=
  ⟨⟨4644810514, 19327352832⟩, 31, [], 31⟩

theorem line73 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4644810514 19327352832 :=
  path (face J) hinv route73 (by decide +kernel)

/-- n = 16145 (mod 65536): B = 4761595666 (mod 19327352832), clock 31, endpoint 95447099 + 387420489 z. -/
def route74 : Chain :=
  ⟨⟨4761595666, 19327352832⟩, 31, [], 31⟩

theorem line74 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4761595666 19327352832 :=
  path (face J) hinv route74 (by decide +kernel)

/-- n = 16249 (mod 65536): B = 4792266514 (mod 19327352832), clock 31, endpoint 32020634 + 129140163 z. -/
def route75 : Chain :=
  ⟨⟨4792266514, 19327352832⟩, 31, [], 31⟩

theorem line75 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4792266514 19327352832 :=
  path (face J) hinv route75 (by decide +kernel)

/-- n = 16465 (mod 65536): B = 4855967506 (mod 19327352832), clock 31, endpoint 97338800 + 387420489 z. -/
def route76 : Chain :=
  ⟨⟨4855967506, 19327352832⟩, 31, [], 31⟩

theorem line76 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4855967506 19327352832 :=
  path (face J) hinv route76 (by decide +kernel)

/-- n = 16601 (mod 65536): B = 4896075538 (mod 19327352832), clock 31, endpoint 10904753 + 43046721 z. -/
def route77 : Chain :=
  ⟨⟨4896075538, 19327352832⟩, 31, [], 31⟩

theorem line77 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4896075538 19327352832 :=
  path (face J) hinv route77 (by decide +kernel)

/-- n = 16645 (mod 65536): B = 4909051666 (mod 19327352832), clock 31, endpoint 32800961 + 129140163 z. -/
def route78 : Chain :=
  ⟨⟨4909051666, 19327352832⟩, 31, [], 31⟩

theorem line78 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4909051666 19327352832 :=
  path (face J) hinv route78 (by decide +kernel)

/-- n = 16711 (mod 65536): B = 4928515858 (mod 19327352832), clock 31, endpoint 98793047 + 387420489 z. -/
def route79 : Chain :=
  ⟨⟨4928515858, 19327352832⟩, 31, [], 31⟩

theorem line79 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4928515858 19327352832 :=
  path (face J) hinv route79 (by decide +kernel)

/-- n = 16769 (mod 65536): B = 4945620754 (mod 19327352832), clock 31, endpoint 297407747 + 1162261467 z. -/
def route80 : Chain :=
  ⟨⟨4945620754, 19327352832⟩, 31, [], 31⟩

theorem line80 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 4945620754 19327352832 :=
  path (face J) hinv route80 (by decide +kernel)

/-- n = 17021 (mod 65536): B = 5019938578 (mod 19327352832), clock 31, endpoint 301876895 + 1162261467 z. -/
def route81 : Chain :=
  ⟨⟨5019938578, 19327352832⟩, 31, [], 31⟩

theorem line81 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5019938578 19327352832 :=
  path (face J) hinv route81 (by decide +kernel)

/-- n = 17223 (mod 65536): B = 5079510802 (mod 19327352832), clock 31, endpoint 11313308 + 43046721 z. -/
def route82 : Chain :=
  ⟨⟨5079510802, 19327352832⟩, 31, [], 31⟩

theorem line82 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5079510802 19327352832 :=
  path (face J) hinv route82 (by decide +kernel)

/-- n = 17361 (mod 65536): B = 5120208658 (mod 19327352832), clock 31, endpoint 34211855 + 129140163 z. -/
def route83 : Chain :=
  ⟨⟨5120208658, 19327352832⟩, 31, [], 31⟩

theorem line83 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5120208658 19327352832 :=
  path (face J) hinv route83 (by decide +kernel)

/-- n = 17532 (mod 65536): B = 5170638610 (mod 19327352832), clock 31, endpoint 34548815 + 129140163 z. -/
def route84 : Chain :=
  ⟨⟨5170638610, 19327352832⟩, 31, [], 31⟩

theorem line84 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5170638610 19327352832 :=
  path (face J) hinv route84 (by decide +kernel)

/-- n = 17935 (mod 65536): B = 5289488146 (mod 19327352832), clock 31, endpoint 106028804 + 387420489 z. -/
def route85 : Chain :=
  ⟨⟨5289488146, 19327352832⟩, 31, [], 31⟩

theorem line85 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5289488146 19327352832 :=
  path (face J) hinv route85 (by decide +kernel)

/-- n = 18205 (mod 65536): B = 5369114386 (mod 19327352832), clock 31, endpoint 107624927 + 387420489 z. -/
def route86 : Chain :=
  ⟨⟨5369114386, 19327352832⟩, 31, [], 31⟩

theorem line86 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5369114386 19327352832 :=
  path (face J) hinv route86 (by decide +kernel)

/-- n = 18524 (mod 65536): B = 5463191314 (mod 19327352832), clock 31, endpoint 12167858 + 43046721 z. -/
def route87 : Chain :=
  ⟨⟨5463191314, 19327352832⟩, 31, [], 31⟩

theorem line87 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5463191314 19327352832 :=
  path (face J) hinv route87 (by decide +kernel)

/-- n = 18717 (mod 65536): B = 5520109330 (mod 19327352832), clock 31, endpoint 331954949 + 1162261467 z. -/
def route88 : Chain :=
  ⟨⟨5520109330, 19327352832⟩, 31, [], 31⟩

theorem line88 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5520109330 19327352832 :=
  path (face J) hinv route88 (by decide +kernel)

/-- n = 20103 (mod 65536): B = 5928857362 (mod 19327352832), clock 31, endpoint 118845083 + 387420489 z. -/
def route89 : Chain :=
  ⟨⟨5928857362, 19327352832⟩, 31, [], 31⟩

theorem line89 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5928857362 19327352832 :=
  path (face J) hinv route89 (by decide +kernel)

/-- n = 20189 (mod 65536): B = 5954219794 (mod 19327352832), clock 31, endpoint 39784493 + 129140163 z. -/
def route90 : Chain :=
  ⟨⟨5954219794, 19327352832⟩, 31, [], 31⟩

theorem line90 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5954219794 19327352832 :=
  path (face J) hinv route90 (by decide +kernel)

/-- n = 20197 (mod 65536): B = 5956579090 (mod 19327352832), clock 31, endpoint 119400770 + 387420489 z. -/
def route91 : Chain :=
  ⟨⟨5956579090, 19327352832⟩, 31, [], 31⟩

theorem line91 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5956579090 19327352832 :=
  path (face J) hinv route91 (by decide +kernel)

/-- n = 20220 (mod 65536): B = 5963362066 (mod 19327352832), clock 31, endpoint 13281860 + 43046721 z. -/
def route92 : Chain :=
  ⟨⟨5963362066, 19327352832⟩, 31, [], 31⟩

theorem line92 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 5963362066 19327352832 :=
  path (face J) hinv route92 (by decide +kernel)

/-- n = 20669 (mod 65536): B = 6095777554 (mod 19327352832), clock 31, endpoint 122191031 + 387420489 z. -/
def route93 : Chain :=
  ⟨⟨6095777554, 19327352832⟩, 31, [], 31⟩

theorem line93 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6095777554 19327352832 :=
  path (face J) hinv route93 (by decide +kernel)

/-- n = 20753 (mod 65536): B = 6120550162 (mod 19327352832), clock 31, endpoint 368062805 + 1162261467 z. -/
def route94 : Chain :=
  ⟨⟨6120550162, 19327352832⟩, 31, [], 31⟩

theorem line94 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6120550162 19327352832 :=
  path (face J) hinv route94 (by decide +kernel)

/-- n = 20811 (mod 65536): B = 6137655058 (mod 19327352832), clock 31, endpoint 41010158 + 129140163 z. -/
def route95 : Chain :=
  ⟨⟨6137655058, 19327352832⟩, 31, [], 31⟩

theorem line95 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6137655058 19327352832 :=
  path (face J) hinv route95 (by decide +kernel)

/-- n = 20932 (mod 65536): B = 6173339410 (mod 19327352832), clock 31, endpoint 123745772 + 387420489 z. -/
def route96 : Chain :=
  ⟨⟨6173339410, 19327352832⟩, 31, [], 31⟩

theorem line96 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6173339410 19327352832 :=
  path (face J) hinv route96 (by decide +kernel)

/-- n = 21093 (mod 65536): B = 6220820242 (mod 19327352832), clock 31, endpoint 41565845 + 129140163 z. -/
def route97 : Chain :=
  ⟨⟨6220820242, 19327352832⟩, 31, [], 31⟩

theorem line97 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6220820242 19327352832 :=
  path (face J) hinv route97 (by decide +kernel)

/-- n = 21181 (mod 65536): B = 6246772498 (mod 19327352832), clock 31, endpoint 13913084 + 43046721 z. -/
def route98 : Chain :=
  ⟨⟨6246772498, 19327352832⟩, 31, [], 31⟩

theorem line98 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6246772498 19327352832 :=
  path (face J) hinv route98 (by decide +kernel)

/-- n = 21431 (mod 65536): B = 6320500498 (mod 19327352832), clock 31, endpoint 3420782381 + 10460353203 z. -/
def route99 : Chain :=
  ⟨⟨6320500498, 19327352832⟩, 31, [], 31⟩

theorem line99 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6320500498 19327352832 :=
  path (face J) hinv route99 (by decide +kernel)

/-- n = 21621 (mod 65536): B = 6376533778 (mod 19327352832), clock 31, endpoint 42606281 + 129140163 z. -/
def route100 : Chain :=
  ⟨⟨6376533778, 19327352832⟩, 31, [], 31⟩

theorem line100 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6376533778 19327352832 :=
  path (face J) hinv route100 (by decide +kernel)

/-- n = 21716 (mod 65536): B = 6404550418 (mod 19327352832), clock 31, endpoint 42793481 + 129140163 z. -/
def route101 : Chain :=
  ⟨⟨6404550418, 19327352832⟩, 31, [], 31⟩

theorem line101 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6404550418 19327352832 :=
  path (face J) hinv route101 (by decide +kernel)

/-- n = 21847 (mod 65536): B = 6443183890 (mod 19327352832), clock 31, endpoint 43051619 + 129140163 z. -/
def route102 : Chain :=
  ⟨⟨6443183890, 19327352832⟩, 31, [], 31⟩

theorem line102 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6443183890 19327352832 :=
  path (face J) hinv route102 (by decide +kernel)

/-- n = 21860 (mod 65536): B = 6447017746 (mod 19327352832), clock 31, endpoint 14359079 + 43046721 z. -/
def route103 : Chain :=
  ⟨⟨6447017746, 19327352832⟩, 31, [], 31⟩

theorem line103 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6447017746 19327352832 :=
  path (face J) hinv route103 (by decide +kernel)

/-- n = 22055 (mod 65536): B = 6504525586 (mod 19327352832), clock 31, endpoint 43461488 + 129140163 z. -/
def route104 : Chain :=
  ⟨⟨6504525586, 19327352832⟩, 31, [], 31⟩

theorem line104 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6504525586 19327352832 :=
  path (face J) hinv route104 (by decide +kernel)

/-- n = 22069 (mod 65536): B = 6508654354 (mod 19327352832), clock 31, endpoint 130467224 + 387420489 z. -/
def route105 : Chain :=
  ⟨⟨6508654354, 19327352832⟩, 31, [], 31⟩

theorem line105 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6508654354 19327352832 :=
  path (face J) hinv route105 (by decide +kernel)

/-- n = 22356 (mod 65536): B = 6593294098 (mod 19327352832), clock 31, endpoint 44054615 + 129140163 z. -/
def route106 : Chain :=
  ⟨⟨6593294098, 19327352832⟩, 31, [], 31⟩

theorem line106 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6593294098 19327352832 :=
  path (face J) hinv route106 (by decide +kernel)

/-- n = 22535 (mod 65536): B = 6646083346 (mod 19327352832), clock 31, endpoint 133222016 + 387420489 z. -/
def route107 : Chain :=
  ⟨⟨6646083346, 19327352832⟩, 31, [], 31⟩

theorem line107 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6646083346 19327352832 :=
  path (face J) hinv route107 (by decide +kernel)

/-- n = 22564 (mod 65536): B = 6654635794 (mod 19327352832), clock 31, endpoint 44464484 + 129140163 z. -/
def route108 : Chain :=
  ⟨⟨6654635794, 19327352832⟩, 31, [], 31⟩

theorem line108 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6654635794 19327352832 :=
  path (face J) hinv route108 (by decide +kernel)

/-- n = 22651 (mod 65536): B = 6680293138 (mod 19327352832), clock 31, endpoint 14878640 + 43046721 z. -/
def route109 : Chain :=
  ⟨⟨6680293138, 19327352832⟩, 31, [], 31⟩

theorem line109 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6680293138 19327352832 :=
  path (face J) hinv route109 (by decide +kernel)

/-- n = 22911 (mod 65536): B = 6756970258 (mod 19327352832), clock 31, endpoint 135444764 + 387420489 z. -/
def route110 : Chain :=
  ⟨⟨6756970258, 19327352832⟩, 31, [], 31⟩

theorem line110 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6756970258 19327352832 :=
  path (face J) hinv route110 (by decide +kernel)

/-- n = 23047 (mod 65536): B = 6797078290 (mod 19327352832), clock 31, endpoint 15138749 + 43046721 z. -/
def route111 : Chain :=
  ⟨⟨6797078290, 19327352832⟩, 31, [], 31⟩

theorem line111 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6797078290 19327352832 :=
  path (face J) hinv route111 (by decide +kernel)

/-- n = 23137 (mod 65536): B = 6823620370 (mod 19327352832), clock 31, endpoint 136780778 + 387420489 z. -/
def route112 : Chain :=
  ⟨⟨6823620370, 19327352832⟩, 31, [], 31⟩

theorem line112 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6823620370 19327352832 :=
  path (face J) hinv route112 (by decide +kernel)

/-- n = 23609 (mod 65536): B = 6962818834 (mod 19327352832), clock 31, endpoint 139571039 + 387420489 z. -/
def route113 : Chain :=
  ⟨⟨6962818834, 19327352832⟩, 31, [], 31⟩

theorem line113 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 6962818834 19327352832 :=
  path (face J) hinv route113 (by decide +kernel)

/-- n = 23839 (mod 65536): B = 7030648594 (mod 19327352832), clock 31, endpoint 15658967 + 43046721 z. -/
def route114 : Chain :=
  ⟨⟨7030648594, 19327352832⟩, 31, [], 31⟩

theorem line114 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7030648594 19327352832 :=
  path (face J) hinv route114 (by decide +kernel)

/-- n = 24543 (mod 65536): B = 7238266642 (mod 19327352832), clock 31, endpoint 48364148 + 129140163 z. -/
def route115 : Chain :=
  ⟨⟨7238266642, 19327352832⟩, 31, [], 31⟩

theorem line115 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7238266642 19327352832 :=
  path (face J) hinv route115 (by decide +kernel)

/-- n = 24673 (mod 65536): B = 7276605202 (mod 19327352832), clock 31, endpoint 437582837 + 1162261467 z. -/
def route116 : Chain :=
  ⟨⟨7276605202, 19327352832⟩, 31, [], 31⟩

theorem line116 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7276605202 19327352832 :=
  path (face J) hinv route116 (by decide +kernel)

/-- n = 24783 (mod 65536): B = 7309045522 (mod 19327352832), clock 31, endpoint 146511218 + 387420489 z. -/
def route117 : Chain :=
  ⟨⟨7309045522, 19327352832⟩, 31, [], 31⟩

theorem line117 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7309045522 19327352832 :=
  path (face J) hinv route117 (by decide +kernel)

/-- n = 25335 (mod 65536): B = 7471836946 (mod 19327352832), clock 31, endpoint 49924802 + 129140163 z. -/
def route118 : Chain :=
  ⟨⟨7471836946, 19327352832⟩, 31, [], 31⟩

theorem line118 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7471836946 19327352832 :=
  path (face J) hinv route118 (by decide +kernel)

/-- n = 25701 (mod 65536): B = 7579774738 (mod 19327352832), clock 31, endpoint 151938038 + 387420489 z. -/
def route119 : Chain :=
  ⟨⟨7579774738, 19327352832⟩, 31, [], 31⟩

theorem line119 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7579774738 19327352832 :=
  path (face J) hinv route119 (by decide +kernel)

/-- n = 26919 (mod 65536): B = 7938977554 (mod 19327352832), clock 31, endpoint 53046110 + 129140163 z. -/
def route120 : Chain :=
  ⟨⟨7938977554, 19327352832⟩, 31, [], 31⟩

theorem line120 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 7938977554 19327352832 :=
  path (face J) hinv route120 (by decide +kernel)

/-- n = 27276 (mod 65536): B = 8044261138 (mod 19327352832), clock 31, endpoint 5972177 + 14348907 z. -/
def route121 : Chain :=
  ⟨⟨8044261138, 19327352832⟩, 31, [], 31⟩

theorem line121 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8044261138 19327352832 :=
  path (face J) hinv route121 (by decide +kernel)

/-- n = 27332 (mod 65536): B = 8060776210 (mod 19327352832), clock 31, endpoint 53859935 + 129140163 z. -/
def route122 : Chain :=
  ⟨⟨8060776210, 19327352832⟩, 31, [], 31⟩

theorem line122 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8060776210 19327352832 :=
  path (face J) hinv route122 (by decide +kernel)

/-- n = 27653 (mod 65536): B = 8155442962 (mod 19327352832), clock 31, endpoint 54492473 + 129140163 z. -/
def route123 : Chain :=
  ⟨⟨8155442962, 19327352832⟩, 31, [], 31⟩

theorem line123 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8155442962 19327352832 :=
  path (face J) hinv route123 (by decide +kernel)

/-- n = 28047 (mod 65536): B = 8271638290 (mod 19327352832), clock 31, endpoint 497419724 + 1162261467 z. -/
def route124 : Chain :=
  ⟨⟨8271638290, 19327352832⟩, 31, [], 31⟩

theorem line124 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8271638290 19327352832 :=
  path (face J) hinv route124 (by decide +kernel)

/-- n = 28097 (mod 65536): B = 8286383890 (mod 19327352832), clock 31, endpoint 498306458 + 1162261467 z. -/
def route125 : Chain :=
  ⟨⟨8286383890, 19327352832⟩, 31, [], 31⟩

theorem line125 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8286383890 19327352832 :=
  path (face J) hinv route125 (by decide +kernel)

/-- n = 28217 (mod 65536): B = 8321773330 (mod 19327352832), clock 31, endpoint 500434625 + 1162261467 z. -/
def route126 : Chain :=
  ⟨⟨8321773330, 19327352832⟩, 31, [], 31⟩

theorem line126 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8321773330 19327352832 :=
  path (face J) hinv route126 (by decide +kernel)

/-- n = 28509 (mod 65536): B = 8407887634 (mod 19327352832), clock 31, endpoint 168537719 + 387420489 z. -/
def route127 : Chain :=
  ⟨⟨8407887634, 19327352832⟩, 31, [], 31⟩

theorem line127 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8407887634 19327352832 :=
  path (face J) hinv route127 (by decide +kernel)

/-- n = 28739 (mod 65536): B = 8475717394 (mod 19327352832), clock 31, endpoint 6292496 + 14348907 z. -/
def route128 : Chain :=
  ⟨⟨8475717394, 19327352832⟩, 31, [], 31⟩

theorem line128 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8475717394 19327352832 :=
  path (face J) hinv route128 (by decide +kernel)

/-- n = 29067 (mod 65536): B = 8572448530 (mod 19327352832), clock 31, endpoint 57278792 + 129140163 z. -/
def route129 : Chain :=
  ⟨⟨8572448530, 19327352832⟩, 31, [], 31⟩

theorem line129 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8572448530 19327352832 :=
  path (face J) hinv route129 (by decide +kernel)

/-- n = 29207 (mod 65536): B = 8613736210 (mod 19327352832), clock 31, endpoint 172663994 + 387420489 z. -/
def route130 : Chain :=
  ⟨⟨8613736210, 19327352832⟩, 31, [], 31⟩

theorem line130 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8613736210 19327352832 :=
  path (face J) hinv route130 (by decide +kernel)

/-- n = 29293 (mod 65536): B = 8639098642 (mod 19327352832), clock 31, endpoint 57724130 + 129140163 z. -/
def route131 : Chain :=
  ⟨⟨8639098642, 19327352832⟩, 31, [], 31⟩

theorem line131 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8639098642 19327352832 :=
  path (face J) hinv route131 (by decide +kernel)

/-- n = 29311 (mod 65536): B = 8644407058 (mod 19327352832), clock 31, endpoint 57759599 + 129140163 z. -/
def route132 : Chain :=
  ⟨⟨8644407058, 19327352832⟩, 31, [], 31⟩

theorem line132 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8644407058 19327352832 :=
  path (face J) hinv route132 (by decide +kernel)

/-- n = 29437 (mod 65536): B = 8681565970 (mod 19327352832), clock 31, endpoint 19335962 + 43046721 z. -/
def route133 : Chain :=
  ⟨⟨8681565970, 19327352832⟩, 31, [], 31⟩

theorem line133 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8681565970 19327352832 :=
  path (face J) hinv route133 (by decide +kernel)

/-- n = 29933 (mod 65536): B = 8827842322 (mod 19327352832), clock 31, endpoint 58985264 + 129140163 z. -/
def route134 : Chain :=
  ⟨⟨8827842322, 19327352832⟩, 31, [], 31⟩

theorem line134 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8827842322 19327352832 :=
  path (face J) hinv route134 (by decide +kernel)

/-- n = 30141 (mod 65536): B = 8889184018 (mod 19327352832), clock 31, endpoint 59395133 + 129140163 z. -/
def route135 : Chain :=
  ⟨⟨8889184018, 19327352832⟩, 31, [], 31⟩

theorem line135 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8889184018 19327352832 :=
  path (face J) hinv route135 (by decide +kernel)

/-- n = 30199 (mod 65536): B = 8906288914 (mod 19327352832), clock 31, endpoint 59509424 + 129140163 z. -/
def route136 : Chain :=
  ⟨⟨8906288914, 19327352832⟩, 31, [], 31⟩

theorem line136 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8906288914 19327352832 :=
  path (face J) hinv route136 (by decide +kernel)

/-- n = 30425 (mod 65536): B = 8972939026 (mod 19327352832), clock 31, endpoint 59954762 + 129140163 z. -/
def route137 : Chain :=
  ⟨⟨8972939026, 19327352832⟩, 31, [], 31⟩

theorem line137 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 8972939026 19327352832 :=
  path (face J) hinv route137 (by decide +kernel)

/-- n = 30933 (mod 65536): B = 9122754322 (mod 19327352832), clock 31, endpoint 60955787 + 129140163 z. -/
def route138 : Chain :=
  ⟨⟨9122754322, 19327352832⟩, 31, [], 31⟩

theorem line138 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9122754322 19327352832 :=
  path (face J) hinv route138 (by decide +kernel)

/-- n = 31403 (mod 65536): B = 9261362962 (mod 19327352832), clock 31, endpoint 61881932 + 129140163 z. -/
def route139 : Chain :=
  ⟨⟨9261362962, 19327352832⟩, 31, [], 31⟩

theorem line139 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9261362962 19327352832 :=
  path (face J) hinv route139 (by decide +kernel)

/-- n = 31460 (mod 65536): B = 9278172946 (mod 19327352832), clock 31, endpoint 61994252 + 129140163 z. -/
def route140 : Chain :=
  ⟨⟨9278172946, 19327352832⟩, 31, [], 31⟩

theorem line140 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9278172946 19327352832 :=
  path (face J) hinv route140 (by decide +kernel)

/-- n = 31573 (mod 65536): B = 9311498002 (mod 19327352832), clock 31, endpoint 62216921 + 129140163 z. -/
def route141 : Chain :=
  ⟨⟨9311498002, 19327352832⟩, 31, [], 31⟩

theorem line141 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9311498002 19327352832 :=
  path (face J) hinv route141 (by decide +kernel)

/-- n = 31755 (mod 65536): B = 9365171986 (mod 19327352832), clock 31, endpoint 20858519 + 43046721 z. -/
def route142 : Chain :=
  ⟨⟨9365171986, 19327352832⟩, 31, [], 31⟩

theorem line142 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9365171986 19327352832 :=
  path (face J) hinv route142 (by decide +kernel)

/-- n = 31781 (mod 65536): B = 9372839698 (mod 19327352832), clock 31, endpoint 62626790 + 129140163 z. -/
def route143 : Chain :=
  ⟨⟨9372839698, 19327352832⟩, 31, [], 31⟩

theorem line143 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9372839698 19327352832 :=
  path (face J) hinv route143 (by decide +kernel)

/-- n = 32007 (mod 65536): B = 9439489810 (mod 19327352832), clock 31, endpoint 63072128 + 129140163 z. -/
def route144 : Chain :=
  ⟨⟨9439489810, 19327352832⟩, 31, [], 31⟩

theorem line144 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9439489810 19327352832 :=
  path (face J) hinv route144 (by decide +kernel)

/-- n = 33439 (mod 65536): B = 9861803794 (mod 19327352832), clock 31, endpoint 65893916 + 129140163 z. -/
def route145 : Chain :=
  ⟨⟨9861803794, 19327352832⟩, 31, [], 31⟩

theorem line145 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9861803794 19327352832 :=
  path (face J) hinv route145 (by decide +kernel)

/-- n = 33617 (mod 65536): B = 9914298130 (mod 19327352832), clock 31, endpoint 198734006 + 387420489 z. -/
def route146 : Chain :=
  ⟨⟨9914298130, 19327352832⟩, 31, [], 31⟩

theorem line146 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9914298130 19327352832 :=
  path (face J) hinv route146 (by decide +kernel)

/-- n = 33815 (mod 65536): B = 9972690706 (mod 19327352832), clock 31, endpoint 599713490 + 1162261467 z. -/
def route147 : Chain :=
  ⟨⟨9972690706, 19327352832⟩, 31, [], 31⟩

theorem line147 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 9972690706 19327352832 :=
  path (face J) hinv route147 (by decide +kernel)

/-- n = 34044 (mod 65536): B = 10040225554 (mod 19327352832), clock 31, endpoint 67086083 + 129140163 z. -/
def route148 : Chain :=
  ⟨⟨10040225554, 19327352832⟩, 31, [], 31⟩

theorem line148 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10040225554 19327352832 :=
  path (face J) hinv route148 (by decide +kernel)

/-- n = 34748 (mod 65536): B = 10247843602 (mod 19327352832), clock 31, endpoint 1848779903 + 3486784401 z. -/
def route149 : Chain :=
  ⟨⟨10247843602, 19327352832⟩, 31, [], 31⟩

theorem line149 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10247843602 19327352832 :=
  path (face J) hinv route149 (by decide +kernel)

/-- n = 34891 (mod 65536): B = 10290016018 (mod 19327352832), clock 31, endpoint 68755115 + 129140163 z. -/
def route150 : Chain :=
  ⟨⟨10290016018, 19327352832⟩, 31, [], 31⟩

theorem line150 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10290016018 19327352832 :=
  path (face J) hinv route150 (by decide +kernel)

/-- n = 34909 (mod 65536): B = 10295324434 (mod 19327352832), clock 31, endpoint 68790584 + 129140163 z. -/
def route151 : Chain :=
  ⟨⟨10295324434, 19327352832⟩, 31, [], 31⟩

theorem line151 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10295324434 19327352832 :=
  path (face J) hinv route151 (by decide +kernel)

/-- n = 34945 (mod 65536): B = 10305941266 (mod 19327352832), clock 31, endpoint 50200049720 + 94143178827 z. -/
def route152 : Chain :=
  ⟨⟨10305941266, 19327352832⟩, 31, [], 31⟩

theorem line152 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10305941266 19327352832 :=
  path (face J) hinv route152 (by decide +kernel)

/-- n = 35531 (mod 65536): B = 10478759698 (mod 19327352832), clock 31, endpoint 70016249 + 129140163 z. -/
def route153 : Chain :=
  ⟨⟨10478759698, 19327352832⟩, 31, [], 31⟩

theorem line153 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10478759698 19327352832 :=
  path (face J) hinv route153 (by decide +kernel)

/-- n = 35765 (mod 65536): B = 10547769106 (mod 19327352832), clock 31, endpoint 17125996232 + 31381059609 z. -/
def route154 : Chain :=
  ⟨⟨10547769106, 19327352832⟩, 31, [], 31⟩

theorem line154 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10547769106 19327352832 :=
  path (face J) hinv route154 (by decide +kernel)

/-- n = 35973 (mod 65536): B = 10609110802 (mod 19327352832), clock 31, endpoint 212661659 + 387420489 z. -/
def route155 : Chain :=
  ⟨⟨10609110802, 19327352832⟩, 31, [], 31⟩

theorem line155 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10609110802 19327352832 :=
  path (face J) hinv route155 (by decide +kernel)

/-- n = 35996 (mod 65536): B = 10615893778 (mod 19327352832), clock 31, endpoint 23644181 + 43046721 z. -/
def route156 : Chain :=
  ⟨⟨10615893778, 19327352832⟩, 31, [], 31⟩

theorem line156 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10615893778 19327352832 :=
  path (face J) hinv route156 (by decide +kernel)

/-- n = 36111 (mod 65536): B = 10649808658 (mod 19327352832), clock 31, endpoint 213477455 + 387420489 z. -/
def route157 : Chain :=
  ⟨⟨10649808658, 19327352832⟩, 31, [], 31⟩

theorem line157 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10649808658 19327352832 :=
  path (face J) hinv route157 (by decide +kernel)

/-- n = 36644 (mod 65536): B = 10806996754 (mod 19327352832), clock 31, endpoint 72209441 + 129140163 z. -/
def route158 : Chain :=
  ⟨⟨10806996754, 19327352832⟩, 31, [], 31⟩

theorem line158 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 10806996754 19327352832 :=
  path (face J) hinv route158 (by decide +kernel)

/-- n = 37463 (mod 65536): B = 11048529682 (mod 19327352832), clock 31, endpoint 221469896 + 387420489 z. -/
def route159 : Chain :=
  ⟨⟨11048529682, 19327352832⟩, 31, [], 31⟩

theorem line159 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11048529682 19327352832 :=
  path (face J) hinv route159 (by decide +kernel)

/-- n = 37975 (mod 65536): B = 11199524626 (mod 19327352832), clock 31, endpoint 24944069 + 43046721 z. -/
def route160 : Chain :=
  ⟨⟨11199524626, 19327352832⟩, 31, [], 31⟩

theorem line160 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11199524626 19327352832 :=
  path (face J) hinv route160 (by decide +kernel)

/-- n = 38623 (mod 65536): B = 11390627602 (mod 19327352832), clock 31, endpoint 76109105 + 129140163 z. -/
def route161 : Chain :=
  ⟨⟨11390627602, 19327352832⟩, 31, [], 31⟩

theorem line161 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11390627602 19327352832 :=
  path (face J) hinv route161 (by decide +kernel)

/-- n = 38763 (mod 65536): B = 11431915282 (mod 19327352832), clock 31, endpoint 229154933 + 387420489 z. -/
def route162 : Chain :=
  ⟨⟨11431915282, 19327352832⟩, 31, [], 31⟩

theorem line162 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11431915282 19327352832 :=
  path (face J) hinv route162 (by decide +kernel)

/-- n = 39037 (mod 65536): B = 11512721170 (mod 19327352832), clock 31, endpoint 76924901 + 129140163 z. -/
def route163 : Chain :=
  ⟨⟨11512721170, 19327352832⟩, 31, [], 31⟩

theorem line163 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11512721170 19327352832 :=
  path (face J) hinv route163 (by decide +kernel)

/-- n = 39276 (mod 65536): B = 11583205138 (mod 19327352832), clock 31, endpoint 25798619 + 43046721 z. -/
def route164 : Chain :=
  ⟨⟨11583205138, 19327352832⟩, 31, [], 31⟩

theorem line164 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11583205138 19327352832 :=
  path (face J) hinv route164 (by decide +kernel)

/-- n = 39332 (mod 65536): B = 11599720210 (mod 19327352832), clock 31, endpoint 25835402 + 43046721 z. -/
def route165 : Chain :=
  ⟨⟨11599720210, 19327352832⟩, 31, [], 31⟩

theorem line165 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11599720210 19327352832 :=
  path (face J) hinv route165 (by decide +kernel)

/-- n = 39900 (mod 65536): B = 11767230226 (mod 19327352832), clock 31, endpoint 26208488 + 43046721 z. -/
def route166 : Chain :=
  ⟨⟨11767230226, 19327352832⟩, 31, [], 31⟩

theorem line166 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11767230226 19327352832 :=
  path (face J) hinv route166 (by decide +kernel)

/-- n = 40263 (mod 65536): B = 11874283282 (mod 19327352832), clock 31, endpoint 79340762 + 129140163 z. -/
def route167 : Chain :=
  ⟨⟨11874283282, 19327352832⟩, 31, [], 31⟩

theorem line167 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11874283282 19327352832 :=
  path (face J) hinv route167 (by decide +kernel)

/-- n = 40449 (mod 65536): B = 11929136914 (mod 19327352832), clock 31, endpoint 717365504 + 1162261467 z. -/
def route168 : Chain :=
  ⟨⟨11929136914, 19327352832⟩, 31, [], 31⟩

theorem line168 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11929136914 19327352832 :=
  path (face J) hinv route168 (by decide +kernel)

/-- n = 40516 (mod 65536): B = 11948896018 (mod 19327352832), clock 31, endpoint 239517911 + 387420489 z. -/
def route169 : Chain :=
  ⟨⟨11948896018, 19327352832⟩, 31, [], 31⟩

theorem line169 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 11948896018 19327352832 :=
  path (face J) hinv route169 (by decide +kernel)

/-- n = 40836 (mod 65536): B = 12043267858 (mod 19327352832), clock 31, endpoint 241409612 + 387420489 z. -/
def route170 : Chain :=
  ⟨⟨12043267858, 19327352832⟩, 31, [], 31⟩

theorem line170 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12043267858 19327352832 :=
  path (face J) hinv route170 (by decide +kernel)

/-- n = 41255 (mod 65536): B = 12166835986 (mod 19327352832), clock 31, endpoint 27098507 + 43046721 z. -/
def route171 : Chain :=
  ⟨⟨12166835986, 19327352832⟩, 31, [], 31⟩

theorem line171 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12166835986 19327352832 :=
  path (face J) hinv route171 (by decide +kernel)

/-- n = 41311 (mod 65536): B = 12183351058 (mod 19327352832), clock 31, endpoint 27135290 + 43046721 z. -/
def route172 : Chain :=
  ⟨⟨12183351058, 19327352832⟩, 31, [], 31⟩

theorem line172 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12183351058 19327352832 :=
  path (face J) hinv route172 (by decide +kernel)

/-- n = 41337 (mod 65536): B = 12191018770 (mod 19327352832), clock 31, endpoint 81457103 + 129140163 z. -/
def route173 : Chain :=
  ⟨⟨12191018770, 19327352832⟩, 31, [], 31⟩

theorem line173 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12191018770 19327352832 :=
  path (face J) hinv route173 (by decide +kernel)

/-- n = 41732 (mod 65536): B = 12307509010 (mod 19327352832), clock 31, endpoint 82235459 + 129140163 z. -/
def route174 : Chain :=
  ⟨⟨12307509010, 19327352832⟩, 31, [], 31⟩

theorem line174 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12307509010 19327352832 :=
  path (face J) hinv route174 (by decide +kernel)

/-- n = 42373 (mod 65536): B = 12496547602 (mod 19327352832), clock 31, endpoint 83498564 + 129140163 z. -/
def route175 : Chain :=
  ⟨⟨12496547602, 19327352832⟩, 31, [], 31⟩

theorem line175 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12496547602 19327352832 :=
  path (face J) hinv route175 (by decide +kernel)

/-- n = 42447 (mod 65536): B = 12518371090 (mod 19327352832), clock 31, endpoint 752799440 + 1162261467 z. -/
def route176 : Chain :=
  ⟨⟨12518371090, 19327352832⟩, 31, [], 31⟩

theorem line176 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12518371090 19327352832 :=
  path (face J) hinv route176 (by decide +kernel)

/-- n = 42468 (mod 65536): B = 12524564242 (mod 19327352832), clock 31, endpoint 83685764 + 129140163 z. -/
def route177 : Chain :=
  ⟨⟨12524564242, 19327352832⟩, 31, [], 31⟩

theorem line177 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12524564242 19327352832 :=
  path (face J) hinv route177 (by decide +kernel)

/-- n = 42495 (mod 65536): B = 12532526866 (mod 19327352832), clock 31, endpoint 251216903 + 387420489 z. -/
def route178 : Chain :=
  ⟨⟨12532526866, 19327352832⟩, 31, [], 31⟩

theorem line178 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12532526866 19327352832 :=
  path (face J) hinv route178 (by decide +kernel)

/-- n = 42556 (mod 65536): B = 12550516498 (mod 19327352832), clock 31, endpoint 27953057 + 43046721 z. -/
def route179 : Chain :=
  ⟨⟨12550516498, 19327352832⟩, 31, [], 31⟩

theorem line179 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12550516498 19327352832 :=
  path (face J) hinv route179 (by decide +kernel)

/-- n = 42769 (mod 65536): B = 12613332754 (mod 19327352832), clock 31, endpoint 84278891 + 129140163 z. -/
def route180 : Chain :=
  ⟨⟨12613332754, 19327352832⟩, 31, [], 31⟩

theorem line180 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12613332754 19327352832 :=
  path (face J) hinv route180 (by decide +kernel)

/-- n = 42815 (mod 65536): B = 12626898706 (mod 19327352832), clock 31, endpoint 253108604 + 387420489 z. -/
def route181 : Chain :=
  ⟨⟨12626898706, 19327352832⟩, 31, [], 31⟩

theorem line181 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12626898706 19327352832 :=
  path (face J) hinv route181 (by decide +kernel)

/-- n = 42951 (mod 65536): B = 12667006738 (mod 19327352832), clock 31, endpoint 28212509 + 43046721 z. -/
def route182 : Chain :=
  ⟨⟨12667006738, 19327352832⟩, 31, [], 31⟩

theorem line182 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12667006738 19327352832 :=
  path (face J) hinv route182 (by decide +kernel)

/-- n = 43201 (mod 65536): B = 12740734738 (mod 19327352832), clock 31, endpoint 766171406 + 1162261467 z. -/
def route183 : Chain :=
  ⟨⟨12740734738, 19327352832⟩, 31, [], 31⟩

theorem line183 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12740734738 19327352832 :=
  path (face J) hinv route183 (by decide +kernel)

/-- n = 43371 (mod 65536): B = 12790869778 (mod 19327352832), clock 31, endpoint 769186307 + 1162261467 z. -/
def route184 : Chain :=
  ⟨⟨12790869778, 19327352832⟩, 31, [], 31⟩

theorem line184 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12790869778 19327352832 :=
  path (face J) hinv route184 (by decide +kernel)

/-- n = 43711 (mod 65536): B = 12891139858 (mod 19327352832), clock 31, endpoint 86135123 + 129140163 z. -/
def route185 : Chain :=
  ⟨⟨12891139858, 19327352832⟩, 31, [], 31⟩

theorem line185 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 12891139858 19327352832 :=
  path (face J) hinv route185 (by decide +kernel)

/-- n = 44221 (mod 65536): B = 13041544978 (mod 19327352832), clock 31, endpoint 87140090 + 129140163 z. -/
def route186 : Chain :=
  ⟨⟨13041544978, 19327352832⟩, 31, [], 31⟩

theorem line186 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13041544978 19327352832 :=
  path (face J) hinv route186 (by decide +kernel)

/-- n = 44447 (mod 65536): B = 13108195090 (mod 19327352832), clock 31, endpoint 87585428 + 129140163 z. -/
def route187 : Chain :=
  ⟨⟨13108195090, 19327352832⟩, 31, [], 31⟩

theorem line187 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13108195090 19327352832 :=
  path (face J) hinv route187 (by decide +kernel)

/-- n = 44535 (mod 65536): B = 13134147346 (mod 19327352832), clock 31, endpoint 29252945 + 43046721 z. -/
def route188 : Chain :=
  ⟨⟨13134147346, 19327352832⟩, 31, [], 31⟩

theorem line188 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13134147346 19327352832 :=
  path (face J) hinv route188 (by decide +kernel)

/-- n = 44729 (mod 65536): B = 13191360274 (mod 19327352832), clock 31, endpoint 88141115 + 129140163 z. -/
def route189 : Chain :=
  ⟨⟨13191360274, 19327352832⟩, 31, [], 31⟩

theorem line189 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13191360274 19327352832 :=
  path (face J) hinv route189 (by decide +kernel)

/-- n = 44761 (mod 65536): B = 13200797458 (mod 19327352832), clock 31, endpoint 29401391 + 43046721 z. -/
def route190 : Chain :=
  ⟨⟨13200797458, 19327352832⟩, 31, [], 31⟩

theorem line190 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13200797458 19327352832 :=
  path (face J) hinv route190 (by decide +kernel)

/-- n = 45124 (mod 65536): B = 13307850514 (mod 19327352832), clock 31, endpoint 800275241 + 1162261467 z. -/
def route191 : Chain :=
  ⟨⟨13307850514, 19327352832⟩, 31, [], 31⟩

theorem line191 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13307850514 19327352832 :=
  path (face J) hinv route191 (by decide +kernel)

/-- n = 45579 (mod 65536): B = 13442035474 (mod 19327352832), clock 31, endpoint 89816060 + 129140163 z. -/
def route192 : Chain :=
  ⟨⟨13442035474, 19327352832⟩, 31, [], 31⟩

theorem line192 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13442035474 19327352832 :=
  path (face J) hinv route192 (by decide +kernel)

/-- n = 45724 (mod 65536): B = 13484797714 (mod 19327352832), clock 31, endpoint 30033929 + 43046721 z. -/
def route193 : Chain :=
  ⟨⟨13484797714, 19327352832⟩, 31, [], 31⟩

theorem line193 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13484797714 19327352832 :=
  path (face J) hinv route193 (by decide +kernel)

/-- n = 45879 (mod 65536): B = 13530509074 (mod 19327352832), clock 31, endpoint 90407216 + 129140163 z. -/
def route194 : Chain :=
  ⟨⟨13530509074, 19327352832⟩, 31, [], 31⟩

theorem line194 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13530509074 19327352832 :=
  path (face J) hinv route194 (by decide +kernel)

/-- n = 46087 (mod 65536): B = 13591850770 (mod 19327352832), clock 31, endpoint 90817085 + 129140163 z. -/
def route195 : Chain :=
  ⟨⟨13591850770, 19327352832⟩, 31, [], 31⟩

theorem line195 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13591850770 19327352832 :=
  path (face J) hinv route195 (by decide +kernel)

/-- n = 46231 (mod 65536): B = 13634318098 (mod 19327352832), clock 31, endpoint 30366947 + 43046721 z. -/
def route196 : Chain :=
  ⟨⟨13634318098, 19327352832⟩, 31, [], 31⟩

theorem line196 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13634318098 19327352832 :=
  path (face J) hinv route196 (by decide +kernel)

/-- n = 46425 (mod 65536): B = 13691531026 (mod 19327352832), clock 31, endpoint 823348091 + 1162261467 z. -/
def route197 : Chain :=
  ⟨⟨13691531026, 19327352832⟩, 31, [], 31⟩

theorem line197 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13691531026 19327352832 :=
  path (face J) hinv route197 (by decide +kernel)

/-- n = 46727 (mod 65536): B = 13780594450 (mod 19327352832), clock 31, endpoint 92078219 + 129140163 z. -/
def route198 : Chain :=
  ⟨⟨13780594450, 19327352832⟩, 31, [], 31⟩

theorem line198 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13780594450 19327352832 :=
  path (face J) hinv route198 (by decide +kernel)

/-- n = 46735 (mod 65536): B = 13782953746 (mod 19327352832), clock 31, endpoint 2486537534 + 3486784401 z. -/
def route199 : Chain :=
  ⟨⟨13782953746, 19327352832⟩, 31, [], 31⟩

theorem line199 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13782953746 19327352832 :=
  path (face J) hinv route199 (by decide +kernel)

/-- n = 46773 (mod 65536): B = 13794160402 (mod 19327352832), clock 31, endpoint 276506588 + 387420489 z. -/
def route200 : Chain :=
  ⟨⟨13794160402, 19327352832⟩, 31, [], 31⟩

theorem line200 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13794160402 19327352832 :=
  path (face J) hinv route200 (by decide +kernel)

/-- n = 46909 (mod 65536): B = 13834268434 (mod 19327352832), clock 31, endpoint 30812285 + 43046721 z. -/
def route201 : Chain :=
  ⟨⟨13834268434, 19327352832⟩, 31, [], 31⟩

theorem line201 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13834268434 19327352832 :=
  path (face J) hinv route201 (by decide +kernel)

/-- n = 46935 (mod 65536): B = 13841936146 (mod 19327352832), clock 31, endpoint 92488088 + 129140163 z. -/
def route202 : Chain :=
  ⟨⟨13841936146, 19327352832⟩, 31, [], 31⟩

theorem line202 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13841936146 19327352832 :=
  path (face J) hinv route202 (by decide +kernel)

/-- n = 47087 (mod 65536): B = 13886762770 (mod 19327352832), clock 31, endpoint 278362820 + 387420489 z. -/
def route203 : Chain :=
  ⟨⟨13886762770, 19327352832⟩, 31, [], 31⟩

theorem line203 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13886762770 19327352832 :=
  path (face J) hinv route203 (by decide +kernel)

/-- n = 47103 (mod 65536): B = 13891481362 (mod 19327352832), clock 31, endpoint 835372217 + 1162261467 z. -/
def route204 : Chain :=
  ⟨⟨13891481362, 19327352832⟩, 31, [], 31⟩

theorem line204 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13891481362 19327352832 :=
  path (face J) hinv route204 (by decide +kernel)

/-- n = 47329 (mod 65536): B = 13958131474 (mod 19327352832), clock 31, endpoint 839380259 + 1162261467 z. -/
def route205 : Chain :=
  ⟨⟨13958131474, 19327352832⟩, 31, [], 31⟩

theorem line205 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 13958131474 19327352832 :=
  path (face J) hinv route205 (by decide +kernel)

/-- n = 47781 (mod 65536): B = 14091431698 (mod 19327352832), clock 31, endpoint 7626567089 + 10460353203 z. -/
def route206 : Chain :=
  ⟨⟨14091431698, 19327352832⟩, 31, [], 31⟩

theorem line206 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14091431698 19327352832 :=
  path (face J) hinv route206 (by decide +kernel)

/-- n = 48084 (mod 65536): B = 14180790034 (mod 19327352832), clock 31, endpoint 94752218 + 129140163 z. -/
def route207 : Chain :=
  ⟨⟨14180790034, 19327352832⟩, 31, [], 31⟩

theorem line207 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14180790034 19327352832 :=
  path (face J) hinv route207 (by decide +kernel)

/-- n = 48093 (mod 65536): B = 14183444242 (mod 19327352832), clock 31, endpoint 284309858 + 387420489 z. -/
def route208 : Chain :=
  ⟨⟨14183444242, 19327352832⟩, 31, [], 31⟩

theorem line208 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14183444242 19327352832 :=
  path (face J) hinv route208 (by decide +kernel)

/-- n = 48197 (mod 65536): B = 14214115090 (mod 19327352832), clock 31, endpoint 94974887 + 129140163 z. -/
def route209 : Chain :=
  ⟨⟨14214115090, 19327352832⟩, 31, [], 31⟩

theorem line209 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14214115090 19327352832 :=
  path (face J) hinv route209 (by decide +kernel)

/-- n = 48380 (mod 65536): B = 14268083986 (mod 19327352832), clock 31, endpoint 31778498 + 43046721 z. -/
def route210 : Chain :=
  ⟨⟨14268083986, 19327352832⟩, 31, [], 31⟩

theorem line210 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14268083986 19327352832 :=
  path (face J) hinv route210 (by decide +kernel)

/-- n = 48413 (mod 65536): B = 14277816082 (mod 19327352832), clock 31, endpoint 286201559 + 387420489 z. -/
def route211 : Chain :=
  ⟨⟨14277816082, 19327352832⟩, 31, [], 31⟩

theorem line211 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14277816082 19327352832 :=
  path (face J) hinv route211 (by decide +kernel)

/-- n = 48687 (mod 65536): B = 14358621970 (mod 19327352832), clock 31, endpoint 95940443 + 129140163 z. -/
def route212 : Chain :=
  ⟨⟨14358621970, 19327352832⟩, 31, [], 31⟩

theorem line212 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14358621970 19327352832 :=
  path (face J) hinv route212 (by decide +kernel)

/-- n = 49309 (mod 65536): B = 14542057234 (mod 19327352832), clock 31, endpoint 97166108 + 129140163 z. -/
def route213 : Chain :=
  ⟨⟨14542057234, 19327352832⟩, 31, [], 31⟩

theorem line213 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14542057234 19327352832 :=
  path (face J) hinv route213 (by decide +kernel)

/-- n = 49337 (mod 65536): B = 14550314770 (mod 19327352832), clock 31, endpoint 291663848 + 387420489 z. -/
def route214 : Chain :=
  ⟨⟨14550314770, 19327352832⟩, 31, [], 31⟩

theorem line214 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14550314770 19327352832 :=
  path (face J) hinv route214 (by decide +kernel)

/-- n = 50044 (mod 65536): B = 14758817554 (mod 19327352832), clock 31, endpoint 887529980 + 1162261467 z. -/
def route215 : Chain :=
  ⟨⟨14758817554, 19327352832⟩, 31, [], 31⟩

theorem line215 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14758817554 19327352832 :=
  path (face J) hinv route215 (by decide +kernel)

/-- n = 50045 (mod 65536): B = 14759112466 (mod 19327352832), clock 31, endpoint 98616413 + 129140163 z. -/
def route216 : Chain :=
  ⟨⟨14759112466, 19327352832⟩, 31, [], 31⟩

theorem line216 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14759112466 19327352832 :=
  path (face J) hinv route216 (by decide +kernel)

/-- n = 50063 (mod 65536): B = 14764420882 (mod 19327352832), clock 31, endpoint 98651882 + 129140163 z. -/
def route217 : Chain :=
  ⟨⟨14764420882, 19327352832⟩, 31, [], 31⟩

theorem line217 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14764420882 19327352832 :=
  path (face J) hinv route217 (by decide +kernel)

/-- n = 50233 (mod 65536): B = 14814555922 (mod 19327352832), clock 31, endpoint 98986871 + 129140163 z. -/
def route218 : Chain :=
  ⟨⟨14814555922, 19327352832⟩, 31, [], 31⟩

theorem line218 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 14814555922 19327352832 :=
  path (face J) hinv route218 (by decide +kernel)

/-- n = 51307 (mod 65536): B = 15131291410 (mod 19327352832), clock 31, endpoint 101103212 + 129140163 z. -/
def route219 : Chain :=
  ⟨⟨15131291410, 19327352832⟩, 31, [], 31⟩

theorem line219 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15131291410 19327352832 :=
  path (face J) hinv route219 (by decide +kernel)

/-- n = 52225 (mod 65536): B = 15402020626 (mod 19327352832), clock 31, endpoint 926209361 + 1162261467 z. -/
def route220 : Chain :=
  ⟨⟨15402020626, 19327352832⟩, 31, [], 31⟩

theorem line220 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15402020626 19327352832 :=
  path (face J) hinv route220 (by decide +kernel)

/-- n = 52277 (mod 65536): B = 15417356050 (mod 19327352832), clock 31, endpoint 309043856 + 387420489 z. -/
def route221 : Chain :=
  ⟨⟨15417356050, 19327352832⟩, 31, [], 31⟩

theorem line221 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15417356050 19327352832 :=
  path (face J) hinv route221 (by decide +kernel)

/-- n = 52284 (mod 65536): B = 15419420434 (mod 19327352832), clock 31, endpoint 34342805 + 43046721 z. -/
def route222 : Chain :=
  ⟨⟨15419420434, 19327352832⟩, 31, [], 31⟩

theorem line222 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15419420434 19327352832 :=
  path (face J) hinv route222 (by decide +kernel)

/-- n = 52305 (mod 65536): B = 15425613586 (mod 19327352832), clock 31, endpoint 927628139 + 1162261467 z. -/
def route223 : Chain :=
  ⟨⟨15425613586, 19327352832⟩, 31, [], 31⟩

theorem line223 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15425613586 19327352832 :=
  path (face J) hinv route223 (by decide +kernel)

/-- n = 52325 (mod 65536): B = 15431511826 (mod 19327352832), clock 31, endpoint 103109204 + 129140163 z. -/
def route224 : Chain :=
  ⟨⟨15431511826, 19327352832⟩, 31, [], 31⟩

theorem line224 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15431511826 19327352832 :=
  path (face J) hinv route224 (by decide +kernel)

/-- n = 52701 (mod 65536): B = 15542398738 (mod 19327352832), clock 31, endpoint 934651082 + 1162261467 z. -/
def route225 : Chain :=
  ⟨⟨15542398738, 19327352832⟩, 31, [], 31⟩

theorem line225 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15542398738 19327352832 :=
  path (face J) hinv route225 (by decide +kernel)

/-- n = 53263 (mod 65536): B = 15708139282 (mod 19327352832), clock 31, endpoint 314872661 + 387420489 z. -/
def route226 : Chain :=
  ⟨⟨15708139282, 19327352832⟩, 31, [], 31⟩

theorem line226 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15708139282 19327352832 :=
  path (face J) hinv route226 (by decide +kernel)

/-- n = 53295 (mod 65536): B = 15717576466 (mod 19327352832), clock 31, endpoint 315061832 + 387420489 z. -/
def route227 : Chain :=
  ⟨⟨15717576466, 19327352832⟩, 31, [], 31⟩

theorem line227 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15717576466 19327352832 :=
  path (face J) hinv route227 (by decide +kernel)

/-- n = 53777 (mod 65536): B = 15859724050 (mod 19327352832), clock 31, endpoint 105970403 + 129140163 z. -/
def route228 : Chain :=
  ⟨⟨15859724050, 19327352832⟩, 31, [], 31⟩

theorem line228 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15859724050 19327352832 :=
  path (face J) hinv route228 (by decide +kernel)

/-- n = 53860 (mod 65536): B = 15884201746 (mod 19327352832), clock 31, endpoint 2865616805 + 3486784401 z. -/
def route229 : Chain :=
  ⟨⟨15884201746, 19327352832⟩, 31, [], 31⟩

theorem line229 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 15884201746 19327352832 :=
  path (face J) hinv route229 (by decide +kernel)

/-- n = 54455 (mod 65536): B = 16059674386 (mod 19327352832), clock 31, endpoint 107306417 + 129140163 z. -/
def route230 : Chain :=
  ⟨⟨16059674386, 19327352832⟩, 31, [], 31⟩

theorem line230 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16059674386 19327352832 :=
  path (face J) hinv route230 (by decide +kernel)

/-- n = 54991 (mod 65536): B = 16217747218 (mod 19327352832), clock 31, endpoint 325087850 + 387420489 z. -/
def route231 : Chain :=
  ⟨⟨16217747218, 19327352832⟩, 31, [], 31⟩

theorem line231 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16217747218 19327352832 :=
  path (face J) hinv route231 (by decide +kernel)

/-- n = 55393 (mod 65536): B = 16336301842 (mod 19327352832), clock 31, endpoint 327464300 + 387420489 z. -/
def route232 : Chain :=
  ⟨⟨16336301842, 19327352832⟩, 31, [], 31⟩

theorem line232 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16336301842 19327352832 :=
  path (face J) hinv route232 (by decide +kernel)

/-- n = 55557 (mod 65536): B = 16384667410 (mod 19327352832), clock 31, endpoint 328433798 + 387420489 z. -/
def route233 : Chain :=
  ⟨⟨16384667410, 19327352832⟩, 31, [], 31⟩

theorem line233 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16384667410 19327352832 :=
  path (face J) hinv route233 (by decide +kernel)

/-- n = 55661 (mod 65536): B = 16415338258 (mod 19327352832), clock 31, endpoint 109682867 + 129140163 z. -/
def route234 : Chain :=
  ⟨⟨16415338258, 19327352832⟩, 31, [], 31⟩

theorem line234 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16415338258 19327352832 :=
  path (face J) hinv route234 (by decide +kernel)

/-- n = 55831 (mod 65536): B = 16465473298 (mod 19327352832), clock 31, endpoint 110017856 + 129140163 z. -/
def route235 : Chain :=
  ⟨⟨16465473298, 19327352832⟩, 31, [], 31⟩

theorem line235 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16465473298 19327352832 :=
  path (face J) hinv route235 (by decide +kernel)

/-- n = 55839 (mod 65536): B = 16467832594 (mod 19327352832), clock 31, endpoint 2970907733 + 3486784401 z. -/
def route236 : Chain :=
  ⟨⟨16467832594, 19327352832⟩, 31, [], 31⟩

theorem line236 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16467832594 19327352832 :=
  path (face J) hinv route236 (by decide +kernel)

/-- n = 55897 (mod 65536): B = 16484937490 (mod 19327352832), clock 31, endpoint 330443732 + 387420489 z. -/
def route237 : Chain :=
  ⟨⟨16484937490, 19327352832⟩, 31, [], 31⟩

theorem line237 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16484937490 19327352832 :=
  path (face J) hinv route237 (by decide +kernel)

/-- n = 55900 (mod 65536): B = 16485822226 (mod 19327352832), clock 31, endpoint 36717941 + 43046721 z. -/
def route238 : Chain :=
  ⟨⟨16485822226, 19327352832⟩, 31, [], 31⟩

theorem line238 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16485822226 19327352832 :=
  path (face J) hinv route238 (by decide +kernel)

/-- n = 56037 (mod 65536): B = 16526225170 (mod 19327352832), clock 31, endpoint 993814049 + 1162261467 z. -/
def route239 : Chain :=
  ⟨⟨16526225170, 19327352832⟩, 31, [], 31⟩

theorem line239 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16526225170 19327352832 :=
  path (face J) hinv route239 (by decide +kernel)

/-- n = 56409 (mod 65536): B = 16635932434 (mod 19327352832), clock 31, endpoint 37052273 + 43046721 z. -/
def route240 : Chain :=
  ⟨⟨16635932434, 19327352832⟩, 31, [], 31⟩

theorem line240 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16635932434 19327352832 :=
  path (face J) hinv route240 (by decide +kernel)

/-- n = 56491 (mod 65536): B = 16660115218 (mod 19327352832), clock 31, endpoint 111318401 + 129140163 z. -/
def route241 : Chain :=
  ⟨⟨16660115218, 19327352832⟩, 31, [], 31⟩

theorem line241 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16660115218 19327352832 :=
  path (face J) hinv route241 (by decide +kernel)

/-- n = 56775 (mod 65536): B = 16743870226 (mod 19327352832), clock 31, endpoint 111878030 + 129140163 z. -/
def route242 : Chain :=
  ⟨⟨16743870226, 19327352832⟩, 31, [], 31⟩

theorem line242 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 16743870226 19327352832 :=
  path (face J) hinv route242 (by decide +kernel)

/-- n = 57743 (mod 65536): B = 17029345042 (mod 19327352832), clock 31, endpoint 341356484 + 387420489 z. -/
def route243 : Chain :=
  ⟨⟨17029345042, 19327352832⟩, 31, [], 31⟩

theorem line243 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17029345042 19327352832 :=
  path (face J) hinv route243 (by decide +kernel)

/-- n = 58076 (mod 65536): B = 17127550738 (mod 19327352832), clock 31, endpoint 114441680 + 129140163 z. -/
def route244 : Chain :=
  ⟨⟨17127550738, 19327352832⟩, 31, [], 31⟩

theorem line244 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17127550738 19327352832 :=
  path (face J) hinv route244 (by decide +kernel)

/-- n = 58987 (mod 65536): B = 17396215570 (mod 19327352832), clock 31, endpoint 348710474 + 387420489 z. -/
def route245 : Chain :=
  ⟨⟨17396215570, 19327352832⟩, 31, [], 31⟩

theorem line245 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17396215570 19327352832 :=
  path (face J) hinv route245 (by decide +kernel)

/-- n = 59516 (mod 65536): B = 17552224018 (mod 19327352832), clock 31, endpoint 351837695 + 387420489 z. -/
def route246 : Chain :=
  ⟨⟨17552224018, 19327352832⟩, 31, [], 31⟩

theorem line246 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17552224018 19327352832 :=
  path (face J) hinv route246 (by decide +kernel)

/-- n = 59883 (mod 65536): B = 17660456722 (mod 19327352832), clock 31, endpoint 118002413 + 129140163 z. -/
def route247 : Chain :=
  ⟨⟨17660456722, 19327352832⟩, 31, [], 31⟩

theorem line247 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17660456722 19327352832 :=
  path (face J) hinv route247 (by decide +kernel)

/-- n = 59915 (mod 65536): B = 17669893906 (mod 19327352832), clock 31, endpoint 39355157 + 43046721 z. -/
def route248 : Chain :=
  ⟨⟨17669893906, 19327352832⟩, 31, [], 31⟩

theorem line248 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17669893906 19327352832 :=
  path (face J) hinv route248 (by decide +kernel)

/-- n = 60028 (mod 65536): B = 17703218962 (mod 19327352832), clock 31, endpoint 39429380 + 43046721 z. -/
def route249 : Chain :=
  ⟨⟨17703218962, 19327352832⟩, 31, [], 31⟩

theorem line249 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17703218962 19327352832 :=
  path (face J) hinv route249 (by decide +kernel)

/-- n = 60036 (mod 65536): B = 17705578258 (mod 19327352832), clock 31, endpoint 354911708 + 387420489 z. -/
def route250 : Chain :=
  ⟨⟨17705578258, 19327352832⟩, 31, [], 31⟩

theorem line250 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17705578258 19327352832 :=
  path (face J) hinv route250 (by decide +kernel)

/-- n = 60165 (mod 65536): B = 17743621906 (mod 19327352832), clock 31, endpoint 1067022902 + 1162261467 z. -/
def route251 : Chain :=
  ⟨⟨17743621906, 19327352832⟩, 31, [], 31⟩

theorem line251 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17743621906 19327352832 :=
  path (face J) hinv route251 (by decide +kernel)

/-- n = 60533 (mod 65536): B = 17852149522 (mod 19327352832), clock 31, endpoint 357849758 + 387420489 z. -/
def route252 : Chain :=
  ⟨⟨17852149522, 19327352832⟩, 31, [], 31⟩

theorem line252 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17852149522 19327352832 :=
  path (face J) hinv route252 (by decide +kernel)

/-- n = 61015 (mod 65536): B = 17994297106 (mod 19327352832), clock 31, endpoint 120233045 + 129140163 z. -/
def route253 : Chain :=
  ⟨⟨17994297106, 19327352832⟩, 31, [], 31⟩

theorem line253 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 17994297106 19327352832 :=
  path (face J) hinv route253 (by decide +kernel)

/-- n = 61241 (mod 65536): B = 18060947218 (mod 19327352832), clock 31, endpoint 120678383 + 129140163 z. -/
def route254 : Chain :=
  ⟨⟨18060947218, 19327352832⟩, 31, [], 31⟩

theorem line254 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18060947218 19327352832 :=
  path (face J) hinv route254 (by decide +kernel)

/-- n = 61259 (mod 65536): B = 18066255634 (mod 19327352832), clock 31, endpoint 120713852 + 129140163 z. -/
def route255 : Chain :=
  ⟨⟨18066255634, 19327352832⟩, 31, [], 31⟩

theorem line255 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18066255634 19327352832 :=
  path (face J) hinv route255 (by decide +kernel)

/-- n = 61268 (mod 65536): B = 18068909842 (mod 19327352832), clock 31, endpoint 362194760 + 387420489 z. -/
def route256 : Chain :=
  ⟨⟨18068909842, 19327352832⟩, 31, [], 31⟩

theorem line256 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18068909842 19327352832 :=
  path (face J) hinv route256 (by decide +kernel)

/-- n = 61437 (mod 65536): B = 18118749970 (mod 19327352832), clock 31, endpoint 3268744328 + 3486784401 z. -/
def route257 : Chain :=
  ⟨⟨18118749970, 19327352832⟩, 31, [], 31⟩

theorem line257 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18118749970 19327352832 :=
  path (face J) hinv route257 (by decide +kernel)

/-- n = 61579 (mod 65536): B = 18160627474 (mod 19327352832), clock 31, endpoint 1092099773 + 1162261467 z. -/
def route258 : Chain :=
  ⟨⟨18160627474, 19327352832⟩, 31, [], 31⟩

theorem line258 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18160627474 19327352832 :=
  path (face J) hinv route258 (by decide +kernel)

/-- n = 61636 (mod 65536): B = 18177437458 (mod 19327352832), clock 31, endpoint 121456739 + 129140163 z. -/
def route259 : Chain :=
  ⟨⟨18177437458, 19327352832⟩, 31, [], 31⟩

theorem line259 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18177437458 19327352832 :=
  path (face J) hinv route259 (by decide +kernel)

/-- n = 62015 (mod 65536): B = 18289209106 (mod 19327352832), clock 31, endpoint 366610700 + 387420489 z. -/
def route260 : Chain :=
  ⟨⟨18289209106, 19327352832⟩, 31, [], 31⟩

theorem line260 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18289209106 19327352832 :=
  path (face J) hinv route260 (by decide +kernel)

/-- n = 63012 (mod 65536): B = 18583236370 (mod 19327352832), clock 31, endpoint 124168178 + 129140163 z. -/
def route261 : Chain :=
  ⟨⟨18583236370, 19327352832⟩, 31, [], 31⟩

theorem line261 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18583236370 19327352832 :=
  path (face J) hinv route261 (by decide +kernel)

/-- n = 63615 (mod 65536): B = 18761068306 (mod 19327352832), clock 31, endpoint 125356403 + 129140163 z. -/
def route262 : Chain :=
  ⟨⟨18761068306, 19327352832⟩, 31, [], 31⟩

theorem line262 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18761068306 19327352832 :=
  path (face J) hinv route262 (by decide +kernel)

/-- n = 63700 (mod 65536): B = 18786135826 (mod 19327352832), clock 31, endpoint 376571693 + 387420489 z. -/
def route263 : Chain :=
  ⟨⟨18786135826, 19327352832⟩, 31, [], 31⟩

theorem line263 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18786135826 19327352832 :=
  path (face J) hinv route263 (by decide +kernel)

/-- n = 63703 (mod 65536): B = 18787020562 (mod 19327352832), clock 31, endpoint 41843270 + 43046721 z. -/
def route264 : Chain :=
  ⟨⟨18787020562, 19327352832⟩, 31, [], 31⟩

theorem line264 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18787020562 19327352832 :=
  path (face J) hinv route264 (by decide +kernel)

/-- n = 64212 (mod 65536): B = 18937130770 (mod 19327352832), clock 31, endpoint 42177602 + 43046721 z. -/
def route265 : Chain :=
  ⟨⟨18937130770, 19327352832⟩, 31, [], 31⟩

theorem line265 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18937130770 19327352832 :=
  path (face J) hinv route265 (by decide +kernel)

/-- n = 64235 (mod 65536): B = 18943913746 (mod 19327352832), clock 31, endpoint 379734380 + 387420489 z. -/
def route266 : Chain :=
  ⟨⟨18943913746, 19327352832⟩, 31, [], 31⟩

theorem line266 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 18943913746 19327352832 :=
  path (face J) hinv route266 (by decide +kernel)

/-- n = 64860 (mod 65536): B = 19128233746 (mod 19327352832), clock 31, endpoint 127809704 + 129140163 z. -/
def route267 : Chain :=
  ⟨⟨19128233746, 19327352832⟩, 31, [], 31⟩

theorem line267 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19128233746 19327352832 :=
  path (face J) hinv route267 (by decide +kernel)

/-- n = 64991 (mod 65536): B = 19166867218 (mod 19327352832), clock 31, endpoint 128067842 + 129140163 z. -/
def route268 : Chain :=
  ⟨⟨19166867218, 19327352832⟩, 31, [], 31⟩

theorem line268 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19166867218 19327352832 :=
  path (face J) hinv route268 (by decide +kernel)

/-- n = 65387 (mod 65536): B = 19283652370 (mod 19327352832), clock 31, endpoint 128848169 + 129140163 z. -/
def route269 : Chain :=
  ⟨⟨19283652370, 19327352832⟩, 31, [], 31⟩

theorem line269 (hinv : ∀ n, P n ↔ P (shortcutStep n)) : Line (WalletUnifiedResidual.V J) P 19283652370 19327352832 :=
  path (face J) hinv route269 (by decide +kernel)

end CollatzConjecture.UnifiedMergedRow9Depth16
