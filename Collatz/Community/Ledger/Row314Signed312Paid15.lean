import Collatz.Community.Ledger.Row314Signed312PaidCore

namespace CollatzConjecture.Row314Signed312Paid15
open Row314B02OddPaths
open Row314CriticalTransfer (Inv)
open Row314CommonRank (Below)
open Row314CriticalOriginal (old)
open Row314CostedPointed (K)
open ThreeLowPairRank (Q)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

open Row314Signed312PaidCore

private abbrev b31_64 : Line := comp buyer (31,64)
theorem leaf31_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 31 64 := by
  have left := ordinary iv b31_64 b31_64 (5918441696212419362,12157665459056928801) 32 (by decide +kernel)
  have right := ordinary iv b31_64 (upper b31_64) (1972813898737473074,4052555153018976267) 32 (by decide +kernel)
  have e0 := buy iv bk b31_64 .w9 (411072317513988,844424930131968) (5918441696212419362,12157665459056928801) (24355727144907077,50031545098999707) 75 (by decide +kernel)
  have e1 := buy iv bk b31_64 .w18 (6423004961156,13194139533312) (24355727144907077,50031545098999707) (1972813898737473074,4052555153018976267) 74 (by decide +kernel)
  exact closeCarryLeaf 31 64 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b63_64 : Line := comp buyer (63,64)
theorem leaf63_64 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 63 64 := by
  have left := ordinary iv b63_64 b63_64 (3999091475246961254,4052555153018976267) 32 (by decide +kernel)
  have right := ordinary iv b63_64 (upper b63_64) (1333030491748987069,1350851717672992089) 32 (by decide +kernel)
  have e0 := buy iv bk b63_64 .w9 (833284782579972,844424930131968) (3999091475246961254,4052555153018976267) (16457166564802310,16677181699666569) 75 (by decide +kernel)
  have e1 := buy iv bk b63_64 .w9 (71106968113490970,72057594037927936) (16457166564802310,16677181699666569) (1333030491748987069,1350851717672992089) 83 (by decide +kernel)
  exact closeCarryLeaf 63 64 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b15_128 : Line := comp buyer (15,128)
theorem leaf15_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 15 128 := by
  have left := ordinary iv b15_128 b15_128 (12955613991516842228,109418989131512359209) 33 (by decide +kernel)
  have right := ordinary iv b15_128 (upper b15_128) (53315283915707167,450283905890997363) 33 (by decide +kernel)
  have e0 := buy iv bk b15_128 .w9 (199966084980996,1688849860263936) (12955613991516842228,109418989131512359209) (5923920435078575,50031545098999707) 76 (by decide +kernel)
  have e1 := buy iv bk b15_128 .w9 (17063772585045018,144115188075855872) (5923920435078575,50031545098999707) (53315283915707167,450283905890997363) 84 (by decide +kernel)
  exact closeCarryLeaf 15 128 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b79_128 : Line := comp buyer (79,128)
theorem leaf79_128 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 79 128 := by
  have left := ordinary iv b79_128 b79_128 (22555036185757673944,36472996377170786403) 33 (by decide +kernel)
  have right := ordinary iv b79_128 (upper b79_128) (835371710583617546,1350851717672992089) 33 (by decide +kernel)
  have e0 := buy iv bk b79_128 .w9 (1044391015112964,1688849860263936) (22555036185757673944,36472996377170786403) (92819078953735286,150094635296999121) 76 (by decide +kernel)
  have e1 := buy iv bk b79_128 .w18 (16318609611140,26388279066624) (92819078953735286,150094635296999121) (835371710583617546,1350851717672992089) 75 (by decide +kernel)
  exact closeCarryLeaf 79 128 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b111_256 : Line := comp buyer (111,256)
theorem leaf111_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 111 256 := by
  have left := ordinary iv b111_256 b111_256 (47509927920075555818,109418989131512359209) 34 (by decide +kernel)
  have right := ordinary iv b111_256 (upper b111_256) (586542320000932784,1350851717672992089) 34 (by decide +kernel)
  have e0 := buy iv bk b111_256 .w9 (1466603480178948,3377699720527872) (47509927920075555818,109418989131512359209) (65171368888992533,150094635296999121) 77 (by decide +kernel)
  have e1 := buy iv bk b111_256 .w9 (125150163641936922,288230376151711744) (65171368888992533,150094635296999121) (586542320000932784,1350851717672992089) 85 (by decide +kernel)
  exact closeCarryLeaf 111 256 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b239_256 : Line := comp buyer (239,256)
theorem leaf239_256 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 239 256 := by
  have left := ordinary iv b239_256 b239_256 (34073140828610578474,36472996377170786403) 34 (by decide +kernel)
  have right := ordinary iv b239_256 (upper b239_256) (3785904536512286486,4052555153018976267) 34 (by decide +kernel)
  have e0 := buy iv bk b239_256 .w9 (3155453340442884,3377699720527872) (34073140828610578474,36472996377170786403) (420656059612476281,450283905890997363) 77 (by decide +kernel)
  have e1 := buy iv bk b239_256 .w18 (49303958444420,52776558133248) (420656059612476281,450283905890997363) (3785904536512286486,4052555153018976267) 76 (by decide +kernel)
  exact closeCarryLeaf 239 256 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b175_512 : Line := comp buyer (175,512)
theorem leaf175_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 175 512 := by
  have left := ordinary iv b175_512 b175_512 (12477445867158940937,36472996377170786403) 35 (by decide +kernel)
  have right := ordinary iv b175_512 (upper b175_512) (4159148622386313629,12157665459056928801) 35 (by decide +kernel)
  have e0 := buy iv bk b175_512 .w9 (2311028410310916,6755399441055744) (12477445867158940937,36472996377170786403) (154042541569863470,450283905890997363) 78 (by decide +kernel)
  have e1 := buy iv bk b175_512 .w9 (197207757679864858,576460752303423488) (154042541569863470,450283905890997363) (4159148622386313629,12157665459056928801) 86 (by decide +kernel)
  exact closeCarryLeaf 175 512 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b431_512 : Line := comp buyer (431,512)
theorem leaf431_512 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 431 512 := by
  have left := ordinary iv b431_512 b431_512 (10237981351914778046,12157665459056928801) 35 (by decide +kernel)
  have right := ordinary iv b431_512 (upper b431_512) (3412660450638259343,4052555153018976267) 35 (by decide +kernel)
  have e0 := buy iv bk b431_512 .w9 (5688728130838788,6755399441055744) (10237981351914778046,12157665459056928801) (1137553483546086455,1350851717672992089) 78 (by decide +kernel)
  have e1 := buy iv bk b431_512 .w18 (88886377044356,105553116266496) (1137553483546086455,1350851717672992089) (3412660450638259343,4052555153018976267) 77 (by decide +kernel)
  exact closeCarryLeaf 431 512 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b47_1024 : Line := comp buyer (47,1024)
theorem leaf47_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 47 1024 := by
  have left := ordinary iv b47_1024 b47_1024 (1679598386433122168,36472996377170786403) 36 (by decide +kernel)
  have right := ordinary iv b47_1024 (upper b47_1024) (1679598386433122143,36472996377170786403) 36 (by decide +kernel)
  have e0 := buy iv bk b47_1024 .w9 (622178550046980,13510798882111488) (1679598386433122168,36472996377170786403) (62207347645671194,1350851717672992089) 79 (by decide +kernel)
  have e1 := buy iv bk b47_1024 .w9 (53092569604008986,1152921504606846976) (62207347645671194,1350851717672992089) (1679598386433122143,36472996377170786403) 87 (by decide +kernel)
  exact closeCarryLeaf 47 1024 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b559_1024 : Line := comp buyer (559,1024)
theorem leaf559_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 559 1024 := by
  have left := ordinary iv b559_1024 b559_1024 (59748289725055546109,109418989131512359209) 36 (by decide +kernel)
  have right := ordinary iv b559_1024 (upper b559_1024) (59748289725055546034,109418989131512359209) 36 (by decide +kernel)
  have e0 := buy iv bk b559_1024 .w9 (7377577991102724,13510798882111488) (59748289725055546109,109418989131512359209) (2212899619446501716,4052555153018976267) 79 (by decide +kernel)
  have e1 := buy iv bk b559_1024 .w18 (115274656110980,211106232532992) (2212899619446501716,4052555153018976267) (59748289725055546034,109418989131512359209) 78 (by decide +kernel)
  exact closeCarryLeaf 559 1024 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b815_1024 : Line := comp buyer (815,1024)
theorem leaf815_1024 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 815 1024 := by
  have left := ordinary iv b815_1024 b815_1024 (87103037007933635911,109418989131512359209) 36 (by decide +kernel)
  have right := ordinary iv b815_1024 (upper b815_1024) (9678115223103737315,12157665459056928801) 36 (by decide +kernel)
  have e0 := buy iv bk b815_1024 .w9 (10755277711630596,13510798882111488) (87103037007933635911,109418989131512359209) (9678115223103737348,12157665459056928801) 79 (by decide +kernel)
  have e1 := buy iv bk b815_1024 .w48 (2016614570930736,2533274790395904) (9678115223103737348,12157665459056928801) (9678115223103737315,12157665459056928801) 75 (by decide +kernel)
  exact closeCarryLeaf 815 1024 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b303_2048 : Line := comp buyer (303,2048)
theorem leaf303_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 303 2048 := by
  have left := ordinary iv b303_2048 b303_2048 (48590313663266184460,328256967394537077627) 37 (by decide +kernel)
  have right := ordinary iv b303_2048 (upper b303_2048) (5398923740362909372,36472996377170786403) 37 (by decide +kernel)
  have e0 := buy iv bk b303_2048 .w9 (3999878270574852,27021597764222976) (48590313663266184460,328256967394537077627) (1799641246787636474,12157665459056928801) 80 (by decide +kernel)
  have e1 := buy iv bk b303_2048 .w18 (62498097977732,422212465065984) (1799641246787636474,12157665459056928801) (5398923740362909372,36472996377170786403) 79 (by decide +kernel)
  exact closeCarryLeaf 303 2048 (chain left (chain e0 (chain e1 (flip right))))

private abbrev b1327_2048 : Line := comp buyer (1327,2048)
theorem leaf1327_2048 {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 1327 2048 := by
  have left := ordinary iv b1327_2048 b1327_2048 (638156392081604169821,984770902183611232881) 37 (by decide +kernel)
  have right := ordinary iv b1327_2048 (upper b1327_2048) (70906265786844907721,109418989131512359209) 37 (by decide +kernel)
  have e0 := buy iv bk b1327_2048 .w9 (17510677152686340,27021597764222976) (638156392081604169821,984770902183611232881) (2626157992105366958,4052555153018976267) 80 (by decide +kernel)
  have e1 := buy iv bk b1327_2048 .w9 (1494244450362567706,2305843009213693952) (2626157992105366958,4052555153018976267) (70906265786844907721,109418989131512359209) 88 (by decide +kernel)
  exact closeCarryLeaf 1327 2048 (chain left (chain e0 (chain e1 (flip right))))

theorem cover {P : ℕ → Prop} (iv : Inv P) (bk : Book) : Covers (Goal P) 15 16 :=
  halves 15 16 (halves 15 32 (halves 15 64 (leaf15_128 iv bk) (leaf79_128 iv bk)) (halves 47 64 (halves 47 128 (halves 47 256 (halves 47 512 (leaf47_1024 iv bk) (leaf559_1024 iv bk)) (halves 303 512 (halves 303 1024 (leaf303_2048 iv bk) (leaf1327_2048 iv bk)) (leaf815_1024 iv bk))) (halves 175 256 (leaf175_512 iv bk) (leaf431_512 iv bk))) (halves 111 128 (leaf111_256 iv bk) (leaf239_256 iv bk)))) (halves 31 32 (leaf31_64 iv bk) (leaf63_64 iv bk))

#print axioms cover
end CollatzConjecture.Row314Signed312Paid15
