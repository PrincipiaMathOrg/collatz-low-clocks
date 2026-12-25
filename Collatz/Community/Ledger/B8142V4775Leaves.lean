import Collatz.Community.Ledger.NativeProfileFlow
import Collatz.Community.Ledger.Row314JointInteriorCore
import Collatz.Community.Ledger.Row314FootData
import Collatz.Community.Ledger.B8142V12967TwoPaths

/-!
# b81_42 upper buyer: the chart v = 4775 mod 16384 by 24 leaves (n-56d9ae7d90)

Buyer `B(v) = 3262650918149458 + 4874877920083968 v` restricted to
`v = 4775 + 16384 u`.  Pool: 51 helpers of the 1913-helper pool of
n-a84e4e2c46 (one-based pool indices 35, 37, 62, 80, 81, 100, 107, 252, 339, 340, 434, 469, 487, 507, 522, 539, 624, 659, 733, 736, 740, 746, 806, 839, 968, 981, 1032, 1039, 1088, 1098, 1102, 1183, 1188, 1240, 1335, 1390, 1405, 1450, 1546, 1552, 1656, 1664, 1667, 1675, 1682, 1713, 1777, 1789, 1840, 1903, 1914; 1914 is
`H = Form(3456092364725789731491634, 2^71*3^7)` of n-f8cbfee1a6, receipt
P book729_114 0 b243_107 0), each rebased to the `u` coordinate
(`a + 4775 s`, `16384 s`, clock `e = v2(slope)`).

Every helper gets its own price receipt (`NativeProfileFlow.interior`,
`called` or `from127`), and `NativeUpperPathAPI.verify` checks, in the
kernel, the 24 signed helper paths of n-56d9ae7d90 on the 24 leaves
`u mod 2^h` (leaf `z mod 2^d` with `z = 2u` even).  Nothing is assumed:
`supported` is unconditional.  With `B8142V12967TwoPaths.supported` this
gives the whole chart `v = 4775 mod 8192` (`chart`).
-/

set_option maxHeartbeats 64000000
set_option maxRecDepth 100000

namespace CollatzConjecture.B8142V4775Leaves
open CollatzConjecture.NativeUpperPathAPI (Form Tree)

/-- Buyer for `b81_42`, `v = 4775 + 16384 * u`. -/
def buyer : Form := ⟨23280804719319096658,79869999842655731712,36⟩

/-- 51 helpers in the `u` coordinate, ordered by their pool index. -/
def pool : List Form := [
  ⟨16440743729283647108029424434,56403643039940138775091347456,86⟩,
  ⟨10960495819522431406857593650,37602428693293425850060898304,87⟩,
  ⟨3901465552945240475700447538,13384848885454544650729684992,76⟩,
  ⟨3653498606507477138147166514,12534142897764475283353632768,87⟩,
  ⟨21920991639044862810003392818,75204857386586851700121796608,88⟩,
  ⟨2435665737671651423321272882,8356095265176316855569088512,88⟩,
  ⟨228343662906717321179845426,783383931110279705209602048,83⟩,
  ⟨520782785906447810166633010,1786661652373601632760365056,62⟩,
  ⟨21920991639044862808765647154,75204857386586851700121796608,88⟩,
  ⟨21920991639044862809973606706,75204857386586851700121796608,88⟩,
  ⟨3515283804868522718075327026,12059966153521811021132464128,60⟩,
  ⟨617224042555789997098439218,2117524921331676009197469696,67⟩,
  ⟨1950732776472620237864079922,6692424442727272325364842496,75⟩,
  ⟨2311979586930512874481422898,7931762302491582015247220736,80⟩,
  ⟨18495836695444102996871123506,63454098419932656121977765888,83⟩,
  ⟨1217832868835825711668040242,4178047632588158427784544256,87⟩,
  ⟨8220371864641823553778764082,28201821519970069387545673728,85⟩,
  ⟨3336773299152543048766982194,11447545997288281555215581184,52⟩,
  ⟨5852198329417860713543764018,20077273328181816976094527488,75⟩,
  ⟨17556594988253582140912044082,60231819984545450928283582464,75⟩,
  ⟨3901465552945240476051703858,13384848885454544650729684992,76⟩,
  ⟨1155989793465256437518305330,3965881151245791007623610368,79⟩,
  ⟨19485325901373211386635749426,66848762121410534844552708096,91⟩,
  ⟨2311979586930512875991372338,7931762302491582015247220736,80⟩,
  ⟨182881197794308147300099378,627414791505681780502953984,70⟩,
  ⟨866992345098942328052737330,2974410863434343255717707776,77⟩,
  ⟨3247554316895535231340733746,11141460353568422474092118016,90⟩,
  ⟨19485325901373211384168932658,66848762121410534844552708096,91⟩,
  ⟨15605862211780961902806845746,53539395541818178602918739968,78⟩,
  ⟨4110185932320911776984484146,14100910759985034693772836864,84⟩,
  ⟨5480247909761215702494497074,18801214346646712925030449152,86⟩,
  ⟨7306997213014954269960081970,25068285795528950566707265536,88⟩,
  ⟨14613994426029908540152123954,50136571591057901133414531072,89⟩,
  ⟨3653498606507477135323711282,12534142897764475283353632768,87⟩,
  ⟨7802931105890480951382675250,26769697770909089301459369984,77⟩,
  ⟨15240099816192345592024882,52284565958806815041912832,68⟩,
  ⟨2600977035296826983793807154,8923232590303029767153123328,77⟩,
  ⟨9742662950686605692449836850,33424381060705267422276354048,90⟩,
  ⟨18495836695444102995869662258,63454098419932656121977765888,83⟩,
  ⟨1826749303253738567522548786,6267071448882237641676816384,86⟩,
  ⟨10960495819522431405494538034,37602428693293425850060898304,87⟩,
  ⟨1234448085111579994261607218,4235049842663352018394939392,68⟩,
  ⟨1733984690197884656088830770,5948821726868686511435415552,78⟩,
  ⟨24661115593925470661223875890,84605464559910208162637021184,85⟩,
  ⟨21920991639044862809963201842,75204857386586851700121796608,88⟩,
  ⟨2378579821944972092867890,8160249282398746929266688,78⟩,
  ⟨20807816282374615870368351538,71385860722424238137224986624,80⟩,
  ⟨12330557796962735330557920562,42302732279955104081318510592,84⟩,
  ⟨50743036201492737987918130,174085318024506601157689344,84⟩,
  ⟨10960495819522431404952992050,37602428693293425850060898304,87⟩,
  ⟨24661115593925470661349642034,84605464559910208162637021184,85⟩]

/-- The 24-leaf certificate tree (leaves `u mod 2^h`). -/
def tree : Tree :=
  (Tree.fork (Tree.fork (Tree.fork (Tree.fork (Tree.done [96,48,4,19]) (Tree.fork (Tree.done [96,10,98,86,36]) (Tree.fork (Tree.done [96,48,60,57]) (Tree.fork (Tree.done [96,10,98,36]) (Tree.done [6,71,22,16,36]))))) (Tree.done [80,48,26,36])) (Tree.done [3,14,64,24,100])) (Tree.fork (Tree.fork (Tree.fork (Tree.fork (Tree.done [13,74,10,36]) (Tree.done [13,90,62,95,88,36])) (Tree.done [46,85,90,62,95,76,69])) (Tree.done [43,55,48,100])) (Tree.fork (Tree.done [46,85,64,30,76,69]) (Tree.fork (Tree.done [53,48,100]) (Tree.fork (Tree.fork (Tree.fork (Tree.done [78,59,93,36]) (Tree.done [13,90,73,82,44,36])) (Tree.fork (Tree.fork (Tree.done [50,10]) (Tree.fork (Tree.done [80,8,86,57]) (Tree.fork (Tree.done [50,10,20]) (Tree.done [80,93,36])))) (Tree.fork (Tree.done [13,64,44,36]) (Tree.done [3,1,93,36])))) (Tree.fork (Tree.done [3,28,38,62,95,44,36]) (Tree.fork (Tree.done [66,41,10,33]) (Tree.done [13,90,73,82,44,34,36]))))))))

theorem tree_ok :
    NativeUpperPathAPI.verify pool.toArray buyer (NativeUpperPathAPI.upper buyer) 0 0 tree = true := by
  decide +kernel

theorem ready_all {f : Form} (hf : f ∈ pool) :
    NativeProfileFlow.Ready 23280804719319096658 79869999842655731712 f.a f.s := by
  unfold pool at hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact NativeProfileFlow.from127 Row314FootRank.CompanionBook.of243_104 12 (by decide)
      198214985162081007764629 680020773533228910772224 16440743729283647108029424434 56403643039940138775091347456 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.from127 Row314FootRank.CompanionBook.of243_104 12 (by decide)
      132143323441387338527893 453347182355485940514816 10960495819522431406857593650 37602428693293425850060898304 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_103090Path 20 (by decide)
      3901465552945240475700447538 13384848885454544650729684992 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_23730Path 0 (by decide)
      3653498606507477138147166514 12534142897764475283353632768 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_23730Path 0 (by decide)
      21920991639044862810003392818 75204857386586851700121796608 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_37554Path 0 (by decide)
      2435665737671651423321272882 8356095265176316855569088512 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b124416_42162Path 0 (by decide)
      228343662906717321179845426 783383931110279705209602048 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b13824_4274Path 1 (by decide)
      520782785906447810166633010 1786661652373601632760365056 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_100Path 0 (by decide)
      21920991639044862808765647154 75204857386586851700121796608 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_100Path 0 (by decide)
      21920991639044862809973606706 75204857386586851700121796608 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide)
      3515283804868522718075327026 12059966153521811021132464128 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide)
      617224042555789997098439218 2117524921331676009197469696 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide)
      1950732776472620237864079922 6692424442727272325364842496 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide)
      2311979586930512874481422898 7931762302491582015247220736 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide)
      18495836695444102996871123506 63454098419932656121977765888 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_12772Path 0 (by decide)
      1217832868835825711668040242 4178047632588158427784544256 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_18610Path 0 (by decide)
      8220371864641823553778764082 28201821519970069387545673728 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide)
      3336773299152543048766982194 11447545997288281555215581184 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide)
      5852198329417860713543764018 20077273328181816976094527488 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide)
      17556594988253582140912044082 60231819984545450928283582464 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide)
      3901465552945240476051703858 13384848885454544650729684992 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide)
      1155989793465256437518305330 3965881151245791007623610368 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_22194Path 0 (by decide)
      19485325901373211386635749426 66848762121410534844552708096 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_23140Path 0 (by decide)
      2311979586930512875991372338 7931762302491582015247220736 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide)
      182881197794308147300099378 627414791505681780502953984 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide)
      866992345098942328052737330 2974410863434343255717707776 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide)
      3247554316895535231340733746 11141460353568422474092118016 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_28338Path 0 (by decide)
      19485325901373211384168932658 66848762121410534844552708096 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide)
      15605862211780961902806845746 53539395541818178602918739968 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide)
      4110185932320911776984484146 14100910759985034693772836864 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_31204Path 0 (by decide)
      5480247909761215702494497074 18801214346646712925030449152 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide)
      7306997213014954269960081970 25068285795528950566707265536 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_33508Path 0 (by decide)
      14613994426029908540152123954 50136571591057901133414531072 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.interior Row314JointInterior.PathData.b41472_40420Path 0 (by decide)
      3653498606507477135323711282 12534142897764475283353632768 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of81_73 0 0
      (by decide) (by decide) 68902361003473784758 236384937241422594048 7802931105890480951382675250 26769697770909089301459369984 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1
      (by decide) (by decide) 807449543009458413 2770135983297921024 15240099816192345592024882 52284565958806815041912832 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1
      (by decide) (by decide) 137804722006947569517 472769874482845188096 2600977035296826983793807154 8923232590303029767153123328 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_212 Row314FootRank.CompanionBook.of81_28 0 1
      (by decide) (by decide) 516184857192919290989 1770887431076116955136 9742662950686605692449836850 33424381060705267422276354048 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0
      (by decide) (by decide) 1959889379654365433148 6723838214867131564032 18495836695444102995869662258 63454098419932656121977765888 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_220 Row314FootRank.CompanionBook.of81_64 0 0
      (by decide) (by decide) 193569321447344734140 664082786653543858176 1826749303253738567522548786 6267071448882237641676816384 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_600 Row314FootRank.CompanionBook.of81_73 0 0
      (by decide) (by decide) 96784660723672367073 332041393326771929088 10960495819522431405494538034 37602428693293425850060898304 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_656 Row314FootRank.CompanionBook.of81_28 0 0
      (by decide) (by decide) 43602275322510754417 149587343098087735296 1234448085111579994261607218 4235049842663352018394939392 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_656 Row314FootRank.CompanionBook.of81_28 0 0
      (by decide) (by decide) 61246543114198919793 210119944214597861376 1733984690197884656088830770 5948821726868686511435415552 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of2187_20 0 12
      (by decide) (by decide) 5226371679078307821744 17930235239645684170752 24661115593925470661223875890 84605464559910208162637021184 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of2187_492 0 15
      (by decide) (by decide) 4645663714736273619325 15937986879685052596224 21920991639044862809963201842 75204857386586851700121796608 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_28 0 0
      (by decide) (by decide) 504086774602460244 1729382256910270464 2378579821944972092867890 8160249282398746929266688 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_64 0 0
      (by decide) (by decide) 4409751104222322224588 15128635983451046019072 20807816282374615870368351538 71385860722424238137224986624 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_76 Row314FootRank.CompanionBook.of81_64 0 0
      (by decide) (by decide) 2613185839539153910860 8965117619822842085376 12330557796962735330557920562 42302732279955104081318510592 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_90 Row314FootRank.CompanionBook.of243_147 0 0
      (by decide) (by decide) 1344231398939893986 4611686018427387904 50743036201492737987918130 174085318024506601157689344 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_90 Row314FootRank.CompanionBook.of81_28 0 0
      (by decide) (by decide) 290353982171017101206 996124179980315787264 10960495819522431404952992050 37602428693293425850060898304 (by decide +kernel) (by decide +kernel)
  · exact NativeProfileFlow.called Row314FootCallerCheap.Paired.of729_114 Row314FootRank.CompanionBook.of243_107 0 0
      (by decide) (by decide) 217765486628262825906 747093134985236840448 24661115593925470661349642034 84605464559910208162637021184 (by decide +kernel) (by decide +kernel)

/-- The `v = 4775 mod 16384` half: supported for every `u`. -/
theorem supported (u : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (4775 + 16384 * u)) := by
  have h := NativeProfileFlow.assemble (b := buyer) (fs := pool) (by decide) ready_all
    (fun {P H} inv fund => NativeUpperPathAPI.sound inv fund tree_ok) u
  have heq :
      3262650918149458 + 4874877920083968 * (4775 + 16384 * u) =
        NativeUpperPathAPI.value buyer u := by
    simp only [buyer, NativeUpperPathAPI.value]
    ring
  rw [heq]
  exact h

/-- The whole chart `v = 4775 mod 8192`, both halves. -/
theorem chart (z : ℕ) :
    NativeProfileFlow.Supported (3262650918149458 + 4874877920083968 * (4775 + 8192 * z)) := by
  rcases Nat.even_or_odd z with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have e : 4775 + 8192 * (u + u) = 4775 + 16384 * u := by ring
    rw [e]; exact supported u
  · have e : 4775 + 8192 * (2 * u + 1) = 12967 + 16384 * u := by ring
    rw [e]; exact B8142V12967TwoPaths.supported u

#print axioms tree_ok
#print axioms ready_all
#print axioms supported
#print axioms chart

end CollatzConjecture.B8142V4775Leaves
