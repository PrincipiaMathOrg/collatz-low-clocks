import Collatz.Community.Ledger.AffineHelperChain
import Collatz.Community.Ledger.Row224HeightThreeDAG

namespace CollatzConjecture.Row314Bridge65PositiveTable
open ThreeHeightSixGateCertificates (Form value)
open AffineHelperChain (Chain Hop)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
set_option exponentiation.threshold 4096
private def caller : Form := ⟨15094657271955115745348050,16320498564797493858533376⟩
private def h3 : Form := ⟨160880987026,173946175488⟩
private def h4 : Form := ⟨7722287378578,8349416423424⟩
private def h5 : Form := ⟨4343786623378,4696546738176⟩
private def h6 : Form := ⟨34750292987026,37572373905408⟩
private def h7 : Form := ⟨241321479058,260919263232⟩
private def h8 : Form := ⟨1199615579601535378,1297036692682702848⟩
private def h9 : Form := ⟨3935338908882836819986,4254928870345606692864⟩
private def h99 : Form := ⟨398003658537879028441810,430325645751496420098048⟩
private def h100 : Form := ⟨7547328635977557872675218,8160249282398746929266688⟩
private def h102 : Form := ⟨8490744715474752606762130,9180280442698590295425024⟩
private def h104 : Form := ⟨27328742422797470482,29548117155177824256⟩
private def h105 : Form := ⟨2399231159203070098,2594073385365405696⟩
private def h106 : Form := ⟨10796540216413389202,11673330234144325632⟩
private def h107 : Form := ⟨86372321731307113618,93386641873154605056⟩
private def h110 : Form := ⟨18219161615197594258,19698744770118549504⟩
private def h115 : Form := ⟨777350895581764130194,840479776858391445504⟩
private def h116 : Form := ⟨1171499589454546,1266637395197952⟩
private def h117 : Form := ⟨9371996715636370,10133099161583616⟩
private def h118 : Form := ⟨41185532441746,44530220924928⟩
private def h119 : Form := ⟨50903749522,55037657088⟩
private def helpers : List Form := [h3,h4,h5,h6,h7,h8,h9,h99,h100,h102,h104,h105,h106,h107,h110,h115,h116,h117,h118,h119]
private def lift (f : Form) (a n : ℕ) : Form :=
  ⟨f.constant+f.slope*a,f.slope*n⟩
private theorem lift_value (f : Form) (a n z : ℕ) :
    value (lift f a n) z=value f (a+n*z) := by
  dsimp [lift,value]
  ring
private structure Section where
  offset : ℕ
  stride : ℕ
  startClock : ℕ
  finishClock : ℕ
  hops : List Hop
private def liftedHop (s : Section) (h : Hop) : Hop :=
  ⟨lift h.form s.offset s.stride,h.backwards,h.inClock,h.outClock⟩
private def circuit (s : Section) : Chain :=
  ⟨lift caller s.offset s.stride,s.startClock,s.hops.map (liftedHop s),s.finishClock⟩
private def good (s : Section) : Prop :=
  (circuit s).Valid ∧ s.hops.all (fun h => decide (h.form ∈ helpers))=true
private instance (s : Section) : Decidable (good s) := by unfold good; infer_instance
private def s0 : Section := ⟨184191,1048576,99,99,[⟨h104,true,72,72⟩,⟨h105,false,78,78⟩,⟨h118,false,59,59⟩,⟨h8,false,77,77⟩,⟨h102,false,95,95⟩,⟨h100,true,98,98⟩]⟩
private theorem c0 : good s0 := by decide +kernel
private def s1 : Section := ⟨37759,65536,95,95,[⟨h104,true,68,68⟩,⟨h105,false,74,74⟩,⟨h118,false,55,55⟩,⟨h8,false,73,73⟩,⟨h102,false,91,91⟩,⟨h100,true,94,94⟩]⟩
private theorem c1 : good s1 := by decide +kernel
private def s2 : Section := ⟨886559,1048576,99,99,[⟨h116,true,67,67⟩,⟨h118,false,59,59⟩,⟨h8,false,77,77⟩,⟨h102,false,95,95⟩,⟨h100,true,98,98⟩]⟩
private theorem c2 : good s2 := by decide +kernel
private def s3 : Section := ⟨144440,1048576,99,99,[⟨h104,true,72,72⟩,⟨h100,true,98,98⟩]⟩
private theorem c3 : good s3 := by decide +kernel
private def s4 : Section := ⟨8521,32768,94,94,[⟨h117,true,65,65⟩,⟨h118,false,54,54⟩,⟨h8,false,72,72⟩,⟨h102,false,90,90⟩,⟨h100,true,93,93⟩]⟩
private theorem c4 : good s4 := by decide +kernel
private def s5 : Section := ⟨91449,131072,96,96,[⟨h104,true,69,69⟩,⟨h100,true,95,95⟩]⟩
private theorem c5 : good s5 := by decide +kernel
private def s6 : Section := ⟨66047,262144,97,97,[⟨h117,true,68,68⟩,⟨h118,false,57,57⟩,⟨h8,false,75,75⟩,⟨h102,false,93,93⟩,⟨h100,true,96,96⟩]⟩
private theorem c6 : good s6 := by decide +kernel
private def s7 : Section := ⟨115901,524288,98,98,[⟨h104,true,71,71⟩,⟨h100,true,97,97⟩]⟩
private theorem c7 : good s7 := by decide +kernel
private def s8 : Section := ⟨119552,131072,96,96,[⟨h104,true,69,69⟩,⟨h100,true,95,95⟩]⟩
private theorem c8 : good s8 := by decide +kernel
private def s9 : Section := ⟨161921,524288,98,98,[⟨h104,true,71,71⟩,⟨h9,true,75,75⟩,⟨h102,false,94,94⟩,⟨h100,true,97,97⟩]⟩
private theorem c9 : good s9 := by decide +kernel
private def s10 : Section := ⟨216600,524288,98,98,[⟨h104,true,71,71⟩,⟨h100,true,97,97⟩]⟩
private theorem c10 : good s10 := by decide +kernel
private def s11 : Section := ⟨144645,262144,97,97,[⟨h104,true,70,70⟩,⟨h100,true,96,96⟩]⟩
private theorem c11 : good s11 := by decide +kernel
private def s12 : Section := ⟨127016,131072,96,96,[⟨h104,true,69,69⟩,⟨h100,true,95,95⟩]⟩
private theorem c12 : good s12 := by decide +kernel
private def s13 : Section := ⟨58748,65536,95,95,[⟨h117,true,66,66⟩,⟨h118,false,55,55⟩,⟨h8,false,73,73⟩,⟨h102,false,91,91⟩,⟨h100,true,94,94⟩]⟩
private theorem c13 : good s13 := by decide +kernel
private def s14 : Section := ⟨265417,1048576,99,99,[⟨h117,true,70,70⟩,⟨h118,false,59,59⟩,⟨h8,false,77,77⟩,⟨h102,false,95,95⟩,⟨h100,true,98,98⟩]⟩
private theorem c14 : good s14 := by decide +kernel
private def s15 : Section := ⟨36017,65536,95,95,[⟨h117,true,66,66⟩,⟨h118,false,55,55⟩,⟨h7,true,46,46⟩,⟨h8,false,73,73⟩,⟨h102,false,91,91⟩,⟨h100,true,94,94⟩]⟩
private theorem c15 : good s15 := by decide +kernel
private def s16 : Section := ⟨113439,524288,98,98,[⟨h117,true,69,69⟩,⟨h118,false,58,58⟩,⟨h8,false,76,76⟩,⟨h102,false,94,94⟩,⟨h100,true,97,97⟩]⟩
private theorem c16 : good s16 := by decide +kernel
private def s17 : Section := ⟨97225,131072,96,96,[⟨h117,true,67,67⟩,⟨h118,false,56,56⟩,⟨h8,false,74,74⟩,⟨h102,false,92,92⟩,⟨h100,true,95,95⟩]⟩
private theorem c17 : good s17 := by decide +kernel
private def s18 : Section := ⟨206232,524288,98,98,[⟨h104,true,71,71⟩,⟨h100,true,97,97⟩]⟩
private theorem c18 : good s18 := by decide +kernel
private def s19 : Section := ⟨10703,131072,96,96,[⟨h104,true,69,69⟩,⟨h9,true,73,73⟩,⟨h102,false,92,92⟩,⟨h100,true,95,95⟩]⟩
private theorem c19 : good s19 := by decide +kernel
private def s20 : Section := ⟨30604,32768,94,94,[⟨h104,true,67,67⟩,⟨h105,false,73,73⟩,⟨h116,false,62,62⟩,⟨h117,true,65,65⟩,⟨h118,false,54,54⟩,⟨h8,false,72,72⟩,⟨h102,false,90,90⟩,⟨h100,true,93,93⟩]⟩
private theorem c20 : good s20 := by decide +kernel
private def s21 : Section := ⟨56,1048576,99,99,[⟨h104,true,72,72⟩,⟨h100,true,98,98⟩]⟩
private theorem c21 : good s21 := by decide +kernel
private def s22 : Section := ⟨461816,524288,98,98,[⟨h104,true,71,71⟩,⟨h100,true,97,97⟩]⟩
private theorem c22 : good s22 := by decide +kernel
private def s23 : Section := ⟨39297,65536,95,95,[⟨h104,true,68,68⟩,⟨h9,true,72,72⟩,⟨h102,false,91,91⟩,⟨h100,true,94,94⟩]⟩
private theorem c23 : good s23 := by decide +kernel
private def s24 : Section := ⟨728073,1048576,99,99,[⟨h117,true,70,70⟩,⟨h118,false,59,59⟩,⟨h8,false,77,77⟩,⟨h102,false,95,95⟩,⟨h100,true,98,98⟩]⟩
private theorem c24 : good s24 := by decide +kernel
private def s25 : Section := ⟨7856,8192,92,92,[⟨h104,true,65,65⟩,⟨h100,true,91,91⟩]⟩
private theorem c25 : good s25 := by decide +kernel
private def s26 : Section := ⟨13810,32768,94,94,[⟨h104,true,67,67⟩,⟨h100,true,93,93⟩]⟩
private theorem c26 : good s26 := by decide +kernel
private def s27 : Section := ⟨211921,1048576,99,99,[⟨h104,true,72,72⟩,⟨h105,false,78,78⟩,⟨h116,false,67,67⟩,⟨h117,true,70,70⟩,⟨h118,false,59,59⟩,⟨h8,false,77,77⟩,⟨h102,false,95,95⟩,⟨h100,true,98,98⟩]⟩
private theorem c27 : good s27 := by decide +kernel
private def s28 : Section := ⟨28440,65536,95,95,[⟨h104,true,68,68⟩,⟨h100,true,94,94⟩]⟩
private theorem c28 : good s28 := by decide +kernel
private def s29 : Section := ⟨121,2048,90,90,[⟨h104,true,63,63⟩,⟨h100,true,89,89⟩]⟩
private theorem c29 : good s29 := by decide +kernel
private def s30 : Section := ⟨12680,16384,93,93,[⟨h104,true,66,66⟩,⟨h100,true,92,92⟩]⟩
private theorem c30 : good s30 := by decide +kernel
private def s31 : Section := ⟨2452,131072,96,96,[⟨h104,true,69,69⟩,⟨h105,false,75,75⟩,⟨h116,false,64,64⟩,⟨h117,true,67,67⟩,⟨h118,false,56,56⟩,⟨h8,false,74,74⟩,⟨h102,false,92,92⟩,⟨h100,true,95,95⟩]⟩
private theorem c31 : good s31 := by decide +kernel
private def s32 : Section := ⟨838028,1048576,99,99,[⟨h104,true,72,72⟩,⟨h105,false,78,78⟩,⟨h115,false,80,80⟩,⟨h100,true,98,98⟩]⟩
private theorem c32 : good s32 := by decide +kernel
private def s33 : Section := ⟨719289,1048576,99,99,[⟨h116,true,67,67⟩,⟨h118,false,59,59⟩,⟨h8,false,77,77⟩,⟨h102,false,95,95⟩,⟨h100,true,98,98⟩]⟩
private theorem c33 : good s33 := by decide +kernel
private def s34 : Section := ⟨51027,262144,97,97,[⟨h117,true,68,68⟩,⟨h8,false,75,75⟩,⟨h102,false,93,93⟩,⟨h100,true,96,96⟩]⟩
private theorem c34 : good s34 := by decide +kernel
private def s35 : Section := ⟨5653,8192,92,92,[⟨h104,true,65,65⟩,⟨h105,false,71,71⟩,⟨h116,false,60,60⟩,⟨h117,true,63,63⟩,⟨h118,false,52,52⟩,⟨h8,false,70,70⟩,⟨h102,false,88,88⟩,⟨h100,true,91,91⟩]⟩
private theorem c35 : good s35 := by decide +kernel
private def s36 : Section := ⟨49098,65536,95,95,[⟨h104,true,68,68⟩,⟨h105,false,74,74⟩,⟨h116,false,63,63⟩,⟨h117,true,66,66⟩,⟨h118,false,55,55⟩,⟨h119,true,39,39⟩,⟨h3,false,47,47⟩,⟨h4,false,51,51⟩,⟨h5,false,47,47⟩,⟨h6,true,50,50⟩,⟨h7,true,46,46⟩,⟨h8,false,73,73⟩,⟨h102,false,91,91⟩,⟨h100,true,94,94⟩]⟩
private theorem c36 : good s36 := by decide +kernel
private def s37 : Section := ⟨184273,524288,98,98,[⟨h104,true,71,71⟩,⟨h105,false,77,77⟩,⟨h116,false,66,66⟩,⟨h117,true,69,69⟩,⟨h118,false,58,58⟩,⟨h8,false,76,76⟩,⟨h100,true,97,97⟩]⟩
private theorem c37 : good s37 := by decide +kernel
private def s38 : Section := ⟨57806,65536,95,95,[⟨h104,true,68,68⟩,⟨h105,false,74,74⟩,⟨h116,false,63,63⟩,⟨h117,true,66,66⟩,⟨h118,false,55,55⟩,⟨h8,false,73,73⟩,⟨h102,false,91,91⟩,⟨h100,true,94,94⟩]⟩
private theorem c38 : good s38 := by decide +kernel
private def s39 : Section := ⟨4812,8192,92,92,[⟨h104,true,65,65⟩,⟨h105,false,71,71⟩,⟨h116,false,60,60⟩,⟨h117,true,63,63⟩,⟨h118,false,52,52⟩,⟨h8,false,70,70⟩,⟨h100,true,91,91⟩]⟩
private theorem c39 : good s39 := by decide +kernel
private def s40 : Section := ⟨994418,1048576,99,99,[⟨h104,true,72,72⟩,⟨h100,true,98,98⟩]⟩
private theorem c40 : good s40 := by decide +kernel
private def s41 : Section := ⟨74226,262144,97,97,[⟨h104,true,70,70⟩,⟨h100,true,96,96⟩]⟩
private theorem c41 : good s41 := by decide +kernel
private def s42 : Section := ⟨82232,131072,96,96,[⟨h104,true,69,69⟩,⟨h100,true,95,95⟩]⟩
private theorem c42 : good s42 := by decide +kernel
private def s43 : Section := ⟨4088,65536,95,95,[⟨h104,true,68,68⟩,⟨h100,true,94,94⟩]⟩
private theorem c43 : good s43 := by decide +kernel
private def s44 : Section := ⟨102239,131072,96,96,[⟨h104,true,69,69⟩,⟨h102,false,92,92⟩,⟨h100,true,95,95⟩]⟩
private theorem c44 : good s44 := by decide +kernel
private def s45 : Section := ⟨100576,262144,97,97,[⟨h104,true,70,70⟩,⟨h100,true,96,96⟩]⟩
private theorem c45 : good s45 := by decide +kernel
private def s46 : Section := ⟨59253,65536,95,95,[⟨h117,true,66,66⟩,⟨h118,false,55,55⟩,⟨h8,false,73,73⟩,⟨h102,false,91,91⟩,⟨h100,true,94,94⟩]⟩
private theorem c46 : good s46 := by decide +kernel
private def s47 : Section := ⟨5123,8192,92,92,[⟨h104,true,65,65⟩,⟨h102,false,88,88⟩,⟨h100,true,91,91⟩]⟩
private theorem c47 : good s47 := by decide +kernel
private def s48 : Section := ⟨2687,8192,92,92,[⟨h104,true,65,65⟩,⟨h105,false,71,71⟩,⟨h116,false,60,60⟩,⟨h117,true,63,63⟩,⟨h118,false,52,52⟩,⟨h8,false,70,70⟩,⟨h102,false,88,88⟩,⟨h100,true,91,91⟩]⟩
private theorem c48 : good s48 := by decide +kernel
private def s49 : Section := ⟨279205,524288,98,98,[⟨h104,true,71,71⟩,⟨h100,true,97,97⟩]⟩
private theorem c49 : good s49 := by decide +kernel
private def s50 : Section := ⟨427410,524288,98,98,[⟨h104,true,71,71⟩,⟨h100,true,97,97⟩]⟩
private theorem c50 : good s50 := by decide +kernel
private def s51 : Section := ⟨222301,524288,98,98,[⟨h117,true,69,69⟩,⟨h118,false,58,58⟩,⟨h8,false,76,76⟩,⟨h102,false,94,94⟩,⟨h100,true,97,97⟩]⟩
private theorem c51 : good s51 := by decide +kernel
private def s52 : Section := ⟨15955,524288,98,98,[⟨h117,true,69,69⟩,⟨h118,false,58,58⟩,⟨h7,true,49,49⟩,⟨h8,false,76,76⟩,⟨h102,false,94,94⟩,⟨h100,true,97,97⟩]⟩
private theorem c52 : good s52 := by decide +kernel
private def s53 : Section := ⟨199532,524288,98,98,[⟨h104,true,71,71⟩,⟨h105,false,77,77⟩,⟨h116,false,66,66⟩,⟨h117,true,69,69⟩,⟨h118,false,58,58⟩,⟨h8,false,76,76⟩,⟨h102,false,94,94⟩,⟨h100,true,97,97⟩]⟩
private theorem c53 : good s53 := by decide +kernel
private def s54 : Section := ⟨76571,524288,98,98,[⟨h104,true,71,71⟩,⟨h100,true,97,97⟩]⟩
private theorem c54 : good s54 := by decide +kernel
private def s55 : Section := ⟨390557,1048576,99,99,[⟨h104,true,72,72⟩,⟨h100,true,98,98⟩]⟩
private theorem c55 : good s55 := by decide +kernel
private def s56 : Section := ⟨92893,131072,96,96,[⟨h117,true,67,67⟩,⟨h118,false,56,56⟩,⟨h8,false,74,74⟩,⟨h102,false,92,92⟩,⟨h100,true,95,95⟩]⟩
private theorem c56 : good s56 := by decide +kernel
private def s57 : Section := ⟨149,4096,91,91,[⟨h104,true,64,64⟩,⟨h105,false,70,70⟩,⟨h116,false,59,59⟩,⟨h117,true,62,62⟩,⟨h118,false,51,51⟩,⟨h8,false,69,69⟩,⟨h102,false,87,87⟩,⟨h100,true,90,90⟩]⟩
private theorem c57 : good s57 := by decide +kernel
private def s58 : Section := ⟨724568,1048576,99,99,[⟨h104,true,72,72⟩,⟨h100,true,98,98⟩]⟩
private theorem c58 : good s58 := by decide +kernel
private def s59 : Section := ⟨454383,524288,98,98,[⟨h104,true,71,71⟩,⟨h105,false,77,77⟩,⟨h116,false,66,66⟩,⟨h117,true,69,69⟩,⟨h118,false,58,58⟩,⟨h8,false,76,76⟩,⟨h102,false,94,94⟩,⟨h100,true,97,97⟩]⟩
private theorem c59 : good s59 := by decide +kernel
private def s60 : Section := ⟨31500,32768,94,94,[⟨h104,true,67,67⟩,⟨h105,false,73,73⟩,⟨h116,false,62,62⟩,⟨h117,true,65,65⟩,⟨h118,false,54,54⟩,⟨h8,false,72,72⟩,⟨h100,true,93,93⟩]⟩
private theorem c60 : good s60 := by decide +kernel
private def s61 : Section := ⟨43068,65536,95,95,[⟨h117,true,66,66⟩,⟨h118,false,55,55⟩,⟨h8,false,73,73⟩,⟨h102,false,91,91⟩,⟨h100,true,94,94⟩]⟩
private theorem c61 : good s61 := by decide +kernel
private def s62 : Section := ⟨195200,262144,97,97,[⟨h104,true,70,70⟩,⟨h100,true,96,96⟩]⟩
private theorem c62 : good s62 := by decide +kernel
private def s63 : Section := ⟨68889,262144,97,97,[⟨h117,true,68,68⟩,⟨h118,false,57,57⟩,⟨h8,false,75,75⟩,⟨h102,false,93,93⟩,⟨h100,true,96,96⟩]⟩
private theorem c63 : good s63 := by decide +kernel
private def s64 : Section := ⟨46812,65536,95,95,[⟨h117,true,66,66⟩,⟨h118,false,55,55⟩,⟨h8,false,73,73⟩,⟨h102,false,91,91⟩,⟨h100,true,94,94⟩]⟩
private theorem c64 : good s64 := by decide +kernel
private def s65 : Section := ⟨45047,65536,95,95,[⟨h104,true,68,68⟩,⟨h105,false,74,74⟩,⟨h116,false,63,63⟩,⟨h117,true,66,66⟩,⟨h118,false,55,55⟩,⟨h8,false,73,73⟩,⟨h102,false,91,91⟩,⟨h100,true,94,94⟩]⟩
private theorem c65 : good s65 := by decide +kernel
private def s66 : Section := ⟨25456,32768,94,94,[⟨h104,true,67,67⟩,⟨h100,true,93,93⟩]⟩
private theorem c66 : good s66 := by decide +kernel
private def s67 : Section := ⟨4741,16384,93,93,[⟨h104,true,66,66⟩,⟨h100,true,92,92⟩]⟩
private theorem c67 : good s67 := by decide +kernel
private def s68 : Section := ⟨93321,262144,97,97,[⟨h117,true,68,68⟩,⟨h118,false,57,57⟩,⟨h8,false,75,75⟩,⟨h102,false,93,93⟩,⟨h100,true,96,96⟩]⟩
private theorem c68 : good s68 := by decide +kernel
private def s69 : Section := ⟨486209,4194304,101,101,[⟨h116,true,69,69⟩,⟨h106,false,79,79⟩,⟨h107,true,82,82⟩,⟨h102,false,97,97⟩,⟨h100,true,100,100⟩]⟩
private theorem c69 : good s69 := by decide +kernel
private def s70 : Section := ⟨1783637,2097152,100,100,[⟨h104,true,73,73⟩,⟨h105,false,79,79⟩,⟨h106,false,78,78⟩,⟨h110,true,74,74⟩,⟨h100,true,99,99⟩]⟩
private theorem c70 : good s70 := by decide +kernel
private def s71 : Section := ⟨42125,65536,95,95,[⟨h104,true,68,68⟩,⟨h100,true,94,94⟩]⟩
private theorem c71 : good s71 := by decide +kernel
private def s72 : Section := ⟨2585,8192,92,92,[⟨h117,true,63,63⟩,⟨h118,false,52,52⟩,⟨h8,false,70,70⟩,⟨h102,false,88,88⟩,⟨h100,true,91,91⟩]⟩
private theorem c72 : good s72 := by decide +kernel
private def s73 : Section := ⟨42265,131072,96,96,[⟨h117,true,67,67⟩,⟨h118,false,56,56⟩,⟨h8,false,74,74⟩,⟨h102,false,92,92⟩,⟨h100,true,95,95⟩]⟩
private theorem c73 : good s73 := by decide +kernel
private def s74 : Section := ⟨249,256,87,87,[⟨h117,true,58,58⟩,⟨h118,false,47,47⟩,⟨h8,false,65,65⟩,⟨h102,false,83,83⟩,⟨h100,true,86,86⟩]⟩
private theorem c74 : good s74 := by decide +kernel
private def s75 : Section := ⟨25297,262144,97,97,[⟨h104,true,70,70⟩,⟨h105,false,76,76⟩,⟨h116,false,65,65⟩,⟨h117,true,68,68⟩,⟨h118,false,57,57⟩,⟨h8,false,75,75⟩,⟨h100,true,96,96⟩]⟩
private theorem c75 : good s75 := by decide +kernel
private def s76 : Section := ⟨419961,2097152,100,100,[⟨h104,true,73,73⟩,⟨h100,true,99,99⟩]⟩
private theorem c76 : good s76 := by decide +kernel
private def s77 : Section := ⟨7401593,8388608,102,102,[⟨h104,true,75,75⟩,⟨h100,true,101,101⟩]⟩
private theorem c77 : good s77 := by decide +kernel
private def s78 : Section := ⟨1431673,4194304,101,101,[⟨h104,true,74,74⟩,⟨h100,true,100,100⟩]⟩
private theorem c78 : good s78 := by decide +kernel
private def s79 : Section := ⟨7153785,16777216,103,103,[⟨h104,true,76,76⟩,⟨h100,true,102,102⟩]⟩
private theorem c79 : good s79 := by decide +kernel
private def s80 : Section := ⟨58602757,268435456,107,107,[⟨h104,true,80,80⟩,⟨h100,true,106,106⟩]⟩
private theorem c80 : good s80 := by decide +kernel
private def s81 : Section := ⟨6217849,16777216,103,103,[⟨h104,true,76,76⟩,⟨h100,true,102,102⟩]⟩
private theorem c81 : good s81 := by decide +kernel
private def s82 : Section := ⟨59852921,67108864,105,105,[⟨h104,true,78,78⟩,⟨h100,true,104,104⟩]⟩
private theorem c82 : good s82 := by decide +kernel
private def s83 : Section := ⟨20179065,67108864,105,105,[⟨h104,true,78,78⟩,⟨h100,true,104,104⟩]⟩
private theorem c83 : good s83 := by decide +kernel
private def s84 : Section := ⟨47614073,67108864,105,105,[⟨h104,true,78,78⟩,⟨h100,true,104,104⟩]⟩
private theorem c84 : good s84 := by decide +kernel
private def s85 : Section := ⟨61724793,134217728,106,106,[⟨h104,true,79,79⟩,⟨h100,true,105,105⟩]⟩
private theorem c85 : good s85 := by decide +kernel
private def s86 : Section := ⟨49934457,67108864,105,105,[⟨h104,true,78,78⟩,⟨h100,true,104,104⟩]⟩
private theorem c86 : good s86 := by decide +kernel
private def s87 : Section := ⟨325148793,536870912,108,108,[⟨h102,false,104,104⟩,⟨h100,true,107,107⟩]⟩
private theorem c87 : good s87 := by decide +kernel
private def s88 : Section := ⟨7288002681,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h100,true,111,111⟩]⟩
private theorem c88 : good s88 := by decide +kernel
private def s89 : Section := ⟨41887865,134217728,106,106,[⟨h104,true,79,79⟩,⟨h100,true,105,105⟩]⟩
private theorem c89 : good s89 := by decide +kernel
private def s90 : Section := ⟨15444089,33554432,104,104,[⟨h104,true,77,77⟩,⟨h100,true,103,103⟩]⟩
private theorem c90 : good s90 := by decide +kernel
private def s91 : Section := ⟨259723385,536870912,108,108,[⟨h104,true,81,81⟩,⟨h100,true,107,107⟩]⟩
private theorem c91 : good s91 := by decide +kernel
private def s92 : Section := ⟨6241196153,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h100,true,111,111⟩]⟩
private theorem c92 : good s92 := by decide +kernel
private def s93 : Section := ⟨39567481,134217728,106,106,[⟨h104,true,79,79⟩,⟨h100,true,105,105⟩]⟩
private theorem c93 : good s93 := by decide +kernel
private def s94 : Section := ⟨192296197,536870912,108,108,[⟨h104,true,81,81⟩,⟨h100,true,107,107⟩]⟩
private theorem c94 : good s94 := by decide +kernel
private def s95 : Section := ⟨120948960,268435456,107,107,[⟨h104,true,80,80⟩,⟨h100,true,106,106⟩]⟩
private theorem c95 : good s95 := by decide +kernel
private def s96 : Section := ⟨31035231,134217728,106,106,[⟨h104,true,79,79⟩,⟨h9,false,83,83⟩,⟨h100,true,105,105⟩]⟩
private theorem c96 : good s96 := by decide +kernel
private def s97 : Section := ⟨1407071493,2147483648,110,110,[⟨h104,true,83,83⟩,⟨h100,true,109,109⟩]⟩
private theorem c97 : good s97 := by decide +kernel
private def s98 : Section := ⟨933377285,1073741824,109,109,[⟨h104,true,82,82⟩,⟨h100,true,108,108⟩]⟩
private theorem c98 : good s98 := by decide +kernel
private def s99 : Section := ⟨12161266949,17179869184,113,113,[⟨h104,true,86,86⟩,⟨h100,true,112,112⟩]⟩
private theorem c99 : good s99 := by decide +kernel
private def s100 : Section := ⟨534744927,536870912,108,108,[⟨h104,true,81,81⟩,⟨h9,false,85,85⟩,⟨h100,true,107,107⟩]⟩
private theorem c100 : good s100 := by decide +kernel
private def s101 : Section := ⟨1155151109,2147483648,110,110,[⟨h104,true,83,83⟩,⟨h100,true,109,109⟩]⟩
private theorem c101 : good s101 := by decide +kernel
private def s102 : Section := ⟨434736991,1073741824,109,109,[⟨h104,true,82,82⟩,⟨h9,false,86,86⟩,⟨h100,true,108,108⟩]⟩
private theorem c102 : good s102 := by decide +kernel
private def s103 : Section := ⟨1763587333,4294967296,111,111,[⟨h104,true,84,84⟩,⟨h100,true,110,110⟩]⟩
private theorem c103 : good s103 := by decide +kernel
private def s104 : Section := ⟨7031895301,17179869184,113,113,[⟨h104,true,86,86⟩,⟨h100,true,112,112⟩]⟩
private theorem c104 : good s104 := by decide +kernel
private def s105 : Section := ⟨1465223392,2147483648,110,110,[⟨h104,true,83,83⟩,⟨h100,true,109,109⟩]⟩
private theorem c105 : good s105 := by decide +kernel
private def s106 : Section := ⟨591497440,1073741824,109,109,[⟨h104,true,82,82⟩,⟨h100,true,108,108⟩]⟩
private theorem c106 : good s106 := by decide +kernel
private def s107 : Section := ⟨165513440,536870912,108,108,[⟨h104,true,81,81⟩,⟨h100,true,107,107⟩]⟩
private theorem c107 : good s107 := by decide +kernel
private def s108 : Section := ⟨963523845,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h100,true,111,111⟩]⟩
private theorem c108 : good s108 := by decide +kernel
private def s109 : Section := ⟨53317471,268435456,107,107,[⟨h104,true,80,80⟩,⟨h9,false,84,84⟩,⟨h100,true,106,106⟩]⟩
private theorem c109 : good s109 := by decide +kernel
private def s110 : Section := ⟨8457958661,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h100,true,111,111⟩]⟩
private theorem c110 : good s110 := by decide +kernel
private def s111 : Section := ⟨5171459333,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h100,true,111,111⟩]⟩
private theorem c111 : good s111 := by decide +kernel
private def s112 : Section := ⟨789460229,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h100,true,111,111⟩]⟩
private theorem c112 : good s112 := by decide +kernel
private def s113 : Section := ⟨3464857824,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h100,true,111,111⟩]⟩
private theorem c113 : good s113 := by decide +kernel
private def s114 : Section := ⟨3099691232,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h100,true,111,111⟩]⟩
private theorem c114 : good s114 := by decide +kernel
private def s115 : Section := ⟨2004191456,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h100,true,111,111⟩]⟩
private theorem c115 : good s115 := by decide +kernel
private def s116 : Section := ⟨543525088,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h100,true,111,111⟩]⟩
private theorem c116 : good s116 := by decide +kernel
private def s117 : Section := ⟨360812383,4294967296,111,111,[⟨h104,true,84,84⟩,⟨h102,false,107,107⟩,⟨h100,true,110,110⟩]⟩
private theorem c117 : good s117 := by decide +kernel
private def s118 : Section := ⟨178229087,4294967296,111,111,[⟨h104,true,84,84⟩,⟨h9,false,88,88⟩,⟨h100,true,110,110⟩]⟩
private theorem c118 : good s118 := by decide +kernel
private def s119 : Section := ⟨3925446495,4294967296,111,111,[⟨h104,true,84,84⟩,⟨h9,false,88,88⟩,⟨h100,true,110,110⟩]⟩
private theorem c119 : good s119 := by decide +kernel
private def s120 : Section := ⟨3195113311,4294967296,111,111,[⟨h104,true,84,84⟩,⟨h102,false,107,107⟩,⟨h100,true,110,110⟩]⟩
private theorem c120 : good s120 := by decide +kernel
private def s121 : Section := ⟨8350959840,17179869184,113,113,[⟨h104,true,86,86⟩,⟨h100,true,112,112⟩]⟩
private theorem c121 : good s121 := by decide +kernel
private def s122 : Section := ⟨2299889888,4294967296,111,111,[⟨h104,true,84,84⟩,⟨h100,true,110,110⟩]⟩
private theorem c122 : good s122 := by decide +kernel
private def s123 : Section := ⟨69925305,1073741824,109,109,[⟨h116,true,77,77⟩,⟨h118,false,69,69⟩,⟨h8,false,87,87⟩,⟨h102,false,105,105⟩,⟨h100,true,108,108⟩]⟩
private theorem c123 : good s123 := by decide +kernel
private def s124 : Section := ⟨795447135,8589934592,112,112,[⟨h104,true,85,85⟩,⟨h9,false,89,89⟩,⟨h100,true,111,111⟩]⟩
private theorem c124 : good s124 := by decide +kernel
private def s125 : Section := ⟨34836319,1073741824,109,109,[⟨h104,true,82,82⟩,⟨h102,false,105,105⟩,⟨h100,true,108,108⟩]⟩
private theorem c125 : good s125 := by decide +kernel
private def s126 : Section := ⟨1925812063,2147483648,110,110,[⟨h104,true,83,83⟩,⟨h9,false,87,87⟩,⟨h100,true,109,109⟩]⟩
private theorem c126 : good s126 := by decide +kernel
private def s127 : Section := ⟨665422048,2147483648,110,110,[⟨h104,true,83,83⟩,⟨h100,true,109,109⟩]⟩
private theorem c127 : good s127 := by decide +kernel
private def s128 : Section := ⟨4334127328,17179869184,113,113,[⟨h104,true,86,86⟩,⟨h100,true,112,112⟩]⟩
private theorem c128 : good s128 := by decide +kernel
private def s129 : Section := ⟨566950329,2147483648,110,110,[⟨h116,true,78,78⟩,⟨h118,false,70,70⟩,⟨h8,false,88,88⟩,⟨h102,false,106,106⟩,⟨h100,true,109,109⟩]⟩
private theorem c129 : good s129 := by decide +kernel
private def s130 : Section := ⟨517667257,4294967296,111,111,[⟨h116,true,79,79⟩,⟨h8,false,89,89⟩,⟨h102,false,107,107⟩,⟨h100,true,110,110⟩]⟩
private theorem c130 : good s130 := by decide +kernel
private def s131 : Section := ⟨3769301433,8589934592,112,112,[⟨h116,true,80,80⟩,⟨h118,false,72,72⟩,⟨h8,false,90,90⟩,⟨h102,false,108,108⟩,⟨h100,true,111,111⟩]⟩
private theorem c131 : good s131 := by decide +kernel
private def s132 : Section := ⟨34508306873,68719476736,115,115,[⟨h116,true,83,83⟩,⟨h118,false,75,75⟩,⟨h8,false,93,93⟩,⟨h102,false,111,111⟩,⟨h100,true,114,114⟩]⟩
private theorem c132 : good s132 := by decide +kernel
private def s133 : Section := ⟨32336705977,34359738368,114,114,[⟨h116,true,82,82⟩,⟨h118,false,74,74⟩,⟨h8,false,92,92⟩,⟨h102,false,110,110⟩,⟨h100,true,113,113⟩]⟩
private theorem c133 : good s133 := by decide +kernel
private def s134 : Section := ⟨47994042809,68719476736,115,115,[⟨h116,true,83,83⟩,⟨h115,false,96,96⟩,⟨h9,false,92,92⟩,⟨h100,true,114,114⟩]⟩
private theorem c134 : good s134 := by decide +kernel
private def s135 : Section := ⟨5094701497,17179869184,113,113,[⟨h116,true,81,81⟩,⟨h118,false,73,73⟩,⟨h8,false,91,91⟩,⟨h102,false,109,109⟩,⟨h100,true,112,112⟩]⟩
private theorem c135 : good s135 := by decide +kernel
private def s136 : Section := ⟨27869772217,34359738368,114,114,[⟨h116,true,82,82⟩,⟨h118,false,74,74⟩,⟨h8,false,92,92⟩,⟨h102,false,110,110⟩,⟨h100,true,113,113⟩]⟩
private theorem c136 : good s136 := by decide +kernel
private def s137 : Section := ⟨23402838457,34359738368,114,114,[⟨h104,true,87,87⟩,⟨h102,false,110,110⟩,⟨h100,true,113,113⟩]⟩
private theorem c137 : good s137 := by decide +kernel
private def s138 : Section := ⟨5450168761,34359738368,114,114,[⟨h116,true,82,82⟩,⟨h118,false,74,74⟩,⟨h8,false,92,92⟩,⟨h102,false,110,110⟩,⟨h100,true,113,113⟩]⟩
private theorem c138 : good s138 := by decide +kernel
private def s139 : Section := ⟨3413834169,8589934592,112,112,[⟨h116,true,80,80⟩,⟨h118,false,72,72⟩,⟨h8,false,90,90⟩,⟨h102,false,108,108⟩,⟨h100,true,111,111⟩]⟩
private theorem c139 : good s139 := by decide +kernel
private def s140 : Section := ⟨364815,524288,98,98,[⟨h104,true,71,71⟩,⟨h105,false,77,77⟩,⟨h116,false,66,66⟩,⟨h117,true,69,69⟩,⟨h118,false,58,58⟩,⟨h8,false,76,76⟩,⟨h102,false,94,94⟩,⟨h100,true,97,97⟩]⟩
private theorem c140 : good s140 := by decide +kernel
private def s141 : Section := ⟨418585,1048576,99,99,[⟨h117,true,70,70⟩,⟨h118,false,59,59⟩,⟨h8,false,77,77⟩,⟨h102,false,95,95⟩,⟨h100,true,98,98⟩]⟩
private theorem c141 : good s141 := by decide +kernel
private def s142 : Section := ⟨2984863,4194304,101,101,[⟨h116,true,69,69⟩,⟨h118,false,61,61⟩,⟨h8,false,79,79⟩,⟨h102,false,97,97⟩,⟨h100,true,100,100⟩]⟩
private theorem c142 : good s142 := by decide +kernel
private def s143 : Section := ⟨1755494,2097152,100,100,[⟨h104,true,73,73⟩,⟨h100,true,99,99⟩]⟩
private theorem c143 : good s143 := by decide +kernel
private def s144 : Section := ⟨461854,524288,98,98,[⟨h104,true,71,71⟩,⟨h100,true,97,97⟩]⟩
private theorem c144 : good s144 := by decide +kernel
private def s145 : Section := ⟨332047,8388608,102,102,[⟨h104,true,75,75⟩,⟨h105,false,81,81⟩,⟨h116,false,70,70⟩,⟨h117,true,73,73⟩,⟨h118,false,62,62⟩,⟨h8,false,80,80⟩,⟨h102,false,98,98⟩,⟨h100,true,101,101⟩]⟩
private theorem c145 : good s145 := by decide +kernel
private def s146 : Section := ⟨1242902,2097152,100,100,[⟨h104,true,73,73⟩,⟨h100,true,99,99⟩]⟩
private theorem c146 : good s146 := by decide +kernel
private def s147 : Section := ⟨1435124,8388608,102,102,[⟨h117,true,73,73⟩,⟨h118,false,62,62⟩,⟨h8,false,80,80⟩,⟨h102,false,98,98⟩,⟨h99,false,92,92⟩]⟩
private theorem c147 : good s147 := by decide +kernel
private def s148 : Section := ⟨6488973,8388608,102,102,[⟨h104,true,75,75⟩,⟨h100,true,101,101⟩]⟩
private theorem c148 : good s148 := by decide +kernel
private def s149 : Section := ⟨7841875,8388608,102,102,[⟨h117,true,73,73⟩,⟨h118,false,62,62⟩,⟨h119,true,46,46⟩,⟨h3,false,54,54⟩,⟨h4,false,58,58⟩,⟨h5,false,54,54⟩,⟨h6,true,57,57⟩,⟨h7,true,53,53⟩,⟨h8,false,80,80⟩,⟨h102,false,98,98⟩,⟨h100,true,101,101⟩]⟩
private theorem c149 : good s149 := by decide +kernel
private def s150 : Section := ⟨5670828,8388608,102,102,[⟨h104,true,75,75⟩,⟨h105,false,81,81⟩,⟨h116,false,70,70⟩,⟨h117,true,73,73⟩,⟨h118,false,62,62⟩,⟨h8,false,80,80⟩,⟨h102,false,98,98⟩,⟨h100,true,101,101⟩]⟩
private theorem c150 : good s150 := by decide +kernel
private def s151 : Section := ⟨4034831,8388608,102,102,[⟨h104,true,75,75⟩,⟨h105,false,81,81⟩,⟨h116,false,70,70⟩,⟨h117,true,73,73⟩,⟨h118,false,62,62⟩,⟨h8,false,80,80⟩,⟨h102,false,98,98⟩,⟨h100,true,101,101⟩]⟩
private theorem c151 : good s151 := by decide +kernel
private def sections : List Section := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35,s36,s37,s38,s39,s40,s41,s42,s43,s44,s45,s46,s47,s48,s49,s50,s51,s52,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69,s70,s71,s72,s73,s74,s75,s76,s77,s78,s79,s80,s81,s82,s83,s84,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100,s101,s102,s103,s104,s105,s106,s107,s108,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121,s122,s123,s124,s125,s126,s127,s128,s129,s130,s131,s132,s133,s134,s135,s136,s137,s138,s139,s140,s141,s142,s143,s144,s145,s146,s147,s148,s149,s150,s151]
private theorem all_good {s : Section} (known : s ∈ sections) : good s := by
  simp only [sections,List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34
  · exact c35
  · exact c36
  · exact c37
  · exact c38
  · exact c39
  · exact c40
  · exact c41
  · exact c42
  · exact c43
  · exact c44
  · exact c45
  · exact c46
  · exact c47
  · exact c48
  · exact c49
  · exact c50
  · exact c51
  · exact c52
  · exact c53
  · exact c54
  · exact c55
  · exact c56
  · exact c57
  · exact c58
  · exact c59
  · exact c60
  · exact c61
  · exact c62
  · exact c63
  · exact c64
  · exact c65
  · exact c66
  · exact c67
  · exact c68
  · exact c69
  · exact c70
  · exact c71
  · exact c72
  · exact c73
  · exact c74
  · exact c75
  · exact c76
  · exact c77
  · exact c78
  · exact c79
  · exact c80
  · exact c81
  · exact c82
  · exact c83
  · exact c84
  · exact c85
  · exact c86
  · exact c87
  · exact c88
  · exact c89
  · exact c90
  · exact c91
  · exact c92
  · exact c93
  · exact c94
  · exact c95
  · exact c96
  · exact c97
  · exact c98
  · exact c99
  · exact c100
  · exact c101
  · exact c102
  · exact c103
  · exact c104
  · exact c105
  · exact c106
  · exact c107
  · exact c108
  · exact c109
  · exact c110
  · exact c111
  · exact c112
  · exact c113
  · exact c114
  · exact c115
  · exact c116
  · exact c117
  · exact c118
  · exact c119
  · exact c120
  · exact c121
  · exact c122
  · exact c123
  · exact c124
  · exact c125
  · exact c126
  · exact c127
  · exact c128
  · exact c129
  · exact c130
  · exact c131
  · exact c132
  · exact c133
  · exact c134
  · exact c135
  · exact c136
  · exact c137
  · exact c138
  · exact c139
  · exact c140
  · exact c141
  · exact c142
  · exact c143
  · exact c144
  · exact c145
  · exact c146
  · exact c147
  · exact c148
  · exact c149
  · exact c150
  · exact c151
def sectionAddresses : List (ℕ × ℕ) := sections.map (fun s => (s.offset,s.stride))
def helperForms : List ThreeHeightSixGateCertificates.Form := helpers
private theorem helper_values {f : Form} (known : f ∈ helpers) (t : ℕ) :
    0<value f t ∧ value f t%9=1 := by
  have all : helpers.all (fun f => decide (0<f.constant ∧ f.constant%9=1 ∧ f.slope%9=0))=true := by decide +kernel
  obtain ⟨positive,residue,flat⟩ := of_decide_eq_true (List.all_eq_true.mp all f known)
  constructor
  · exact positive.trans_le (Nat.le_add_right _ _)
  · simp [value,Nat.add_mod,Nat.mul_mod,residue,flat]
private theorem section_sound {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (s : Section) (known : s ∈ sections) (z : ℕ)
    (paid : ∀ f ∈ helpers,P (value f (s.offset+s.stride*z)) ↔ P (9*value f (s.offset+s.stride*z)-1)) :
    P (value caller (s.offset+s.stride*z)) ↔ P (9*value caller (s.offset+s.stride*z)-1) := by
  have ok := all_good known
  have result := AffineHelperChain.Chain.sound inv ok.1 z (by
    intro h member
    change h ∈ s.hops.map (liftedHop s) at member
    obtain ⟨base,mem,rfl⟩ := List.mem_map.mp member
    have allowed : base.form ∈ helpers := of_decide_eq_true (List.all_eq_true.mp ok.2 base mem)
    change P (value (lift base.form s.offset s.stride) z) ↔
      P (9*value (lift base.form s.offset s.stride) z-1)
    rw [lift_value]
    exact paid base.form allowed)
  change P (value (lift caller s.offset s.stride) z) ↔
    P (9*value (lift caller s.offset s.stride) z-1) at result
  simpa only [lift_value] using result
theorem ordinary_paid {P : ℕ → Prop} (inv : ∀ n,P n ↔ P (shortcutStep n))
    (t : ℕ) (onSection : ∃ a n z : ℕ,(a,n) ∈ sectionAddresses ∧ t=a+n*z)
    (paid : ∀ f ∈ helperForms,
      P (ThreeHeightSixGateCertificates.value f t) ↔
      P (9*ThreeHeightSixGateCertificates.value f t-1)) :
    P (15094657271955115745348050+16320498564797493858533376*t) ↔ P (9*(15094657271955115745348050+16320498564797493858533376*t)-1) := by
  obtain ⟨a,n,z,member,rfl⟩ := onSection
  have mem : (a,n) ∈ sections.map (fun s => (s.offset,s.stride)) := by
    exact member
  obtain ⟨s,hs,address⟩ := List.mem_map.mp mem
  have ha : s.offset=a := congrArg Prod.fst address
  have hn : s.stride=n := congrArg Prod.snd address
  subst a
  subst n
  exact section_sound inv s hs z paid
#print axioms ordinary_paid
theorem priced_paid {W : ℕ → ℕ} {P : ℕ → Prop}
    (inv : ∀ n,P n ↔ P (shortcutStep n)) (t : ℕ) (onSection : ∃ a n z : ℕ,(a,n) ∈ sectionAddresses ∧ t=a+n*z)
    (prices : ∀ f ∈ helperForms,
      W (ThreeHeightSixGateCertificates.value f t)<W (15094657271955115745348050+16320498564797493858533376*t))
    (below : TriplingAgreementBelowWith W P (15094657271955115745348050+16320498564797493858533376*t)) :
    P (15094657271955115745348050+16320498564797493858533376*t) ↔ P (9*(15094657271955115745348050+16320498564797493858533376*t)-1) := by
  apply ordinary_paid inv t onSection
  intro f known
  obtain ⟨positive,unit⟩ := helper_values known t
  exact below _ positive unit (prices f known)
#print axioms priced_paid
end CollatzConjecture.Row314Bridge65PositiveTable
