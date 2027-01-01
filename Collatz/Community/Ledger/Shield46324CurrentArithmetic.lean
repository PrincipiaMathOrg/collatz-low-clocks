/- Standalone arithmetic for Shield46324CurrentBridge subclasses. No imports. -/
namespace Shield46324CurrentArithmetic
def c (t : Nat) : Nat := 5332114 + 10616832*t
def B (t : Nat) : Nat := 9479314 + 18874368*t
theorem c_lt_B (t : Nat) : c t < B t := by unfold c B; omega
theorem c_mod (t : Nat) : c t % 576 = 82 := by unfold c; omega
theorem shield_729_54_0_form (v : Nat) : c (1968516+4194304*v) = 20899408993426+44530220924928*v := by unfold c; omega
theorem shield_729_54_1_form (v : Nat) : c (4000132+4194304*v) = 42468734753938+44530220924928*v := by unfold c; omega
theorem shield_729_54_2_form (v : Nat) : c (2656644+4194304*v) = 28205148363922+44530220924928*v := by unfold c; omega
theorem shield_729_54_3_form (v : Nat) : c (14879108+16777216*v) = 157968995277970+178120883699712*v := by unfold c; omega
theorem shield_729_54_4_form (v : Nat) : c (16353668+33554432*v) = 173624151071890+356241767399424*v := by unfold c; omega
theorem shield_729_54_5_form (v : Nat) : c (20253060+33554432*v) = 215023340838034+356241767399424*v := by unfold c; omega
theorem shield_6561_2191_0_form (v : Nat) : c (17416223+50331648*v) = 184905118997650+534362651099136*v := by unfold c; omega
theorem shield_6561_2191_1_form (v : Nat) : c (23658527+50331648*v) = 251178611858578+534362651099136*v := by unfold c; omega
theorem shield_6561_2191_2_form (v : Nat) : c (24444959+50331648*v) = 259528028282002+534362651099136*v := by unfold c; omega
theorem shield_6561_1462_0_form (v : Nat) : c (229727391+254803968*v) = 2438977121377426+2705210921189376*v := by unfold c; omega
theorem shield_6561_1462_1_form (v : Nat) : c (6525087+254803968*v) = 69275757796498+2705210921189376*v := by unfold c; omega
theorem shield_6561_1462_2_form (v : Nat) : c (10506399+254803968*v) = 111544678440082+2705210921189376*v := by unfold c; omega
theorem shield_6561_3721_0_form (v : Nat) : c (10093576+16777216*v) = 107161806003346+178120883699712*v := by unfold c; omega
theorem shield_6561_3721_1_form (v : Nat) : c (1033224+16777216*v) = 10969570958482+178120883699712*v := by unfold c; omega
theorem shield_6561_2286_0_form (v : Nat) : c (9121860+16777216*v) = 96845260479634+178120883699712*v := by unfold c; omega
theorem shield_6561_2286_1_form (v : Nat) : c (15544388+67108864*v) = 165032161270930+712483534798848*v := by unfold c; omega
theorem shield_6561_2286_2_form (v : Nat) : c (131936324+134217728*v) = 1400745791937682+1424967069597696*v := by unfold c; omega
theorem shield_59049_12651_0_form (v : Nat) : c (182824+1048576*v) = 1941017025682+11132555231232*v := by unfold c; omega
theorem shield_59049_12651_1_form (v : Nat) : c (3426856+4194304*v) = 36382359772306+44530220924928*v := by unfold c; omega
theorem shield_59049_12651_2_form (v : Nat) : c (25479720+33554432*v) = 270513911979154+356241767399424*v := by unfold c; omega
theorem shield_59049_12651_3_form (v : Nat) : c (23874088+33554432*v) = 253467186781330+356241767399424*v := by unfold c; omega
theorem shield_243_212_0_form (v : Nat) : c (1115+9216*v) = 11843099794+97844723712*v := by unfold c; omega
theorem shield_243_212_1_form (v : Nat) : c (25307+147456*v) = 268685499538+1565515579392*v := by unfold c; omega
theorem shield_243_212_2_form (v : Nat) : c (136475+147456*v) = 1448937479314+1565515579392*v := by unfold c; omega
theorem shield_243_212_3_form (v : Nat) : c (105947+294912*v) = 1124826832018+3131031158784*v := by unfold c; omega
theorem shield_243_212_4_form (v : Nat) : c (38267+294912*v) = 406279642258+3131031158784*v := by unfold c; omega
theorem shield_243_212_5_form (v : Nat) : c (208763+294912*v) = 2216407030930+3131031158784*v := by unfold c; omega
theorem shield_2187_1950_0_form (v : Nat) : c (2592529+5971968*v) = 27524450180242+63403380965376*v := by unfold c; omega
theorem shield_2187_1950_1_form (v : Nat) : c (13230097+23887872*v) = 140461722524818+253613523861504*v := by unfold c; omega
theorem shield_2187_1950_2_form (v : Nat) : c (4832017+191102976*v) = 51300718042258+2028908190892032*v := by unfold c; omega
theorem shield_2187_1950_3_form (v : Nat) : c (146852881+191102976*v) = 1559112371625106+2028908190892032*v := by unfold c; omega
#print axioms c_lt_B
end Shield46324CurrentArithmetic
