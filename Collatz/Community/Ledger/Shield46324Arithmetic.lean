/- (46,324) Shield subcylinder arithmetic, n-57b6cb90c1. Standalone, no imports. -/
namespace Shield46324Arithmetic
def c (t : Nat) : Nat := 5332114 + 10616832*t
def B (t : Nat) : Nat := 9479314 + 18874368*t
theorem c_lt_B (t : Nat) : c t < B t := by unfold c B; omega
theorem c_residue (t : Nat) : c t % 576 = 82 ∧ c t % 9 = 1 ∧ c t % 147456 ≠ 65170 := by unfold c; omega
theorem B_residue (t : Nat) : B t % 576 = 82 := by unfold B; omega
theorem class_729_54 (u : Nat) : c (35204+32768*u) = 373760285842+347892350976*(0+1*u) ∧ c (35204+32768*u) < B (35204+32768*u) := ⟨by unfold c; omega, c_lt_B _⟩
theorem class_6561_2191 (u : Nat) : c (65567+49152*u) = 696119155858+521838526464*(0+1*u) ∧ c (65567+49152*u) < B (65567+49152*u) := ⟨by unfold c; omega, c_lt_B _⟩
theorem class_6561_1462 (u : Nat) : c (304287+248832*u) = 3230569290898+2641807540224*(0+1*u) ∧ c (304287+248832*u) < B (304287+248832*u) := ⟨by unfold c; omega, c_lt_B _⟩
theorem class_6561_3721 (u : Nat) : c (17416+16384*u) = 30289255570+19327352832*(8+9*u) ∧ c (17416+16384*u) < B (17416+16384*u) := ⟨by unfold c; omega, c_lt_B _⟩
theorem class_6561_2286 (u : Nat) : c (77892+131072*u) = 363115142290+154618822656*(3+9*u) ∧ c (77892+131072*u) < B (77892+131072*u) := ⟨by unfold c; omega, c_lt_B _⟩
theorem class_59049_12651 (u : Nat) : c (18984+32768*u) = 46936448146+38654705664*(4+9*u) ∧ c (18984+32768*u) < B (18984+32768*u) := ⟨by unfold c; omega, c_lt_B _⟩
theorem class_243_212 (u : Nat) : c (539+288*u) = 5727804562+3057647616*(0+1*u) ∧ c (539+288*u) < B (539+288*u) := ⟨by unfold c; omega, c_lt_B _⟩
theorem class_2187_1950 (u : Nat) : c (353041+186624*u) = 3748182318226+1981355655168*(0+1*u) ∧ c (353041+186624*u) < B (353041+186624*u) := ⟨by unfold c; omega, c_lt_B _⟩
#print axioms c_lt_B
#print axioms class_729_54
#print axioms class_6561_2191
#print axioms class_6561_1462
#print axioms class_6561_3721
#print axioms class_6561_2286
#print axioms class_59049_12651
#print axioms class_243_212
#print axioms class_2187_1950
end Shield46324Arithmetic
