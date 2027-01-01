set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3986.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3986, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3986 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3986.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3986

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 3986: u = 0 + 3986*2 = 7972, B = 4591954, arrivals 146/146. -/
theorem cell0_arrivals :
    iter 146 4591954 = 1 ∧ iter 146 41327585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4591954 ↔ P 41327585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 69, value 31529. -/
theorem cell0_meet : iter 69 4591954 = iter 69 41327585 := by
  decide +kernel
/-- Cell 1 at j = 3986: u = 1 + 3986*4 = 15945, B = 9184402, arrivals 120/128. -/
theorem cell1_arrivals :
    iter 120 9184402 = 1 ∧ iter 128 82659617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9184402 ↔ P 82659617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 9184402 = iter 127 82659617 := by
  decide +kernel
/-- Cell 2 at j = 3986: u = 7 + 3986*8 = 31895, B = 18371602, arrivals 121/156. -/
theorem cell2_arrivals :
    iter 121 18371602 = 1 ∧ iter 156 165344417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18371602 ↔ P 165344417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18371602 ≠ iter k 165344417 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3986: u = 11 + 3986*16 = 63787, B = 36741394, arrivals 111/84. -/
theorem cell3_arrivals :
    iter 111 36741394 = 1 ∧ iter 84 330672545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36741394 ↔ P 330672545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36741394 ≠ iter k 330672545 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3986: u = 19 + 3986*32 = 127571, B = 73480978, arrivals 112/123. -/
theorem cell4_arrivals :
    iter 112 73480978 = 1 ∧ iter 123 661328801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73480978 ↔ P 661328801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73480978 ≠ iter k 661328801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3986: u = 3 + 3986*64 = 255107, B = 146941714, arrivals 151/189. -/
theorem cell5_arrivals :
    iter 151 146941714 = 1 ∧ iter 189 1322475425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146941714 ↔ P 1322475425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 146941714 = iter 188 1322475425 := by
  decide +kernel
/-- Cell 6 at j = 3986: u = 99 + 3986*128 = 510307, B = 293936914, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 293936914 = 1 ∧ iter 114 2645432225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293936914 ↔ P 2645432225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 36, value 4971395. -/
theorem cell6_meet : iter 36 293936914 = iter 36 2645432225 := by
  decide +kernel
/-- Cell 7 at j = 3986: u = 35 + 3986*256 = 1020451, B = 587779858, arrivals 153/64. -/
theorem cell7_arrivals :
    iter 153 587779858 = 1 ∧ iter 64 5290018721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587779858 ↔ P 5290018721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 587779858 ≠ iter k 5290018721 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3986: u = 419 + 3986*512 = 2041251, B = 1175760658, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 1175760658 = 1 ∧ iter 116 10581845921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1175760658 ↔ P 10581845921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 198633647. -/
theorem cell8_meet : iter 20 1175760658 = iter 20 10581845921 := by
  decide +kernel
/-- Cell 9 at j = 3986: u = 675 + 3986*1024 = 4082339, B = 2351427346, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 2351427346 = 1 ∧ iter 155 21162846113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2351427346 ↔ P 21162846113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 74484641. -/
theorem cell9_meet : iter 24 2351427346 = iter 24 21162846113 := by
  decide +kernel
/-- Cell 10 at j = 3986: u = 163 + 3986*2048 = 8163491, B = 4702170898, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 4702170898 = 1 ∧ iter 156 42319538081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4702170898 ↔ P 42319538081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 79, value 31529. -/
theorem cell10_meet : iter 79 4702170898 = iter 79 42319538081 := by
  decide +kernel
/-- Cell 11 at j = 3986: u = 1187 + 3986*4096 = 16327843, B = 9404837650, arrivals 138/222. -/
theorem cell11_arrivals :
    iter 138 9404837650 = 1 ∧ iter 222 84643538849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9404837650 ↔ P 84643538849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 221, value 2. -/
theorem cell11_meet : iter 221 9404837650 = iter 221 84643538849 := by
  decide +kernel
/-- Cell 12 at j = 3986: u = 7331 + 3986*8192 = 32660643, B = 18812530450, arrivals 166/166. -/
theorem cell12_arrivals :
    iter 166 18812530450 = 1 ∧ iter 166 169312774049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18812530450 ↔ P 169312774049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 103, value 323615. -/
theorem cell12_meet : iter 103 18812530450 = iter 103 169312774049 := by
  decide +kernel
/-- Cell 13 at j = 3986: u = 3235 + 3986*16384 = 65309859, B = 37618478866, arrivals 159/159. -/
theorem cell13_arrivals :
    iter 159 37618478866 = 1 ∧ iter 159 338566309793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37618478866 ↔ P 338566309793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 119296172. -/
theorem cell13_meet : iter 40 37618478866 = iter 40 338566309793 := by
  decide +kernel
/-- Cell 14 at j = 3986: u = 11427 + 3986*32768 = 130624675, B = 75239812882, arrivals 141/168. -/
theorem cell14_arrivals :
    iter 141 75239812882 = 1 ∧ iter 168 677158315937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75239812882 ↔ P 677158315937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75239812882 ≠ iter k 677158315937 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3986: u = 27811 + 3986*131072 = 522480803, B = 300948942610, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 300948942610 = 1 ∧ iter 143 2708540483489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300948942610 ↔ P 2708540483489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 335143289. -/
theorem cell16_meet : iter 32 300948942610 = iter 32 2708540483489 := by
  decide +kernel
/-- Cell 17 at j = 3986: u = 224419 + 3986*262144 = 1045130403, B = 601995112210, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 601995112210 = 1 ∧ iter 182 5417956009889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601995112210 ↔ P 5417956009889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 73, value 1062983. -/
theorem cell17_meet : iter 73 601995112210 = iter 73 5417956009889 := by
  decide +kernel
/-- Cell 18 at j = 3986: u = 93347 + 3986*524288 = 2089905315, B = 1203785461522, arrivals 145/202. -/
theorem cell18_arrivals :
    iter 145 1203785461522 = 1 ∧ iter 202 10834069153697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1203785461522 ↔ P 10834069153697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1203785461522 ≠ iter k 10834069153697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3986: u = 409824419 + 3986*452984832 = 1806007364771, B = 1040260242108178, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 1040260242108178 = 1 ∧ iter 177 9362342178973601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1040260242108178 ↔ P 9362342178973601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 408190097. -/
theorem cell28_meet : iter 72 1040260242108178 = iter 72 9362342178973601 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3986: [2, 3, 4, 7, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18371602 ≠ iter k 165344417 ∧
    iter k 36741394 ≠ iter k 330672545 ∧
    iter k 73480978 ≠ iter k 661328801 ∧
    iter k 587779858 ≠ iter k 5290018721 ∧
    iter k 75239812882 ≠ iter k 677158315937 ∧
    iter k 1203785461522 ≠ iter k 10834069153697 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3986
