set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3981.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3981, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3981 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3981.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3981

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










/-- Cell 0 at j = 3981: u = 0 + 3981*2 = 7962, B = 4586194, arrivals 92/127. -/
theorem cell0_arrivals :
    iter 92 4586194 = 1 ∧ iter 127 41275745 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4586194 ↔ P 41275745 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4586194 ≠ iter k 41275745 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3981: u = 1 + 3981*4 = 15925, B = 9172882, arrivals 74/212. -/
theorem cell1_arrivals :
    iter 74 9172882 = 1 ∧ iter 212 82555937 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9172882 ↔ P 82555937 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 211, value 2. -/
theorem cell1_meet : iter 211 9172882 = iter 211 82555937 := by
  decide +kernel
/-- Cell 2 at j = 3981: u = 7 + 3981*8 = 31855, B = 18348562, arrivals 59/59. -/
theorem cell2_arrivals :
    iter 59 18348562 = 1 ∧ iter 59 165137057 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18348562 ↔ P 165137057 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 39, value 38792. -/
theorem cell2_meet : iter 39 18348562 = iter 39 165137057 := by
  decide +kernel
/-- Cell 3 at j = 3981: u = 11 + 3981*16 = 63707, B = 36695314, arrivals 60/84. -/
theorem cell3_arrivals :
    iter 60 36695314 = 1 ∧ iter 84 330257825 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36695314 ↔ P 330257825 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 83, value 2. -/
theorem cell3_meet : iter 83 36695314 = iter 83 330257825 := by
  decide +kernel
/-- Cell 4 at j = 3981: u = 19 + 3981*32 = 127411, B = 73388818, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 73388818 = 1 ∧ iter 96 660499361 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73388818 ↔ P 660499361 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 43, value 87275. -/
theorem cell4_meet : iter 43 73388818 = iter 43 660499361 := by
  decide +kernel
/-- Cell 5 at j = 3981: u = 3 + 3981*64 = 254787, B = 146757394, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 146757394 = 1 ∧ iter 151 1320816545 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146757394 ↔ P 1320816545 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 68, value 24878. -/
theorem cell5_meet : iter 68 146757394 = iter 68 1320816545 := by
  decide +kernel
/-- Cell 6 at j = 3981: u = 99 + 3981*128 = 509667, B = 293568274, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 293568274 = 1 ∧ iter 87 2642114465 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293568274 ↔ P 2642114465 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 37, value 2482580. -/
theorem cell6_meet : iter 37 293568274 = iter 37 2642114465 := by
  decide +kernel
/-- Cell 7 at j = 3981: u = 35 + 3981*256 = 1019171, B = 587042578, arrivals 134/153. -/
theorem cell7_arrivals :
    iter 134 587042578 = 1 ∧ iter 153 5283383201 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 587042578 ↔ P 5283383201 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 587042578 ≠ iter k 5283383201 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3981: u = 419 + 3981*512 = 2038691, B = 1174286098, arrivals 162/162. -/
theorem cell8_arrivals :
    iter 162 1174286098 = 1 ∧ iter 162 10568574881 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1174286098 ↔ P 10568574881 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 139, value 344. -/
theorem cell8_meet : iter 139 1174286098 = iter 139 10568574881 := by
  decide +kernel
/-- Cell 9 at j = 3981: u = 675 + 3981*1024 = 4077219, B = 2348478226, arrivals 90/212. -/
theorem cell9_arrivals :
    iter 90 2348478226 = 1 ∧ iter 212 21136304033 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2348478226 ↔ P 21136304033 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 211, value 2. -/
theorem cell9_meet : iter 211 2348478226 = iter 211 21136304033 := by
  decide +kernel
/-- Cell 10 at j = 3981: u = 163 + 3981*2048 = 8153251, B = 4696272658, arrivals 137/137. -/
theorem cell10_arrivals :
    iter 137 4696272658 = 1 ∧ iter 137 42266453921 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4696272658 ↔ P 42266453921 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 45, value 155135. -/
theorem cell10_meet : iter 45 4696272658 = iter 45 42266453921 := by
  decide +kernel
/-- Cell 11 at j = 3981: u = 1187 + 3981*4096 = 16307363, B = 9393041170, arrivals 203/363. -/
theorem cell11_arrivals :
    iter 203 9393041170 = 1 ∧ iter 363 84537370529 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9393041170 ↔ P 84537370529 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 362, value 2. -/
theorem cell11_meet : iter 362 9393041170 = iter 362 84537370529 := by
  decide +kernel
/-- Cell 12 at j = 3981: u = 7331 + 3981*8192 = 32619683, B = 18788937490, arrivals 104/166. -/
theorem cell12_arrivals :
    iter 104 18788937490 = 1 ∧ iter 166 169100437409 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18788937490 ↔ P 169100437409 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 165, value 2. -/
theorem cell12_meet : iter 165 18788937490 = iter 165 169100437409 := by
  decide +kernel
/-- Cell 13 at j = 3981: u = 3235 + 3981*16384 = 65227939, B = 37571292946, arrivals 105/105. -/
theorem cell13_arrivals :
    iter 105 37571292946 = 1 ∧ iter 105 338141636513 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37571292946 ↔ P 338141636513 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 81, value 2333. -/
theorem cell13_meet : iter 81 37571292946 = iter 81 338141636513 := by
  decide +kernel
/-- Cell 14 at j = 3981: u = 11427 + 3981*32768 = 130460835, B = 75145441042, arrivals 141/141. -/
theorem cell14_arrivals :
    iter 141 75145441042 = 1 ∧ iter 141 676308969377 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75145441042 ↔ P 676308969377 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 78, value 27205436. -/
theorem cell14_meet : iter 78 75145441042 = iter 78 676308969377 := by
  decide +kernel
/-- Cell 16 at j = 3981: u = 27811 + 3981*131072 = 521825443, B = 300571455250, arrivals 208/143. -/
theorem cell16_arrivals :
    iter 208 300571455250 = 1 ∧ iter 143 2705143097249 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300571455250 ↔ P 2705143097249 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 300571455250 ≠ iter k 2705143097249 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3981: u = 224419 + 3981*262144 = 1043819683, B = 601240137490, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 601240137490 = 1 ∧ iter 182 5411161237409 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 601240137490 ↔ P 5411161237409 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 76, value 1194356. -/
theorem cell17_meet : iter 76 601240137490 = iter 76 5411161237409 := by
  decide +kernel
/-- Cell 18 at j = 3981: u = 93347 + 3981*524288 = 2087283875, B = 1202275512082, arrivals 172/210. -/
theorem cell18_arrivals :
    iter 172 1202275512082 = 1 ∧ iter 210 10820479608737 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1202275512082 ↔ P 10820479608737 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 209, value 2. -/
theorem cell18_meet : iter 209 1202275512082 = iter 209 10820479608737 := by
  decide +kernel
/-- Cell 28 at j = 3981: u = 409824419 + 3981*452984832 = 1803742440611, B = 1038955645792018, arrivals 215/234. -/
theorem cell28_arrivals :
    iter 215 1038955645792018 = 1 ∧ iter 234 9350600812128161 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038955645792018 ↔ P 9350600812128161 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1038955645792018 ≠ iter k 9350600812128161 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3981: [0, 7, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4586194 ≠ iter k 41275745 ∧
    iter k 587042578 ≠ iter k 5283383201 ∧
    iter k 300571455250 ≠ iter k 2705143097249 ∧
    iter k 1038955645792018 ≠ iter k 9350600812128161 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3981
