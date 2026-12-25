set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1646.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1646, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1646 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1646.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1646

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










/-- Cell 0 at j = 1646: u = 0 + 1646*2 = 3292, B = 1896274, arrivals 132/132. -/
theorem cell0_arrivals :
    iter 132 1896274 = 1 ∧ iter 132 17066465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1896274 ↔ P 17066465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 202727. -/
theorem cell0_meet : iter 27 1896274 = iter 27 17066465 := by
  decide +kernel
/-- Cell 1 at j = 1646: u = 1 + 1646*4 = 6585, B = 3793042, arrivals 114/114. -/
theorem cell1_arrivals :
    iter 114 3793042 = 1 ∧ iter 114 34137377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3793042 ↔ P 34137377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 182. -/
theorem cell1_meet : iter 54 3793042 = iter 54 34137377 := by
  decide +kernel
/-- Cell 2 at j = 1646: u = 7 + 1646*8 = 13175, B = 7588882, arrivals 77/142. -/
theorem cell2_arrivals :
    iter 77 7588882 = 1 ∧ iter 142 68299937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7588882 ↔ P 68299937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7588882 ≠ iter k 68299937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1646: u = 11 + 1646*16 = 26347, B = 15175954, arrivals 105/143. -/
theorem cell3_arrivals :
    iter 105 15175954 = 1 ∧ iter 143 136583585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15175954 ↔ P 136583585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 142, value 2. -/
theorem cell3_meet : iter 142 15175954 = iter 142 136583585 := by
  decide +kernel
/-- Cell 4 at j = 1646: u = 19 + 1646*32 = 52691, B = 30350098, arrivals 74/90. -/
theorem cell4_arrivals :
    iter 74 30350098 = 1 ∧ iter 90 273150881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30350098 ↔ P 273150881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 89, value 2. -/
theorem cell4_meet : iter 89 30350098 = iter 89 273150881 := by
  decide +kernel
/-- Cell 5 at j = 1646: u = 3 + 1646*64 = 105347, B = 60679954, arrivals 99/183. -/
theorem cell5_arrivals :
    iter 99 60679954 = 1 ∧ iter 183 546119585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60679954 ↔ P 546119585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 182, value 2. -/
theorem cell5_meet : iter 182 60679954 = iter 182 546119585 := by
  decide +kernel
/-- Cell 6 at j = 1646: u = 99 + 1646*128 = 210787, B = 121413394, arrivals 146/146. -/
theorem cell6_arrivals :
    iter 146 121413394 = 1 ∧ iter 146 1092720545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121413394 ↔ P 1092720545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 1949204. -/
theorem cell6_meet : iter 44 121413394 = iter 44 1092720545 := by
  decide +kernel
/-- Cell 7 at j = 1646: u = 35 + 1646*256 = 421411, B = 242732818, arrivals 120/139. -/
theorem cell7_arrivals :
    iter 120 242732818 = 1 ∧ iter 139 2184595361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242732818 ↔ P 2184595361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 242732818 ≠ iter k 2184595361 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1646: u = 419 + 1646*512 = 843171, B = 485666578, arrivals 94/94. -/
theorem cell8_arrivals :
    iter 94 485666578 = 1 ∧ iter 94 4370999201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485666578 ↔ P 4370999201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 54699185. -/
theorem cell8_meet : iter 19 485666578 = iter 19 4370999201 := by
  decide +kernel
/-- Cell 9 at j = 1646: u = 675 + 1646*1024 = 1686179, B = 971239186, arrivals 95/79. -/
theorem cell9_arrivals :
    iter 95 971239186 = 1 ∧ iter 79 8741152673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 971239186 ↔ P 8741152673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 94, value 2. -/
theorem cell9_meet : iter 94 971239186 = iter 94 8741152673 := by
  decide +kernel
/-- Cell 10 at j = 1646: u = 163 + 1646*2048 = 3371171, B = 1941794578, arrivals 169/104. -/
theorem cell10_arrivals :
    iter 169 1941794578 = 1 ∧ iter 104 17476151201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1941794578 ↔ P 17476151201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1941794578 ≠ iter k 17476151201 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1646: u = 1187 + 1646*4096 = 6743203, B = 3884085010, arrivals 81/116. -/
theorem cell11_arrivals :
    iter 81 3884085010 = 1 ∧ iter 116 34956765089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3884085010 ↔ P 34956765089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3884085010 ≠ iter k 34956765089 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1646: u = 7331 + 1646*8192 = 13491363, B = 7771025170, arrivals 182/182. -/
theorem cell12_arrivals :
    iter 182 7771025170 = 1 ∧ iter 182 69939226529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7771025170 ↔ P 69939226529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 102, value 802082. -/
theorem cell12_meet : iter 102 7771025170 = iter 102 69939226529 := by
  decide +kernel
/-- Cell 13 at j = 1646: u = 3235 + 1646*16384 = 26971299, B = 15535468306, arrivals 107/191. -/
theorem cell13_arrivals :
    iter 107 15535468306 = 1 ∧ iter 191 139819214753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15535468306 ↔ P 139819214753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 190, value 2. -/
theorem cell13_meet : iter 190 15535468306 = iter 190 139819214753 := by
  decide +kernel
/-- Cell 14 at j = 1646: u = 11427 + 1646*32768 = 53947555, B = 31073791762, arrivals 116/119. -/
theorem cell14_arrivals :
    iter 116 31073791762 = 1 ∧ iter 119 279664125857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31073791762 ↔ P 279664125857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31073791762 ≠ iter k 279664125857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1646: u = 27811 + 1646*131072 = 215772323, B = 124284858130, arrivals 259/186. -/
theorem cell16_arrivals :
    iter 259 124284858130 = 1 ∧ iter 186 1118563723169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124284858130 ↔ P 1118563723169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 124284858130 ≠ iter k 1118563723169 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1646: u = 224419 + 1646*262144 = 431713443, B = 248666943250, arrivals 157/157. -/
theorem cell17_arrivals :
    iter 157 248666943250 = 1 ∧ iter 157 2238002489249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248666943250 ↔ P 2238002489249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 115, value 3134. -/
theorem cell17_meet : iter 115 248666943250 = iter 115 2238002489249 := by
  decide +kernel
/-- Cell 18 at j = 1646: u = 93347 + 1646*524288 = 863071395, B = 497129123602, arrivals 172/172. -/
theorem cell18_arrivals :
    iter 172 497129123602 = 1 ∧ iter 172 4474162112417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497129123602 ↔ P 4474162112417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 96, value 55613. -/
theorem cell18_meet : iter 96 497129123602 = iter 96 4474162112417 := by
  decide +kernel
/-- Cell 28 at j = 1646: u = 409824419 + 1646*452984832 = 746022857891, B = 429709166145298, arrivals 177/228. -/
theorem cell28_arrivals :
    iter 177 429709166145298 = 1 ∧ iter 228 3867382495307681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 429709166145298 ↔ P 3867382495307681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 429709166145298 ≠ iter k 3867382495307681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 1646: [2, 7, 10, 11, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7588882 ≠ iter k 68299937 ∧
    iter k 242732818 ≠ iter k 2184595361 ∧
    iter k 1941794578 ≠ iter k 17476151201 ∧
    iter k 3884085010 ≠ iter k 34956765089 ∧
    iter k 31073791762 ≠ iter k 279664125857 ∧
    iter k 124284858130 ≠ iter k 1118563723169 ∧
    iter k 429709166145298 ≠ iter k 3867382495307681 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1646
