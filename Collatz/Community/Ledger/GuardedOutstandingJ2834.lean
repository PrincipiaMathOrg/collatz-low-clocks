set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2834.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2834, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2834 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2834.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2834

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










/-- Cell 0 at j = 2834: u = 0 + 2834*2 = 5668, B = 3264850, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 3264850 = 1 ∧ iter 117 29383649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3264850 ↔ P 29383649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 38. -/
theorem cell0_meet : iter 102 3264850 = iter 102 29383649 := by
  decide +kernel
/-- Cell 1 at j = 2834: u = 1 + 2834*4 = 11337, B = 6530194, arrivals 118/137. -/
theorem cell1_arrivals :
    iter 118 6530194 = 1 ∧ iter 137 58771745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6530194 ↔ P 58771745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6530194 ≠ iter k 58771745 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2834: u = 7 + 2834*8 = 22679, B = 13063186, arrivals 49/146. -/
theorem cell2_arrivals :
    iter 49 13063186 = 1 ∧ iter 146 117568673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13063186 ↔ P 117568673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13063186 ≠ iter k 117568673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2834: u = 11 + 2834*16 = 45355, B = 26124562, arrivals 158/158. -/
theorem cell3_arrivals :
    iter 158 26124562 = 1 ∧ iter 158 235121057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26124562 ↔ P 235121057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 235919. -/
theorem cell3_meet : iter 48 26124562 = iter 48 235121057 := by
  decide +kernel
/-- Cell 4 at j = 2834: u = 19 + 2834*32 = 90707, B = 52247314, arrivals 75/124. -/
theorem cell4_arrivals :
    iter 75 52247314 = 1 ∧ iter 124 470225825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52247314 ↔ P 470225825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52247314 ≠ iter k 470225825 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2834: u = 3 + 2834*64 = 181379, B = 104474386, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 104474386 = 1 ∧ iter 122 940269473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104474386 ↔ P 940269473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 38. -/
theorem cell5_meet : iter 107 104474386 = iter 107 940269473 := by
  decide +kernel
/-- Cell 6 at j = 2834: u = 99 + 2834*128 = 362851, B = 209002258, arrivals 85/85. -/
theorem cell6_arrivals :
    iter 85 209002258 = 1 ∧ iter 85 1881020321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209002258 ↔ P 1881020321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 47, value 139808. -/
theorem cell6_meet : iter 47 209002258 = iter 47 1881020321 := by
  decide +kernel
/-- Cell 7 at j = 2834: u = 35 + 2834*256 = 725539, B = 417910546, arrivals 189/143. -/
theorem cell7_arrivals :
    iter 189 417910546 = 1 ∧ iter 143 3761194913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417910546 ↔ P 3761194913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 188, value 2. -/
theorem cell7_meet : iter 188 417910546 = iter 188 3761194913 := by
  decide +kernel
/-- Cell 8 at j = 2834: u = 419 + 2834*512 = 1451427, B = 836022034, arrivals 190/190. -/
theorem cell8_arrivals :
    iter 190 836022034 = 1 ∧ iter 190 7524198305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 836022034 ↔ P 7524198305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 141238019. -/
theorem cell8_meet : iter 20 836022034 = iter 20 7524198305 := by
  decide +kernel
/-- Cell 9 at j = 2834: u = 675 + 2834*1024 = 2902691, B = 1671950098, arrivals 126/145. -/
theorem cell9_arrivals :
    iter 126 1671950098 = 1 ∧ iter 145 15047550881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1671950098 ↔ P 15047550881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1671950098 ≠ iter k 15047550881 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2834: u = 163 + 2834*2048 = 5804195, B = 3343216402, arrivals 192/154. -/
theorem cell10_arrivals :
    iter 192 3343216402 = 1 ∧ iter 154 30088947617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3343216402 ↔ P 30088947617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 3343216402 = iter 191 30088947617 := by
  decide +kernel
/-- Cell 11 at j = 2834: u = 1187 + 2834*4096 = 11609251, B = 6686928658, arrivals 166/166. -/
theorem cell11_arrivals :
    iter 166 6686928658 = 1 ∧ iter 166 60182357921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6686928658 ↔ P 60182357921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 73, value 25823105. -/
theorem cell11_meet : iter 73 6686928658 = iter 73 60182357921 := by
  decide +kernel
/-- Cell 12 at j = 2834: u = 7331 + 2834*8192 = 23223459, B = 13376712466, arrivals 148/224. -/
theorem cell12_arrivals :
    iter 148 13376712466 = 1 ∧ iter 224 120390412193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13376712466 ↔ P 120390412193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 223, value 2. -/
theorem cell12_meet : iter 223 13376712466 = iter 223 120390412193 := by
  decide +kernel
/-- Cell 13 at j = 2834: u = 3235 + 2834*16384 = 46435491, B = 26746842898, arrivals 130/130. -/
theorem cell13_arrivals :
    iter 130 26746842898 = 1 ∧ iter 130 240721586081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26746842898 ↔ P 240721586081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 56546606. -/
theorem cell13_meet : iter 39 26746842898 = iter 39 240721586081 := by
  decide +kernel
/-- Cell 14 at j = 2834: u = 11427 + 2834*32768 = 92875939, B = 53496540946, arrivals 207/96. -/
theorem cell14_arrivals :
    iter 207 53496540946 = 1 ∧ iter 96 481468868513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53496540946 ↔ P 481468868513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53496540946 ≠ iter k 481468868513 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2834: u = 27811 + 2834*131072 = 371485859, B = 213975854866, arrivals 198/98. -/
theorem cell16_arrivals :
    iter 198 213975854866 = 1 ∧ iter 98 1925782693793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213975854866 ↔ P 1925782693793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 213975854866 = iter 197 1925782693793 := by
  decide +kernel
/-- Cell 17 at j = 2834: u = 224419 + 2834*262144 = 743140515, B = 428048936722, arrivals 96/153. -/
theorem cell17_arrivals :
    iter 96 428048936722 = 1 ∧ iter 153 3852440430497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 428048936722 ↔ P 3852440430497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 428048936722 ≠ iter k 3852440430497 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2834: u = 93347 + 2834*524288 = 1485925539, B = 855893110546, arrivals 154/200. -/
theorem cell18_arrivals :
    iter 154 855893110546 = 1 ∧ iter 200 7703037994913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855893110546 ↔ P 7703037994913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 855893110546 = iter 199 7703037994913 := by
  decide +kernel
/-- Cell 28 at j = 2834: u = 409824419 + 2834*452984832 = 1284168838307, B = 739681250864914, arrivals 254/254. -/
theorem cell28_arrivals :
    iter 254 739681250864914 = 1 ∧ iter 254 6657131257784225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 739681250864914 ↔ P 6657131257784225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 86877259769. -/
theorem cell28_meet : iter 40 739681250864914 = iter 40 6657131257784225 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2834: [1, 2, 4, 9, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6530194 ≠ iter k 58771745 ∧
    iter k 13063186 ≠ iter k 117568673 ∧
    iter k 52247314 ≠ iter k 470225825 ∧
    iter k 1671950098 ≠ iter k 15047550881 ∧
    iter k 53496540946 ≠ iter k 481468868513 ∧
    iter k 428048936722 ≠ iter k 3852440430497 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell9_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2834
