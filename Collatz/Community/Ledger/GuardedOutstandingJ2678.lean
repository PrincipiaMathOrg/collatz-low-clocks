set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2678.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2678, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2678 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2678.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2678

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










/-- Cell 0 at j = 2678: u = 0 + 2678*2 = 5356, B = 3085138, arrivals 128/212. -/
theorem cell0_arrivals :
    iter 128 3085138 = 1 ∧ iter 212 27766241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3085138 ↔ P 27766241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 211, value 2. -/
theorem cell0_meet : iter 211 3085138 = iter 211 27766241 := by
  decide +kernel
/-- Cell 1 at j = 2678: u = 1 + 2678*4 = 10713, B = 6170770, arrivals 56/56. -/
theorem cell1_arrivals :
    iter 56 6170770 = 1 ∧ iter 56 55536929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6170770 ↔ P 55536929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 463331. -/
theorem cell1_meet : iter 18 6170770 = iter 18 55536929 := by
  decide +kernel
/-- Cell 2 at j = 2678: u = 7 + 2678*8 = 21431, B = 12344338, arrivals 57/138. -/
theorem cell2_arrivals :
    iter 57 12344338 = 1 ∧ iter 138 111099041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12344338 ↔ P 111099041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12344338 ≠ iter k 111099041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2678: u = 11 + 2678*16 = 42859, B = 24686866, arrivals 123/196. -/
theorem cell3_arrivals :
    iter 123 24686866 = 1 ∧ iter 196 222181793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24686866 ↔ P 222181793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24686866 ≠ iter k 222181793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2678: u = 19 + 2678*32 = 85715, B = 49371922, arrivals 59/143. -/
theorem cell4_arrivals :
    iter 59 49371922 = 1 ∧ iter 143 444347297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49371922 ↔ P 444347297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 142, value 2. -/
theorem cell4_meet : iter 142 49371922 = iter 142 444347297 := by
  decide +kernel
/-- Cell 5 at j = 2678: u = 3 + 2678*64 = 171395, B = 98723602, arrivals 133/171. -/
theorem cell5_arrivals :
    iter 133 98723602 = 1 ∧ iter 171 888512417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98723602 ↔ P 888512417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 170, value 2. -/
theorem cell5_meet : iter 170 98723602 = iter 170 888512417 := by
  decide +kernel
/-- Cell 6 at j = 2678: u = 99 + 2678*128 = 342883, B = 197500690, arrivals 172/115. -/
theorem cell6_arrivals :
    iter 172 197500690 = 1 ∧ iter 115 1777506209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197500690 ↔ P 1777506209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 197500690 ≠ iter k 1777506209 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2678: u = 35 + 2678*256 = 685603, B = 394907410, arrivals 135/97. -/
theorem cell7_arrivals :
    iter 135 394907410 = 1 ∧ iter 97 3554166689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394907410 ↔ P 3554166689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 134, value 2. -/
theorem cell7_meet : iter 134 394907410 = iter 134 3554166689 := by
  decide +kernel
/-- Cell 8 at j = 2678: u = 419 + 2678*512 = 1371555, B = 790015762, arrivals 155/117. -/
theorem cell8_arrivals :
    iter 155 790015762 = 1 ∧ iter 117 7110141857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 790015762 ↔ P 7110141857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 154, value 2. -/
theorem cell8_meet : iter 154 790015762 = iter 154 7110141857 := by
  decide +kernel
/-- Cell 9 at j = 2678: u = 675 + 2678*1024 = 2742947, B = 1579937554, arrivals 175/175. -/
theorem cell9_arrivals :
    iter 175 1579937554 = 1 ∧ iter 175 14219437985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1579937554 ↔ P 14219437985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 100, value 299. -/
theorem cell9_meet : iter 100 1579937554 = iter 100 14219437985 := by
  decide +kernel
/-- Cell 10 at j = 2678: u = 163 + 2678*2048 = 5484707, B = 3159191314, arrivals 165/157. -/
theorem cell10_arrivals :
    iter 165 3159191314 = 1 ∧ iter 157 28432721825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3159191314 ↔ P 28432721825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 2. -/
theorem cell10_meet : iter 164 3159191314 = iter 164 28432721825 := by
  decide +kernel
/-- Cell 11 at j = 2678: u = 1187 + 2678*4096 = 10970275, B = 6318878482, arrivals 158/158. -/
theorem cell11_arrivals :
    iter 158 6318878482 = 1 ∧ iter 158 56869906337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6318878482 ↔ P 56869906337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 64, value 211583. -/
theorem cell11_meet : iter 64 6318878482 = iter 64 56869906337 := by
  decide +kernel
/-- Cell 12 at j = 2678: u = 7331 + 2678*8192 = 21945507, B = 12640612114, arrivals 148/135. -/
theorem cell12_arrivals :
    iter 148 12640612114 = 1 ∧ iter 135 113765509025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12640612114 ↔ P 113765509025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12640612114 ≠ iter k 113765509025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2678: u = 3235 + 2678*16384 = 43879587, B = 25274642194, arrivals 168/301. -/
theorem cell13_arrivals :
    iter 168 25274642194 = 1 ∧ iter 301 227471779745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25274642194 ↔ P 227471779745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25274642194 ≠ iter k 227471779745 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2678: u = 11427 + 2678*32768 = 87764131, B = 50552139538, arrivals 161/169. -/
theorem cell14_arrivals :
    iter 161 50552139538 = 1 ∧ iter 169 454969255841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50552139538 ↔ P 454969255841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 50552139538 = iter 168 454969255841 := by
  decide +kernel
/-- Cell 16 at j = 2678: u = 27811 + 2678*131072 = 351038627, B = 202198249234, arrivals 171/163. -/
theorem cell16_arrivals :
    iter 171 202198249234 = 1 ∧ iter 163 1819784243105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202198249234 ↔ P 1819784243105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 170, value 2. -/
theorem cell16_meet : iter 170 202198249234 = iter 170 1819784243105 := by
  decide +kernel
/-- Cell 17 at j = 2678: u = 224419 + 2678*262144 = 702246051, B = 404493725458, arrivals 126/172. -/
theorem cell17_arrivals :
    iter 126 404493725458 = 1 ∧ iter 172 3640443529121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 404493725458 ↔ P 3640443529121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 404493725458 = iter 171 3640443529121 := by
  decide +kernel
/-- Cell 18 at j = 2678: u = 93347 + 2678*524288 = 1404136611, B = 808782688018, arrivals 173/173. -/
theorem cell18_arrivals :
    iter 173 808782688018 = 1 ∧ iter 173 7279044192161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 808782688018 ↔ P 7279044192161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 123, value 261164. -/
theorem cell18_meet : iter 123 808782688018 = iter 123 7279044192161 := by
  decide +kernel
/-- Cell 28 at j = 2678: u = 409824419 + 2678*452984832 = 1213503204515, B = 698977845800722, arrivals 162/178. -/
theorem cell28_arrivals :
    iter 162 698977845800722 = 1 ∧ iter 178 6290800612206497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698977845800722 ↔ P 6290800612206497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 177, value 2. -/
theorem cell28_meet : iter 177 698977845800722 = iter 177 6290800612206497 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2678: [2, 3, 6, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12344338 ≠ iter k 111099041 ∧
    iter k 24686866 ≠ iter k 222181793 ∧
    iter k 197500690 ≠ iter k 1777506209 ∧
    iter k 12640612114 ≠ iter k 113765509025 ∧
    iter k 25274642194 ≠ iter k 227471779745 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2678
