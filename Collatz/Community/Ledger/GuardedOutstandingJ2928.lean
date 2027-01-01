set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2928.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2928, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2928 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2928.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2928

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










/-- Cell 0 at j = 2928: u = 0 + 2928*2 = 5856, B = 3373138, arrivals 90/79. -/
theorem cell0_arrivals :
    iter 90 3373138 = 1 ∧ iter 79 30358241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3373138 ↔ P 30358241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3373138 ≠ iter k 30358241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2928: u = 1 + 2928*4 = 11713, B = 6746770, arrivals 75/191. -/
theorem cell1_arrivals :
    iter 75 6746770 = 1 ∧ iter 191 60720929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6746770 ↔ P 60720929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 190, value 2. -/
theorem cell1_meet : iter 190 6746770 = iter 190 60720929 := by
  decide +kernel
/-- Cell 2 at j = 2928: u = 7 + 2928*8 = 23431, B = 13496338, arrivals 76/165. -/
theorem cell2_arrivals :
    iter 76 13496338 = 1 ∧ iter 165 121467041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13496338 ↔ P 121467041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 13496338 ≠ iter k 121467041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2928: u = 11 + 2928*16 = 46859, B = 26990866, arrivals 204/185. -/
theorem cell3_arrivals :
    iter 204 26990866 = 1 ∧ iter 185 242917793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26990866 ↔ P 242917793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 26990866 ≠ iter k 242917793 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2928: u = 19 + 2928*32 = 93715, B = 53979922, arrivals 78/167. -/
theorem cell4_arrivals :
    iter 78 53979922 = 1 ∧ iter 167 485819297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53979922 ↔ P 485819297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 53979922 ≠ iter k 485819297 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2928: u = 3 + 2928*64 = 187395, B = 107939602, arrivals 260/111. -/
theorem cell5_arrivals :
    iter 260 107939602 = 1 ∧ iter 111 971456417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107939602 ↔ P 971456417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 107939602 ≠ iter k 971456417 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2928: u = 99 + 2928*128 = 374883, B = 215932690, arrivals 112/80. -/
theorem cell6_arrivals :
    iter 112 215932690 = 1 ∧ iter 80 1943394209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215932690 ↔ P 1943394209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 111, value 2. -/
theorem cell6_meet : iter 111 215932690 = iter 111 1943394209 := by
  decide +kernel
/-- Cell 7 at j = 2928: u = 35 + 2928*256 = 749603, B = 431771410, arrivals 113/113. -/
theorem cell7_arrivals :
    iter 113 431771410 = 1 ∧ iter 113 3885942689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431771410 ↔ P 3885942689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 43225895. -/
theorem cell7_meet : iter 16 431771410 = iter 16 3885942689 := by
  decide +kernel
/-- Cell 8 at j = 2928: u = 419 + 2928*512 = 1499555, B = 863743762, arrivals 171/171. -/
theorem cell8_arrivals :
    iter 171 863743762 = 1 ∧ iter 171 7773693857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863743762 ↔ P 7773693857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 64853930. -/
theorem cell8_meet : iter 18 863743762 = iter 18 7773693857 := by
  decide +kernel
/-- Cell 9 at j = 2928: u = 675 + 2928*1024 = 2998947, B = 1727393554, arrivals 83/172. -/
theorem cell9_arrivals :
    iter 83 1727393554 = 1 ∧ iter 172 15546541985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1727393554 ↔ P 15546541985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1727393554 ≠ iter k 15546541985 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2928: u = 163 + 2928*2048 = 5996707, B = 3454103314, arrivals 116/192. -/
theorem cell10_arrivals :
    iter 116 3454103314 = 1 ∧ iter 192 31086929825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3454103314 ↔ P 31086929825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 3454103314 = iter 191 31086929825 := by
  decide +kernel
/-- Cell 11 at j = 2928: u = 1187 + 2928*4096 = 11994275, B = 6908702482, arrivals 155/231. -/
theorem cell11_arrivals :
    iter 155 6908702482 = 1 ∧ iter 231 62178322337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6908702482 ↔ P 62178322337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 230, value 2. -/
theorem cell11_meet : iter 230 6908702482 = iter 230 62178322337 := by
  decide +kernel
/-- Cell 12 at j = 2928: u = 7331 + 2928*8192 = 23993507, B = 13820260114, arrivals 86/278. -/
theorem cell12_arrivals :
    iter 86 13820260114 = 1 ∧ iter 278 124382341025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13820260114 ↔ P 124382341025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 277, value 2. -/
theorem cell12_meet : iter 277 13820260114 = iter 277 124382341025 := by
  decide +kernel
/-- Cell 13 at j = 2928: u = 3235 + 2928*16384 = 47975587, B = 27633938194, arrivals 195/157. -/
theorem cell13_arrivals :
    iter 195 27633938194 = 1 ∧ iter 157 248705443745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27633938194 ↔ P 248705443745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 194, value 2. -/
theorem cell13_meet : iter 194 27633938194 = iter 194 248705443745 := by
  decide +kernel
/-- Cell 14 at j = 2928: u = 11427 + 2928*32768 = 95956131, B = 55270731538, arrivals 196/172. -/
theorem cell14_arrivals :
    iter 196 55270731538 = 1 ∧ iter 172 497436583841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55270731538 ↔ P 497436583841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 55270731538 = iter 195 497436583841 := by
  decide +kernel
/-- Cell 16 at j = 2928: u = 27811 + 2928*131072 = 383806627, B = 221072617234, arrivals 198/263. -/
theorem cell16_arrivals :
    iter 198 221072617234 = 1 ∧ iter 263 1989653555105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221072617234 ↔ P 1989653555105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 221072617234 ≠ iter k 1989653555105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2928: u = 224419 + 2928*262144 = 767782051, B = 442242461458, arrivals 126/126. -/
theorem cell17_arrivals :
    iter 126 442242461458 = 1 ∧ iter 126 3980182153121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442242461458 ↔ P 3980182153121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 69, value 1388261. -/
theorem cell17_meet : iter 69 442242461458 = iter 69 3980182153121 := by
  decide +kernel
/-- Cell 18 at j = 2928: u = 93347 + 2928*524288 = 1535208611, B = 884280160018, arrivals 200/124. -/
theorem cell18_arrivals :
    iter 200 884280160018 = 1 ∧ iter 124 7958521440161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 884280160018 ↔ P 7958521440161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 884280160018 = iter 199 7958521440161 := by
  decide +kernel
/-- Cell 28 at j = 2928: u = 409824419 + 2928*452984832 = 1326749412515, B = 764207661608722, arrivals 289/289. -/
theorem cell28_arrivals :
    iter 289 764207661608722 = 1 ∧ iter 289 6877868954478497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764207661608722 ↔ P 6877868954478497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 283, value 20. -/
theorem cell28_meet : iter 283 764207661608722 = iter 283 6877868954478497 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2928: [0, 2, 3, 4, 5, 9, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3373138 ≠ iter k 30358241 ∧
    iter k 13496338 ≠ iter k 121467041 ∧
    iter k 26990866 ≠ iter k 242917793 ∧
    iter k 53979922 ≠ iter k 485819297 ∧
    iter k 107939602 ≠ iter k 971456417 ∧
    iter k 1727393554 ≠ iter k 15546541985 ∧
    iter k 221072617234 ≠ iter k 1989653555105 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2928
