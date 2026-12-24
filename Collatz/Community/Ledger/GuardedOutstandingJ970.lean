set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 970.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 970, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 970 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 970.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ970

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










/-- Cell 0 at j = 970: u = 0 + 970*2 = 1940, B = 1117522, arrivals 117/117. -/
theorem cell0_arrivals :
    iter 117 1117522 = 1 ∧ iter 117 10057697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117522 ↔ P 10057697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 61, value 218234. -/
theorem cell0_meet : iter 61 1117522 = iter 61 10057697 := by
  decide +kernel
/-- Cell 1 at j = 970: u = 1 + 970*4 = 3881, B = 2235538, arrivals 80/80. -/
theorem cell1_arrivals :
    iter 80 2235538 = 1 ∧ iter 80 20119841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2235538 ↔ P 20119841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 34, value 16805. -/
theorem cell1_meet : iter 34 2235538 = iter 34 20119841 := by
  decide +kernel
/-- Cell 2 at j = 970: u = 7 + 970*8 = 7767, B = 4473874, arrivals 108/165. -/
theorem cell2_arrivals :
    iter 108 4473874 = 1 ∧ iter 165 40264865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4473874 ↔ P 40264865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4473874 ≠ iter k 40264865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 970: u = 11 + 970*16 = 15531, B = 8945938, arrivals 223/82. -/
theorem cell3_arrivals :
    iter 223 8945938 = 1 ∧ iter 82 80513441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8945938 ↔ P 80513441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8945938 ≠ iter k 80513441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 970: u = 19 + 970*32 = 31059, B = 17890066, arrivals 94/140. -/
theorem cell4_arrivals :
    iter 94 17890066 = 1 ∧ iter 140 161010593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17890066 ↔ P 161010593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 17890066 = iter 139 161010593 := by
  decide +kernel
/-- Cell 5 at j = 970: u = 3 + 970*64 = 62083, B = 35759890, arrivals 84/160. -/
theorem cell5_arrivals :
    iter 84 35759890 = 1 ∧ iter 160 321839009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35759890 ↔ P 321839009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 35759890 = iter 159 321839009 := by
  decide +kernel
/-- Cell 6 at j = 970: u = 99 + 970*128 = 124259, B = 71573266, arrivals 161/88. -/
theorem cell6_arrivals :
    iter 161 71573266 = 1 ∧ iter 88 644159393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71573266 ↔ P 644159393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 71573266 ≠ iter k 644159393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 970: u = 35 + 970*256 = 248355, B = 143052562, arrivals 86/89. -/
theorem cell7_arrivals :
    iter 86 143052562 = 1 ∧ iter 89 1287473057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143052562 ↔ P 1287473057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 143052562 ≠ iter k 1287473057 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 970: u = 419 + 970*512 = 497059, B = 286306066, arrivals 90/190. -/
theorem cell8_arrivals :
    iter 90 286306066 = 1 ∧ iter 190 2576754593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286306066 ↔ P 2576754593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 189, value 2. -/
theorem cell8_meet : iter 189 286306066 = iter 189 2576754593 := by
  decide +kernel
/-- Cell 9 at j = 970: u = 675 + 970*1024 = 993955, B = 572518162, arrivals 164/88. -/
theorem cell9_arrivals :
    iter 164 572518162 = 1 ∧ iter 88 5152663457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572518162 ↔ P 5152663457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 572518162 = iter 163 5152663457 := by
  decide +kernel
/-- Cell 10 at j = 970: u = 163 + 970*2048 = 1986723, B = 1144352530, arrivals 146/257. -/
theorem cell10_arrivals :
    iter 146 1144352530 = 1 ∧ iter 257 10299172769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1144352530 ↔ P 10299172769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1144352530 ≠ iter k 10299172769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 970: u = 1187 + 970*4096 = 3974307, B = 2289200914, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 2289200914 = 1 ∧ iter 139 20602808225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2289200914 ↔ P 20602808225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 48, value 62018036. -/
theorem cell11_meet : iter 48 2289200914 = iter 48 20602808225 := by
  decide +kernel
/-- Cell 12 at j = 970: u = 7331 + 970*8192 = 7953571, B = 4581256978, arrivals 91/156. -/
theorem cell12_arrivals :
    iter 91 4581256978 = 1 ∧ iter 156 41231312801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4581256978 ↔ P 41231312801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4581256978 ≠ iter k 41231312801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 970: u = 3235 + 970*16384 = 15895715, B = 9155931922, arrivals 95/122. -/
theorem cell13_arrivals :
    iter 95 9155931922 = 1 ∧ iter 122 82403387297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9155931922 ↔ P 82403387297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9155931922 ≠ iter k 82403387297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 970: u = 11427 + 970*32768 = 31796387, B = 18314718994, arrivals 96/256. -/
theorem cell14_arrivals :
    iter 96 18314718994 = 1 ∧ iter 256 164832470945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18314718994 ↔ P 164832470945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 255, value 2. -/
theorem cell14_meet : iter 255 18314718994 = iter 255 164832470945 := by
  decide +kernel
/-- Cell 16 at j = 970: u = 27811 + 970*131072 = 127167651, B = 73248567058, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 73248567058 = 1 ∧ iter 160 659237103521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73248567058 ↔ P 659237103521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 64, value 7357997. -/
theorem cell16_meet : iter 64 73248567058 = iter 64 659237103521 := by
  decide +kernel
/-- Cell 17 at j = 970: u = 224419 + 970*262144 = 254504099, B = 146594361106, arrivals 96/283. -/
theorem cell17_arrivals :
    iter 96 146594361106 = 1 ∧ iter 283 1319349249953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146594361106 ↔ P 1319349249953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 146594361106 ≠ iter k 1319349249953 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 970: u = 93347 + 970*524288 = 508652707, B = 292983959314, arrivals 173/238. -/
theorem cell18_arrivals :
    iter 173 292983959314 = 1 ∧ iter 238 2636855633825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292983959314 ↔ P 2636855633825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 292983959314 ≠ iter k 2636855633825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 970: u = 409824419 + 970*452984832 = 439805111459, B = 253327744200466, arrivals 167/289. -/
theorem cell28_arrivals :
    iter 167 253327744200466 = 1 ∧ iter 289 2279949697804193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253327744200466 ↔ P 2279949697804193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 288, value 2. -/
theorem cell28_meet : iter 288 253327744200466 = iter 288 2279949697804193 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 970: [2, 3, 6, 7, 10, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4473874 ≠ iter k 40264865 ∧
    iter k 8945938 ≠ iter k 80513441 ∧
    iter k 71573266 ≠ iter k 644159393 ∧
    iter k 143052562 ≠ iter k 1287473057 ∧
    iter k 1144352530 ≠ iter k 10299172769 ∧
    iter k 4581256978 ≠ iter k 41231312801 ∧
    iter k 9155931922 ≠ iter k 82403387297 ∧
    iter k 146594361106 ≠ iter k 1319349249953 ∧
    iter k 292983959314 ≠ iter k 2636855633825 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ970
