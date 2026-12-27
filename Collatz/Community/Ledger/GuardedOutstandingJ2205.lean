set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2205.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2205, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2205 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2205.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2205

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










/-- Cell 0 at j = 2205: u = 0 + 2205*2 = 4410, B = 2540242, arrivals 161/153. -/
theorem cell0_arrivals :
    iter 161 2540242 = 1 ∧ iter 153 22862177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2540242 ↔ P 22862177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 160, value 2. -/
theorem cell0_meet : iter 160 2540242 = iter 160 22862177 := by
  decide +kernel
/-- Cell 1 at j = 2205: u = 1 + 2205*4 = 8821, B = 5080978, arrivals 116/143. -/
theorem cell1_arrivals :
    iter 116 5080978 = 1 ∧ iter 143 45728801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5080978 ↔ P 45728801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5080978 ≠ iter k 45728801 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2205: u = 7 + 2205*8 = 17647, B = 10164754, arrivals 171/79. -/
theorem cell2_arrivals :
    iter 171 10164754 = 1 ∧ iter 79 91482785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10164754 ↔ P 91482785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 170, value 2. -/
theorem cell2_meet : iter 170 10164754 = iter 170 91482785 := by
  decide +kernel
/-- Cell 3 at j = 2205: u = 11 + 2205*16 = 35291, B = 20327698, arrivals 107/183. -/
theorem cell3_arrivals :
    iter 107 20327698 = 1 ∧ iter 183 182949281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20327698 ↔ P 182949281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 182, value 2. -/
theorem cell3_meet : iter 182 20327698 = iter 182 182949281 := by
  decide +kernel
/-- Cell 4 at j = 2205: u = 19 + 2205*32 = 70579, B = 40653586, arrivals 157/81. -/
theorem cell4_arrivals :
    iter 157 40653586 = 1 ∧ iter 81 365882273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40653586 ↔ P 365882273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 156, value 2. -/
theorem cell4_meet : iter 156 40653586 = iter 156 365882273 := by
  decide +kernel
/-- Cell 5 at j = 2205: u = 3 + 2205*64 = 141123, B = 81286930, arrivals 166/139. -/
theorem cell5_arrivals :
    iter 166 81286930 = 1 ∧ iter 139 731582369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81286930 ↔ P 731582369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 81286930 ≠ iter k 731582369 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2205: u = 99 + 2205*128 = 282339, B = 162627346, arrivals 110/110. -/
theorem cell6_arrivals :
    iter 110 162627346 = 1 ∧ iter 110 1463646113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162627346 ↔ P 1463646113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 79, value 1091. -/
theorem cell6_meet : iter 79 162627346 = iter 79 1463646113 := by
  decide +kernel
/-- Cell 7 at j = 2205: u = 35 + 2205*256 = 564515, B = 325160722, arrivals 103/187. -/
theorem cell7_arrivals :
    iter 103 325160722 = 1 ∧ iter 187 2926446497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325160722 ↔ P 2926446497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 186, value 2. -/
theorem cell7_meet : iter 186 325160722 = iter 186 2926446497 := by
  decide +kernel
/-- Cell 8 at j = 2205: u = 419 + 2205*512 = 1129379, B = 650522386, arrivals 188/131. -/
theorem cell8_arrivals :
    iter 188 650522386 = 1 ∧ iter 131 5854701473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 650522386 ↔ P 5854701473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 650522386 ≠ iter k 5854701473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2205: u = 675 + 2205*1024 = 2258595, B = 1300950802, arrivals 132/86. -/
theorem cell9_arrivals :
    iter 132 1300950802 = 1 ∧ iter 86 11708557217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1300950802 ↔ P 11708557217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 131, value 2. -/
theorem cell9_meet : iter 131 1300950802 = iter 131 11708557217 := by
  decide +kernel
/-- Cell 10 at j = 2205: u = 163 + 2205*2048 = 4516003, B = 2601217810, arrivals 98/179. -/
theorem cell10_arrivals :
    iter 98 2601217810 = 1 ∧ iter 179 23410960289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2601217810 ↔ P 23410960289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2601217810 ≠ iter k 23410960289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2205: u = 1187 + 2205*4096 = 9032867, B = 5202931474, arrivals 180/180. -/
theorem cell11_arrivals :
    iter 180 5202931474 = 1 ∧ iter 180 46826383265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5202931474 ↔ P 46826383265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 52858334. -/
theorem cell11_meet : iter 51 5202931474 = iter 51 46826383265 := by
  decide +kernel
/-- Cell 12 at j = 2205: u = 7331 + 2205*8192 = 18070691, B = 10408718098, arrivals 108/154. -/
theorem cell12_arrivals :
    iter 108 10408718098 = 1 ∧ iter 154 93678462881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10408718098 ↔ P 93678462881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 10408718098 = iter 153 93678462881 := by
  decide +kernel
/-- Cell 13 at j = 2205: u = 3235 + 2205*16384 = 36129955, B = 20810854162, arrivals 117/277. -/
theorem cell13_arrivals :
    iter 117 20810854162 = 1 ∧ iter 277 187297687457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20810854162 ↔ P 187297687457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 276, value 2. -/
theorem cell13_meet : iter 276 20810854162 = iter 276 187297687457 := by
  decide +kernel
/-- Cell 14 at j = 2205: u = 11427 + 2205*32768 = 72264867, B = 41624563474, arrivals 240/213. -/
theorem cell14_arrivals :
    iter 240 41624563474 = 1 ∧ iter 213 374621071265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41624563474 ↔ P 374621071265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 41624563474 ≠ iter k 374621071265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2205: u = 27811 + 2205*131072 = 289041571, B = 166487944978, arrivals 169/196. -/
theorem cell16_arrivals :
    iter 169 166487944978 = 1 ∧ iter 196 1498391504801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 166487944978 ↔ P 1498391504801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 166487944978 ≠ iter k 1498391504801 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2205: u = 224419 + 2205*262144 = 578251939, B = 333073116946, arrivals 113/159. -/
theorem cell17_arrivals :
    iter 113 333073116946 = 1 ∧ iter 159 2997658052513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 333073116946 ↔ P 2997658052513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 158, value 2. -/
theorem cell17_meet : iter 158 333073116946 = iter 158 2997658052513 := by
  decide +kernel
/-- Cell 18 at j = 2205: u = 93347 + 2205*524288 = 1156148387, B = 665941470994, arrivals 122/187. -/
theorem cell18_arrivals :
    iter 122 665941470994 = 1 ∧ iter 187 5993473238945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 665941470994 ↔ P 5993473238945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 665941470994 ≠ iter k 5993473238945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2205: u = 409824419 + 2205*452984832 = 999241378979, B = 575563034291986, arrivals 249/195. -/
theorem cell28_arrivals :
    iter 249 575563034291986 = 1 ∧ iter 195 5180067308627873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 575563034291986 ↔ P 5180067308627873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 248, value 2. -/
theorem cell28_meet : iter 248 575563034291986 = iter 248 5180067308627873 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2205: [1, 5, 8, 10, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5080978 ≠ iter k 45728801 ∧
    iter k 81286930 ≠ iter k 731582369 ∧
    iter k 650522386 ≠ iter k 5854701473 ∧
    iter k 2601217810 ≠ iter k 23410960289 ∧
    iter k 41624563474 ≠ iter k 374621071265 ∧
    iter k 166487944978 ≠ iter k 1498391504801 ∧
    iter k 665941470994 ≠ iter k 5993473238945 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2205
