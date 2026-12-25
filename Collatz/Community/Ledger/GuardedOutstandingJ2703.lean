set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2703.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2703, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2703 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2703.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2703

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










/-- Cell 0 at j = 2703: u = 0 + 2703*2 = 5406, B = 3113938, arrivals 147/147. -/
theorem cell0_arrivals :
    iter 147 3113938 = 1 ∧ iter 147 28025441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3113938 ↔ P 28025441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 31637. -/
theorem cell0_meet : iter 51 3113938 = iter 51 28025441 := by
  decide +kernel
/-- Cell 1 at j = 2703: u = 1 + 2703*4 = 10813, B = 6228370, arrivals 56/129. -/
theorem cell1_arrivals :
    iter 56 6228370 = 1 ∧ iter 129 56055329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6228370 ↔ P 56055329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6228370 ≠ iter k 56055329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2703: u = 7 + 2703*8 = 21631, B = 12459538, arrivals 130/190. -/
theorem cell2_arrivals :
    iter 130 12459538 = 1 ∧ iter 190 112135841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12459538 ↔ P 112135841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 189, value 2. -/
theorem cell2_meet : iter 189 12459538 = iter 189 112135841 := by
  decide +kernel
/-- Cell 3 at j = 2703: u = 11 + 2703*16 = 43259, B = 24917266, arrivals 150/131. -/
theorem cell3_arrivals :
    iter 150 24917266 = 1 ∧ iter 131 224255393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24917266 ↔ P 224255393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24917266 ≠ iter k 224255393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2703: u = 19 + 2703*32 = 86515, B = 49832722, arrivals 86/170. -/
theorem cell4_arrivals :
    iter 86 49832722 = 1 ∧ iter 170 448494497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49832722 ↔ P 448494497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 169, value 2. -/
theorem cell4_meet : iter 169 49832722 = iter 169 448494497 := by
  decide +kernel
/-- Cell 5 at j = 2703: u = 3 + 2703*64 = 172995, B = 99645202, arrivals 152/152. -/
theorem cell5_arrivals :
    iter 152 99645202 = 1 ∧ iter 152 896806817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99645202 ↔ P 896806817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 68, value 1368191. -/
theorem cell5_meet : iter 68 99645202 = iter 68 896806817 := by
  decide +kernel
/-- Cell 6 at j = 2703: u = 99 + 2703*128 = 346083, B = 199343890, arrivals 110/283. -/
theorem cell6_arrivals :
    iter 110 199343890 = 1 ∧ iter 283 1794095009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199343890 ↔ P 1794095009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 199343890 ≠ iter k 1794095009 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2703: u = 35 + 2703*256 = 692003, B = 398593810, arrivals 192/192. -/
theorem cell7_arrivals :
    iter 192 398593810 = 1 ∧ iter 192 3587344289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398593810 ↔ P 3587344289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 89784875. -/
theorem cell7_meet : iter 18 398593810 = iter 18 3587344289 := by
  decide +kernel
/-- Cell 8 at j = 2703: u = 419 + 2703*512 = 1384355, B = 797388562, arrivals 155/155. -/
theorem cell8_arrivals :
    iter 155 797388562 = 1 ∧ iter 155 7176497057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797388562 ↔ P 7176497057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 28415657. -/
theorem cell8_meet : iter 27 797388562 = iter 27 7176497057 := by
  decide +kernel
/-- Cell 9 at j = 2703: u = 675 + 2703*1024 = 2768547, B = 1594683154, arrivals 202/175. -/
theorem cell9_arrivals :
    iter 202 1594683154 = 1 ∧ iter 175 14352148385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1594683154 ↔ P 14352148385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1594683154 ≠ iter k 14352148385 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2703: u = 163 + 2703*2048 = 5535907, B = 3188682514, arrivals 138/114. -/
theorem cell10_arrivals :
    iter 138 3188682514 = 1 ∧ iter 114 28698142625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3188682514 ↔ P 28698142625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3188682514 = iter 137 28698142625 := by
  decide +kernel
/-- Cell 11 at j = 2703: u = 1187 + 2703*4096 = 11072675, B = 6377860882, arrivals 115/177. -/
theorem cell11_arrivals :
    iter 115 6377860882 = 1 ∧ iter 177 57400747937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6377860882 ↔ P 57400747937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 176, value 2. -/
theorem cell11_meet : iter 176 6377860882 = iter 176 57400747937 := by
  decide +kernel
/-- Cell 12 at j = 2703: u = 7331 + 2703*8192 = 22150307, B = 12758576914, arrivals 116/281. -/
theorem cell12_arrivals :
    iter 116 12758576914 = 1 ∧ iter 281 114827192225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12758576914 ↔ P 114827192225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12758576914 ≠ iter k 114827192225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2703: u = 3235 + 2703*16384 = 44289187, B = 25510571794, arrivals 206/179. -/
theorem cell13_arrivals :
    iter 206 25510571794 = 1 ∧ iter 179 229595146145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25510571794 ↔ P 229595146145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25510571794 ≠ iter k 229595146145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2703: u = 11427 + 2703*32768 = 88583331, B = 51023998738, arrivals 180/188. -/
theorem cell14_arrivals :
    iter 180 51023998738 = 1 ∧ iter 188 459215988641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51023998738 ↔ P 459215988641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 51023998738 = iter 187 459215988641 := by
  decide +kernel
/-- Cell 16 at j = 2703: u = 27811 + 2703*131072 = 354315427, B = 204085686034, arrivals 120/204. -/
theorem cell16_arrivals :
    iter 120 204085686034 = 1 ∧ iter 204 1836771174305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204085686034 ↔ P 1836771174305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 204085686034 = iter 203 1836771174305 := by
  decide +kernel
/-- Cell 17 at j = 2703: u = 224419 + 2703*262144 = 708799651, B = 408268599058, arrivals 156/137. -/
theorem cell17_arrivals :
    iter 156 408268599058 = 1 ∧ iter 137 3674417391521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408268599058 ↔ P 3674417391521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 408268599058 ≠ iter k 3674417391521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2703: u = 93347 + 2703*524288 = 1417243811, B = 816332435218, arrivals 211/222. -/
theorem cell18_arrivals :
    iter 211 816332435218 = 1 ∧ iter 222 7346991916961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816332435218 ↔ P 7346991916961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 816332435218 ≠ iter k 7346991916961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2703: u = 409824419 + 2703*452984832 = 1224827825315, B = 705500827381522, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 705500827381522 = 1 ∧ iter 216 6349507446433697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705500827381522 ↔ P 6349507446433697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 115, value 2962901. -/
theorem cell28_meet : iter 115 705500827381522 = iter 115 6349507446433697 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2703: [1, 3, 6, 9, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6228370 ≠ iter k 56055329 ∧
    iter k 24917266 ≠ iter k 224255393 ∧
    iter k 199343890 ≠ iter k 1794095009 ∧
    iter k 1594683154 ≠ iter k 14352148385 ∧
    iter k 12758576914 ≠ iter k 114827192225 ∧
    iter k 25510571794 ≠ iter k 229595146145 ∧
    iter k 408268599058 ≠ iter k 3674417391521 ∧
    iter k 816332435218 ≠ iter k 7346991916961 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2703
