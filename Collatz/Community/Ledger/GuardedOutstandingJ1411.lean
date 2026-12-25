set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1411.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1411, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1411 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1411.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1411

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










/-- Cell 0 at j = 1411: u = 0 + 1411*2 = 2822, B = 1625554, arrivals 62/116. -/
theorem cell0_arrivals :
    iter 62 1625554 = 1 ∧ iter 116 14629985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1625554 ↔ P 14629985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 1625554 = iter 115 14629985 := by
  decide +kernel
/-- Cell 1 at j = 1411: u = 1 + 1411*4 = 5645, B = 3251602, arrivals 79/98. -/
theorem cell1_arrivals :
    iter 79 3251602 = 1 ∧ iter 98 29264417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3251602 ↔ P 29264417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3251602 ≠ iter k 29264417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1411: u = 7 + 1411*8 = 11295, B = 6506002, arrivals 229/118. -/
theorem cell2_arrivals :
    iter 229 6506002 = 1 ∧ iter 118 58554017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6506002 ↔ P 58554017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6506002 ≠ iter k 58554017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1411: u = 11 + 1411*16 = 22587, B = 13010194, arrivals 103/103. -/
theorem cell3_arrivals :
    iter 103 13010194 = 1 ∧ iter 103 117091745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13010194 ↔ P 117091745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 1236347. -/
theorem cell3_meet : iter 24 13010194 = iter 24 117091745 := by
  decide +kernel
/-- Cell 4 at j = 1411: u = 19 + 1411*32 = 45171, B = 26018578, arrivals 147/101. -/
theorem cell4_arrivals :
    iter 147 26018578 = 1 ∧ iter 101 234167201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26018578 ↔ P 234167201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 146, value 2. -/
theorem cell4_meet : iter 146 26018578 = iter 146 234167201 := by
  decide +kernel
/-- Cell 5 at j = 1411: u = 3 + 1411*64 = 90307, B = 52016914, arrivals 102/121. -/
theorem cell5_arrivals :
    iter 102 52016914 = 1 ∧ iter 121 468152225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52016914 ↔ P 468152225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 52016914 ≠ iter k 468152225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1411: u = 99 + 1411*128 = 180707, B = 104087314, arrivals 187/206. -/
theorem cell6_arrivals :
    iter 187 104087314 = 1 ∧ iter 206 936785825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104087314 ↔ P 936785825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 104087314 ≠ iter k 936785825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1411: u = 35 + 1411*256 = 361251, B = 208080658, arrivals 123/107. -/
theorem cell7_arrivals :
    iter 123 208080658 = 1 ∧ iter 107 1872725921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 208080658 ↔ P 1872725921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 122, value 2. -/
theorem cell7_meet : iter 122 208080658 = iter 122 1872725921 := by
  decide +kernel
/-- Cell 8 at j = 1411: u = 419 + 1411*512 = 722851, B = 416362258, arrivals 124/105. -/
theorem cell8_arrivals :
    iter 124 416362258 = 1 ∧ iter 105 3747260321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416362258 ↔ P 3747260321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 416362258 ≠ iter k 3747260321 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1411: u = 675 + 1411*1024 = 1445539, B = 832630546, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 832630546 = 1 ∧ iter 144 7493674913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 832630546 ↔ P 7493674913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 260786. -/
theorem cell9_meet : iter 37 832630546 = iter 37 7493674913 := by
  decide +kernel
/-- Cell 10 at j = 1411: u = 163 + 1411*2048 = 2889891, B = 1664577298, arrivals 183/183. -/
theorem cell10_arrivals :
    iter 183 1664577298 = 1 ∧ iter 183 14981195681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1664577298 ↔ P 14981195681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 57, value 792704. -/
theorem cell10_meet : iter 57 1664577298 = iter 57 14981195681 := by
  decide +kernel
/-- Cell 11 at j = 1411: u = 1187 + 1411*4096 = 5780643, B = 3329650450, arrivals 108/165. -/
theorem cell11_arrivals :
    iter 108 3329650450 = 1 ∧ iter 165 29966854049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3329650450 ↔ P 29966854049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3329650450 ≠ iter k 29966854049 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1411: u = 7331 + 1411*8192 = 11566243, B = 6662156050, arrivals 109/109. -/
theorem cell12_arrivals :
    iter 109 6662156050 = 1 ∧ iter 109 59959404449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6662156050 ↔ P 59959404449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 76, value 4412. -/
theorem cell12_meet : iter 76 6662156050 = iter 76 59959404449 := by
  decide +kernel
/-- Cell 13 at j = 1411: u = 3235 + 1411*16384 = 23121059, B = 13317730066, arrivals 175/167. -/
theorem cell13_arrivals :
    iter 175 13317730066 = 1 ∧ iter 167 119859570593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13317730066 ↔ P 119859570593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 174, value 2. -/
theorem cell13_meet : iter 174 13317730066 = iter 174 119859570593 := by
  decide +kernel
/-- Cell 14 at j = 1411: u = 11427 + 1411*32768 = 46247075, B = 26638315282, arrivals 130/130. -/
theorem cell14_arrivals :
    iter 130 26638315282 = 1 ∧ iter 130 239744837537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26638315282 ↔ P 239744837537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 8027651. -/
theorem cell14_meet : iter 64 26638315282 = iter 64 239744837537 := by
  decide +kernel
/-- Cell 16 at j = 1411: u = 27811 + 1411*131072 = 184970403, B = 106542952210, arrivals 178/132. -/
theorem cell16_arrivals :
    iter 178 106542952210 = 1 ∧ iter 132 958886569889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106542952210 ↔ P 958886569889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 177, value 2. -/
theorem cell16_meet : iter 177 106542952210 = iter 177 958886569889 := by
  decide +kernel
/-- Cell 17 at j = 1411: u = 224419 + 1411*262144 = 370109603, B = 213183131410, arrivals 198/198. -/
theorem cell17_arrivals :
    iter 198 213183131410 = 1 ∧ iter 198 1918648182689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213183131410 ↔ P 1918648182689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 125, value 17210. -/
theorem cell17_meet : iter 125 213183131410 = iter 125 1918648182689 := by
  decide +kernel
/-- Cell 18 at j = 1411: u = 93347 + 1411*524288 = 739863715, B = 426161499922, arrivals 191/180. -/
theorem cell18_arrivals :
    iter 191 426161499922 = 1 ∧ iter 180 3835453499297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426161499922 ↔ P 3835453499297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 426161499922 ≠ iter k 3835453499297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1411: u = 409824419 + 1411*452984832 = 639571422371, B = 368393139285778, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 368393139285778 = 1 ∧ iter 204 3315538253572001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 368393139285778 ↔ P 3315538253572001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 1234925660. -/
theorem cell28_meet : iter 80 368393139285778 = iter 80 3315538253572001 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1411: [1, 2, 5, 6, 8, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3251602 ≠ iter k 29264417 ∧
    iter k 6506002 ≠ iter k 58554017 ∧
    iter k 52016914 ≠ iter k 468152225 ∧
    iter k 104087314 ≠ iter k 936785825 ∧
    iter k 416362258 ≠ iter k 3747260321 ∧
    iter k 3329650450 ≠ iter k 29966854049 ∧
    iter k 426161499922 ≠ iter k 3835453499297 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1411
