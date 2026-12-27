set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3268.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3268, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3268 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3268.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3268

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










/-- Cell 0 at j = 3268: u = 0 + 3268*2 = 6536, B = 3764818, arrivals 76/160. -/
theorem cell0_arrivals :
    iter 76 3764818 = 1 ∧ iter 160 33883361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3764818 ↔ P 33883361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 3764818 = iter 159 33883361 := by
  decide +kernel
/-- Cell 1 at j = 3268: u = 1 + 3268*4 = 13073, B = 7530130, arrivals 77/142. -/
theorem cell1_arrivals :
    iter 77 7530130 = 1 ∧ iter 142 67771169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7530130 ↔ P 67771169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7530130 ≠ iter k 67771169 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3268: u = 7 + 3268*8 = 26151, B = 15063058, arrivals 108/108. -/
theorem cell2_arrivals :
    iter 108 15063058 = 1 ∧ iter 108 135567521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15063058 ↔ P 135567521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 39, value 95537. -/
theorem cell2_meet : iter 39 15063058 = iter 39 135567521 := by
  decide +kernel
/-- Cell 3 at j = 3268: u = 11 + 3268*16 = 52299, B = 30124306, arrivals 136/136. -/
theorem cell3_arrivals :
    iter 136 30124306 = 1 ∧ iter 136 271118753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30124306 ↔ P 271118753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 603848. -/
theorem cell3_meet : iter 31 30124306 = iter 31 271118753 := by
  decide +kernel
/-- Cell 4 at j = 3268: u = 19 + 3268*32 = 104595, B = 60246802, arrivals 110/164. -/
theorem cell4_arrivals :
    iter 110 60246802 = 1 ∧ iter 164 542221217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60246802 ↔ P 542221217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 60246802 = iter 163 542221217 := by
  decide +kernel
/-- Cell 5 at j = 3268: u = 3 + 3268*64 = 209155, B = 120473362, arrivals 176/138. -/
theorem cell5_arrivals :
    iter 176 120473362 = 1 ∧ iter 138 1084260257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120473362 ↔ P 1084260257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 175, value 2. -/
theorem cell5_meet : iter 175 120473362 = iter 175 1084260257 := by
  decide +kernel
/-- Cell 6 at j = 3268: u = 99 + 3268*128 = 418403, B = 241000210, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 241000210 = 1 ∧ iter 109 2169001889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 241000210 ↔ P 2169001889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 143300. -/
theorem cell6_meet : iter 44 241000210 = iter 44 2169001889 := by
  decide +kernel
/-- Cell 7 at j = 3268: u = 35 + 3268*256 = 836643, B = 481906450, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 481906450 = 1 ∧ iter 140 4337158049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481906450 ↔ P 4337158049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 48245060. -/
theorem cell7_meet : iter 16 481906450 = iter 16 4337158049 := by
  decide +kernel
/-- Cell 8 at j = 3268: u = 419 + 3268*512 = 1673635, B = 964013842, arrivals 130/160. -/
theorem cell8_arrivals :
    iter 130 964013842 = 1 ∧ iter 160 8676124577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 964013842 ↔ P 8676124577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 964013842 = iter 159 8676124577 := by
  decide +kernel
/-- Cell 9 at j = 3268: u = 675 + 3268*1024 = 3347107, B = 1927933714, arrivals 169/131. -/
theorem cell9_arrivals :
    iter 169 1927933714 = 1 ∧ iter 131 17351403425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1927933714 ↔ P 17351403425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 1927933714 = iter 168 17351403425 := by
  decide +kernel
/-- Cell 10 at j = 3268: u = 163 + 3268*2048 = 6693027, B = 3855183634, arrivals 170/132. -/
theorem cell10_arrivals :
    iter 170 3855183634 = 1 ∧ iter 132 34696652705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3855183634 ↔ P 34696652705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 169, value 2. -/
theorem cell10_meet : iter 169 3855183634 = iter 169 34696652705 := by
  decide +kernel
/-- Cell 11 at j = 3268: u = 1187 + 3268*4096 = 13386915, B = 7710863122, arrivals 171/133. -/
theorem cell11_arrivals :
    iter 171 7710863122 = 1 ∧ iter 133 69397768097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7710863122 ↔ P 69397768097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 2. -/
theorem cell11_meet : iter 170 7710863122 = iter 170 69397768097 := by
  decide +kernel
/-- Cell 12 at j = 3268: u = 7331 + 3268*8192 = 26778787, B = 15424581394, arrivals 118/172. -/
theorem cell12_arrivals :
    iter 118 15424581394 = 1 ∧ iter 172 138821232545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15424581394 ↔ P 138821232545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 15424581394 = iter 171 138821232545 := by
  decide +kernel
/-- Cell 13 at j = 3268: u = 3235 + 3268*16384 = 53546147, B = 30842580754, arrivals 173/138. -/
theorem cell13_arrivals :
    iter 173 30842580754 = 1 ∧ iter 138 277583226785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30842580754 ↔ P 277583226785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30842580754 ≠ iter k 277583226785 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3268: u = 11427 + 3268*32768 = 107097251, B = 61688016658, arrivals 193/174. -/
theorem cell14_arrivals :
    iter 193 61688016658 = 1 ∧ iter 174 555192149921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61688016658 ↔ P 555192149921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 61688016658 ≠ iter k 555192149921 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3268: u = 27811 + 3268*131072 = 428371107, B = 246741757714, arrivals 141/176. -/
theorem cell16_arrivals :
    iter 141 246741757714 = 1 ∧ iter 176 2220675819425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246741757714 ↔ P 2220675819425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 246741757714 ≠ iter k 2220675819425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3268: u = 224419 + 3268*262144 = 856911011, B = 493580742418, arrivals 188/234. -/
theorem cell17_arrivals :
    iter 188 493580742418 = 1 ∧ iter 234 4442226681761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 493580742418 ↔ P 4442226681761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 493580742418 = iter 233 4442226681761 := by
  decide +kernel
/-- Cell 18 at j = 3268: u = 93347 + 3268*524288 = 1713466531, B = 986956721938, arrivals 124/124. -/
theorem cell18_arrivals :
    iter 124 986956721938 = 1 ∧ iter 124 8882610497441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986956721938 ↔ P 8882610497441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 77, value 36308. -/
theorem cell18_meet : iter 77 986956721938 = iter 77 8882610497441 := by
  decide +kernel
/-- Cell 28 at j = 3268: u = 409824419 + 3268*452984832 = 1480764255395, B = 852920211107602, arrivals 267/183. -/
theorem cell28_arrivals :
    iter 267 852920211107602 = 1 ∧ iter 183 7676281899968417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 852920211107602 ↔ P 7676281899968417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 266, value 2. -/
theorem cell28_meet : iter 266 852920211107602 = iter 266 7676281899968417 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3268: [1, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7530130 ≠ iter k 67771169 ∧
    iter k 30842580754 ≠ iter k 277583226785 ∧
    iter k 61688016658 ≠ iter k 555192149921 ∧
    iter k 246741757714 ≠ iter k 2220675819425 :=
  ⟨cell1_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3268
