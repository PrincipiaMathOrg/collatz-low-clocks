set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1466.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1466, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1466 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1466.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1466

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










/-- Cell 0 at j = 1466: u = 0 + 1466*2 = 2932, B = 1688914, arrivals 73/127. -/
theorem cell0_arrivals :
    iter 73 1688914 = 1 ∧ iter 127 15200225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1688914 ↔ P 15200225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 1688914 = iter 126 15200225 := by
  decide +kernel
/-- Cell 1 at j = 1466: u = 1 + 1466*4 = 5865, B = 3378322, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 3378322 = 1 ∧ iter 90 30404897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3378322 ↔ P 30404897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 30098. -/
theorem cell1_meet : iter 29 3378322 = iter 29 30404897 := by
  decide +kernel
/-- Cell 2 at j = 1466: u = 7 + 1466*8 = 11735, B = 6759442, arrivals 107/175. -/
theorem cell2_arrivals :
    iter 107 6759442 = 1 ∧ iter 175 60834977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6759442 ↔ P 60834977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 174, value 2. -/
theorem cell2_meet : iter 174 6759442 = iter 174 60834977 := by
  decide +kernel
/-- Cell 3 at j = 1466: u = 11 + 1466*16 = 23467, B = 13517074, arrivals 127/184. -/
theorem cell3_arrivals :
    iter 127 13517074 = 1 ∧ iter 184 121653665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13517074 ↔ P 121653665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 13517074 ≠ iter k 121653665 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1466: u = 19 + 1466*32 = 46931, B = 27032338, arrivals 93/109. -/
theorem cell4_arrivals :
    iter 93 27032338 = 1 ∧ iter 109 243291041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27032338 ↔ P 243291041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 108, value 2. -/
theorem cell4_meet : iter 108 27032338 = iter 108 243291041 := by
  decide +kernel
/-- Cell 5 at j = 1466: u = 3 + 1466*64 = 93827, B = 54044434, arrivals 194/289. -/
theorem cell5_arrivals :
    iter 194 54044434 = 1 ∧ iter 289 486399905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54044434 ↔ P 486399905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 54044434 ≠ iter k 486399905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1466: u = 99 + 1466*128 = 187747, B = 108142354, arrivals 111/130. -/
theorem cell6_arrivals :
    iter 111 108142354 = 1 ∧ iter 130 973281185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108142354 ↔ P 973281185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 108142354 ≠ iter k 973281185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1466: u = 35 + 1466*256 = 375331, B = 216190738, arrivals 80/188. -/
theorem cell7_arrivals :
    iter 80 216190738 = 1 ∧ iter 188 1945716641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216190738 ↔ P 1945716641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 187, value 2. -/
theorem cell7_meet : iter 187 216190738 = iter 187 1945716641 := by
  decide +kernel
/-- Cell 8 at j = 1466: u = 419 + 1466*512 = 751011, B = 432582418, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 432582418 = 1 ∧ iter 113 3893241761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432582418 ↔ P 3893241761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 65, value 21728. -/
theorem cell8_meet : iter 65 432582418 = iter 65 3893241761 := by
  decide +kernel
/-- Cell 9 at j = 1466: u = 675 + 1466*1024 = 1501859, B = 865070866, arrivals 136/171. -/
theorem cell9_arrivals :
    iter 136 865070866 = 1 ∧ iter 171 7785637793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 865070866 ↔ P 7785637793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 865070866 ≠ iter k 7785637793 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1466: u = 163 + 1466*2048 = 3002531, B = 1729457938, arrivals 199/210. -/
theorem cell10_arrivals :
    iter 199 1729457938 = 1 ∧ iter 210 15565121441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1729457938 ↔ P 15565121441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1729457938 ≠ iter k 15565121441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1466: u = 1187 + 1466*4096 = 6005923, B = 3459411730, arrivals 173/138. -/
theorem cell11_arrivals :
    iter 173 3459411730 = 1 ∧ iter 138 31134705569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3459411730 ↔ P 31134705569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3459411730 ≠ iter k 31134705569 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1466: u = 7331 + 1466*8192 = 12016803, B = 6921678610, arrivals 109/136. -/
theorem cell12_arrivals :
    iter 109 6921678610 = 1 ∧ iter 136 62295107489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6921678610 ↔ P 62295107489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6921678610 ≠ iter k 62295107489 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1466: u = 3235 + 1466*16384 = 24022179, B = 13836775186, arrivals 170/202. -/
theorem cell13_arrivals :
    iter 170 13836775186 = 1 ∧ iter 202 124530976673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13836775186 ↔ P 124530976673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 201, value 2. -/
theorem cell13_meet : iter 201 13836775186 = iter 201 124530976673 := by
  decide +kernel
/-- Cell 14 at j = 1466: u = 11427 + 1466*32768 = 48049315, B = 27676405522, arrivals 176/168. -/
theorem cell14_arrivals :
    iter 176 27676405522 = 1 ∧ iter 168 249087649697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27676405522 ↔ P 249087649697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 175, value 2. -/
theorem cell14_meet : iter 175 27676405522 = iter 175 249087649697 := by
  decide +kernel
/-- Cell 16 at j = 1466: u = 27811 + 1466*131072 = 192179363, B = 110695313170, arrivals 105/216. -/
theorem cell16_arrivals :
    iter 105 110695313170 = 1 ∧ iter 216 996257818529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110695313170 ↔ P 996257818529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 110695313170 ≠ iter k 996257818529 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1466: u = 224419 + 1466*262144 = 384527523, B = 221487853330, arrivals 179/160. -/
theorem cell17_arrivals :
    iter 179 221487853330 = 1 ∧ iter 160 1993390679969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221487853330 ↔ P 1993390679969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 221487853330 ≠ iter k 1993390679969 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1466: u = 93347 + 1466*524288 = 768699555, B = 442770943762, arrivals 207/180. -/
theorem cell18_arrivals :
    iter 207 442770943762 = 1 ∧ iter 180 3984938493857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442770943762 ↔ P 3984938493857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 442770943762 ≠ iter k 3984938493857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1466: u = 409824419 + 1466*452984832 = 664485588131, B = 382743698763538, arrivals 150/288. -/
theorem cell28_arrivals :
    iter 150 382743698763538 = 1 ∧ iter 288 3444693288871841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382743698763538 ↔ P 3444693288871841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 287, value 2. -/
theorem cell28_meet : iter 287 382743698763538 = iter 287 3444693288871841 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1466: [3, 5, 6, 9, 10, 11, 12, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 13517074 ≠ iter k 121653665 ∧
    iter k 54044434 ≠ iter k 486399905 ∧
    iter k 108142354 ≠ iter k 973281185 ∧
    iter k 865070866 ≠ iter k 7785637793 ∧
    iter k 1729457938 ≠ iter k 15565121441 ∧
    iter k 3459411730 ≠ iter k 31134705569 ∧
    iter k 6921678610 ≠ iter k 62295107489 ∧
    iter k 110695313170 ≠ iter k 996257818529 ∧
    iter k 221487853330 ≠ iter k 1993390679969 ∧
    iter k 442770943762 ≠ iter k 3984938493857 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1466
