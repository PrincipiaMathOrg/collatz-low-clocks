set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3826.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3826, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3826 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3826.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3826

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










/-- Cell 0 at j = 3826: u = 0 + 3826*2 = 7652, B = 4407634, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 4407634 = 1 ∧ iter 119 39668705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4407634 ↔ P 39668705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 1413632. -/
theorem cell0_meet : iter 27 4407634 = iter 27 39668705 := by
  decide +kernel
/-- Cell 1 at j = 3826: u = 1 + 3826*4 = 15305, B = 8815762, arrivals 101/147. -/
theorem cell1_arrivals :
    iter 101 8815762 = 1 ∧ iter 147 79341857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8815762 ↔ P 79341857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 8815762 = iter 146 79341857 := by
  decide +kernel
/-- Cell 2 at j = 3826: u = 7 + 3826*8 = 30615, B = 17634322, arrivals 102/64. -/
theorem cell2_arrivals :
    iter 102 17634322 = 1 ∧ iter 64 158708897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17634322 ↔ P 158708897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 17634322 = iter 101 158708897 := by
  decide +kernel
/-- Cell 3 at j = 3826: u = 11 + 3826*16 = 61227, B = 35266834, arrivals 133/160. -/
theorem cell3_arrivals :
    iter 133 35266834 = 1 ∧ iter 160 317401505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35266834 ↔ P 317401505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35266834 ≠ iter k 317401505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3826: u = 19 + 3826*32 = 122451, B = 70531858, arrivals 85/180. -/
theorem cell4_arrivals :
    iter 85 70531858 = 1 ∧ iter 180 634786721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70531858 ↔ P 634786721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70531858 ≠ iter k 634786721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3826: u = 3 + 3826*64 = 244867, B = 141043474, arrivals 154/154. -/
theorem cell5_arrivals :
    iter 154 141043474 = 1 ∧ iter 154 1269391265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141043474 ↔ P 1269391265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 126, value 37352. -/
theorem cell5_meet : iter 126 141043474 = iter 126 1269391265 := by
  decide +kernel
/-- Cell 6 at j = 3826: u = 99 + 3826*128 = 489827, B = 282140434, arrivals 163/217. -/
theorem cell6_arrivals :
    iter 163 282140434 = 1 ∧ iter 217 2539263905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282140434 ↔ P 2539263905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 216, value 2. -/
theorem cell6_meet : iter 216 282140434 = iter 216 2539263905 := by
  decide +kernel
/-- Cell 7 at j = 3826: u = 35 + 3826*256 = 979491, B = 564186898, arrivals 137/107. -/
theorem cell7_arrivals :
    iter 137 564186898 = 1 ∧ iter 107 5077682081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564186898 ↔ P 5077682081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 136, value 2. -/
theorem cell7_meet : iter 136 564186898 = iter 136 5077682081 := by
  decide +kernel
/-- Cell 8 at j = 3826: u = 419 + 3826*512 = 1959331, B = 1128574738, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 1128574738 = 1 ∧ iter 108 10157172641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1128574738 ↔ P 10157172641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 190662032. -/
theorem cell8_meet : iter 20 1128574738 = iter 20 10157172641 := by
  decide +kernel
/-- Cell 9 at j = 3826: u = 675 + 3826*1024 = 3918499, B = 2257055506, arrivals 109/166. -/
theorem cell9_arrivals :
    iter 109 2257055506 = 1 ∧ iter 166 20313499553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2257055506 ↔ P 20313499553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2257055506 ≠ iter k 20313499553 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3826: u = 163 + 3826*2048 = 7835811, B = 4513427218, arrivals 221/110. -/
theorem cell10_arrivals :
    iter 221 4513427218 = 1 ∧ iter 110 40620844961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4513427218 ↔ P 40620844961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4513427218 ≠ iter k 40620844961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3826: u = 1187 + 3826*4096 = 15672483, B = 9027350290, arrivals 222/111. -/
theorem cell11_arrivals :
    iter 222 9027350290 = 1 ∧ iter 111 81246152609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9027350290 ↔ P 81246152609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9027350290 ≠ iter k 81246152609 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3826: u = 7331 + 3826*8192 = 31349923, B = 18057555730, arrivals 188/169. -/
theorem cell12_arrivals :
    iter 188 18057555730 = 1 ∧ iter 169 162518001569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18057555730 ↔ P 162518001569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18057555730 ≠ iter k 162518001569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3826: u = 3235 + 3826*16384 = 62688419, B = 36108529426, arrivals 113/224. -/
theorem cell13_arrivals :
    iter 113 36108529426 = 1 ∧ iter 224 324976764833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36108529426 ↔ P 324976764833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 36108529426 ≠ iter k 324976764833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3826: u = 11427 + 3826*32768 = 125381795, B = 72219914002, arrivals 114/255. -/
theorem cell14_arrivals :
    iter 114 72219914002 = 1 ∧ iter 255 649979226017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72219914002 ↔ P 649979226017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72219914002 ≠ iter k 649979226017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3826: u = 27811 + 3826*131072 = 501509283, B = 288869347090, arrivals 116/284. -/
theorem cell16_arrivals :
    iter 116 288869347090 = 1 ∧ iter 284 2599824123809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288869347090 ↔ P 2599824123809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 283, value 2. -/
theorem cell16_meet : iter 283 288869347090 = iter 283 2599824123809 := by
  decide +kernel
/-- Cell 17 at j = 3826: u = 224419 + 3826*262144 = 1003187363, B = 577835921170, arrivals 193/220. -/
theorem cell17_arrivals :
    iter 193 577835921170 = 1 ∧ iter 220 5200523290529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 577835921170 ↔ P 5200523290529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 577835921170 ≠ iter k 5200523290529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3826: u = 93347 + 3826*524288 = 2006019235, B = 1155467079442, arrivals 286/229. -/
theorem cell18_arrivals :
    iter 286 1155467079442 = 1 ∧ iter 229 10399203714977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1155467079442 ↔ P 10399203714977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1155467079442 ≠ iter k 10399203714977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3826: u = 409824419 + 3826*452984832 = 1733529791651, B = 998513159991058, arrivals 234/172. -/
theorem cell28_arrivals :
    iter 234 998513159991058 = 1 ∧ iter 172 8986618439919521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998513159991058 ↔ P 8986618439919521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 998513159991058 = iter 233 8986618439919521 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3826: [3, 4, 9, 10, 11, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35266834 ≠ iter k 317401505 ∧
    iter k 70531858 ≠ iter k 634786721 ∧
    iter k 2257055506 ≠ iter k 20313499553 ∧
    iter k 4513427218 ≠ iter k 40620844961 ∧
    iter k 9027350290 ≠ iter k 81246152609 ∧
    iter k 18057555730 ≠ iter k 162518001569 ∧
    iter k 36108529426 ≠ iter k 324976764833 ∧
    iter k 72219914002 ≠ iter k 649979226017 ∧
    iter k 577835921170 ≠ iter k 5200523290529 ∧
    iter k 1155467079442 ≠ iter k 10399203714977 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3826
