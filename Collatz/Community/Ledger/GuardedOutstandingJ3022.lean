set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3022.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3022, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3022 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3022.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3022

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










/-- Cell 0 at j = 3022: u = 0 + 3022*2 = 6044, B = 3481426, arrivals 125/144. -/
theorem cell0_arrivals :
    iter 125 3481426 = 1 ∧ iter 144 31332833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3481426 ↔ P 31332833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3481426 ≠ iter k 31332833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3022: u = 1 + 3022*4 = 12089, B = 6963346, arrivals 145/145. -/
theorem cell1_arrivals :
    iter 145 6963346 = 1 ∧ iter 145 62670113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6963346 ↔ P 62670113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 39, value 397487. -/
theorem cell1_meet : iter 39 6963346 = iter 39 62670113 := by
  decide +kernel
/-- Cell 2 at j = 3022: u = 7 + 3022*8 = 24183, B = 13929490, arrivals 108/146. -/
theorem cell2_arrivals :
    iter 108 13929490 = 1 ∧ iter 146 125365409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13929490 ↔ P 125365409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 13929490 = iter 145 125365409 := by
  decide +kernel
/-- Cell 3 at j = 3022: u = 11 + 3022*16 = 48363, B = 27857170, arrivals 109/147. -/
theorem cell3_arrivals :
    iter 109 27857170 = 1 ∧ iter 147 250714529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27857170 ↔ P 250714529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 27857170 = iter 146 250714529 := by
  decide +kernel
/-- Cell 4 at j = 3022: u = 19 + 3022*32 = 96723, B = 55712530, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 55712530 = 1 ∧ iter 110 501412769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55712530 ↔ P 501412769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 88, value 533. -/
theorem cell4_meet : iter 88 55712530 = iter 88 501412769 := by
  decide +kernel
/-- Cell 5 at j = 3022: u = 3 + 3022*64 = 193411, B = 111404818, arrivals 111/141. -/
theorem cell5_arrivals :
    iter 111 111404818 = 1 ∧ iter 141 1002643361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111404818 ↔ P 1002643361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 111404818 = iter 140 1002643361 := by
  decide +kernel
/-- Cell 6 at j = 3022: u = 99 + 3022*128 = 386915, B = 222863122, arrivals 131/215. -/
theorem cell6_arrivals :
    iter 131 222863122 = 1 ∧ iter 215 2005768097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222863122 ↔ P 2005768097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 214, value 2. -/
theorem cell6_meet : iter 214 222863122 = iter 214 2005768097 := by
  decide +kernel
/-- Cell 7 at j = 3022: u = 35 + 3022*256 = 773667, B = 445632274, arrivals 151/140. -/
theorem cell7_arrivals :
    iter 151 445632274 = 1 ∧ iter 140 4010690465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445632274 ↔ P 4010690465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 445632274 ≠ iter k 4010690465 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3022: u = 419 + 3022*512 = 1547683, B = 891465490, arrivals 217/217. -/
theorem cell8_arrivals :
    iter 217 891465490 = 1 ∧ iter 217 8023189409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 891465490 ↔ P 8023189409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 100403111. -/
theorem cell8_meet : iter 19 891465490 = iter 19 8023189409 := by
  decide +kernel
/-- Cell 9 at j = 3022: u = 675 + 3022*1024 = 3095203, B = 1782837010, arrivals 199/237. -/
theorem cell9_arrivals :
    iter 199 1782837010 = 1 ∧ iter 237 16045533089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1782837010 ↔ P 16045533089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 236, value 2. -/
theorem cell9_meet : iter 236 1782837010 = iter 236 16045533089 := by
  decide +kernel
/-- Cell 10 at j = 3022: u = 163 + 3022*2048 = 6189219, B = 3564990226, arrivals 116/211. -/
theorem cell10_arrivals :
    iter 116 3564990226 = 1 ∧ iter 211 32084912033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3564990226 ↔ P 32084912033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3564990226 ≠ iter k 32084912033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3022: u = 1187 + 3022*4096 = 12379299, B = 7130476306, arrivals 117/201. -/
theorem cell11_arrivals :
    iter 117 7130476306 = 1 ∧ iter 201 64174286753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7130476306 ↔ P 64174286753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 200, value 2. -/
theorem cell11_meet : iter 200 7130476306 = iter 200 64174286753 := by
  decide +kernel
/-- Cell 12 at j = 3022: u = 7331 + 3022*8192 = 24763555, B = 14263807762, arrivals 118/164. -/
theorem cell12_arrivals :
    iter 118 14263807762 = 1 ∧ iter 164 128374269857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14263807762 ↔ P 128374269857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 14263807762 = iter 163 128374269857 := by
  decide +kernel
/-- Cell 13 at j = 3022: u = 3235 + 3022*16384 = 49515683, B = 28521033490, arrivals 203/146. -/
theorem cell13_arrivals :
    iter 203 28521033490 = 1 ∧ iter 146 256689301409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28521033490 ↔ P 256689301409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28521033490 ≠ iter k 256689301409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3022: u = 11427 + 3022*32768 = 99036323, B = 57044922130, arrivals 158/204. -/
theorem cell14_arrivals :
    iter 158 57044922130 = 1 ∧ iter 204 513404299169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57044922130 ↔ P 513404299169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 57044922130 = iter 203 513404299169 := by
  decide +kernel
/-- Cell 16 at j = 3022: u = 27811 + 3022*131072 = 396127395, B = 228169379602, arrivals 244/244. -/
theorem cell16_arrivals :
    iter 244 228169379602 = 1 ∧ iter 244 2053524416417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228169379602 ↔ P 2053524416417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 44, value 135670025. -/
theorem cell16_meet : iter 44 228169379602 = iter 44 2053524416417 := by
  decide +kernel
/-- Cell 17 at j = 3022: u = 224419 + 3022*262144 = 792423587, B = 456435986194, arrivals 123/226. -/
theorem cell17_arrivals :
    iter 123 456435986194 = 1 ∧ iter 226 4107923875745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 456435986194 ↔ P 4107923875745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 456435986194 ≠ iter k 4107923875745 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3022: u = 93347 + 3022*524288 = 1584491683, B = 912667209490, arrivals 151/151. -/
theorem cell18_arrivals :
    iter 151 912667209490 = 1 ∧ iter 151 8214004885409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912667209490 ↔ P 8214004885409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 70, value 348096116. -/
theorem cell18_meet : iter 70 912667209490 = iter 70 8214004885409 := by
  decide +kernel
/-- Cell 28 at j = 3022: u = 409824419 + 3022*452984832 = 1369329986723, B = 788734072352530, arrivals 316/167. -/
theorem cell28_arrivals :
    iter 316 788734072352530 = 1 ∧ iter 167 7098606651172769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788734072352530 ↔ P 7098606651172769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 788734072352530 ≠ iter k 7098606651172769 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3022: [0, 7, 10, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3481426 ≠ iter k 31332833 ∧
    iter k 445632274 ≠ iter k 4010690465 ∧
    iter k 3564990226 ≠ iter k 32084912033 ∧
    iter k 28521033490 ≠ iter k 256689301409 ∧
    iter k 456435986194 ≠ iter k 4107923875745 ∧
    iter k 788734072352530 ≠ iter k 7098606651172769 :=
  ⟨cell0_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3022
