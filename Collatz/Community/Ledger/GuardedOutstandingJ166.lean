set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 166.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 166, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 166 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 166.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ166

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










/-- Cell 0 at j = 166: u = 0 + 166*2 = 332, B = 191314, arrivals 116/70. -/
theorem cell0_arrivals :
    iter 116 191314 = 1 ∧ iter 70 1721825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191314 ↔ P 1721825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 191314 = iter 115 1721825 := by
  decide +kernel
/-- Cell 1 at j = 166: u = 1 + 166*4 = 665, B = 383122, arrivals 98/209. -/
theorem cell1_arrivals :
    iter 98 383122 = 1 ∧ iter 209 3448097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 383122 ↔ P 3448097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 383122 ≠ iter k 3448097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 166: u = 7 + 166*8 = 1335, B = 769042, arrivals 37/137. -/
theorem cell2_arrivals :
    iter 37 769042 = 1 ∧ iter 137 6921377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 769042 ↔ P 6921377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 769042 = iter 136 6921377 := by
  decide +kernel
/-- Cell 3 at j = 166: u = 11 + 166*16 = 2667, B = 1536274, arrivals 127/100. -/
theorem cell3_arrivals :
    iter 127 1536274 = 1 ∧ iter 100 13826465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1536274 ↔ P 13826465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1536274 ≠ iter k 13826465 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 166: u = 19 + 166*32 = 5331, B = 3070738, arrivals 128/147. -/
theorem cell4_arrivals :
    iter 128 3070738 = 1 ∧ iter 147 27636641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3070738 ↔ P 27636641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 3070738 ≠ iter k 27636641 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 166: u = 3 + 166*64 = 10627, B = 6121234, arrivals 94/94. -/
theorem cell5_arrivals :
    iter 94 6121234 = 1 ∧ iter 94 55091105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6121234 ↔ P 55091105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 775595. -/
theorem cell5_meet : iter 22 6121234 = iter 22 55091105 := by
  decide +kernel
/-- Cell 6 at j = 166: u = 99 + 166*128 = 21347, B = 12295954, arrivals 130/214. -/
theorem cell6_arrivals :
    iter 130 12295954 = 1 ∧ iter 214 110663585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12295954 ↔ P 110663585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 213, value 2. -/
theorem cell6_meet : iter 213 12295954 = iter 213 110663585 := by
  decide +kernel
/-- Cell 7 at j = 166: u = 35 + 166*256 = 42531, B = 24497938, arrivals 85/74. -/
theorem cell7_arrivals :
    iter 85 24497938 = 1 ∧ iter 74 220481441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24497938 ↔ P 220481441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 24497938 ≠ iter k 220481441 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 166: u = 419 + 166*512 = 85411, B = 49196818, arrivals 132/132. -/
theorem cell8_arrivals :
    iter 132 49196818 = 1 ∧ iter 132 442771361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49196818 ↔ P 442771361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 30818. -/
theorem cell8_meet : iter 36 49196818 = iter 36 442771361 := by
  decide +kernel
/-- Cell 9 at j = 166: u = 675 + 166*1024 = 170659, B = 98299666, arrivals 171/160. -/
theorem cell9_arrivals :
    iter 171 98299666 = 1 ∧ iter 160 884696993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98299666 ↔ P 884696993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 98299666 ≠ iter k 884696993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 166: u = 163 + 166*2048 = 340131, B = 195915538, arrivals 153/153. -/
theorem cell10_arrivals :
    iter 153 195915538 = 1 ∧ iter 153 1763239841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195915538 ↔ P 1763239841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 96, value 5327. -/
theorem cell10_meet : iter 96 195915538 = iter 96 1763239841 := by
  decide +kernel
/-- Cell 11 at j = 166: u = 1187 + 166*4096 = 681123, B = 392326930, arrivals 200/219. -/
theorem cell11_arrivals :
    iter 200 392326930 = 1 ∧ iter 219 3530942369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392326930 ↔ P 3530942369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 392326930 ≠ iter k 3530942369 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 166: u = 7331 + 166*8192 = 1367203, B = 787509010, arrivals 128/220. -/
theorem cell12_arrivals :
    iter 128 787509010 = 1 ∧ iter 220 7087581089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 787509010 ↔ P 7087581089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 219, value 2. -/
theorem cell12_meet : iter 219 787509010 = iter 219 7087581089 := by
  decide +kernel
/-- Cell 13 at j = 166: u = 3235 + 166*16384 = 2722979, B = 1568435986, arrivals 175/221. -/
theorem cell13_arrivals :
    iter 175 1568435986 = 1 ∧ iter 221 14115923873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1568435986 ↔ P 14115923873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 220, value 2. -/
theorem cell13_meet : iter 220 1568435986 = iter 220 14115923873 := by
  decide +kernel
/-- Cell 14 at j = 166: u = 11427 + 166*32768 = 5450915, B = 3139727122, arrivals 203/222. -/
theorem cell14_arrivals :
    iter 203 3139727122 = 1 ∧ iter 222 28257544097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3139727122 ↔ P 28257544097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 3139727122 ≠ iter k 28257544097 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 166: u = 27811 + 166*131072 = 21785763, B = 12548599570, arrivals 159/105. -/
theorem cell16_arrivals :
    iter 159 12548599570 = 1 ∧ iter 105 112937396129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12548599570 ↔ P 112937396129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 158, value 2. -/
theorem cell16_meet : iter 158 12548599570 = iter 158 112937396129 := by
  decide +kernel
/-- Cell 17 at j = 166: u = 224419 + 166*262144 = 43740323, B = 25194426130, arrivals 133/179. -/
theorem cell17_arrivals :
    iter 133 25194426130 = 1 ∧ iter 179 226749835169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25194426130 ↔ P 226749835169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 25194426130 = iter 178 226749835169 := by
  decide +kernel
/-- Cell 18 at j = 166: u = 93347 + 166*524288 = 87125155, B = 50184089362, arrivals 88/226. -/
theorem cell18_arrivals :
    iter 88 50184089362 = 1 ∧ iter 226 451656804257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50184089362 ↔ P 451656804257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 225, value 2. -/
theorem cell18_meet : iter 225 50184089362 = iter 225 451656804257 := by
  decide +kernel
/-- Cell 28 at j = 166: u = 409824419 + 166*452984832 = 75605306531, B = 43548656561938, arrivals 231/231. -/
theorem cell28_arrivals :
    iter 231 43548656561938 = 1 ∧ iter 231 391937909057441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43548656561938 ↔ P 391937909057441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 77, value 43254398. -/
theorem cell28_meet : iter 77 43548656561938 = iter 77 391937909057441 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 166: [1, 3, 4, 7, 9, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 383122 ≠ iter k 3448097 ∧
    iter k 1536274 ≠ iter k 13826465 ∧
    iter k 3070738 ≠ iter k 27636641 ∧
    iter k 24497938 ≠ iter k 220481441 ∧
    iter k 98299666 ≠ iter k 884696993 ∧
    iter k 392326930 ≠ iter k 3530942369 ∧
    iter k 3139727122 ≠ iter k 28257544097 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ166
