set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3716.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3716, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3716 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3716.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3716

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










/-- Cell 0 at j = 3716: u = 0 + 3716*2 = 7432, B = 4280914, arrivals 100/165. -/
theorem cell0_arrivals :
    iter 100 4280914 = 1 ∧ iter 165 38528225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4280914 ↔ P 38528225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4280914 ≠ iter k 38528225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3716: u = 1 + 3716*4 = 14865, B = 8562322, arrivals 101/139. -/
theorem cell1_arrivals :
    iter 101 8562322 = 1 ∧ iter 139 77060897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8562322 ↔ P 77060897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8562322 = iter 138 77060897 := by
  decide +kernel
/-- Cell 2 at j = 3716: u = 7 + 3716*8 = 29735, B = 17127442, arrivals 102/70. -/
theorem cell2_arrivals :
    iter 102 17127442 = 1 ∧ iter 70 154146977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17127442 ↔ P 154146977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 17127442 = iter 101 154146977 := by
  decide +kernel
/-- Cell 3 at j = 3716: u = 11 + 3716*16 = 59467, B = 34253074, arrivals 160/103. -/
theorem cell3_arrivals :
    iter 160 34253074 = 1 ∧ iter 103 308277665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34253074 ↔ P 308277665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34253074 ≠ iter k 308277665 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3716: u = 19 + 3716*32 = 118931, B = 68504338, arrivals 104/104. -/
theorem cell4_arrivals :
    iter 104 68504338 = 1 ∧ iter 104 616539041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68504338 ↔ P 616539041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 82, value 173. -/
theorem cell4_meet : iter 82 68504338 = iter 82 616539041 := by
  decide +kernel
/-- Cell 5 at j = 3716: u = 3 + 3716*64 = 237827, B = 136988434, arrivals 170/246. -/
theorem cell5_arrivals :
    iter 170 136988434 = 1 ∧ iter 246 1232895905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136988434 ↔ P 1232895905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 245, value 2. -/
theorem cell5_meet : iter 245 136988434 = iter 245 1232895905 := by
  decide +kernel
/-- Cell 6 at j = 3716: u = 99 + 3716*128 = 475747, B = 274030354, arrivals 106/247. -/
theorem cell6_arrivals :
    iter 106 274030354 = 1 ∧ iter 247 2466273185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274030354 ↔ P 2466273185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 274030354 ≠ iter k 2466273185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3716: u = 35 + 3716*256 = 951331, B = 547966738, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 547966738 = 1 ∧ iter 145 4931700641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 547966738 ↔ P 4931700641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54858548. -/
theorem cell7_meet : iter 16 547966738 = iter 16 4931700641 := by
  decide +kernel
/-- Cell 8 at j = 3716: u = 419 + 3716*512 = 1903011, B = 1096134418, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1096134418 = 1 ∧ iter 165 9865209761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096134418 ↔ P 9865209761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 99, value 47. -/
theorem cell8_meet : iter 99 1096134418 = iter 99 9865209761 := by
  decide +kernel
/-- Cell 9 at j = 3716: u = 675 + 3716*1024 = 3805859, B = 2192174866, arrivals 166/166. -/
theorem cell9_arrivals :
    iter 166 2192174866 = 1 ∧ iter 166 19729573793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2192174866 ↔ P 19729573793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 71, value 46451. -/
theorem cell9_meet : iter 71 2192174866 = iter 71 19729573793 := by
  decide +kernel
/-- Cell 10 at j = 3716: u = 163 + 3716*2048 = 7610531, B = 4383665938, arrivals 110/251. -/
theorem cell10_arrivals :
    iter 110 4383665938 = 1 ∧ iter 251 39452993441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4383665938 ↔ P 39452993441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4383665938 ≠ iter k 39452993441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3716: u = 1187 + 3716*4096 = 15221923, B = 8767827730, arrivals 206/206. -/
theorem cell11_arrivals :
    iter 206 8767827730 = 1 ∧ iter 206 78910449569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8767827730 ↔ P 78910449569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 2372662631. -/
theorem cell11_meet : iter 32 8767827730 = iter 32 78910449569 := by
  decide +kernel
/-- Cell 12 at j = 3716: u = 7331 + 3716*8192 = 30448803, B = 17538510610, arrivals 142/196. -/
theorem cell12_arrivals :
    iter 142 17538510610 = 1 ∧ iter 196 157846595489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17538510610 ↔ P 157846595489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 17538510610 = iter 195 157846595489 := by
  decide +kernel
/-- Cell 13 at j = 3716: u = 3235 + 3716*16384 = 60886179, B = 35070439186, arrivals 254/197. -/
theorem cell13_arrivals :
    iter 254 35070439186 = 1 ∧ iter 197 315633952673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35070439186 ↔ P 315633952673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35070439186 ≠ iter k 315633952673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3716: u = 11427 + 3716*32768 = 121777315, B = 70143733522, arrivals 171/209. -/
theorem cell14_arrivals :
    iter 171 70143733522 = 1 ∧ iter 209 631293601697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70143733522 ↔ P 631293601697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 70143733522 = iter 208 631293601697 := by
  decide +kernel
/-- Cell 16 at j = 3716: u = 27811 + 3716*131072 = 487091363, B = 280564625170, arrivals 181/257. -/
theorem cell16_arrivals :
    iter 181 280564625170 = 1 ∧ iter 257 2525081626529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280564625170 ↔ P 2525081626529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 256, value 2. -/
theorem cell16_meet : iter 256 280564625170 = iter 256 2525081626529 := by
  decide +kernel
/-- Cell 17 at j = 3716: u = 224419 + 3716*262144 = 974351523, B = 561226477330, arrivals 117/193. -/
theorem cell17_arrivals :
    iter 117 561226477330 = 1 ∧ iter 193 5051038295969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561226477330 ↔ P 5051038295969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 192, value 2. -/
theorem cell17_meet : iter 192 561226477330 = iter 192 5051038295969 := by
  decide +kernel
/-- Cell 18 at j = 3716: u = 93347 + 3716*524288 = 1948347555, B = 1122248191762, arrivals 183/213. -/
theorem cell18_arrivals :
    iter 183 1122248191762 = 1 ∧ iter 213 10100233725857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122248191762 ↔ P 10100233725857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 212, value 2. -/
theorem cell18_meet : iter 212 1122248191762 = iter 212 10100233725857 := by
  decide +kernel
/-- Cell 28 at j = 3716: u = 409824419 + 3716*452984832 = 1683701460131, B = 969812041035538, arrivals 302/302. -/
theorem cell28_arrivals :
    iter 302 969812041035538 = 1 ∧ iter 302 8728308369319841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 969812041035538 ↔ P 8728308369319841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 50, value 729825707135. -/
theorem cell28_meet : iter 50 969812041035538 = iter 50 8728308369319841 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3716: [0, 3, 6, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4280914 ≠ iter k 38528225 ∧
    iter k 34253074 ≠ iter k 308277665 ∧
    iter k 274030354 ≠ iter k 2466273185 ∧
    iter k 4383665938 ≠ iter k 39452993441 ∧
    iter k 35070439186 ≠ iter k 315633952673 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3716
