set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1728.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1728, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1728 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1728.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1728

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










/-- Cell 0 at j = 1728: u = 0 + 1728*2 = 3456, B = 1990738, arrivals 140/167. -/
theorem cell0_arrivals :
    iter 140 1990738 = 1 ∧ iter 167 17916641 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1990738 ↔ P 17916641 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1990738 ≠ iter k 17916641 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1728: u = 1 + 1728*4 = 6913, B = 3981970, arrivals 141/65. -/
theorem cell1_arrivals :
    iter 141 3981970 = 1 ∧ iter 65 35837729 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3981970 ↔ P 35837729 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 3981970 = iter 140 35837729 := by
  decide +kernel
/-- Cell 2 at j = 1728: u = 7 + 1728*8 = 13831, B = 7966738, arrivals 66/169. -/
theorem cell2_arrivals :
    iter 66 7966738 = 1 ∧ iter 169 71700641 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7966738 ↔ P 71700641 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7966738 ≠ iter k 71700641 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1728: u = 11 + 1728*16 = 27659, B = 15931666, arrivals 170/170. -/
theorem cell3_arrivals :
    iter 170 15931666 = 1 ∧ iter 170 143384993 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15931666 ↔ P 143384993 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 4541915. -/
theorem cell3_meet : iter 24 15931666 = iter 24 143384993 := by
  decide +kernel
/-- Cell 4 at j = 1728: u = 19 + 1728*32 = 55315, B = 31861522, arrivals 190/190. -/
theorem cell4_arrivals :
    iter 190 31861522 = 1 ∧ iter 190 286753697 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31861522 ↔ P 286753697 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 958007. -/
theorem cell4_meet : iter 32 31861522 = iter 32 286753697 := by
  decide +kernel
/-- Cell 5 at j = 1728: u = 3 + 1728*64 = 110595, B = 63702802, arrivals 88/88. -/
theorem cell5_arrivals :
    iter 88 63702802 = 1 ∧ iter 88 573325217 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63702802 ↔ P 573325217 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 7174658. -/
theorem cell5_meet : iter 19 63702802 = iter 19 573325217 := by
  decide +kernel
/-- Cell 6 at j = 1728: u = 99 + 1728*128 = 221283, B = 127459090, arrivals 108/108. -/
theorem cell6_arrivals :
    iter 108 127459090 = 1 ∧ iter 108 1147131809 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127459090 ↔ P 1147131809 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 32, value 11497241. -/
theorem cell6_meet : iter 32 127459090 = iter 32 1147131809 := by
  decide +kernel
/-- Cell 7 at j = 1728: u = 35 + 1728*256 = 442403, B = 254824210, arrivals 174/174. -/
theorem cell7_arrivals :
    iter 174 254824210 = 1 ∧ iter 174 2293417889 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254824210 ↔ P 2293417889 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 25511195. -/
theorem cell7_meet : iter 16 254824210 = iter 16 2293417889 := by
  decide +kernel
/-- Cell 8 at j = 1728: u = 419 + 1728*512 = 885155, B = 509849362, arrivals 121/121. -/
theorem cell8_arrivals :
    iter 121 509849362 = 1 ∧ iter 121 4588644257 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 509849362 ↔ P 4588644257 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 38281880. -/
theorem cell8_meet : iter 18 509849362 = iter 18 4588644257 := by
  decide +kernel
/-- Cell 9 at j = 1728: u = 675 + 1728*1024 = 1770147, B = 1019604754, arrivals 157/119. -/
theorem cell9_arrivals :
    iter 157 1019604754 = 1 ∧ iter 119 9176442785 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1019604754 ↔ P 9176442785 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 156, value 2. -/
theorem cell9_meet : iter 156 1019604754 = iter 156 9176442785 := by
  decide +kernel
/-- Cell 10 at j = 1728: u = 163 + 1728*2048 = 3539107, B = 2038525714, arrivals 169/158. -/
theorem cell10_arrivals :
    iter 169 2038525714 = 1 ∧ iter 158 18346731425 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2038525714 ↔ P 18346731425 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2038525714 ≠ iter k 18346731425 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1728: u = 1187 + 1728*4096 = 7079075, B = 4077547282, arrivals 113/151. -/
theorem cell11_arrivals :
    iter 113 4077547282 = 1 ∧ iter 151 36697925537 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4077547282 ↔ P 36697925537 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 150, value 2. -/
theorem cell11_meet : iter 150 4077547282 = iter 150 36697925537 := by
  decide +kernel
/-- Cell 12 at j = 1728: u = 7331 + 1728*8192 = 14163107, B = 8157949714, arrivals 152/160. -/
theorem cell12_arrivals :
    iter 152 8157949714 = 1 ∧ iter 160 73421547425 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8157949714 ↔ P 73421547425 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 159, value 2. -/
theorem cell12_meet : iter 159 8157949714 = iter 159 73421547425 := by
  decide +kernel
/-- Cell 13 at j = 1728: u = 3235 + 1728*16384 = 28314787, B = 16309317394, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 16309317394 = 1 ∧ iter 153 146783856545 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16309317394 ↔ P 146783856545 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 147, value 20. -/
theorem cell13_meet : iter 147 16309317394 = iter 147 146783856545 := by
  decide +kernel
/-- Cell 14 at j = 1728: u = 11427 + 1728*32768 = 56634531, B = 32621489938, arrivals 200/192. -/
theorem cell14_arrivals :
    iter 200 32621489938 = 1 ∧ iter 192 293593409441 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32621489938 ↔ P 293593409441 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 199, value 2. -/
theorem cell14_meet : iter 199 32621489938 = iter 199 293593409441 := by
  decide +kernel
/-- Cell 16 at j = 1728: u = 27811 + 1728*131072 = 226520227, B = 130475650834, arrivals 118/129. -/
theorem cell16_arrivals :
    iter 118 130475650834 = 1 ∧ iter 129 1174280857505 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130475650834 ↔ P 1174280857505 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 130475650834 ≠ iter k 1174280857505 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1728: u = 224419 + 1728*262144 = 453209251, B = 261048528658, arrivals 157/179. -/
theorem cell17_arrivals :
    iter 157 261048528658 = 1 ∧ iter 179 2349436757921 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261048528658 ↔ P 2349436757921 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 178, value 2. -/
theorem cell17_meet : iter 178 261048528658 = iter 178 2349436757921 := by
  decide +kernel
/-- Cell 18 at j = 1728: u = 93347 + 1728*524288 = 906063011, B = 521892294418, arrivals 177/166. -/
theorem cell18_arrivals :
    iter 177 521892294418 = 1 ∧ iter 166 4697030649761 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521892294418 ↔ P 4697030649761 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 521892294418 ≠ iter k 4697030649761 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1728: u = 409824419 + 1728*452984832 = 783167614115, B = 451104545730322, arrivals 358/293. -/
theorem cell28_arrivals :
    iter 358 451104545730322 = 1 ∧ iter 293 4059940911572897 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451104545730322 ↔ P 4059940911572897 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 451104545730322 ≠ iter k 4059940911572897 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1728: [0, 2, 10, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1990738 ≠ iter k 17916641 ∧
    iter k 7966738 ≠ iter k 71700641 ∧
    iter k 2038525714 ≠ iter k 18346731425 ∧
    iter k 130475650834 ≠ iter k 1174280857505 ∧
    iter k 521892294418 ≠ iter k 4697030649761 ∧
    iter k 451104545730322 ≠ iter k 4059940911572897 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1728
