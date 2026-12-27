set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1738.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1738, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1738 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1738.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1738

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










/-- Cell 0 at j = 1738: u = 0 + 1738*2 = 3476, B = 2002258, arrivals 64/167. -/
theorem cell0_arrivals :
    iter 64 2002258 = 1 ∧ iter 167 18020321 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2002258 ↔ P 18020321 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2002258 ≠ iter k 18020321 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1738: u = 1 + 1738*4 = 6953, B = 4005010, arrivals 68/65. -/
theorem cell1_arrivals :
    iter 68 4005010 = 1 ∧ iter 65 36045089 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4005010 ↔ P 36045089 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4005010 ≠ iter k 36045089 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1738: u = 7 + 1738*8 = 13911, B = 8012818, arrivals 66/131. -/
theorem cell2_arrivals :
    iter 66 8012818 = 1 ∧ iter 131 72115361 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8012818 ↔ P 72115361 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8012818 ≠ iter k 72115361 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1738: u = 11 + 1738*16 = 27819, B = 16023826, arrivals 97/189. -/
theorem cell3_arrivals :
    iter 97 16023826 = 1 ∧ iter 189 144214433 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16023826 ↔ P 144214433 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 188, value 2. -/
theorem cell3_meet : iter 188 16023826 = iter 188 144214433 := by
  decide +kernel
/-- Cell 4 at j = 1738: u = 19 + 1738*32 = 55635, B = 32045842, arrivals 82/133. -/
theorem cell4_arrivals :
    iter 82 32045842 = 1 ∧ iter 133 288412577 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32045842 ↔ P 288412577 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32045842 ≠ iter k 288412577 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1738: u = 3 + 1738*64 = 111235, B = 64071442, arrivals 172/115. -/
theorem cell5_arrivals :
    iter 172 64071442 = 1 ∧ iter 115 576642977 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64071442 ↔ P 576642977 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64071442 ≠ iter k 576642977 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1738: u = 99 + 1738*128 = 222563, B = 128196370, arrivals 211/173. -/
theorem cell6_arrivals :
    iter 211 128196370 = 1 ∧ iter 173 1153767329 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128196370 ↔ P 1153767329 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 210, value 2. -/
theorem cell6_meet : iter 210 128196370 = iter 210 1153767329 := by
  decide +kernel
/-- Cell 7 at j = 1738: u = 35 + 1738*256 = 444963, B = 256298770, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 256298770 = 1 ∧ iter 101 2306688929 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256298770 ↔ P 2306688929 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 80, value 7733. -/
theorem cell7_meet : iter 80 256298770 = iter 80 2306688929 := by
  decide +kernel
/-- Cell 8 at j = 1738: u = 419 + 1738*512 = 890275, B = 512798482, arrivals 183/140. -/
theorem cell8_arrivals :
    iter 183 512798482 = 1 ∧ iter 140 4615186337 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512798482 ↔ P 4615186337 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 512798482 ≠ iter k 4615186337 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1738: u = 675 + 1738*1024 = 1780387, B = 1025502994, arrivals 214/130. -/
theorem cell9_arrivals :
    iter 214 1025502994 = 1 ∧ iter 130 9229526945 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025502994 ↔ P 9229526945 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 213, value 2. -/
theorem cell9_meet : iter 213 1025502994 = iter 213 9229526945 := by
  decide +kernel
/-- Cell 10 at j = 1738: u = 163 + 1738*2048 = 3559587, B = 2050322194, arrivals 215/169. -/
theorem cell10_arrivals :
    iter 215 2050322194 = 1 ∧ iter 169 18452899745 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2050322194 ↔ P 18452899745 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 214, value 2. -/
theorem cell10_meet : iter 214 2050322194 = iter 214 18452899745 := by
  decide +kernel
/-- Cell 11 at j = 1738: u = 1187 + 1738*4096 = 7120035, B = 4101140242, arrivals 140/243. -/
theorem cell11_arrivals :
    iter 140 4101140242 = 1 ∧ iter 243 36910262177 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4101140242 ↔ P 36910262177 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4101140242 ≠ iter k 36910262177 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1738: u = 7331 + 1738*8192 = 14245027, B = 8205135634, arrivals 122/179. -/
theorem cell12_arrivals :
    iter 122 8205135634 = 1 ∧ iter 179 73846220705 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8205135634 ↔ P 73846220705 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8205135634 ≠ iter k 73846220705 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1738: u = 3235 + 1738*16384 = 28478627, B = 16403689234, arrivals 142/218. -/
theorem cell13_arrivals :
    iter 142 16403689234 = 1 ∧ iter 218 147633203105 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16403689234 ↔ P 147633203105 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 217, value 2. -/
theorem cell13_meet : iter 217 16403689234 = iter 217 147633203105 := by
  decide +kernel
/-- Cell 14 at j = 1738: u = 11427 + 1738*32768 = 56962211, B = 32810233618, arrivals 219/143. -/
theorem cell14_arrivals :
    iter 219 32810233618 = 1 ∧ iter 143 295292102561 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32810233618 ↔ P 295292102561 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 218, value 2. -/
theorem cell14_meet : iter 218 32810233618 = iter 218 295292102561 := by
  decide +kernel
/-- Cell 16 at j = 1738: u = 27811 + 1738*131072 = 227830947, B = 131230625554, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 131230625554 = 1 ∧ iter 145 1181075629985 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131230625554 ↔ P 1181075629985 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 85, value 4583. -/
theorem cell16_meet : iter 85 131230625554 = iter 85 1181075629985 := by
  decide +kernel
/-- Cell 17 at j = 1738: u = 224419 + 1738*262144 = 455830691, B = 262558478098, arrivals 211/184. -/
theorem cell17_arrivals :
    iter 211 262558478098 = 1 ∧ iter 184 2363026302881 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262558478098 ↔ P 2363026302881 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 262558478098 ≠ iter k 2363026302881 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1738: u = 93347 + 1738*524288 = 911305891, B = 524912193298, arrivals 223/212. -/
theorem cell18_arrivals :
    iter 223 524912193298 = 1 ∧ iter 212 4724209739681 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 524912193298 ↔ P 4724209739681 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 524912193298 ≠ iter k 4724209739681 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1738: u = 409824419 + 1738*452984832 = 787697462435, B = 453713738362642, arrivals 155/217. -/
theorem cell28_arrivals :
    iter 155 453713738362642 = 1 ∧ iter 217 4083423645263777 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453713738362642 ↔ P 4083423645263777 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 216, value 2. -/
theorem cell28_meet : iter 216 453713738362642 = iter 216 4083423645263777 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1738: [0, 1, 2, 4, 5, 8, 11, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2002258 ≠ iter k 18020321 ∧
    iter k 4005010 ≠ iter k 36045089 ∧
    iter k 8012818 ≠ iter k 72115361 ∧
    iter k 32045842 ≠ iter k 288412577 ∧
    iter k 64071442 ≠ iter k 576642977 ∧
    iter k 512798482 ≠ iter k 4615186337 ∧
    iter k 4101140242 ≠ iter k 36910262177 ∧
    iter k 8205135634 ≠ iter k 73846220705 ∧
    iter k 262558478098 ≠ iter k 2363026302881 ∧
    iter k 524912193298 ≠ iter k 4724209739681 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1738
