set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3169.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3169, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3169 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3169.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3169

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










/-- Cell 0 at j = 3169: u = 0 + 3169*2 = 6338, B = 3650770, arrivals 79/217. -/
theorem cell0_arrivals :
    iter 79 3650770 = 1 ∧ iter 217 32856929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3650770 ↔ P 32856929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 216, value 2. -/
theorem cell0_meet : iter 216 3650770 = iter 216 32856929 := by
  decide +kernel
/-- Cell 1 at j = 3169: u = 1 + 3169*4 = 12677, B = 7302034, arrivals 107/183. -/
theorem cell1_arrivals :
    iter 107 7302034 = 1 ∧ iter 183 65718305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7302034 ↔ P 65718305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 182, value 2. -/
theorem cell1_meet : iter 182 7302034 = iter 182 65718305 := by
  decide +kernel
/-- Cell 2 at j = 3169: u = 7 + 3169*8 = 25359, B = 14606866, arrivals 108/116. -/
theorem cell2_arrivals :
    iter 108 14606866 = 1 ∧ iter 116 131461793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14606866 ↔ P 131461793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 14606866 = iter 115 131461793 := by
  decide +kernel
/-- Cell 3 at j = 3169: u = 11 + 3169*16 = 50715, B = 29211922, arrivals 155/155. -/
theorem cell3_arrivals :
    iter 155 29211922 = 1 ∧ iter 155 262907297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29211922 ↔ P 262907297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 53, value 222581. -/
theorem cell3_meet : iter 53 29211922 = iter 53 262907297 := by
  decide +kernel
/-- Cell 4 at j = 3169: u = 19 + 3169*32 = 101427, B = 58422034, arrivals 80/80. -/
theorem cell4_arrivals :
    iter 80 58422034 = 1 ∧ iter 80 525798305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58422034 ↔ P 525798305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 37, value 164684. -/
theorem cell4_meet : iter 37 58422034 = iter 37 525798305 := by
  decide +kernel
/-- Cell 5 at j = 3169: u = 3 + 3169*64 = 202819, B = 116823826, arrivals 119/119. -/
theorem cell5_arrivals :
    iter 119 116823826 = 1 ∧ iter 119 1051414433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 116823826 ↔ P 1051414433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 2341757. -/
theorem cell5_meet : iter 31 116823826 = iter 31 1051414433 := by
  decide +kernel
/-- Cell 6 at j = 3169: u = 99 + 3169*128 = 405731, B = 233701138, arrivals 112/166. -/
theorem cell6_arrivals :
    iter 112 233701138 = 1 ∧ iter 166 2103310241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 233701138 ↔ P 2103310241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 233701138 = iter 165 2103310241 := by
  decide +kernel
/-- Cell 7 at j = 3169: u = 35 + 3169*256 = 811299, B = 467308306, arrivals 186/186. -/
theorem cell7_arrivals :
    iter 186 467308306 = 1 ∧ iter 186 4205774753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 467308306 ↔ P 4205774753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 70175396. -/
theorem cell7_meet : iter 17 467308306 = iter 17 4205774753 := by
  decide +kernel
/-- Cell 8 at j = 3169: u = 419 + 3169*512 = 1622947, B = 934817554, arrivals 122/103. -/
theorem cell8_arrivals :
    iter 122 934817554 = 1 ∧ iter 103 8413357985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 934817554 ↔ P 8413357985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 934817554 ≠ iter k 8413357985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3169: u = 675 + 3169*1024 = 3245731, B = 1869541138, arrivals 142/142. -/
theorem cell9_arrivals :
    iter 142 1869541138 = 1 ∧ iter 142 16825870241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1869541138 ↔ P 16825870241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 118440488. -/
theorem cell9_meet : iter 23 1869541138 = iter 23 16825870241 := by
  decide +kernel
/-- Cell 10 at j = 3169: u = 163 + 3169*2048 = 6490275, B = 3738398482, arrivals 89/127. -/
theorem cell10_arrivals :
    iter 89 3738398482 = 1 ∧ iter 127 33645586337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3738398482 ↔ P 33645586337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 126, value 2. -/
theorem cell10_meet : iter 126 3738398482 = iter 126 33645586337 := by
  decide +kernel
/-- Cell 11 at j = 3169: u = 1187 + 3169*4096 = 12981411, B = 7477292818, arrivals 128/236. -/
theorem cell11_arrivals :
    iter 128 7477292818 = 1 ∧ iter 236 67295635361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7477292818 ↔ P 67295635361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 235, value 2. -/
theorem cell11_meet : iter 235 7477292818 = iter 235 67295635361 := by
  decide +kernel
/-- Cell 12 at j = 3169: u = 7331 + 3169*8192 = 25967779, B = 14957440786, arrivals 183/267. -/
theorem cell12_arrivals :
    iter 183 14957440786 = 1 ∧ iter 267 134616967073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14957440786 ↔ P 134616967073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 266, value 2. -/
theorem cell12_meet : iter 266 14957440786 = iter 266 134616967073 := by
  decide +kernel
/-- Cell 13 at j = 3169: u = 3235 + 3169*16384 = 51924131, B = 29908299538, arrivals 276/276. -/
theorem cell13_arrivals :
    iter 276 29908299538 = 1 ∧ iter 276 269174695841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29908299538 ↔ P 269174695841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 3560726. -/
theorem cell13_meet : iter 59 29908299538 = iter 59 269174695841 := by
  decide +kernel
/-- Cell 14 at j = 3169: u = 11427 + 3169*32768 = 103853219, B = 59819454226, arrivals 231/231. -/
theorem cell14_arrivals :
    iter 231 59819454226 = 1 ∧ iter 231 538375088033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59819454226 ↔ P 538375088033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 80, value 601580. -/
theorem cell14_meet : iter 80 59819454226 = iter 80 538375088033 := by
  decide +kernel
/-- Cell 16 at j = 3169: u = 27811 + 3169*131072 = 415394979, B = 239267507986, arrivals 111/233. -/
theorem cell16_arrivals :
    iter 111 239267507986 = 1 ∧ iter 233 2153407571873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239267507986 ↔ P 2153407571873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 232, value 2. -/
theorem cell16_meet : iter 232 239267507986 = iter 232 2153407571873 := by
  decide +kernel
/-- Cell 17 at j = 3169: u = 224419 + 3169*262144 = 830958755, B = 478632242962, arrivals 177/112. -/
theorem cell17_arrivals :
    iter 177 478632242962 = 1 ∧ iter 112 4307690186657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 478632242962 ↔ P 4307690186657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 478632242962 ≠ iter k 4307690186657 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3169: u = 93347 + 3169*524288 = 1661562019, B = 957059723026, arrivals 132/146. -/
theorem cell18_arrivals :
    iter 132 957059723026 = 1 ∧ iter 146 8613537507233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957059723026 ↔ P 8613537507233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 2. -/
theorem cell18_meet : iter 145 957059723026 = iter 145 8613537507233 := by
  decide +kernel
/-- Cell 28 at j = 3169: u = 409824419 + 3169*452984832 = 1435918757027, B = 827089204047634, arrivals 213/205. -/
theorem cell28_arrivals :
    iter 213 827089204047634 = 1 ∧ iter 205 7443802836428705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 827089204047634 ↔ P 7443802836428705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 212, value 2. -/
theorem cell28_meet : iter 212 827089204047634 = iter 212 7443802836428705 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3169: [8, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 934817554 ≠ iter k 8413357985 ∧
    iter k 478632242962 ≠ iter k 4307690186657 :=
  ⟨cell8_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3169
