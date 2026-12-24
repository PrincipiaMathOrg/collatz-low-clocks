set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2074.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2074, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2074 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2074.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2074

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










/-- Cell 0 at j = 2074: u = 0 + 2074*2 = 4148, B = 2389330, arrivals 96/153. -/
theorem cell0_arrivals :
    iter 96 2389330 = 1 ∧ iter 153 21503969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2389330 ↔ P 21503969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2389330 ≠ iter k 21503969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2074: u = 1 + 2074*4 = 8297, B = 4779154, arrivals 97/97. -/
theorem cell1_arrivals :
    iter 97 4779154 = 1 ∧ iter 97 43012385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4779154 ↔ P 43012385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 53, value 36416. -/
theorem cell1_meet : iter 53 4779154 = iter 53 43012385 := by
  decide +kernel
/-- Cell 2 at j = 2074: u = 7 + 2074*8 = 16599, B = 9561106, arrivals 90/212. -/
theorem cell2_arrivals :
    iter 90 9561106 = 1 ∧ iter 212 86049953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9561106 ↔ P 86049953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 211, value 2. -/
theorem cell2_meet : iter 211 9561106 = iter 211 86049953 := by
  decide +kernel
/-- Cell 3 at j = 2074: u = 11 + 2074*16 = 33195, B = 19120402, arrivals 175/129. -/
theorem cell3_arrivals :
    iter 175 19120402 = 1 ∧ iter 129 172083617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19120402 ↔ P 172083617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 174, value 2. -/
theorem cell3_meet : iter 174 19120402 = iter 174 172083617 := by
  decide +kernel
/-- Cell 4 at j = 2074: u = 19 + 2074*32 = 66387, B = 38238994, arrivals 130/152. -/
theorem cell4_arrivals :
    iter 130 38238994 = 1 ∧ iter 152 344150945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38238994 ↔ P 344150945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 151, value 2. -/
theorem cell4_meet : iter 151 38238994 = iter 151 344150945 := by
  decide +kernel
/-- Cell 5 at j = 2074: u = 3 + 2074*64 = 132739, B = 76457746, arrivals 104/101. -/
theorem cell5_arrivals :
    iter 104 76457746 = 1 ∧ iter 101 688119713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76457746 ↔ P 688119713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 76457746 ≠ iter k 688119713 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2074: u = 99 + 2074*128 = 265571, B = 152968978, arrivals 178/178. -/
theorem cell6_arrivals :
    iter 178 152968978 = 1 ∧ iter 178 1376720801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152968978 ↔ P 1376720801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 44, value 2455805. -/
theorem cell6_meet : iter 44 152968978 = iter 44 1376720801 := by
  decide +kernel
/-- Cell 7 at j = 2074: u = 35 + 2074*256 = 530979, B = 305843986, arrivals 152/217. -/
theorem cell7_arrivals :
    iter 152 305843986 = 1 ∧ iter 217 2752595873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305843986 ↔ P 2752595873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 305843986 ≠ iter k 2752595873 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2074: u = 419 + 2074*512 = 1062307, B = 611888914, arrivals 180/180. -/
theorem cell8_arrivals :
    iter 180 611888914 = 1 ∧ iter 180 5507000225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611888914 ↔ P 5507000225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 36, value 93140615. -/
theorem cell8_meet : iter 36 611888914 = iter 36 5507000225 := by
  decide +kernel
/-- Cell 9 at j = 2074: u = 675 + 2074*1024 = 2124451, B = 1223683858, arrivals 265/173. -/
theorem cell9_arrivals :
    iter 265 1223683858 = 1 ∧ iter 173 11013154721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1223683858 ↔ P 11013154721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 264, value 2. -/
theorem cell9_meet : iter 264 1223683858 = iter 264 11013154721 := by
  decide +kernel
/-- Cell 10 at j = 2074: u = 163 + 2074*2048 = 4247715, B = 2446683922, arrivals 79/163. -/
theorem cell10_arrivals :
    iter 79 2446683922 = 1 ∧ iter 163 22020155297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2446683922 ↔ P 22020155297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 162, value 2. -/
theorem cell10_meet : iter 162 2446683922 = iter 162 22020155297 := by
  decide +kernel
/-- Cell 11 at j = 2074: u = 1187 + 2074*4096 = 8496291, B = 4893863698, arrivals 107/107. -/
theorem cell11_arrivals :
    iter 107 4893863698 = 1 ∧ iter 107 44044773281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4893863698 ↔ P 44044773281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 27590186. -/
theorem cell11_meet : iter 36 4893863698 = iter 36 44044773281 := by
  decide +kernel
/-- Cell 12 at j = 2074: u = 7331 + 2074*8192 = 16997539, B = 9790582546, arrivals 222/260. -/
theorem cell12_arrivals :
    iter 222 9790582546 = 1 ∧ iter 260 88115242913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9790582546 ↔ P 88115242913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 259, value 2. -/
theorem cell12_meet : iter 259 9790582546 = iter 259 88115242913 := by
  decide +kernel
/-- Cell 13 at j = 2074: u = 3235 + 2074*16384 = 33983651, B = 19574583058, arrivals 223/223. -/
theorem cell13_arrivals :
    iter 223 19574583058 = 1 ∧ iter 223 176171247521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19574583058 ↔ P 176171247521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 182. -/
theorem cell13_meet : iter 163 19574583058 = iter 163 176171247521 := by
  decide +kernel
/-- Cell 14 at j = 2074: u = 11427 + 2074*32768 = 67972259, B = 39152021266, arrivals 224/140. -/
theorem cell14_arrivals :
    iter 224 39152021266 = 1 ∧ iter 140 352368191393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39152021266 ↔ P 352368191393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 223, value 2. -/
theorem cell14_meet : iter 223 39152021266 = iter 223 352368191393 := by
  decide +kernel
/-- Cell 16 at j = 2074: u = 27811 + 2074*131072 = 271871139, B = 156597776146, arrivals 188/234. -/
theorem cell16_arrivals :
    iter 188 156597776146 = 1 ∧ iter 234 1409379985313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156597776146 ↔ P 1409379985313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 233, value 2. -/
theorem cell16_meet : iter 233 156597776146 = iter 233 1409379985313 := by
  decide +kernel
/-- Cell 17 at j = 2074: u = 224419 + 2074*262144 = 543911075, B = 313292779282, arrivals 189/189. -/
theorem cell17_arrivals :
    iter 189 313292779282 = 1 ∧ iter 189 2819635013537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 313292779282 ↔ P 2819635013537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 20. -/
theorem cell17_meet : iter 183 313292779282 = iter 183 2819635013537 := by
  decide +kernel
/-- Cell 18 at j = 2074: u = 93347 + 2074*524288 = 1087466659, B = 626380795666, arrivals 152/190. -/
theorem cell18_arrivals :
    iter 152 626380795666 = 1 ∧ iter 190 5637427160993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 626380795666 ↔ P 5637427160993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 626380795666 = iter 189 5637427160993 := by
  decide +kernel
/-- Cell 28 at j = 2074: u = 409824419 + 2074*452984832 = 939900365987, B = 541382610808594, arrivals 171/203. -/
theorem cell28_arrivals :
    iter 171 541382610808594 = 1 ∧ iter 203 4872443497277345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541382610808594 ↔ P 4872443497277345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 202, value 2. -/
theorem cell28_meet : iter 202 541382610808594 = iter 202 4872443497277345 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2074: [0, 5, 7]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2389330 ≠ iter k 21503969 ∧
    iter k 76457746 ≠ iter k 688119713 ∧
    iter k 305843986 ≠ iter k 2752595873 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell7_never_meet k⟩

end GuardedOutstandingJ2074
