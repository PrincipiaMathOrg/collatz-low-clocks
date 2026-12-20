set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 758.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 758, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 758 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 758.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ758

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










/-- Cell 0 at j = 758: u = 0 + 758*2 = 1516, B = 873298, arrivals 188/207. -/
theorem cell0_arrivals :
    iter 188 873298 = 1 ∧ iter 207 7859681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 873298 ↔ P 7859681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 873298 ≠ iter k 7859681 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 758: u = 1 + 758*4 = 3033, B = 1747090, arrivals 59/86. -/
theorem cell1_arrivals :
    iter 59 1747090 = 1 ∧ iter 86 15723809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1747090 ↔ P 15723809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1747090 ≠ iter k 15723809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 758: u = 7 + 758*8 = 6071, B = 3496978, arrivals 68/125. -/
theorem cell2_arrivals :
    iter 68 3496978 = 1 ∧ iter 125 31472801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3496978 ↔ P 31472801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3496978 ≠ iter k 31472801 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 758: u = 11 + 758*16 = 12139, B = 6992146, arrivals 99/164. -/
theorem cell3_arrivals :
    iter 99 6992146 = 1 ∧ iter 164 62929313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6992146 ↔ P 62929313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6992146 ≠ iter k 62929313 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 758: u = 19 + 758*32 = 24275, B = 13982482, arrivals 100/165. -/
theorem cell4_arrivals :
    iter 100 13982482 = 1 ∧ iter 165 125842337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13982482 ↔ P 125842337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13982482 ≠ iter k 125842337 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 758: u = 3 + 758*64 = 48515, B = 27944722, arrivals 63/109. -/
theorem cell5_arrivals :
    iter 63 27944722 = 1 ∧ iter 109 251502497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27944722 ↔ P 251502497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 108, value 2. -/
theorem cell5_meet : iter 108 27944722 = iter 108 251502497 := by
  decide +kernel
/-- Cell 6 at j = 758: u = 99 + 758*128 = 97123, B = 55942930, arrivals 167/232. -/
theorem cell6_arrivals :
    iter 167 55942930 = 1 ∧ iter 232 503486369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55942930 ↔ P 503486369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 55942930 ≠ iter k 503486369 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 758: u = 35 + 758*256 = 194083, B = 111791890, arrivals 138/111. -/
theorem cell7_arrivals :
    iter 138 111791890 = 1 ∧ iter 111 1006127009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111791890 ↔ P 1006127009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 111791890 ≠ iter k 1006127009 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 758: u = 419 + 758*512 = 388515, B = 223784722, arrivals 177/177. -/
theorem cell8_arrivals :
    iter 177 223784722 = 1 ∧ iter 177 2014062497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223784722 ↔ P 2014062497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 66, value 1874. -/
theorem cell8_meet : iter 66 223784722 = iter 66 2014062497 := by
  decide +kernel
/-- Cell 9 at j = 758: u = 675 + 758*1024 = 776867, B = 447475474, arrivals 216/170. -/
theorem cell9_arrivals :
    iter 216 447475474 = 1 ∧ iter 170 4027279265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 447475474 ↔ P 4027279265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 215, value 2. -/
theorem cell9_meet : iter 215 447475474 = iter 215 4027279265 := by
  decide +kernel
/-- Cell 10 at j = 758: u = 163 + 758*2048 = 1552547, B = 894267154, arrivals 171/198. -/
theorem cell10_arrivals :
    iter 171 894267154 = 1 ∧ iter 198 8048404385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 894267154 ↔ P 8048404385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 894267154 ≠ iter k 8048404385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 758: u = 1187 + 758*4096 = 3105955, B = 1789030162, arrivals 115/153. -/
theorem cell11_arrivals :
    iter 115 1789030162 = 1 ∧ iter 153 16101271457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1789030162 ↔ P 16101271457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 152, value 2. -/
theorem cell11_meet : iter 152 1789030162 = iter 152 16101271457 := by
  decide +kernel
/-- Cell 12 at j = 758: u = 7331 + 758*8192 = 6216867, B = 3580915474, arrivals 111/111. -/
theorem cell12_arrivals :
    iter 111 3580915474 = 1 ∧ iter 111 32228239265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3580915474 ↔ P 32228239265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 49, value 598844. -/
theorem cell12_meet : iter 49 3580915474 = iter 49 32228239265 := by
  decide +kernel
/-- Cell 13 at j = 758: u = 3235 + 758*16384 = 12422307, B = 7155248914, arrivals 82/220. -/
theorem cell13_arrivals :
    iter 82 7155248914 = 1 ∧ iter 220 64397240225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7155248914 ↔ P 64397240225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 219, value 2. -/
theorem cell13_meet : iter 219 7155248914 = iter 219 64397240225 := by
  decide +kernel
/-- Cell 14 at j = 758: u = 11427 + 758*32768 = 24849571, B = 14313352978, arrivals 129/202. -/
theorem cell14_arrivals :
    iter 129 14313352978 = 1 ∧ iter 202 128820176801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14313352978 ↔ P 128820176801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14313352978 ≠ iter k 128820176801 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 758: u = 27811 + 758*131072 = 99380387, B = 57243102994, arrivals 150/120. -/
theorem cell16_arrivals :
    iter 150 57243102994 = 1 ∧ iter 120 515187926945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57243102994 ↔ P 515187926945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 149, value 2. -/
theorem cell16_meet : iter 149 57243102994 = iter 149 515187926945 := by
  decide +kernel
/-- Cell 17 at j = 758: u = 224419 + 758*262144 = 198929571, B = 114583432978, arrivals 102/178. -/
theorem cell17_arrivals :
    iter 102 114583432978 = 1 ∧ iter 178 1031250896801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114583432978 ↔ P 1031250896801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 177, value 2. -/
theorem cell17_meet : iter 177 114583432978 = iter 177 1031250896801 := by
  decide +kernel
/-- Cell 18 at j = 758: u = 93347 + 758*524288 = 397503651, B = 228962103058, arrivals 122/206. -/
theorem cell18_arrivals :
    iter 122 228962103058 = 1 ∧ iter 206 2060658927521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 228962103058 ↔ P 2060658927521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 205, value 2. -/
theorem cell18_meet : iter 205 228962103058 = iter 205 2060658927521 := by
  decide +kernel
/-- Cell 28 at j = 758: u = 409824419 + 758*452984832 = 343772327075, B = 198012860395282, arrivals 206/238. -/
theorem cell28_arrivals :
    iter 206 198012860395282 = 1 ∧ iter 238 1782115743557537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198012860395282 ↔ P 1782115743557537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 237, value 2. -/
theorem cell28_meet : iter 237 198012860395282 = iter 237 1782115743557537 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 758: [0, 1, 2, 3, 4, 6, 7, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 873298 ≠ iter k 7859681 ∧
    iter k 1747090 ≠ iter k 15723809 ∧
    iter k 3496978 ≠ iter k 31472801 ∧
    iter k 6992146 ≠ iter k 62929313 ∧
    iter k 13982482 ≠ iter k 125842337 ∧
    iter k 55942930 ≠ iter k 503486369 ∧
    iter k 111791890 ≠ iter k 1006127009 ∧
    iter k 894267154 ≠ iter k 8048404385 ∧
    iter k 14313352978 ≠ iter k 128820176801 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ758
