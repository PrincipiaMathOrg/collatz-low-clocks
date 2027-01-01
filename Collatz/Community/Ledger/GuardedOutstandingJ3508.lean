set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3508.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3508, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3508 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3508.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3508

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










/-- Cell 0 at j = 3508: u = 0 + 3508*2 = 7016, B = 4041298, arrivals 122/168. -/
theorem cell0_arrivals :
    iter 122 4041298 = 1 ∧ iter 168 36371681 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4041298 ↔ P 36371681 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 167, value 2. -/
theorem cell0_meet : iter 167 4041298 = iter 167 36371681 := by
  decide +kernel
/-- Cell 1 at j = 3508: u = 1 + 3508*4 = 14033, B = 8083090, arrivals 66/85. -/
theorem cell1_arrivals :
    iter 66 8083090 = 1 ∧ iter 85 72747809 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8083090 ↔ P 72747809 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8083090 ≠ iter k 72747809 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3508: u = 7 + 3508*8 = 28071, B = 16168978, arrivals 86/86. -/
theorem cell2_arrivals :
    iter 86 16168978 = 1 ∧ iter 86 145520801 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16168978 ↔ P 145520801 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 49, value 902. -/
theorem cell2_meet : iter 49 16168978 = iter 49 145520801 := by
  decide +kernel
/-- Cell 3 at j = 3508: u = 11 + 3508*16 = 56139, B = 32336146, arrivals 152/144. -/
theorem cell3_arrivals :
    iter 152 32336146 = 1 ∧ iter 144 291025313 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32336146 ↔ P 291025313 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 151, value 2. -/
theorem cell3_meet : iter 151 32336146 = iter 151 291025313 := by
  decide +kernel
/-- Cell 4 at j = 3508: u = 19 + 3508*32 = 112275, B = 64670482, arrivals 153/237. -/
theorem cell4_arrivals :
    iter 153 64670482 = 1 ∧ iter 237 582034337 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64670482 ↔ P 582034337 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 236, value 2. -/
theorem cell4_meet : iter 236 64670482 = iter 236 582034337 := by
  decide +kernel
/-- Cell 5 at j = 3508: u = 3 + 3508*64 = 224515, B = 129320722, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 129320722 = 1 ∧ iter 100 1163886497 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129320722 ↔ P 1163886497 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 4608461. -/
theorem cell5_meet : iter 27 129320722 = iter 27 1163886497 := by
  decide +kernel
/-- Cell 6 at j = 3508: u = 99 + 3508*128 = 449123, B = 258694930, arrivals 90/155. -/
theorem cell6_arrivals :
    iter 90 258694930 = 1 ∧ iter 155 2328254369 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258694930 ↔ P 2328254369 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 258694930 ≠ iter k 2328254369 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3508: u = 35 + 3508*256 = 898083, B = 517295890, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 517295890 = 1 ∧ iter 148 4655663009 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517295890 ↔ P 4655663009 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 51788000. -/
theorem cell7_meet : iter 16 517295890 = iter 16 4655663009 := by
  decide +kernel
/-- Cell 8 at j = 3508: u = 419 + 3508*512 = 1796515, B = 1034792722, arrivals 157/92. -/
theorem cell8_arrivals :
    iter 157 1034792722 = 1 ∧ iter 92 9313134497 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034792722 ↔ P 9313134497 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1034792722 ≠ iter k 9313134497 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3508: u = 675 + 3508*1024 = 3592867, B = 2069491474, arrivals 169/169. -/
theorem cell9_arrivals :
    iter 169 2069491474 = 1 ∧ iter 169 18625423265 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2069491474 ↔ P 18625423265 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 64, value 623657. -/
theorem cell9_meet : iter 64 2069491474 = iter 64 18625423265 := by
  decide +kernel
/-- Cell 10 at j = 3508: u = 163 + 3508*2048 = 7184547, B = 4138299154, arrivals 178/197. -/
theorem cell10_arrivals :
    iter 178 4138299154 = 1 ∧ iter 197 37244692385 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4138299154 ↔ P 37244692385 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4138299154 ≠ iter k 37244692385 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3508: u = 1187 + 3508*4096 = 14369955, B = 8277094162, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 8277094162 = 1 ∧ iter 179 74493847457 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8277094162 ↔ P 74493847457 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 87396050. -/
theorem cell11_meet : iter 24 8277094162 = iter 24 74493847457 := by
  decide +kernel
/-- Cell 12 at j = 3508: u = 7331 + 3508*8192 = 28744867, B = 16557043474, arrivals 156/172. -/
theorem cell12_arrivals :
    iter 156 16557043474 = 1 ∧ iter 172 149013391265 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16557043474 ↔ P 149013391265 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 171, value 2. -/
theorem cell12_meet : iter 171 16557043474 = iter 171 149013391265 := by
  decide +kernel
/-- Cell 13 at j = 3508: u = 3235 + 3508*16384 = 57478307, B = 33107504914, arrivals 200/200. -/
theorem cell13_arrivals :
    iter 200 33107504914 = 1 ∧ iter 200 297967544225 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33107504914 ↔ P 297967544225 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 118, value 470. -/
theorem cell13_meet : iter 118 33107504914 = iter 118 297967544225 := by
  decide +kernel
/-- Cell 14 at j = 3508: u = 11427 + 3508*32768 = 114961571, B = 66217864978, arrivals 220/158. -/
theorem cell14_arrivals :
    iter 220 66217864978 = 1 ∧ iter 158 595960784801 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66217864978 ↔ P 595960784801 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 219, value 2. -/
theorem cell14_meet : iter 219 66217864978 = iter 219 595960784801 := by
  decide +kernel
/-- Cell 16 at j = 3508: u = 27811 + 3508*131072 = 459828387, B = 264861150994, arrivals 203/371. -/
theorem cell16_arrivals :
    iter 203 264861150994 = 1 ∧ iter 371 2383750358945 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264861150994 ↔ P 2383750358945 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 370, value 2. -/
theorem cell16_meet : iter 370 264861150994 = iter 370 2383750358945 := by
  decide +kernel
/-- Cell 17 at j = 3508: u = 224419 + 3508*262144 = 919825571, B = 529819528978, arrivals 161/261. -/
theorem cell17_arrivals :
    iter 161 529819528978 = 1 ∧ iter 261 4768375760801 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529819528978 ↔ P 4768375760801 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 260, value 2. -/
theorem cell17_meet : iter 260 529819528978 = iter 260 4768375760801 := by
  decide +kernel
/-- Cell 18 at j = 3508: u = 93347 + 3508*524288 = 1839295651, B = 1059434295058, arrivals 270/186. -/
theorem cell18_arrivals :
    iter 270 1059434295058 = 1 ∧ iter 186 9534908655521 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059434295058 ↔ P 9534908655521 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 269, value 2. -/
theorem cell18_meet : iter 269 1059434295058 = iter 269 9534908655521 := by
  decide +kernel
/-- Cell 28 at j = 3508: u = 409824419 + 3508*452984832 = 1589480615075, B = 915540834283282, arrivals 275/275. -/
theorem cell28_arrivals :
    iter 275 915540834283282 = 1 ∧ iter 275 8239867508549537 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915540834283282 ↔ P 8239867508549537 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 173, value 667424. -/
theorem cell28_meet : iter 173 915540834283282 = iter 173 8239867508549537 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3508: [1, 6, 8, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8083090 ≠ iter k 72747809 ∧
    iter k 258694930 ≠ iter k 2328254369 ∧
    iter k 1034792722 ≠ iter k 9313134497 ∧
    iter k 4138299154 ≠ iter k 37244692385 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3508
