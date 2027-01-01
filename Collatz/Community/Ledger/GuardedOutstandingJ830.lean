set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 830.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 830, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 830 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 830.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ830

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










/-- Cell 0 at j = 830: u = 0 + 830*2 = 1660, B = 956242, arrivals 93/131. -/
theorem cell0_arrivals :
    iter 93 956242 = 1 ∧ iter 131 8606177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956242 ↔ P 8606177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 130, value 2. -/
theorem cell0_meet : iter 130 956242 = iter 130 8606177 := by
  decide +kernel
/-- Cell 1 at j = 830: u = 1 + 830*4 = 3321, B = 1912978, arrivals 83/59. -/
theorem cell1_arrivals :
    iter 83 1912978 = 1 ∧ iter 59 17216801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1912978 ↔ P 17216801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 82, value 2. -/
theorem cell1_meet : iter 82 1912978 = iter 82 17216801 := by
  decide +kernel
/-- Cell 2 at j = 830: u = 7 + 830*8 = 6647, B = 3828754, arrivals 141/198. -/
theorem cell2_arrivals :
    iter 141 3828754 = 1 ∧ iter 198 34458785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3828754 ↔ P 34458785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3828754 ≠ iter k 34458785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 830: u = 11 + 830*16 = 13291, B = 7655698, arrivals 58/199. -/
theorem cell3_arrivals :
    iter 58 7655698 = 1 ∧ iter 199 68901281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7655698 ↔ P 68901281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7655698 ≠ iter k 68901281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 830: u = 19 + 830*32 = 26579, B = 15309586, arrivals 86/143. -/
theorem cell4_arrivals :
    iter 86 15309586 = 1 ∧ iter 143 137786273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15309586 ↔ P 137786273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15309586 ≠ iter k 137786273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 830: u = 3 + 830*64 = 53123, B = 30598930, arrivals 136/136. -/
theorem cell5_arrivals :
    iter 136 30598930 = 1 ∧ iter 136 275390369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30598930 ↔ P 275390369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 54, value 349724. -/
theorem cell5_meet : iter 54 30598930 = iter 54 275390369 := by
  decide +kernel
/-- Cell 6 at j = 830: u = 99 + 830*128 = 106339, B = 61251346, arrivals 140/91. -/
theorem cell6_arrivals :
    iter 140 61251346 = 1 ∧ iter 91 551262113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61251346 ↔ P 551262113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 61251346 ≠ iter k 551262113 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 830: u = 35 + 830*256 = 212515, B = 122408722, arrivals 127/65. -/
theorem cell7_arrivals :
    iter 127 122408722 = 1 ∧ iter 65 1101678497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122408722 ↔ P 1101678497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 126, value 2. -/
theorem cell7_meet : iter 126 122408722 = iter 126 1101678497 := by
  decide +kernel
/-- Cell 8 at j = 830: u = 419 + 830*512 = 425379, B = 245018386, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 245018386 = 1 ∧ iter 128 2205165473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245018386 ↔ P 2205165473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 27595694. -/
theorem cell8_meet : iter 19 245018386 = iter 19 2205165473 := by
  decide +kernel
/-- Cell 9 at j = 830: u = 675 + 830*1024 = 850595, B = 489942802, arrivals 121/129. -/
theorem cell9_arrivals :
    iter 121 489942802 = 1 ∧ iter 129 4409485217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489942802 ↔ P 4409485217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 128, value 2. -/
theorem cell9_meet : iter 128 489942802 = iter 128 4409485217 := by
  decide +kernel
/-- Cell 10 at j = 830: u = 163 + 830*2048 = 1700003, B = 979201810, arrivals 130/149. -/
theorem cell10_arrivals :
    iter 130 979201810 = 1 ∧ iter 149 8812816289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979201810 ↔ P 8812816289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 979201810 ≠ iter k 8812816289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 830: u = 1187 + 830*4096 = 3400867, B = 1958899474, arrivals 234/131. -/
theorem cell11_arrivals :
    iter 234 1958899474 = 1 ∧ iter 131 17630095265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1958899474 ↔ P 17630095265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1958899474 ≠ iter k 17630095265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 830: u = 7331 + 830*8192 = 6806691, B = 3920654098, arrivals 151/246. -/
theorem cell12_arrivals :
    iter 151 3920654098 = 1 ∧ iter 246 35285886881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3920654098 ↔ P 35285886881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3920654098 ≠ iter k 35285886881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 830: u = 3235 + 830*16384 = 13601955, B = 7834726162, arrivals 106/247. -/
theorem cell13_arrivals :
    iter 106 7834726162 = 1 ∧ iter 247 70512535457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7834726162 ↔ P 70512535457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7834726162 ≠ iter k 70512535457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 830: u = 11427 + 830*32768 = 27208867, B = 15672307474, arrivals 134/145. -/
theorem cell14_arrivals :
    iter 134 15672307474 = 1 ∧ iter 145 141050767265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15672307474 ↔ P 141050767265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15672307474 ≠ iter k 141050767265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 830: u = 27811 + 830*131072 = 108817571, B = 62678920978, arrivals 136/296. -/
theorem cell16_arrivals :
    iter 136 62678920978 = 1 ∧ iter 296 564110288801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62678920978 ↔ P 564110288801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 295, value 2. -/
theorem cell16_meet : iter 295 62678920978 = iter 295 564110288801 := by
  decide +kernel
/-- Cell 17 at j = 830: u = 224419 + 830*262144 = 217803939, B = 125455068946, arrivals 175/151. -/
theorem cell17_arrivals :
    iter 175 125455068946 = 1 ∧ iter 151 1129095620513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125455068946 ↔ P 1129095620513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 125455068946 = iter 174 1129095620513 := by
  decide +kernel
/-- Cell 18 at j = 830: u = 93347 + 830*524288 = 435252387, B = 250705374994, arrivals 138/176. -/
theorem cell18_arrivals :
    iter 138 250705374994 = 1 ∧ iter 176 2256348374945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250705374994 ↔ P 2256348374945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 175, value 2. -/
theorem cell18_meet : iter 175 250705374994 = iter 175 2256348374945 := by
  decide +kernel
/-- Cell 28 at j = 830: u = 409824419 + 830*452984832 = 376387234979, B = 216799047347986, arrivals 219/219. -/
theorem cell28_arrivals :
    iter 219 216799047347986 = 1 ∧ iter 219 1951191426131873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216799047347986 ↔ P 1951191426131873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 47852030. -/
theorem cell28_meet : iter 76 216799047347986 = iter 76 1951191426131873 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 830: [2, 3, 4, 6, 10, 11, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3828754 ≠ iter k 34458785 ∧
    iter k 7655698 ≠ iter k 68901281 ∧
    iter k 15309586 ≠ iter k 137786273 ∧
    iter k 61251346 ≠ iter k 551262113 ∧
    iter k 979201810 ≠ iter k 8812816289 ∧
    iter k 1958899474 ≠ iter k 17630095265 ∧
    iter k 3920654098 ≠ iter k 35285886881 ∧
    iter k 7834726162 ≠ iter k 70512535457 ∧
    iter k 15672307474 ≠ iter k 141050767265 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ830
