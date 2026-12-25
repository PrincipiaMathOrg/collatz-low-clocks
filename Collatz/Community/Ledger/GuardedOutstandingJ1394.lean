set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1394.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1394, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1394 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1394.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1394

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










/-- Cell 0 at j = 1394: u = 0 + 1394*2 = 2788, B = 1605970, arrivals 81/65. -/
theorem cell0_arrivals :
    iter 81 1605970 = 1 ∧ iter 65 14453729 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1605970 ↔ P 14453729 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 80, value 2. -/
theorem cell0_meet : iter 80 1605970 = iter 80 14453729 := by
  decide +kernel
/-- Cell 1 at j = 1394: u = 1 + 1394*4 = 5577, B = 3212434, arrivals 98/136. -/
theorem cell1_arrivals :
    iter 98 3212434 = 1 ∧ iter 136 28911905 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3212434 ↔ P 28911905 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 135, value 2. -/
theorem cell1_meet : iter 135 3212434 = iter 135 28911905 := by
  decide +kernel
/-- Cell 2 at j = 1394: u = 7 + 1394*8 = 11159, B = 6427666, arrivals 110/164. -/
theorem cell2_arrivals :
    iter 110 6427666 = 1 ∧ iter 164 57848993 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6427666 ↔ P 57848993 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 163, value 2. -/
theorem cell2_meet : iter 163 6427666 = iter 163 57848993 := by
  decide +kernel
/-- Cell 3 at j = 1394: u = 11 + 1394*16 = 22315, B = 12853522, arrivals 138/138. -/
theorem cell3_arrivals :
    iter 138 12853522 = 1 ∧ iter 138 115681697 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12853522 ↔ P 115681697 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 2934812. -/
theorem cell3_meet : iter 37 12853522 = iter 37 115681697 := by
  decide +kernel
/-- Cell 4 at j = 1394: u = 19 + 1394*32 = 44627, B = 25705234, arrivals 93/101. -/
theorem cell4_arrivals :
    iter 93 25705234 = 1 ∧ iter 101 231347105 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25705234 ↔ P 231347105 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 100, value 2. -/
theorem cell4_meet : iter 100 25705234 = iter 100 231347105 := by
  decide +kernel
/-- Cell 5 at j = 1394: u = 3 + 1394*64 = 89219, B = 51390226, arrivals 102/102. -/
theorem cell5_arrivals :
    iter 102 51390226 = 1 ∧ iter 102 462512033 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51390226 ↔ P 462512033 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 2060255. -/
theorem cell5_meet : iter 30 51390226 = iter 30 462512033 := by
  decide +kernel
/-- Cell 6 at j = 1394: u = 99 + 1394*128 = 178531, B = 102833938, arrivals 87/198. -/
theorem cell6_arrivals :
    iter 87 102833938 = 1 ∧ iter 198 925505441 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102833938 ↔ P 925505441 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 102833938 ≠ iter k 925505441 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1394: u = 35 + 1394*256 = 356899, B = 205573906, arrivals 169/161. -/
theorem cell7_arrivals :
    iter 169 205573906 = 1 ∧ iter 161 1850165153 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205573906 ↔ P 1850165153 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 168, value 2. -/
theorem cell7_meet : iter 168 205573906 = iter 168 1850165153 := by
  decide +kernel
/-- Cell 8 at j = 1394: u = 419 + 1394*512 = 714147, B = 411348754, arrivals 200/200. -/
theorem cell8_arrivals :
    iter 200 411348754 = 1 ∧ iter 200 3702138785 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411348754 ↔ P 3702138785 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 69493484. -/
theorem cell8_meet : iter 20 411348754 = iter 20 3702138785 := by
  decide +kernel
/-- Cell 9 at j = 1394: u = 675 + 1394*1024 = 1428131, B = 822603538, arrivals 106/182. -/
theorem cell9_arrivals :
    iter 106 822603538 = 1 ∧ iter 182 7403431841 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822603538 ↔ P 7403431841 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 181, value 2. -/
theorem cell9_meet : iter 181 822603538 = iter 181 7403431841 := by
  decide +kernel
/-- Cell 10 at j = 1394: u = 163 + 1394*2048 = 2855075, B = 1644523282, arrivals 164/110. -/
theorem cell10_arrivals :
    iter 164 1644523282 = 1 ∧ iter 110 14800709537 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1644523282 ↔ P 14800709537 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 1644523282 = iter 163 14800709537 := by
  decide +kernel
/-- Cell 11 at j = 1394: u = 1187 + 1394*4096 = 5711011, B = 3289542418, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 3289542418 = 1 ∧ iter 176 29605881761 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3289542418 ↔ P 29605881761 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 111, value 53714. -/
theorem cell11_meet : iter 111 3289542418 = iter 111 29605881761 := by
  decide +kernel
/-- Cell 12 at j = 1394: u = 7331 + 1394*8192 = 11426979, B = 6581939986, arrivals 109/231. -/
theorem cell12_arrivals :
    iter 109 6581939986 = 1 ∧ iter 231 59237459873 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6581939986 ↔ P 59237459873 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 6581939986 = iter 230 59237459873 := by
  decide +kernel
/-- Cell 13 at j = 1394: u = 3235 + 1394*16384 = 22842531, B = 13157297938, arrivals 110/178. -/
theorem cell13_arrivals :
    iter 110 13157297938 = 1 ∧ iter 178 118415681441 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13157297938 ↔ P 118415681441 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 13157297938 = iter 177 118415681441 := by
  decide +kernel
/-- Cell 14 at j = 1394: u = 11427 + 1394*32768 = 45690019, B = 26317451026, arrivals 133/168. -/
theorem cell14_arrivals :
    iter 133 26317451026 = 1 ∧ iter 168 236857059233 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26317451026 ↔ P 236857059233 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26317451026 ≠ iter k 236857059233 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1394: u = 27811 + 1394*131072 = 182742179, B = 105259495186, arrivals 97/300. -/
theorem cell16_arrivals :
    iter 97 105259495186 = 1 ∧ iter 300 947335456673 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105259495186 ↔ P 947335456673 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 105259495186 ≠ iter k 947335456673 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1394: u = 224419 + 1394*262144 = 365653155, B = 210616217362, arrivals 152/182. -/
theorem cell17_arrivals :
    iter 152 210616217362 = 1 ∧ iter 182 1895545956257 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210616217362 ↔ P 1895545956257 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 210616217362 = iter 181 1895545956257 := by
  decide +kernel
/-- Cell 18 at j = 1394: u = 93347 + 1394*524288 = 730950819, B = 421027671826, arrivals 172/199. -/
theorem cell18_arrivals :
    iter 172 421027671826 = 1 ∧ iter 199 3789249046433 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421027671826 ↔ P 3789249046433 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 421027671826 ≠ iter k 3789249046433 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1394: u = 409824419 + 1394*452984832 = 631870680227, B = 363957511810834, arrivals 242/215. -/
theorem cell28_arrivals :
    iter 242 363957511810834 = 1 ∧ iter 215 3275617606297505 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 363957511810834 ↔ P 3275617606297505 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 363957511810834 ≠ iter k 3275617606297505 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 1394: [6, 14, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 102833938 ≠ iter k 925505441 ∧
    iter k 26317451026 ≠ iter k 236857059233 ∧
    iter k 105259495186 ≠ iter k 947335456673 ∧
    iter k 421027671826 ≠ iter k 3789249046433 ∧
    iter k 363957511810834 ≠ iter k 3275617606297505 :=
  ⟨cell6_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1394
