set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1986.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1986, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1986 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1986.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1986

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










/-- Cell 0 at j = 1986: u = 0 + 1986*2 = 3972, B = 2287954, arrivals 126/183. -/
theorem cell0_arrivals :
    iter 126 2287954 = 1 ∧ iter 183 20591585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2287954 ↔ P 20591585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2287954 ≠ iter k 20591585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1986: u = 1 + 1986*4 = 7945, B = 4576402, arrivals 57/57. -/
theorem cell1_arrivals :
    iter 57 4576402 = 1 ∧ iter 57 41187617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4576402 ↔ P 41187617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 229079. -/
theorem cell1_meet : iter 17 4576402 = iter 17 41187617 := by
  decide +kernel
/-- Cell 2 at j = 1986: u = 7 + 1986*8 = 15895, B = 9155602, arrivals 82/82. -/
theorem cell2_arrivals :
    iter 82 9155602 = 1 ∧ iter 82 82400417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9155602 ↔ P 82400417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 38, value 116138. -/
theorem cell2_meet : iter 38 9155602 = iter 38 82400417 := by
  decide +kernel
/-- Cell 3 at j = 1986: u = 11 + 1986*16 = 31787, B = 18309394, arrivals 129/91. -/
theorem cell3_arrivals :
    iter 129 18309394 = 1 ∧ iter 91 164784545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18309394 ↔ P 164784545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 128, value 2. -/
theorem cell3_meet : iter 128 18309394 = iter 128 164784545 := by
  decide +kernel
/-- Cell 4 at j = 1986: u = 19 + 1986*32 = 63571, B = 36616978, arrivals 149/168. -/
theorem cell4_arrivals :
    iter 149 36616978 = 1 ∧ iter 168 329552801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36616978 ↔ P 329552801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36616978 ≠ iter k 329552801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1986: u = 3 + 1986*64 = 127107, B = 73213714, arrivals 93/131. -/
theorem cell5_arrivals :
    iter 93 73213714 = 1 ∧ iter 131 658923425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73213714 ↔ P 658923425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 130, value 2. -/
theorem cell5_meet : iter 130 73213714 = iter 130 658923425 := by
  decide +kernel
/-- Cell 6 at j = 1986: u = 99 + 1986*128 = 254307, B = 146480914, arrivals 124/124. -/
theorem cell6_arrivals :
    iter 124 146480914 = 1 ∧ iter 124 1318328225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146480914 ↔ P 1318328225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 35234858. -/
theorem cell6_meet : iter 29 146480914 = iter 29 1318328225 := by
  decide +kernel
/-- Cell 7 at j = 1986: u = 35 + 1986*256 = 508451, B = 292867858, arrivals 163/87. -/
theorem cell7_arrivals :
    iter 163 292867858 = 1 ∧ iter 87 2635810721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292867858 ↔ P 2635810721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 162, value 2. -/
theorem cell7_meet : iter 162 292867858 = iter 162 2635810721 := by
  decide +kernel
/-- Cell 8 at j = 1986: u = 419 + 1986*512 = 1017251, B = 585936658, arrivals 218/161. -/
theorem cell8_arrivals :
    iter 218 585936658 = 1 ∧ iter 161 5273429921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585936658 ↔ P 5273429921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 585936658 ≠ iter k 5273429921 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1986: u = 675 + 1986*1024 = 2034339, B = 1171779346, arrivals 257/257. -/
theorem cell9_arrivals :
    iter 257 1171779346 = 1 ∧ iter 257 10546014113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1171779346 ↔ P 10546014113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 713464463. -/
theorem cell9_meet : iter 34 1171779346 = iter 34 10546014113 := by
  decide +kernel
/-- Cell 10 at j = 1986: u = 163 + 1986*2048 = 4067491, B = 2342874898, arrivals 174/155. -/
theorem cell10_arrivals :
    iter 174 2342874898 = 1 ∧ iter 155 21085874081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2342874898 ↔ P 21085874081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2342874898 ≠ iter k 21085874081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1986: u = 1187 + 1986*4096 = 8135843, B = 4686245650, arrivals 99/167. -/
theorem cell11_arrivals :
    iter 99 4686245650 = 1 ∧ iter 167 42176210849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4686245650 ↔ P 42176210849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 166, value 2. -/
theorem cell11_meet : iter 166 4686245650 = iter 166 42176210849 := by
  decide +kernel
/-- Cell 12 at j = 1986: u = 7331 + 1986*8192 = 16276643, B = 9375346450, arrivals 157/184. -/
theorem cell12_arrivals :
    iter 157 9375346450 = 1 ∧ iter 184 84378118049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9375346450 ↔ P 84378118049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9375346450 ≠ iter k 84378118049 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1986: u = 3235 + 1986*16384 = 32541859, B = 18744110866, arrivals 139/150. -/
theorem cell13_arrivals :
    iter 139 18744110866 = 1 ∧ iter 150 168696997793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18744110866 ↔ P 168696997793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18744110866 ≠ iter k 168696997793 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1986: u = 11427 + 1986*32768 = 65088675, B = 37491076882, arrivals 224/151. -/
theorem cell14_arrivals :
    iter 224 37491076882 = 1 ∧ iter 151 337419691937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37491076882 ↔ P 337419691937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37491076882 ≠ iter k 337419691937 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1986: u = 27811 + 1986*131072 = 260336803, B = 149953998610, arrivals 142/104. -/
theorem cell16_arrivals :
    iter 142 149953998610 = 1 ∧ iter 104 1349585987489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149953998610 ↔ P 1349585987489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 141, value 2. -/
theorem cell16_meet : iter 141 149953998610 = iter 141 1349585987489 := by
  decide +kernel
/-- Cell 17 at j = 1986: u = 224419 + 1986*262144 = 520842403, B = 300005224210, arrivals 143/265. -/
theorem cell17_arrivals :
    iter 143 300005224210 = 1 ∧ iter 265 2700047017889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300005224210 ↔ P 2700047017889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 264, value 2. -/
theorem cell17_meet : iter 264 300005224210 = iter 264 2700047017889 := by
  decide +kernel
/-- Cell 18 at j = 1986: u = 93347 + 1986*524288 = 1041329315, B = 599805685522, arrivals 144/255. -/
theorem cell18_arrivals :
    iter 144 599805685522 = 1 ∧ iter 255 5398251169697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599805685522 ↔ P 5398251169697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 599805685522 ≠ iter k 5398251169697 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1986: u = 409824419 + 1986*452984832 = 900037700771, B = 518421715644178, arrivals 195/195. -/
theorem cell28_arrivals :
    iter 195 518421715644178 = 1 ∧ iter 195 4665795440797601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518421715644178 ↔ P 4665795440797601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 1466311538. -/
theorem cell28_meet : iter 85 518421715644178 = iter 85 4665795440797601 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1986: [0, 4, 8, 10, 12, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2287954 ≠ iter k 20591585 ∧
    iter k 36616978 ≠ iter k 329552801 ∧
    iter k 585936658 ≠ iter k 5273429921 ∧
    iter k 2342874898 ≠ iter k 21085874081 ∧
    iter k 9375346450 ≠ iter k 84378118049 ∧
    iter k 18744110866 ≠ iter k 168696997793 ∧
    iter k 37491076882 ≠ iter k 337419691937 ∧
    iter k 599805685522 ≠ iter k 5398251169697 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1986
