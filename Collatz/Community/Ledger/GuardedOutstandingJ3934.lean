set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3934.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3934, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3934 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3934.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3934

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










/-- Cell 0 at j = 3934: u = 0 + 3934*2 = 7868, B = 4532050, arrivals 100/100. -/
theorem cell0_arrivals :
    iter 100 4532050 = 1 ∧ iter 100 40788449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4532050 ↔ P 40788449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 8721209. -/
theorem cell0_meet : iter 26 4532050 = iter 26 40788449 := by
  decide +kernel
/-- Cell 1 at j = 3934: u = 1 + 3934*4 = 15737, B = 9064594, arrivals 93/120. -/
theorem cell1_arrivals :
    iter 93 9064594 = 1 ∧ iter 120 81581345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9064594 ↔ P 81581345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9064594 ≠ iter k 81581345 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3934: u = 7 + 3934*8 = 31479, B = 18131986, arrivals 167/129. -/
theorem cell2_arrivals :
    iter 167 18131986 = 1 ∧ iter 129 163187873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18131986 ↔ P 163187873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18131986 = iter 166 163187873 := by
  decide +kernel
/-- Cell 3 at j = 3934: u = 11 + 3934*16 = 62955, B = 36262162, arrivals 168/168. -/
theorem cell3_arrivals :
    iter 168 36262162 = 1 ∧ iter 168 326359457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36262162 ↔ P 326359457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 8722586. -/
theorem cell3_meet : iter 29 36262162 = iter 29 326359457 := by
  decide +kernel
/-- Cell 4 at j = 3934: u = 19 + 3934*32 = 125907, B = 72522514, arrivals 142/131. -/
theorem cell4_arrivals :
    iter 142 72522514 = 1 ∧ iter 131 652702625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72522514 ↔ P 652702625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 72522514 ≠ iter k 652702625 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3934: u = 3 + 3934*64 = 251779, B = 145024786, arrivals 143/143. -/
theorem cell5_arrivals :
    iter 143 145024786 = 1 ∧ iter 143 1305223073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145024786 ↔ P 1305223073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 57, value 23024. -/
theorem cell5_meet : iter 57 145024786 = iter 57 1305223073 := by
  decide +kernel
/-- Cell 6 at j = 3934: u = 99 + 3934*128 = 503651, B = 290103058, arrivals 133/236. -/
theorem cell6_arrivals :
    iter 133 290103058 = 1 ∧ iter 236 2610927521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 290103058 ↔ P 2610927521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 290103058 ≠ iter k 2610927521 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3934: u = 35 + 3934*256 = 1007139, B = 580112146, arrivals 145/126. -/
theorem cell7_arrivals :
    iter 145 580112146 = 1 ∧ iter 126 5221009313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580112146 ↔ P 5221009313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 580112146 ≠ iter k 5221009313 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3934: u = 419 + 3934*512 = 2014627, B = 1160425234, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1160425234 = 1 ∧ iter 173 10443827105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1160425234 ↔ P 10443827105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 130695248. -/
theorem cell8_meet : iter 19 1160425234 = iter 19 10443827105 := by
  decide +kernel
/-- Cell 9 at j = 3934: u = 675 + 3934*1024 = 4029091, B = 2320756498, arrivals 155/109. -/
theorem cell9_arrivals :
    iter 155 2320756498 = 1 ∧ iter 109 20886808481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2320756498 ↔ P 20886808481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 154, value 2. -/
theorem cell9_meet : iter 154 2320756498 = iter 154 20886808481 := by
  decide +kernel
/-- Cell 10 at j = 3934: u = 163 + 3934*2048 = 8056995, B = 4640829202, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4640829202 = 1 ∧ iter 148 41767462817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4640829202 ↔ P 41767462817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 77, value 4610. -/
theorem cell10_meet : iter 77 4640829202 = iter 77 41767462817 := by
  decide +kernel
/-- Cell 11 at j = 3934: u = 1187 + 3934*4096 = 16114851, B = 9282154258, arrivals 130/130. -/
theorem cell11_arrivals :
    iter 130 9282154258 = 1 ∧ iter 130 83539388321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9282154258 ↔ P 83539388321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 73506197. -/
theorem cell11_meet : iter 26 9282154258 = iter 26 83539388321 := by
  decide +kernel
/-- Cell 12 at j = 3934: u = 7331 + 3934*8192 = 32234659, B = 18567163666, arrivals 112/215. -/
theorem cell12_arrivals :
    iter 112 18567163666 = 1 ∧ iter 215 167104472993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18567163666 ↔ P 167104472993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18567163666 ≠ iter k 167104472993 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3934: u = 3235 + 3934*16384 = 64457891, B = 37127745298, arrivals 113/178. -/
theorem cell13_arrivals :
    iter 113 37127745298 = 1 ∧ iter 178 334149707681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37127745298 ↔ P 334149707681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37127745298 ≠ iter k 334149707681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3934: u = 11427 + 3934*32768 = 128920739, B = 74258345746, arrivals 160/141. -/
theorem cell14_arrivals :
    iter 160 74258345746 = 1 ∧ iter 141 668325111713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74258345746 ↔ P 668325111713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 74258345746 ≠ iter k 668325111713 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3934: u = 27811 + 3934*131072 = 515665059, B = 297023074066, arrivals 127/219. -/
theorem cell16_arrivals :
    iter 127 297023074066 = 1 ∧ iter 219 2673207666593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 297023074066 ↔ P 2673207666593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 218, value 2. -/
theorem cell16_meet : iter 218 297023074066 = iter 218 2673207666593 := by
  decide +kernel
/-- Cell 17 at j = 3934: u = 224419 + 3934*262144 = 1031498915, B = 594143375122, arrivals 144/228. -/
theorem cell17_arrivals :
    iter 144 594143375122 = 1 ∧ iter 228 5347290376097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594143375122 ↔ P 5347290376097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 594143375122 = iter 227 5347290376097 := by
  decide +kernel
/-- Cell 18 at j = 3934: u = 93347 + 3934*524288 = 2062642339, B = 1188081987346, arrivals 129/243. -/
theorem cell18_arrivals :
    iter 129 1188081987346 = 1 ∧ iter 243 10692737886113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1188081987346 ↔ P 10692737886113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 242, value 2. -/
theorem cell18_meet : iter 242 1188081987346 = iter 242 10692737886113 := by
  decide +kernel
/-- Cell 28 at j = 3934: u = 409824419 + 3934*452984832 = 1782452153507, B = 1026692440420114, arrivals 188/169. -/
theorem cell28_arrivals :
    iter 188 1026692440420114 = 1 ∧ iter 169 9240231963781025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026692440420114 ↔ P 9240231963781025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1026692440420114 ≠ iter k 9240231963781025 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3934: [1, 4, 6, 7, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9064594 ≠ iter k 81581345 ∧
    iter k 72522514 ≠ iter k 652702625 ∧
    iter k 290103058 ≠ iter k 2610927521 ∧
    iter k 580112146 ≠ iter k 5221009313 ∧
    iter k 18567163666 ≠ iter k 167104472993 ∧
    iter k 37127745298 ≠ iter k 334149707681 ∧
    iter k 74258345746 ≠ iter k 668325111713 ∧
    iter k 1026692440420114 ≠ iter k 9240231963781025 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3934
