set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2560.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2560, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2560 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2560.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2560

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










/-- Cell 0 at j = 2560: u = 0 + 2560*2 = 5120, B = 2949202, arrivals 82/180. -/
theorem cell0_arrivals :
    iter 82 2949202 = 1 ∧ iter 180 26542817 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2949202 ↔ P 26542817 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 179, value 2. -/
theorem cell0_meet : iter 179 2949202 = iter 179 26542817 := by
  decide +kernel
/-- Cell 1 at j = 2560: u = 1 + 2560*4 = 10241, B = 5898898, arrivals 159/224. -/
theorem cell1_arrivals :
    iter 159 5898898 = 1 ∧ iter 224 53090081 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5898898 ↔ P 53090081 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5898898 ≠ iter k 53090081 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2560: u = 7 + 2560*8 = 20487, B = 11800594, arrivals 168/168. -/
theorem cell2_arrivals :
    iter 168 11800594 = 1 ∧ iter 168 106205345 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11800594 ↔ P 106205345 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 15788. -/
theorem cell2_meet : iter 46 11800594 = iter 46 106205345 := by
  decide +kernel
/-- Cell 3 at j = 2560: u = 11 + 2560*16 = 40971, B = 23599378, arrivals 161/207. -/
theorem cell3_arrivals :
    iter 161 23599378 = 1 ∧ iter 207 212394401 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23599378 ↔ P 212394401 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 206, value 2. -/
theorem cell3_meet : iter 206 23599378 = iter 206 212394401 := by
  decide +kernel
/-- Cell 4 at j = 2560: u = 19 + 2560*32 = 81939, B = 47196946, arrivals 162/208. -/
theorem cell4_arrivals :
    iter 162 47196946 = 1 ∧ iter 208 424772513 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47196946 ↔ P 424772513 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 207, value 2. -/
theorem cell4_meet : iter 207 47196946 = iter 207 424772513 := by
  decide +kernel
/-- Cell 5 at j = 2560: u = 3 + 2560*64 = 163843, B = 94373650, arrivals 163/163. -/
theorem cell5_arrivals :
    iter 163 94373650 = 1 ∧ iter 163 849362849 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94373650 ↔ P 849362849 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 37, value 88676. -/
theorem cell5_meet : iter 37 94373650 = iter 37 849362849 := by
  decide +kernel
/-- Cell 6 at j = 2560: u = 99 + 2560*128 = 327779, B = 188800786, arrivals 172/210. -/
theorem cell6_arrivals :
    iter 172 188800786 = 1 ∧ iter 210 1699207073 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188800786 ↔ P 1699207073 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 209, value 2. -/
theorem cell6_meet : iter 209 188800786 = iter 209 1699207073 := by
  decide +kernel
/-- Cell 7 at j = 2560: u = 35 + 2560*256 = 655395, B = 377507602, arrivals 146/146. -/
theorem cell7_arrivals :
    iter 146 377507602 = 1 ∧ iter 146 3397568417 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 377507602 ↔ P 3397568417 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37793387. -/
theorem cell7_meet : iter 16 377507602 = iter 16 3397568417 := by
  decide +kernel
/-- Cell 8 at j = 2560: u = 419 + 2560*512 = 1311139, B = 755216146, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 755216146 = 1 ∧ iter 104 6796945313 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 755216146 ↔ P 6796945313 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 56705168. -/
theorem cell8_meet : iter 18 755216146 = iter 18 6796945313 := by
  decide +kernel
/-- Cell 9 at j = 2560: u = 675 + 2560*1024 = 2622115, B = 1510338322, arrivals 91/167. -/
theorem cell9_arrivals :
    iter 91 1510338322 = 1 ∧ iter 167 13593044897 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1510338322 ↔ P 13593044897 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 166, value 2. -/
theorem cell9_meet : iter 166 1510338322 = iter 166 13593044897 := by
  decide +kernel
/-- Cell 10 at j = 2560: u = 163 + 2560*2048 = 5243043, B = 3019992850, arrivals 176/138. -/
theorem cell10_arrivals :
    iter 176 3019992850 = 1 ∧ iter 138 27179935649 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3019992850 ↔ P 27179935649 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 3019992850 = iter 175 27179935649 := by
  decide +kernel
/-- Cell 11 at j = 2560: u = 1187 + 2560*4096 = 10486947, B = 6040481554, arrivals 196/196. -/
theorem cell11_arrivals :
    iter 196 6040481554 = 1 ∧ iter 196 54364333985 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6040481554 ↔ P 54364333985 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 78, value 26999. -/
theorem cell11_meet : iter 78 6040481554 = iter 78 54364333985 := by
  decide +kernel
/-- Cell 12 at j = 2560: u = 7331 + 2560*8192 = 20978851, B = 12083818258, arrivals 170/132. -/
theorem cell12_arrivals :
    iter 170 12083818258 = 1 ∧ iter 132 108754364321 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12083818258 ↔ P 108754364321 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 169, value 2. -/
theorem cell12_meet : iter 169 12083818258 = iter 169 108754364321 := by
  decide +kernel
/-- Cell 13 at j = 2560: u = 3235 + 2560*16384 = 41946275, B = 24161054482, arrivals 236/236. -/
theorem cell13_arrivals :
    iter 236 24161054482 = 1 ∧ iter 236 217449490337 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24161054482 ↔ P 217449490337 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 38441. -/
theorem cell13_meet : iter 89 24161054482 = iter 89 217449490337 := by
  decide +kernel
/-- Cell 14 at j = 2560: u = 11427 + 2560*32768 = 83897507, B = 48324964114, arrivals 172/237. -/
theorem cell14_arrivals :
    iter 172 48324964114 = 1 ∧ iter 237 434924677025 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48324964114 ↔ P 434924677025 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48324964114 ≠ iter k 434924677025 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2560: u = 27811 + 2560*131072 = 335572131, B = 193289547538, arrivals 201/144. -/
theorem cell16_arrivals :
    iter 201 193289547538 = 1 ∧ iter 144 1739605927841 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193289547538 ↔ P 1739605927841 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 193289547538 ≠ iter k 1739605927841 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2560: u = 224419 + 2560*262144 = 671313059, B = 386676322066, arrivals 113/194. -/
theorem cell17_arrivals :
    iter 113 386676322066 = 1 ∧ iter 194 3480086898593 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 386676322066 ↔ P 3480086898593 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 386676322066 ≠ iter k 3480086898593 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2560: u = 93347 + 2560*524288 = 1342270627, B = 773147881234, arrivals 298/146. -/
theorem cell18_arrivals :
    iter 298 773147881234 = 1 ∧ iter 146 6958330931105 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 773147881234 ↔ P 6958330931105 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 297, value 2. -/
theorem cell18_meet : iter 297 773147881234 = iter 297 6958330931105 := by
  decide +kernel
/-- Cell 28 at j = 2560: u = 409824419 + 2560*452984832 = 1160050994339, B = 668189372739346, arrivals 151/273. -/
theorem cell28_arrivals :
    iter 151 668189372739346 = 1 ∧ iter 273 6013704354654113 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 668189372739346 ↔ P 6013704354654113 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 272, value 2. -/
theorem cell28_meet : iter 272 668189372739346 = iter 272 6013704354654113 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2560: [1, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5898898 ≠ iter k 53090081 ∧
    iter k 48324964114 ≠ iter k 434924677025 ∧
    iter k 193289547538 ≠ iter k 1739605927841 ∧
    iter k 386676322066 ≠ iter k 3480086898593 :=
  ⟨cell1_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2560
