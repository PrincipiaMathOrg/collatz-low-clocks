set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3977.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3977, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3977 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3977.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3977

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










/-- Cell 0 at j = 3977: u = 0 + 3977*2 = 7954, B = 4581586, arrivals 165/127. -/
theorem cell0_arrivals :
    iter 165 4581586 = 1 ∧ iter 127 41234273 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4581586 ↔ P 41234273 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 164, value 2. -/
theorem cell0_meet : iter 164 4581586 = iter 164 41234273 := by
  decide +kernel
/-- Cell 1 at j = 3977: u = 1 + 3977*4 = 15909, B = 9163666, arrivals 147/147. -/
theorem cell1_arrivals :
    iter 147 9163666 = 1 ∧ iter 147 82472993 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9163666 ↔ P 82472993 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 10898. -/
theorem cell1_meet : iter 43 9163666 = iter 43 82472993 := by
  decide +kernel
/-- Cell 2 at j = 3977: u = 7 + 3977*8 = 31823, B = 18330130, arrivals 91/110. -/
theorem cell2_arrivals :
    iter 91 18330130 = 1 ∧ iter 110 164971169 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18330130 ↔ P 164971169 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18330130 ≠ iter k 164971169 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3977: u = 11 + 3977*16 = 63643, B = 36658450, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 36658450 = 1 ∧ iter 149 329926049 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36658450 ↔ P 329926049 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 21, value 9289649. -/
theorem cell3_meet : iter 21 36658450 = iter 21 329926049 := by
  decide +kernel
/-- Cell 4 at j = 3977: u = 19 + 3977*32 = 127283, B = 73315090, arrivals 131/188. -/
theorem cell4_arrivals :
    iter 131 73315090 = 1 ∧ iter 188 659835809 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73315090 ↔ P 659835809 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73315090 ≠ iter k 659835809 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3977: u = 3 + 3977*64 = 254531, B = 146609938, arrivals 254/254. -/
theorem cell5_arrivals :
    iter 254 146609938 = 1 ∧ iter 254 1319489441 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146609938 ↔ P 1319489441 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 1859726. -/
theorem cell5_meet : iter 38 146609938 = iter 38 1319489441 := by
  decide +kernel
/-- Cell 6 at j = 3977: u = 99 + 3977*128 = 509155, B = 293273362, arrivals 152/114. -/
theorem cell6_arrivals :
    iter 152 293273362 = 1 ∧ iter 114 2639460257 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 293273362 ↔ P 2639460257 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 151, value 2. -/
theorem cell6_meet : iter 151 293273362 = iter 151 2639460257 := by
  decide +kernel
/-- Cell 7 at j = 3977: u = 35 + 3977*256 = 1018147, B = 586452754, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 586452754 = 1 ∧ iter 172 5278074785 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 586452754 ↔ P 5278074785 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 88067243. -/
theorem cell7_meet : iter 17 586452754 = iter 17 5278074785 := by
  decide +kernel
/-- Cell 8 at j = 3977: u = 419 + 3977*512 = 2036643, B = 1173106450, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1173106450 = 1 ∧ iter 154 10557958049 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1173106450 ↔ P 10557958049 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 66061748. -/
theorem cell8_meet : iter 20 1173106450 = iter 20 10557958049 := by
  decide +kernel
/-- Cell 9 at j = 3977: u = 675 + 3977*1024 = 4073123, B = 2346118930, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2346118930 = 1 ∧ iter 136 21115070369 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2346118930 ↔ P 21115070369 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 66059102. -/
theorem cell9_meet : iter 21 2346118930 = iter 21 21115070369 := by
  decide +kernel
/-- Cell 10 at j = 3977: u = 163 + 3977*2048 = 8145059, B = 4691554066, arrivals 137/137. -/
theorem cell10_arrivals :
    iter 137 4691554066 = 1 ∧ iter 137 42223986593 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4691554066 ↔ P 42223986593 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 34, value 11755388. -/
theorem cell10_meet : iter 34 4691554066 = iter 34 42223986593 := by
  decide +kernel
/-- Cell 11 at j = 3977: u = 1187 + 3977*4096 = 16290979, B = 9383603986, arrivals 138/176. -/
theorem cell11_arrivals :
    iter 138 9383603986 = 1 ∧ iter 176 84452435873 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9383603986 ↔ P 84452435873 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 9383603986 = iter 175 84452435873 := by
  decide +kernel
/-- Cell 12 at j = 3977: u = 7331 + 3977*8192 = 32586915, B = 18770063122, arrivals 242/242. -/
theorem cell12_arrivals :
    iter 242 18770063122 = 1 ∧ iter 242 168930568097 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18770063122 ↔ P 168930568097 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 1195742. -/
theorem cell12_meet : iter 155 18770063122 = iter 155 168930568097 := by
  decide +kernel
/-- Cell 13 at j = 3977: u = 3235 + 3977*16384 = 65162403, B = 37533544210, arrivals 178/251. -/
theorem cell13_arrivals :
    iter 178 37533544210 = 1 ∧ iter 251 337801897889 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37533544210 ↔ P 337801897889 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37533544210 ≠ iter k 337801897889 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3977: u = 11427 + 3977*32768 = 130329763, B = 75069943570, arrivals 198/217. -/
theorem cell14_arrivals :
    iter 198 75069943570 = 1 ∧ iter 217 675629492129 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75069943570 ↔ P 675629492129 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75069943570 ≠ iter k 675629492129 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3977: u = 27811 + 3977*131072 = 521301155, B = 300269465362, arrivals 200/143. -/
theorem cell16_arrivals :
    iter 200 300269465362 = 1 ∧ iter 143 2702425188257 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300269465362 ↔ P 2702425188257 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 300269465362 ≠ iter k 2702425188257 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3977: u = 224419 + 3977*262144 = 1042771107, B = 600636157714, arrivals 163/147. -/
theorem cell17_arrivals :
    iter 163 600636157714 = 1 ∧ iter 147 5405725419425 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600636157714 ↔ P 5405725419425 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 162, value 2. -/
theorem cell17_meet : iter 162 600636157714 = iter 162 5405725419425 := by
  decide +kernel
/-- Cell 18 at j = 3977: u = 93347 + 3977*524288 = 2085186723, B = 1201067552530, arrivals 286/324. -/
theorem cell18_arrivals :
    iter 286 1201067552530 = 1 ∧ iter 324 10809607972769 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1201067552530 ↔ P 10809607972769 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 323, value 2. -/
theorem cell18_meet : iter 323 1201067552530 = iter 323 10809607972769 := by
  decide +kernel
/-- Cell 28 at j = 3977: u = 409824419 + 3977*452984832 = 1801930501283, B = 1037911968739090, arrivals 164/164. -/
theorem cell28_arrivals :
    iter 164 1037911968739090 = 1 ∧ iter 164 9341207718651809 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037911968739090 ↔ P 9341207718651809 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 487620566939. -/
theorem cell28_meet : iter 38 1037911968739090 = iter 38 9341207718651809 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3977: [2, 4, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18330130 ≠ iter k 164971169 ∧
    iter k 73315090 ≠ iter k 659835809 ∧
    iter k 37533544210 ≠ iter k 337801897889 ∧
    iter k 75069943570 ≠ iter k 675629492129 ∧
    iter k 300269465362 ≠ iter k 2702425188257 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3977
