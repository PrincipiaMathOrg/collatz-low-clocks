set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3397.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3397, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3397 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3397.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3397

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










/-- Cell 0 at j = 3397: u = 0 + 3397*2 = 6794, B = 3913426, arrivals 133/160. -/
theorem cell0_arrivals :
    iter 133 3913426 = 1 ∧ iter 160 35220833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3913426 ↔ P 35220833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3913426 ≠ iter k 35220833 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3397: u = 1 + 3397*4 = 13589, B = 7827346, arrivals 104/142. -/
theorem cell1_arrivals :
    iter 104 7827346 = 1 ∧ iter 142 70446113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7827346 ↔ P 70446113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 7827346 = iter 141 70446113 := by
  decide +kernel
/-- Cell 2 at j = 3397: u = 7 + 3397*8 = 27183, B = 15657490, arrivals 119/189. -/
theorem cell2_arrivals :
    iter 119 15657490 = 1 ∧ iter 189 140917409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15657490 ↔ P 140917409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 15657490 = iter 188 140917409 := by
  decide +kernel
/-- Cell 3 at j = 3397: u = 11 + 3397*16 = 54363, B = 31313170, arrivals 117/190. -/
theorem cell3_arrivals :
    iter 117 31313170 = 1 ∧ iter 190 281818529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31313170 ↔ P 281818529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31313170 ≠ iter k 281818529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3397: u = 19 + 3397*32 = 108723, B = 62624530, arrivals 126/210. -/
theorem cell4_arrivals :
    iter 126 62624530 = 1 ∧ iter 210 563620769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62624530 ↔ P 563620769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 209, value 2. -/
theorem cell4_meet : iter 209 62624530 = iter 209 563620769 := by
  decide +kernel
/-- Cell 5 at j = 3397: u = 3 + 3397*64 = 217411, B = 125228818, arrivals 165/108. -/
theorem cell5_arrivals :
    iter 165 125228818 = 1 ∧ iter 108 1127059361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125228818 ↔ P 1127059361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 125228818 ≠ iter k 1127059361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3397: u = 99 + 3397*128 = 434915, B = 250511122, arrivals 93/158. -/
theorem cell6_arrivals :
    iter 93 250511122 = 1 ∧ iter 158 2254600097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250511122 ↔ P 2254600097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 250511122 ≠ iter k 2254600097 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3397: u = 35 + 3397*256 = 869667, B = 500928274, arrivals 213/213. -/
theorem cell7_arrivals :
    iter 213 500928274 = 1 ∧ iter 213 4508354465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500928274 ↔ P 4508354465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 99, value 15320. -/
theorem cell7_meet : iter 99 500928274 = iter 99 4508354465 := by
  decide +kernel
/-- Cell 8 at j = 3397: u = 419 + 3397*512 = 1739683, B = 1002057490, arrivals 141/233. -/
theorem cell8_arrivals :
    iter 141 1002057490 = 1 ∧ iter 233 9018517409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1002057490 ↔ P 9018517409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 232, value 2. -/
theorem cell8_meet : iter 232 1002057490 = iter 232 9018517409 := by
  decide +kernel
/-- Cell 9 at j = 3397: u = 675 + 3397*1024 = 3479203, B = 2004021010, arrivals 234/234. -/
theorem cell9_arrivals :
    iter 234 2004021010 = 1 ∧ iter 234 18036189089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2004021010 ↔ P 18036189089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 4766384. -/
theorem cell9_meet : iter 42 2004021010 = iter 42 18036189089 := by
  decide +kernel
/-- Cell 10 at j = 3397: u = 163 + 3397*2048 = 6957219, B = 4007358226, arrivals 170/197. -/
theorem cell10_arrivals :
    iter 170 4007358226 = 1 ∧ iter 197 36066224033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4007358226 ↔ P 36066224033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4007358226 ≠ iter k 36066224033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3397: u = 1187 + 3397*4096 = 13915299, B = 8015212306, arrivals 274/152. -/
theorem cell11_arrivals :
    iter 274 8015212306 = 1 ∧ iter 152 72136910753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8015212306 ↔ P 72136910753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 273, value 2. -/
theorem cell11_meet : iter 273 8015212306 = iter 273 72136910753 := by
  decide +kernel
/-- Cell 12 at j = 3397: u = 7331 + 3397*8192 = 27835555, B = 16033279762, arrivals 99/256. -/
theorem cell12_arrivals :
    iter 99 16033279762 = 1 ∧ iter 256 144299517857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16033279762 ↔ P 144299517857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16033279762 ≠ iter k 144299517857 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3397: u = 3235 + 3397*16384 = 55659683, B = 32059977490, arrivals 116/219. -/
theorem cell13_arrivals :
    iter 116 32059977490 = 1 ∧ iter 219 288539797409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32059977490 ↔ P 288539797409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32059977490 ≠ iter k 288539797409 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3397: u = 11427 + 3397*32768 = 111324323, B = 64122810130, arrivals 163/174. -/
theorem cell14_arrivals :
    iter 163 64122810130 = 1 ∧ iter 174 577105291169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64122810130 ↔ P 577105291169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64122810130 ≠ iter k 577105291169 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3397: u = 27811 + 3397*131072 = 445279395, B = 256480931602, arrivals 176/222. -/
theorem cell16_arrivals :
    iter 176 256480931602 = 1 ∧ iter 222 2308328384417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256480931602 ↔ P 2308328384417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 221, value 2. -/
theorem cell16_meet : iter 221 256480931602 = iter 221 2308328384417 := by
  decide +kernel
/-- Cell 17 at j = 3397: u = 224419 + 3397*262144 = 890727587, B = 513059090194, arrivals 242/150. -/
theorem cell17_arrivals :
    iter 242 513059090194 = 1 ∧ iter 150 4617531811745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513059090194 ↔ P 4617531811745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 513059090194 = iter 241 4617531811745 := by
  decide +kernel
/-- Cell 18 at j = 3397: u = 93347 + 3397*524288 = 1781099683, B = 1025913417490, arrivals 121/281. -/
theorem cell18_arrivals :
    iter 121 1025913417490 = 1 ∧ iter 281 9233220757409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025913417490 ↔ P 9233220757409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 280, value 2. -/
theorem cell18_meet : iter 280 1025913417490 = iter 280 9233220757409 := by
  decide +kernel
/-- Cell 28 at j = 3397: u = 409824419 + 3397*452984832 = 1539199298723, B = 886578796064530, arrivals 156/156. -/
theorem cell28_arrivals :
    iter 156 886578796064530 = 1 ∧ iter 156 7979209164580769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886578796064530 ↔ P 7979209164580769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 20849658536. -/
theorem cell28_meet : iter 55 886578796064530 = iter 55 7979209164580769 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3397: [0, 3, 5, 6, 10, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3913426 ≠ iter k 35220833 ∧
    iter k 31313170 ≠ iter k 281818529 ∧
    iter k 125228818 ≠ iter k 1127059361 ∧
    iter k 250511122 ≠ iter k 2254600097 ∧
    iter k 4007358226 ≠ iter k 36066224033 ∧
    iter k 16033279762 ≠ iter k 144299517857 ∧
    iter k 32059977490 ≠ iter k 288539797409 ∧
    iter k 64122810130 ≠ iter k 577105291169 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3397
