set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3131.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3131, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3131 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3131.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3131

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










/-- Cell 0 at j = 3131: u = 0 + 3131*2 = 6262, B = 3606994, arrivals 95/179. -/
theorem cell0_arrivals :
    iter 95 3606994 = 1 ∧ iter 179 32462945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3606994 ↔ P 32462945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 178, value 2. -/
theorem cell0_meet : iter 178 3606994 = iter 178 32462945 := by
  decide +kernel
/-- Cell 1 at j = 3131: u = 1 + 3131*4 = 12525, B = 7214482, arrivals 53/96. -/
theorem cell1_arrivals :
    iter 53 7214482 = 1 ∧ iter 96 64930337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7214482 ↔ P 64930337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7214482 ≠ iter k 64930337 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3131: u = 7 + 3131*8 = 25055, B = 14431762, arrivals 81/154. -/
theorem cell2_arrivals :
    iter 81 14431762 = 1 ∧ iter 154 129885857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14431762 ↔ P 129885857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14431762 ≠ iter k 129885857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3131: u = 11 + 3131*16 = 50107, B = 28861714, arrivals 136/155. -/
theorem cell3_arrivals :
    iter 136 28861714 = 1 ∧ iter 155 259755425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28861714 ↔ P 259755425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 28861714 ≠ iter k 259755425 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3131: u = 19 + 3131*32 = 100211, B = 57721618, arrivals 278/183. -/
theorem cell4_arrivals :
    iter 278 57721618 = 1 ∧ iter 183 519494561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57721618 ↔ P 519494561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57721618 ≠ iter k 519494561 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3131: u = 3 + 3131*64 = 200387, B = 115422994, arrivals 122/157. -/
theorem cell5_arrivals :
    iter 122 115422994 = 1 ∧ iter 157 1038806945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115422994 ↔ P 1038806945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 115422994 ≠ iter k 1038806945 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3131: u = 99 + 3131*128 = 400867, B = 230899474, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 230899474 = 1 ∧ iter 139 2078095265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230899474 ↔ P 2078095265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 90, value 4961. -/
theorem cell6_meet : iter 90 230899474 = iter 90 2078095265 := by
  decide +kernel
/-- Cell 7 at j = 3131: u = 35 + 3131*256 = 801571, B = 461704978, arrivals 178/159. -/
theorem cell7_arrivals :
    iter 178 461704978 = 1 ∧ iter 159 4155344801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461704978 ↔ P 4155344801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 461704978 ≠ iter k 4155344801 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3131: u = 419 + 3131*512 = 1603491, B = 923610898, arrivals 103/171. -/
theorem cell8_arrivals :
    iter 103 923610898 = 1 ∧ iter 171 8312498081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923610898 ↔ P 8312498081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 923610898 = iter 170 8312498081 := by
  decide +kernel
/-- Cell 9 at j = 3131: u = 675 + 3131*1024 = 3206819, B = 1847127826, arrivals 161/188. -/
theorem cell9_arrivals :
    iter 161 1847127826 = 1 ∧ iter 188 16624150433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1847127826 ↔ P 16624150433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1847127826 ≠ iter k 16624150433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3131: u = 163 + 3131*2048 = 6412451, B = 3693571858, arrivals 162/127. -/
theorem cell10_arrivals :
    iter 162 3693571858 = 1 ∧ iter 127 33242146721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3693571858 ↔ P 33242146721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3693571858 ≠ iter k 33242146721 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3131: u = 1187 + 3131*4096 = 12825763, B = 7387639570, arrivals 128/144. -/
theorem cell11_arrivals :
    iter 128 7387639570 = 1 ∧ iter 144 66488756129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7387639570 ↔ P 66488756129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 143, value 2. -/
theorem cell11_meet : iter 143 7387639570 = iter 143 66488756129 := by
  decide +kernel
/-- Cell 12 at j = 3131: u = 7331 + 3131*8192 = 25656483, B = 14778134290, arrivals 91/175. -/
theorem cell12_arrivals :
    iter 91 14778134290 = 1 ∧ iter 175 133003208609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14778134290 ↔ P 133003208609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 174, value 2. -/
theorem cell12_meet : iter 174 14778134290 = iter 174 133003208609 := by
  decide +kernel
/-- Cell 13 at j = 3131: u = 3235 + 3131*16384 = 51301539, B = 29549686546, arrivals 192/268. -/
theorem cell13_arrivals :
    iter 192 29549686546 = 1 ∧ iter 268 265947178913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29549686546 ↔ P 265947178913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 267, value 2. -/
theorem cell13_meet : iter 267 29549686546 = iter 267 265947178913 := by
  decide +kernel
/-- Cell 14 at j = 3131: u = 11427 + 3131*32768 = 102608035, B = 59102228242, arrivals 193/231. -/
theorem cell14_arrivals :
    iter 193 59102228242 = 1 ∧ iter 231 531920054177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59102228242 ↔ P 531920054177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 230, value 2. -/
theorem cell14_meet : iter 230 59102228242 = iter 230 531920054177 := by
  decide +kernel
/-- Cell 16 at j = 3131: u = 27811 + 3131*131072 = 410414243, B = 236398604050, arrivals 252/252. -/
theorem cell16_arrivals :
    iter 252 236398604050 = 1 ∧ iter 252 2127587436449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236398604050 ↔ P 2127587436449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 468015338. -/
theorem cell16_meet : iter 28 236398604050 = iter 28 2127587436449 := by
  decide +kernel
/-- Cell 17 at j = 3131: u = 224419 + 3131*262144 = 820997283, B = 472894435090, arrivals 150/337. -/
theorem cell17_arrivals :
    iter 150 472894435090 = 1 ∧ iter 337 4256049915809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472894435090 ↔ P 4256049915809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 472894435090 ≠ iter k 4256049915809 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3131: u = 93347 + 3131*524288 = 1641639075, B = 945584107282, arrivals 170/208. -/
theorem cell18_arrivals :
    iter 170 945584107282 = 1 ∧ iter 208 8510256965537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945584107282 ↔ P 8510256965537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 207, value 2. -/
theorem cell18_meet : iter 207 945584107282 = iter 207 8510256965537 := by
  decide +kernel
/-- Cell 28 at j = 3131: u = 409824419 + 3131*452984832 = 1418705333411, B = 817174272044818, arrivals 240/186. -/
theorem cell28_arrivals :
    iter 240 817174272044818 = 1 ∧ iter 186 7354568448403361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 817174272044818 ↔ P 7354568448403361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 817174272044818 = iter 239 7354568448403361 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3131: [1, 2, 3, 4, 5, 7, 9, 10, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7214482 ≠ iter k 64930337 ∧
    iter k 14431762 ≠ iter k 129885857 ∧
    iter k 28861714 ≠ iter k 259755425 ∧
    iter k 57721618 ≠ iter k 519494561 ∧
    iter k 115422994 ≠ iter k 1038806945 ∧
    iter k 461704978 ≠ iter k 4155344801 ∧
    iter k 1847127826 ≠ iter k 16624150433 ∧
    iter k 3693571858 ≠ iter k 33242146721 ∧
    iter k 472894435090 ≠ iter k 4256049915809 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3131
