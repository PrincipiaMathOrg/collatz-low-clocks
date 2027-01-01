set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3631.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3631, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3631 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3631.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3631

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










/-- Cell 0 at j = 3631: u = 0 + 3631*2 = 7262, B = 4182994, arrivals 92/119. -/
theorem cell0_arrivals :
    iter 92 4182994 = 1 ∧ iter 119 37646945 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4182994 ↔ P 37646945 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4182994 ≠ iter k 37646945 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3631: u = 1 + 3631*4 = 14525, B = 8366482, arrivals 55/93. -/
theorem cell1_arrivals :
    iter 55 8366482 = 1 ∧ iter 93 75298337 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8366482 ↔ P 75298337 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 92, value 2. -/
theorem cell1_meet : iter 92 8366482 = iter 92 75298337 := by
  decide +kernel
/-- Cell 2 at j = 3631: u = 7 + 3631*8 = 29055, B = 16735762, arrivals 178/121. -/
theorem cell2_arrivals :
    iter 178 16735762 = 1 ∧ iter 121 150621857 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16735762 ↔ P 150621857 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16735762 ≠ iter k 150621857 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3631: u = 11 + 3631*16 = 58107, B = 33469714, arrivals 95/171. -/
theorem cell3_arrivals :
    iter 95 33469714 = 1 ∧ iter 171 301227425 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33469714 ↔ P 301227425 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 33469714 = iter 170 301227425 := by
  decide +kernel
/-- Cell 4 at j = 3631: u = 19 + 3631*32 = 116211, B = 66937618, arrivals 180/180. -/
theorem cell4_arrivals :
    iter 180 66937618 = 1 ∧ iter 180 602438561 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66937618 ↔ P 602438561 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 48, value 1813448. -/
theorem cell4_meet : iter 48 66937618 = iter 48 602438561 := by
  decide +kernel
/-- Cell 5 at j = 3631: u = 3 + 3631*64 = 232387, B = 133854994, arrivals 181/97. -/
theorem cell5_arrivals :
    iter 181 133854994 = 1 ∧ iter 97 1204694945 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133854994 ↔ P 1204694945 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 180, value 2. -/
theorem cell5_meet : iter 180 133854994 = iter 180 1204694945 := by
  decide +kernel
/-- Cell 6 at j = 3631: u = 99 + 3631*128 = 464867, B = 267763474, arrivals 109/209. -/
theorem cell6_arrivals :
    iter 109 267763474 = 1 ∧ iter 209 2409871265 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267763474 ↔ P 2409871265 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 208, value 2. -/
theorem cell6_meet : iter 208 267763474 = iter 208 2409871265 := by
  decide +kernel
/-- Cell 7 at j = 3631: u = 35 + 3631*256 = 929571, B = 535432978, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 535432978 = 1 ∧ iter 137 4818896801 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535432978 ↔ P 4818896801 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 120608453. -/
theorem cell7_meet : iter 18 535432978 = iter 18 4818896801 := by
  decide +kernel
/-- Cell 8 at j = 3631: u = 419 + 3631*512 = 1859491, B = 1071066898, arrivals 130/100. -/
theorem cell8_arrivals :
    iter 130 1071066898 = 1 ∧ iter 100 9639602081 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071066898 ↔ P 9639602081 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 129, value 2. -/
theorem cell8_meet : iter 129 1071066898 = iter 129 9639602081 := by
  decide +kernel
/-- Cell 9 at j = 3631: u = 675 + 3631*1024 = 3718819, B = 2142039826, arrivals 101/150. -/
theorem cell9_arrivals :
    iter 101 2142039826 = 1 ∧ iter 150 19278358433 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2142039826 ↔ P 19278358433 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2142039826 ≠ iter k 19278358433 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3631: u = 163 + 3631*2048 = 7436451, B = 4283395858, arrivals 102/148. -/
theorem cell10_arrivals :
    iter 102 4283395858 = 1 ∧ iter 148 38550562721 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4283395858 ↔ P 38550562721 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 4283395858 = iter 147 38550562721 := by
  decide +kernel
/-- Cell 11 at j = 3631: u = 1187 + 3631*4096 = 14873763, B = 8567287570, arrivals 225/206. -/
theorem cell11_arrivals :
    iter 225 8567287570 = 1 ∧ iter 206 77105588129 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8567287570 ↔ P 77105588129 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8567287570 ≠ iter k 77105588129 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3631: u = 7331 + 3631*8192 = 29752483, B = 17137430290, arrivals 188/188. -/
theorem cell12_arrivals :
    iter 188 17137430290 = 1 ∧ iter 188 154236872609 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17137430290 ↔ P 154236872609 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 76, value 919169. -/
theorem cell12_meet : iter 76 17137430290 = iter 76 154236872609 := by
  decide +kernel
/-- Cell 13 at j = 3631: u = 3235 + 3631*16384 = 59493539, B = 34268278546, arrivals 352/208. -/
theorem cell13_arrivals :
    iter 352 34268278546 = 1 ∧ iter 208 308414506913 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34268278546 ↔ P 308414506913 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 351, value 2. -/
theorem cell13_meet : iter 351 34268278546 = iter 351 308414506913 := by
  decide +kernel
/-- Cell 14 at j = 3631: u = 11427 + 3631*32768 = 118992035, B = 68539412242, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 68539412242 = 1 ∧ iter 190 616854710177 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68539412242 ↔ P 616854710177 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 172, value 101. -/
theorem cell14_meet : iter 172 68539412242 = iter 172 616854710177 := by
  decide +kernel
/-- Cell 16 at j = 3631: u = 27811 + 3631*131072 = 475950243, B = 274147340050, arrivals 211/211. -/
theorem cell16_arrivals :
    iter 211 274147340050 = 1 ∧ iter 211 2467326060449 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274147340050 ↔ P 2467326060449 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 49, value 5094020. -/
theorem cell16_meet : iter 49 274147340050 = iter 49 2467326060449 := by
  decide +kernel
/-- Cell 17 at j = 3631: u = 224419 + 3631*262144 = 952069283, B = 548391907090, arrivals 139/139. -/
theorem cell17_arrivals :
    iter 139 548391907090 = 1 ∧ iter 139 4935527163809 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548391907090 ↔ P 4935527163809 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 116, value 1154. -/
theorem cell17_meet : iter 116 548391907090 = iter 116 4935527163809 := by
  decide +kernel
/-- Cell 18 at j = 3631: u = 93347 + 3631*524288 = 1903783075, B = 1096579051282, arrivals 251/159. -/
theorem cell18_arrivals :
    iter 251 1096579051282 = 1 ∧ iter 159 9869211461537 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096579051282 ↔ P 9869211461537 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 250, value 2. -/
theorem cell18_meet : iter 250 1096579051282 = iter 250 9869211461537 := by
  decide +kernel
/-- Cell 28 at j = 3631: u = 409824419 + 3631*452984832 = 1645197749411, B = 947633903660818, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 947633903660818 = 1 ∧ iter 199 8528705132947361 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947633903660818 ↔ P 8528705132947361 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 86, value 446716925. -/
theorem cell28_meet : iter 86 947633903660818 = iter 86 8528705132947361 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3631: [0, 2, 9, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4182994 ≠ iter k 37646945 ∧
    iter k 16735762 ≠ iter k 150621857 ∧
    iter k 2142039826 ≠ iter k 19278358433 ∧
    iter k 8567287570 ≠ iter k 77105588129 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3631
