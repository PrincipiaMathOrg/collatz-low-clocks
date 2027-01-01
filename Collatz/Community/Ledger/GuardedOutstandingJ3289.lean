set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3289.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3289, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3289 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3289.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3289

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










/-- Cell 0 at j = 3289: u = 0 + 3289*2 = 6578, B = 3789010, arrivals 76/103. -/
theorem cell0_arrivals :
    iter 76 3789010 = 1 ∧ iter 103 34101089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3789010 ↔ P 34101089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3789010 ≠ iter k 34101089 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3289: u = 1 + 3289*4 = 13157, B = 7578514, arrivals 88/172. -/
theorem cell1_arrivals :
    iter 88 7578514 = 1 ∧ iter 172 68206625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7578514 ↔ P 68206625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 171, value 2. -/
theorem cell1_meet : iter 171 7578514 = iter 171 68206625 := by
  decide +kernel
/-- Cell 2 at j = 3289: u = 7 + 3289*8 = 26319, B = 15159826, arrivals 143/73. -/
theorem cell2_arrivals :
    iter 143 15159826 = 1 ∧ iter 73 136438433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15159826 ↔ P 136438433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 15159826 = iter 142 136438433 := by
  decide +kernel
/-- Cell 3 at j = 3289: u = 11 + 3289*16 = 52635, B = 30317842, arrivals 174/155. -/
theorem cell3_arrivals :
    iter 174 30317842 = 1 ∧ iter 155 272860577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30317842 ↔ P 272860577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30317842 ≠ iter k 272860577 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3289: u = 19 + 3289*32 = 105267, B = 60633874, arrivals 107/91. -/
theorem cell4_arrivals :
    iter 107 60633874 = 1 ∧ iter 91 545704865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60633874 ↔ P 545704865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 106, value 2. -/
theorem cell4_meet : iter 106 60633874 = iter 106 545704865 := by
  decide +kernel
/-- Cell 5 at j = 3289: u = 3 + 3289*64 = 210499, B = 121247506, arrivals 119/157. -/
theorem cell5_arrivals :
    iter 119 121247506 = 1 ∧ iter 157 1091227553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121247506 ↔ P 1091227553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 121247506 = iter 156 1091227553 := by
  decide +kernel
/-- Cell 6 at j = 3289: u = 99 + 3289*128 = 421091, B = 242548498, arrivals 166/93. -/
theorem cell6_arrivals :
    iter 166 242548498 = 1 ∧ iter 93 2182936481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 242548498 ↔ P 2182936481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 242548498 ≠ iter k 2182936481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3289: u = 35 + 3289*256 = 842019, B = 485003026, arrivals 251/251. -/
theorem cell7_arrivals :
    iter 251 485003026 = 1 ∧ iter 251 4365027233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 485003026 ↔ P 4365027233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 72832601. -/
theorem cell7_meet : iter 17 485003026 = iter 17 4365027233 := by
  decide +kernel
/-- Cell 8 at j = 3289: u = 419 + 3289*512 = 1684387, B = 970206994, arrivals 111/95. -/
theorem cell8_arrivals :
    iter 111 970206994 = 1 ∧ iter 95 8731862945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 970206994 ↔ P 8731862945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 110, value 2. -/
theorem cell8_meet : iter 110 970206994 = iter 110 8731862945 := by
  decide +kernel
/-- Cell 9 at j = 3289: u = 675 + 3289*1024 = 3368611, B = 1940320018, arrivals 112/80. -/
theorem cell9_arrivals :
    iter 112 1940320018 = 1 ∧ iter 80 17462880161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1940320018 ↔ P 17462880161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 111, value 2. -/
theorem cell9_meet : iter 111 1940320018 = iter 111 17462880161 := by
  decide +kernel
/-- Cell 10 at j = 3289: u = 163 + 3289*2048 = 6736035, B = 3879956242, arrivals 143/181. -/
theorem cell10_arrivals :
    iter 143 3879956242 = 1 ∧ iter 181 34919606177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3879956242 ↔ P 34919606177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 180, value 2. -/
theorem cell10_meet : iter 180 3879956242 = iter 180 34919606177 := by
  decide +kernel
/-- Cell 11 at j = 3289: u = 1187 + 3289*4096 = 13472931, B = 7760408338, arrivals 114/182. -/
theorem cell11_arrivals :
    iter 114 7760408338 = 1 ∧ iter 182 69843675041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7760408338 ↔ P 69843675041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 7760408338 = iter 181 69843675041 := by
  decide +kernel
/-- Cell 12 at j = 3289: u = 7331 + 3289*8192 = 26950819, B = 15523671826, arrivals 172/183. -/
theorem cell12_arrivals :
    iter 172 15523671826 = 1 ∧ iter 183 139713046433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15523671826 ↔ P 139713046433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15523671826 ≠ iter k 139713046433 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3289: u = 3235 + 3289*16384 = 53890211, B = 31040761618, arrivals 184/257. -/
theorem cell13_arrivals :
    iter 184 31040761618 = 1 ∧ iter 257 279366854561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31040761618 ↔ P 279366854561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31040761618 ≠ iter k 279366854561 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3289: u = 11427 + 3289*32768 = 107785379, B = 62084378386, arrivals 185/101. -/
theorem cell14_arrivals :
    iter 185 62084378386 = 1 ∧ iter 101 558759405473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62084378386 ↔ P 558759405473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 184, value 2. -/
theorem cell14_meet : iter 184 62084378386 = iter 184 558759405473 := by
  decide +kernel
/-- Cell 16 at j = 3289: u = 27811 + 3289*131072 = 431123619, B = 248327204626, arrivals 130/279. -/
theorem cell16_arrivals :
    iter 130 248327204626 = 1 ∧ iter 279 2234944841633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248327204626 ↔ P 2234944841633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 248327204626 ≠ iter k 2234944841633 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3289: u = 224419 + 3289*262144 = 862416035, B = 496751636242, arrivals 188/188. -/
theorem cell17_arrivals :
    iter 188 496751636242 = 1 ∧ iter 188 4470764726177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496751636242 ↔ P 4470764726177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 116, value 9389. -/
theorem cell17_meet : iter 116 496751636242 = iter 116 4470764726177 := by
  decide +kernel
/-- Cell 18 at j = 3289: u = 93347 + 3289*524288 = 1724476579, B = 993298509586, arrivals 121/189. -/
theorem cell18_arrivals :
    iter 121 993298509586 = 1 ∧ iter 189 8939686586273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993298509586 ↔ P 8939686586273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 188, value 2. -/
theorem cell18_meet : iter 188 993298509586 = iter 188 8939686586273 := by
  decide +kernel
/-- Cell 28 at j = 3289: u = 409824419 + 3289*452984832 = 1490276936867, B = 858399515635474, arrivals 178/178. -/
theorem cell28_arrivals :
    iter 178 858399515635474 = 1 ∧ iter 178 7725595640719265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 858399515635474 ↔ P 7725595640719265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 179237319662. -/
theorem cell28_meet : iter 36 858399515635474 = iter 36 7725595640719265 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3289: [0, 3, 6, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3789010 ≠ iter k 34101089 ∧
    iter k 30317842 ≠ iter k 272860577 ∧
    iter k 242548498 ≠ iter k 2182936481 ∧
    iter k 15523671826 ≠ iter k 139713046433 ∧
    iter k 31040761618 ≠ iter k 279366854561 ∧
    iter k 248327204626 ≠ iter k 2234944841633 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3289
