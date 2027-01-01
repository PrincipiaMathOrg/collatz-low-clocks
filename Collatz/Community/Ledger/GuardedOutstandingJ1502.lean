set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1502.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1502, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1502 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1502.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1502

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










/-- Cell 0 at j = 1502: u = 0 + 1502*2 = 3004, B = 1730386, arrivals 135/67. -/
theorem cell0_arrivals :
    iter 135 1730386 = 1 ∧ iter 67 15573473 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1730386 ↔ P 15573473 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 134, value 2. -/
theorem cell0_meet : iter 134 1730386 = iter 134 15573473 := by
  decide +kernel
/-- Cell 1 at j = 1502: u = 1 + 1502*4 = 6009, B = 3461266, arrivals 136/117. -/
theorem cell1_arrivals :
    iter 136 3461266 = 1 ∧ iter 117 31151393 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3461266 ↔ P 31151393 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3461266 ≠ iter k 31151393 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1502: u = 7 + 1502*8 = 12023, B = 6925330, arrivals 88/137. -/
theorem cell2_arrivals :
    iter 88 6925330 = 1 ∧ iter 137 62327969 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6925330 ↔ P 62327969 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 6925330 ≠ iter k 62327969 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1502: u = 11 + 1502*16 = 24043, B = 13848850, arrivals 108/138. -/
theorem cell3_arrivals :
    iter 108 13848850 = 1 ∧ iter 138 124639649 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13848850 ↔ P 124639649 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 137, value 2. -/
theorem cell3_meet : iter 137 13848850 = iter 137 124639649 := by
  decide +kernel
/-- Cell 4 at j = 1502: u = 19 + 1502*32 = 48083, B = 27695890, arrivals 147/147. -/
theorem cell4_arrivals :
    iter 147 27695890 = 1 ∧ iter 147 249263009 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27695890 ↔ P 249263009 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 438653. -/
theorem cell4_meet : iter 25 27695890 = iter 25 249263009 := by
  decide +kernel
/-- Cell 5 at j = 1502: u = 3 + 1502*64 = 96131, B = 55371538, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 55371538 = 1 ∧ iter 140 498343841 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55371538 ↔ P 498343841 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 2338625. -/
theorem cell5_meet : iter 22 55371538 = iter 22 498343841 := by
  decide +kernel
/-- Cell 6 at j = 1502: u = 99 + 1502*128 = 192355, B = 110796562, arrivals 279/114. -/
theorem cell6_arrivals :
    iter 279 110796562 = 1 ∧ iter 114 997169057 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110796562 ↔ P 997169057 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 110796562 ≠ iter k 997169057 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1502: u = 35 + 1502*256 = 384547, B = 221499154, arrivals 85/112. -/
theorem cell7_arrivals :
    iter 85 221499154 = 1 ∧ iter 112 1993492385 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221499154 ↔ P 1993492385 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 221499154 ≠ iter k 1993492385 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1502: u = 419 + 1502*512 = 769443, B = 443199250, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 443199250 = 1 ∧ iter 143 3988793249 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443199250 ↔ P 3988793249 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 49916216. -/
theorem cell8_meet : iter 19 443199250 = iter 19 3988793249 := by
  decide +kernel
/-- Cell 9 at j = 1502: u = 675 + 1502*1024 = 1538723, B = 886304530, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 886304530 = 1 ∧ iter 144 7976740769 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 886304530 ↔ P 7976740769 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 79, value 1982. -/
theorem cell9_meet : iter 79 886304530 = iter 79 7976740769 := by
  decide +kernel
/-- Cell 10 at j = 1502: u = 163 + 1502*2048 = 3076259, B = 1771925266, arrivals 88/164. -/
theorem cell10_arrivals :
    iter 88 1771925266 = 1 ∧ iter 164 15947327393 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1771925266 ↔ P 15947327393 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 1771925266 = iter 163 15947327393 := by
  decide +kernel
/-- Cell 11 at j = 1502: u = 1187 + 1502*4096 = 6153379, B = 3544346386, arrivals 135/146. -/
theorem cell11_arrivals :
    iter 135 3544346386 = 1 ∧ iter 146 31899117473 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3544346386 ↔ P 31899117473 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 3544346386 ≠ iter k 31899117473 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1502: u = 7331 + 1502*8192 = 12311715, B = 7091547922, arrivals 117/120. -/
theorem cell12_arrivals :
    iter 117 7091547922 = 1 ∧ iter 120 63823931297 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7091547922 ↔ P 63823931297 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7091547922 ≠ iter k 63823931297 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1502: u = 3235 + 1502*16384 = 24612003, B = 14176513810, arrivals 137/148. -/
theorem cell13_arrivals :
    iter 137 14176513810 = 1 ∧ iter 148 127588624289 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14176513810 ↔ P 127588624289 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 14176513810 ≠ iter k 127588624289 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1502: u = 11427 + 1502*32768 = 49228963, B = 28355882770, arrivals 168/168. -/
theorem cell14_arrivals :
    iter 168 28355882770 = 1 ∧ iter 168 255202944929 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28355882770 ↔ P 255202944929 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 130, value 52148. -/
theorem cell14_meet : iter 130 28355882770 = iter 130 255202944929 := by
  decide +kernel
/-- Cell 16 at j = 1502: u = 27811 + 1502*131072 = 196897955, B = 113413222162, arrivals 151/224. -/
theorem cell16_arrivals :
    iter 151 113413222162 = 1 ∧ iter 224 1020718999457 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113413222162 ↔ P 1020718999457 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 113413222162 ≠ iter k 1020718999457 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1502: u = 224419 + 1502*262144 = 393964707, B = 226923671314, arrivals 152/252. -/
theorem cell17_arrivals :
    iter 152 226923671314 = 1 ∧ iter 252 2042313041825 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226923671314 ↔ P 2042313041825 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 251, value 2. -/
theorem cell17_meet : iter 251 226923671314 = iter 251 2042313041825 := by
  decide +kernel
/-- Cell 18 at j = 1502: u = 93347 + 1502*524288 = 787573923, B = 453642579730, arrivals 142/172. -/
theorem cell18_arrivals :
    iter 142 453642579730 = 1 ∧ iter 172 4082783217569 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453642579730 ↔ P 4082783217569 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 171, value 2. -/
theorem cell18_meet : iter 171 453642579730 = iter 171 4082783217569 := by
  decide +kernel
/-- Cell 28 at j = 1502: u = 409824419 + 1502*452984832 = 680793042083, B = 392136792239890, arrivals 212/296. -/
theorem cell28_arrivals :
    iter 212 392136792239890 = 1 ∧ iter 296 3529231130159009 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392136792239890 ↔ P 3529231130159009 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 295, value 2. -/
theorem cell28_meet : iter 295 392136792239890 = iter 295 3529231130159009 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1502: [1, 2, 6, 7, 11, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3461266 ≠ iter k 31151393 ∧
    iter k 6925330 ≠ iter k 62327969 ∧
    iter k 110796562 ≠ iter k 997169057 ∧
    iter k 221499154 ≠ iter k 1993492385 ∧
    iter k 3544346386 ≠ iter k 31899117473 ∧
    iter k 7091547922 ≠ iter k 63823931297 ∧
    iter k 14176513810 ≠ iter k 127588624289 ∧
    iter k 113413222162 ≠ iter k 1020718999457 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ1502
