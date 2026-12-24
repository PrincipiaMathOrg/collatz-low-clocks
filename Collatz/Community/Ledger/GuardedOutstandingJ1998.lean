set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1998.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1998, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1998 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1998.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1998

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










/-- Cell 0 at j = 1998: u = 0 + 1998*2 = 3996, B = 2301778, arrivals 99/145. -/
theorem cell0_arrivals :
    iter 99 2301778 = 1 ∧ iter 145 20716001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2301778 ↔ P 20716001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 144, value 2. -/
theorem cell0_meet : iter 144 2301778 = iter 144 20716001 := by
  decide +kernel
/-- Cell 1 at j = 1998: u = 1 + 1998*4 = 7993, B = 4604050, arrivals 146/108. -/
theorem cell1_arrivals :
    iter 146 4604050 = 1 ∧ iter 108 41436449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4604050 ↔ P 41436449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 145, value 2. -/
theorem cell1_meet : iter 145 4604050 = iter 145 41436449 := by
  decide +kernel
/-- Cell 2 at j = 1998: u = 7 + 1998*8 = 15991, B = 9210898, arrivals 128/204. -/
theorem cell2_arrivals :
    iter 128 9210898 = 1 ∧ iter 204 82898081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9210898 ↔ P 82898081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 203, value 2. -/
theorem cell2_meet : iter 203 9210898 = iter 203 82898081 := by
  decide +kernel
/-- Cell 3 at j = 1998: u = 11 + 1998*16 = 31979, B = 18419986, arrivals 194/110. -/
theorem cell3_arrivals :
    iter 194 18419986 = 1 ∧ iter 110 165779873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18419986 ↔ P 165779873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 193, value 2. -/
theorem cell3_meet : iter 193 18419986 = iter 193 165779873 := by
  decide +kernel
/-- Cell 4 at j = 1998: u = 19 + 1998*32 = 63955, B = 36838162, arrivals 111/111. -/
theorem cell4_arrivals :
    iter 111 36838162 = 1 ∧ iter 111 331543457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36838162 ↔ P 331543457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 57, value 157889. -/
theorem cell4_meet : iter 57 36838162 = iter 57 331543457 := by
  decide +kernel
/-- Cell 5 at j = 1998: u = 3 + 1998*64 = 127875, B = 73656082, arrivals 150/150. -/
theorem cell5_arrivals :
    iter 150 73656082 = 1 ∧ iter 150 662904737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73656082 ↔ P 662904737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 74, value 587. -/
theorem cell5_meet : iter 74 73656082 = iter 74 662904737 := by
  decide +kernel
/-- Cell 6 at j = 1998: u = 99 + 1998*128 = 255843, B = 147365650, arrivals 78/197. -/
theorem cell6_arrivals :
    iter 78 147365650 = 1 ∧ iter 197 1326290849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147365650 ↔ P 1326290849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 147365650 ≠ iter k 1326290849 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1998: u = 35 + 1998*256 = 511523, B = 294637330, arrivals 76/79. -/
theorem cell7_arrivals :
    iter 76 294637330 = 1 ∧ iter 79 2651735969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294637330 ↔ P 2651735969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 294637330 ≠ iter k 2651735969 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1998: u = 419 + 1998*512 = 1023395, B = 589475602, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 589475602 = 1 ∧ iter 145 5305280417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 589475602 ↔ P 5305280417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 66390887. -/
theorem cell8_meet : iter 19 589475602 = iter 19 5305280417 := by
  decide +kernel
/-- Cell 9 at j = 1998: u = 675 + 1998*1024 = 2046627, B = 1178857234, arrivals 154/192. -/
theorem cell9_arrivals :
    iter 154 1178857234 = 1 ∧ iter 192 10609715105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1178857234 ↔ P 10609715105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 191, value 2. -/
theorem cell9_meet : iter 191 1178857234 = iter 191 10609715105 := by
  decide +kernel
/-- Cell 10 at j = 1998: u = 163 + 1998*2048 = 4092067, B = 2357030674, arrivals 109/131. -/
theorem cell10_arrivals :
    iter 109 2357030674 = 1 ∧ iter 131 21213276065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2357030674 ↔ P 21213276065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 130, value 2. -/
theorem cell10_meet : iter 130 2357030674 = iter 130 21213276065 := by
  decide +kernel
/-- Cell 11 at j = 1998: u = 1187 + 1998*4096 = 8184995, B = 4714557202, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 4714557202 = 1 ∧ iter 118 42431014817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4714557202 ↔ P 42431014817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 51, value 591320. -/
theorem cell11_meet : iter 51 4714557202 = iter 51 42431014817 := by
  decide +kernel
/-- Cell 12 at j = 1998: u = 7331 + 1998*8192 = 16374947, B = 9431969554, arrivals 138/149. -/
theorem cell12_arrivals :
    iter 138 9431969554 = 1 ∧ iter 149 84887725985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9431969554 ↔ P 84887725985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9431969554 ≠ iter k 84887725985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1998: u = 3235 + 1998*16384 = 32738467, B = 18857357074, arrivals 166/134. -/
theorem cell13_arrivals :
    iter 166 18857357074 = 1 ∧ iter 134 169716213665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18857357074 ↔ P 169716213665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 165, value 2. -/
theorem cell13_meet : iter 165 18857357074 = iter 165 169716213665 := by
  decide +kernel
/-- Cell 14 at j = 1998: u = 11427 + 1998*32768 = 65481891, B = 37717569298, arrivals 135/205. -/
theorem cell14_arrivals :
    iter 135 37717569298 = 1 ∧ iter 205 339458123681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37717569298 ↔ P 339458123681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 204, value 2. -/
theorem cell14_meet : iter 204 37717569298 = iter 204 339458123681 := by
  decide +kernel
/-- Cell 16 at j = 1998: u = 27811 + 1998*131072 = 261909667, B = 150859968274, arrivals 137/169. -/
theorem cell16_arrivals :
    iter 137 150859968274 = 1 ∧ iter 169 1357739714465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150859968274 ↔ P 1357739714465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 168, value 2. -/
theorem cell16_meet : iter 168 150859968274 = iter 168 1357739714465 := by
  decide +kernel
/-- Cell 17 at j = 1998: u = 224419 + 1998*262144 = 523988131, B = 301817163538, arrivals 162/154. -/
theorem cell17_arrivals :
    iter 162 301817163538 = 1 ∧ iter 154 2716354471841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301817163538 ↔ P 2716354471841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 161, value 2. -/
theorem cell17_meet : iter 161 301817163538 = iter 161 2716354471841 := by
  decide +kernel
/-- Cell 18 at j = 1998: u = 93347 + 1998*524288 = 1047620771, B = 603429564178, arrivals 201/171. -/
theorem cell18_arrivals :
    iter 201 603429564178 = 1 ∧ iter 171 5430866077601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603429564178 ↔ P 5430866077601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 603429564178 = iter 200 5430866077601 := by
  decide +kernel
/-- Cell 28 at j = 1998: u = 409824419 + 1998*452984832 = 905473518755, B = 521552746802962, arrivals 244/168. -/
theorem cell28_arrivals :
    iter 244 521552746802962 = 1 ∧ iter 168 4693974721226657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 521552746802962 ↔ P 4693974721226657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 521552746802962 = iter 243 4693974721226657 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 1998: [6, 7, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 147365650 ≠ iter k 1326290849 ∧
    iter k 294637330 ≠ iter k 2651735969 ∧
    iter k 9431969554 ≠ iter k 84887725985 :=
  ⟨cell6_never_meet k, cell7_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1998
