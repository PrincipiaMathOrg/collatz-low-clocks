set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 178.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 178, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 178 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 178.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ178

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










/-- Cell 0 at j = 178: u = 0 + 178*2 = 356, B = 205138, arrivals 94/151. -/
theorem cell0_arrivals :
    iter 94 205138 = 1 ∧ iter 151 1846241 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205138 ↔ P 1846241 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 205138 ≠ iter k 1846241 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 178: u = 1 + 178*4 = 713, B = 410770, arrivals 41/133. -/
theorem cell1_arrivals :
    iter 41 410770 = 1 ∧ iter 133 3696929 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410770 ↔ P 3696929 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 132, value 2. -/
theorem cell1_meet : iter 132 410770 = iter 132 3696929 := by
  decide +kernel
/-- Cell 2 at j = 178: u = 7 + 178*8 = 1431, B = 824338, arrivals 134/77. -/
theorem cell2_arrivals :
    iter 134 824338 = 1 ∧ iter 77 7419041 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824338 ↔ P 7419041 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 824338 ≠ iter k 7419041 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 178: u = 11 + 178*16 = 2859, B = 1646866, arrivals 97/97. -/
theorem cell3_arrivals :
    iter 97 1646866 = 1 ∧ iter 97 14821793 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1646866 ↔ P 14821793 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 39, value 94007. -/
theorem cell3_meet : iter 39 1646866 = iter 39 14821793 := by
  decide +kernel
/-- Cell 4 at j = 178: u = 19 + 178*32 = 5715, B = 3291922, arrivals 60/144. -/
theorem cell4_arrivals :
    iter 60 3291922 = 1 ∧ iter 144 29627297 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3291922 ↔ P 29627297 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 3291922 = iter 143 29627297 := by
  decide +kernel
/-- Cell 5 at j = 178: u = 3 + 178*64 = 11395, B = 6563602, arrivals 113/145. -/
theorem cell5_arrivals :
    iter 113 6563602 = 1 ∧ iter 145 59072417 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6563602 ↔ P 59072417 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 144, value 2. -/
theorem cell5_meet : iter 144 6563602 = iter 144 59072417 := by
  decide +kernel
/-- Cell 6 at j = 178: u = 99 + 178*128 = 22883, B = 13180690, arrivals 100/100. -/
theorem cell6_arrivals :
    iter 100 13180690 = 1 ∧ iter 100 118626209 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13180690 ↔ P 118626209 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 29, value 352280. -/
theorem cell6_meet : iter 29 13180690 = iter 29 118626209 := by
  decide +kernel
/-- Cell 7 at j = 178: u = 35 + 178*256 = 45603, B = 26267410, arrivals 112/139. -/
theorem cell7_arrivals :
    iter 112 26267410 = 1 ∧ iter 139 236406689 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26267410 ↔ P 236406689 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 26267410 ≠ iter k 236406689 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 178: u = 419 + 178*512 = 91555, B = 52735762, arrivals 148/148. -/
theorem cell8_arrivals :
    iter 148 52735762 = 1 ∧ iter 148 474621857 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52735762 ↔ P 474621857 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 8909210. -/
theorem cell8_meet : iter 20 52735762 = iter 20 474621857 := by
  decide +kernel
/-- Cell 9 at j = 178: u = 675 + 178*1024 = 182947, B = 105377554, arrivals 225/225. -/
theorem cell9_arrivals :
    iter 225 105377554 = 1 ∧ iter 225 948397985 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105377554 ↔ P 948397985 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 34, value 792119. -/
theorem cell9_meet : iter 34 105377554 = iter 34 948397985 := by
  decide +kernel
/-- Cell 10 at j = 178: u = 163 + 178*2048 = 364707, B = 210071314, arrivals 161/115. -/
theorem cell10_arrivals :
    iter 161 210071314 = 1 ∧ iter 115 1890641825 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210071314 ↔ P 1890641825 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 160, value 2. -/
theorem cell10_meet : iter 160 210071314 = iter 160 1890641825 := by
  decide +kernel
/-- Cell 11 at j = 178: u = 1187 + 178*4096 = 730275, B = 420638482, arrivals 135/105. -/
theorem cell11_arrivals :
    iter 135 420638482 = 1 ∧ iter 105 3785746337 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 420638482 ↔ P 3785746337 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 134, value 2. -/
theorem cell11_meet : iter 134 420638482 = iter 134 3785746337 := by
  decide +kernel
/-- Cell 12 at j = 178: u = 7331 + 178*8192 = 1465507, B = 844132114, arrivals 87/106. -/
theorem cell12_arrivals :
    iter 87 844132114 = 1 ∧ iter 106 7597189025 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 844132114 ↔ P 7597189025 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 844132114 ≠ iter k 7597189025 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 178: u = 3235 + 178*16384 = 2919587, B = 1681682194, arrivals 210/210. -/
theorem cell13_arrivals :
    iter 210 1681682194 = 1 ∧ iter 210 15135139745 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1681682194 ↔ P 15135139745 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 144, value 47. -/
theorem cell13_meet : iter 144 1681682194 = iter 144 15135139745 := by
  decide +kernel
/-- Cell 14 at j = 178: u = 11427 + 178*32768 = 5844131, B = 3366219538, arrivals 146/154. -/
theorem cell14_arrivals :
    iter 146 3366219538 = 1 ∧ iter 154 30295975841 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3366219538 ↔ P 30295975841 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 153, value 2. -/
theorem cell14_meet : iter 153 3366219538 = iter 153 30295975841 := by
  decide +kernel
/-- Cell 16 at j = 178: u = 27811 + 178*131072 = 23358627, B = 13454569234, arrivals 121/124. -/
theorem cell16_arrivals :
    iter 121 13454569234 = 1 ∧ iter 124 121091123105 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13454569234 ↔ P 121091123105 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 13454569234 ≠ iter k 121091123105 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 178: u = 224419 + 178*262144 = 46886051, B = 27006365458, arrivals 92/206. -/
theorem cell17_arrivals :
    iter 92 27006365458 = 1 ∧ iter 206 243057289121 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27006365458 ↔ P 243057289121 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 205, value 2. -/
theorem cell17_meet : iter 205 27006365458 = iter 205 243057289121 := by
  decide +kernel
/-- Cell 18 at j = 178: u = 93347 + 178*524288 = 93416611, B = 53807968018, arrivals 161/215. -/
theorem cell18_arrivals :
    iter 161 53807968018 = 1 ∧ iter 215 484271712161 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53807968018 ↔ P 484271712161 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 214, value 2. -/
theorem cell18_meet : iter 214 53807968018 = iter 214 484271712161 := by
  decide +kernel
/-- Cell 28 at j = 178: u = 409824419 + 178*452984832 = 81041124515, B = 46679687720722, arrivals 163/163. -/
theorem cell28_arrivals :
    iter 163 46679687720722 = 1 ∧ iter 163 420117189486497 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46679687720722 ↔ P 420117189486497 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 139, value 692. -/
theorem cell28_meet : iter 139 46679687720722 = iter 139 420117189486497 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 178: [0, 2, 7, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 205138 ≠ iter k 1846241 ∧
    iter k 824338 ≠ iter k 7419041 ∧
    iter k 26267410 ≠ iter k 236406689 ∧
    iter k 844132114 ≠ iter k 7597189025 ∧
    iter k 13454569234 ≠ iter k 121091123105 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell7_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ178
