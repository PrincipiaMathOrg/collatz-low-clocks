set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1786.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1786, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1786 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1786.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1786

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










/-- Cell 0 at j = 1786: u = 0 + 1786*2 = 3572, B = 2057554, arrivals 156/110. -/
theorem cell0_arrivals :
    iter 156 2057554 = 1 ∧ iter 110 18517985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2057554 ↔ P 18517985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 155, value 2. -/
theorem cell0_meet : iter 155 2057554 = iter 155 18517985 := by
  decide +kernel
/-- Cell 1 at j = 1786: u = 1 + 1786*4 = 7145, B = 4115602, arrivals 95/95. -/
theorem cell1_arrivals :
    iter 95 4115602 = 1 ∧ iter 95 37040417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4115602 ↔ P 37040417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 463529. -/
theorem cell1_meet : iter 19 4115602 = iter 19 37040417 := by
  decide +kernel
/-- Cell 2 at j = 1786: u = 7 + 1786*8 = 14295, B = 8234002, arrivals 74/177. -/
theorem cell2_arrivals :
    iter 74 8234002 = 1 ∧ iter 177 74106017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8234002 ↔ P 74106017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8234002 ≠ iter k 74106017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1786: u = 11 + 1786*16 = 28587, B = 16466194, arrivals 59/94. -/
theorem cell3_arrivals :
    iter 59 16466194 = 1 ∧ iter 94 148195745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16466194 ↔ P 148195745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16466194 ≠ iter k 148195745 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1786: u = 19 + 1786*32 = 57171, B = 32930578, arrivals 98/95. -/
theorem cell4_arrivals :
    iter 98 32930578 = 1 ∧ iter 95 296375201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32930578 ↔ P 296375201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32930578 ≠ iter k 296375201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1786: u = 3 + 1786*64 = 114307, B = 65840914, arrivals 153/161. -/
theorem cell5_arrivals :
    iter 153 65840914 = 1 ∧ iter 161 592568225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65840914 ↔ P 592568225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 160, value 2. -/
theorem cell5_meet : iter 160 65840914 = iter 160 592568225 := by
  decide +kernel
/-- Cell 6 at j = 1786: u = 99 + 1786*128 = 228707, B = 131735314, arrivals 181/143. -/
theorem cell6_arrivals :
    iter 181 131735314 = 1 ∧ iter 143 1185617825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131735314 ↔ P 1185617825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 131735314 = iter 180 1185617825 := by
  decide +kernel
/-- Cell 7 at j = 1786: u = 35 + 1786*256 = 457251, B = 263376658, arrivals 147/163. -/
theorem cell7_arrivals :
    iter 147 263376658 = 1 ∧ iter 163 2370389921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263376658 ↔ P 2370389921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 162, value 2. -/
theorem cell7_meet : iter 162 263376658 = iter 162 2370389921 := by
  decide +kernel
/-- Cell 8 at j = 1786: u = 419 + 1786*512 = 914851, B = 526954258, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 526954258 = 1 ∧ iter 137 4742588321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526954258 ↔ P 4742588321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 200303867. -/
theorem cell8_meet : iter 22 526954258 = iter 22 4742588321 := by
  decide +kernel
/-- Cell 9 at j = 1786: u = 675 + 1786*1024 = 1829539, B = 1053814546, arrivals 103/287. -/
theorem cell9_arrivals :
    iter 103 1053814546 = 1 ∧ iter 287 9484330913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1053814546 ↔ P 9484330913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 286, value 2. -/
theorem cell9_meet : iter 286 1053814546 = iter 286 9484330913 := by
  decide +kernel
/-- Cell 10 at j = 1786: u = 163 + 1786*2048 = 3657891, B = 2106945298, arrivals 150/150. -/
theorem cell10_arrivals :
    iter 150 2106945298 = 1 ∧ iter 150 18962507681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2106945298 ↔ P 18962507681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 46, value 8456363. -/
theorem cell10_meet : iter 46 2106945298 = iter 46 18962507681 := by
  decide +kernel
/-- Cell 11 at j = 1786: u = 1187 + 1786*4096 = 7316643, B = 4214386450, arrivals 121/121. -/
theorem cell11_arrivals :
    iter 121 4214386450 = 1 ∧ iter 121 37929478049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4214386450 ↔ P 37929478049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 37545860. -/
theorem cell11_meet : iter 29 4214386450 = iter 29 37929478049 := by
  decide +kernel
/-- Cell 12 at j = 1786: u = 7331 + 1786*8192 = 14638243, B = 8431628050, arrivals 187/187. -/
theorem cell12_arrivals :
    iter 187 8431628050 = 1 ∧ iter 187 75884652449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8431628050 ↔ P 75884652449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 119, value 4841. -/
theorem cell12_meet : iter 119 8431628050 = iter 119 75884652449 := by
  decide +kernel
/-- Cell 13 at j = 1786: u = 3235 + 1786*16384 = 29265059, B = 16856674066, arrivals 169/161. -/
theorem cell13_arrivals :
    iter 169 16856674066 = 1 ∧ iter 161 151710066593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16856674066 ↔ P 151710066593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 168, value 2. -/
theorem cell13_meet : iter 168 16856674066 = iter 168 151710066593 := by
  decide +kernel
/-- Cell 14 at j = 1786: u = 11427 + 1786*32768 = 58535075, B = 33716203282, arrivals 151/170. -/
theorem cell14_arrivals :
    iter 151 33716203282 = 1 ∧ iter 170 303445829537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33716203282 ↔ P 303445829537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33716203282 ≠ iter k 303445829537 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1786: u = 27811 + 1786*131072 = 234122403, B = 134854504210, arrivals 126/172. -/
theorem cell16_arrivals :
    iter 126 134854504210 = 1 ∧ iter 172 1213690537889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134854504210 ↔ P 1213690537889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 171, value 2. -/
theorem cell16_meet : iter 171 134854504210 = iter 171 1213690537889 := by
  decide +kernel
/-- Cell 17 at j = 1786: u = 224419 + 1786*262144 = 468413603, B = 269806235410, arrivals 108/238. -/
theorem cell17_arrivals :
    iter 108 269806235410 = 1 ∧ iter 238 2428256118689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269806235410 ↔ P 2428256118689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 237, value 2. -/
theorem cell17_meet : iter 237 269806235410 = iter 237 2428256118689 := by
  decide +kernel
/-- Cell 18 at j = 1786: u = 93347 + 1786*524288 = 936471715, B = 539407707922, arrivals 174/212. -/
theorem cell18_arrivals :
    iter 174 539407707922 = 1 ∧ iter 212 4854669371297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539407707922 ↔ P 4854669371297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 211, value 2. -/
theorem cell18_meet : iter 211 539407707922 = iter 211 4854669371297 := by
  decide +kernel
/-- Cell 28 at j = 1786: u = 409824419 + 1786*452984832 = 809440734371, B = 466237862997778, arrivals 198/244. -/
theorem cell28_arrivals :
    iter 198 466237862997778 = 1 ∧ iter 244 4196140766980001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 466237862997778 ↔ P 4196140766980001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 243, value 2. -/
theorem cell28_meet : iter 243 466237862997778 = iter 243 4196140766980001 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1786: [2, 3, 4, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8234002 ≠ iter k 74106017 ∧
    iter k 16466194 ≠ iter k 148195745 ∧
    iter k 32930578 ≠ iter k 296375201 ∧
    iter k 33716203282 ≠ iter k 303445829537 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1786
