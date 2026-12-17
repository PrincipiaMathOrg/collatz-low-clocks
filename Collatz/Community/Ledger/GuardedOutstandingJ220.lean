set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 220.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 220, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 220 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 220.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ220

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










/-- Cell 0 at j = 220: u = 0 + 220*2 = 440, B = 253522, arrivals 72/110. -/
theorem cell0_arrivals :
    iter 72 253522 = 1 ∧ iter 110 2281697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 253522 ↔ P 2281697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 253522 = iter 109 2281697 := by
  decide +kernel
/-- Cell 1 at j = 220: u = 1 + 220*4 = 881, B = 507538, arrivals 111/146. -/
theorem cell1_arrivals :
    iter 111 507538 = 1 ∧ iter 146 4567841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 507538 ↔ P 4567841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 507538 ≠ iter k 4567841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 220: u = 7 + 220*8 = 1767, B = 1017874, arrivals 90/63. -/
theorem cell2_arrivals :
    iter 90 1017874 = 1 ∧ iter 63 9160865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017874 ↔ P 9160865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1017874 ≠ iter k 9160865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 220: u = 11 + 220*16 = 3531, B = 2033938, arrivals 167/167. -/
theorem cell3_arrivals :
    iter 167 2033938 = 1 ∧ iter 167 18305441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2033938 ↔ P 18305441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 81, value 830. -/
theorem cell3_meet : iter 81 2033938 = iter 81 18305441 := by
  decide +kernel
/-- Cell 4 at j = 220: u = 19 + 220*32 = 7059, B = 4066066, arrivals 60/149. -/
theorem cell4_arrivals :
    iter 60 4066066 = 1 ∧ iter 149 36594593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4066066 ↔ P 36594593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 4066066 ≠ iter k 36594593 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 220: u = 3 + 220*64 = 14083, B = 8111890, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 8111890 = 1 ∧ iter 123 73007009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8111890 ↔ P 73007009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 513911. -/
theorem cell5_meet : iter 23 8111890 = iter 23 73007009 := by
  decide +kernel
/-- Cell 6 at j = 220: u = 99 + 220*128 = 28259, B = 16277266, arrivals 94/151. -/
theorem cell6_arrivals :
    iter 94 16277266 = 1 ∧ iter 151 146495393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16277266 ↔ P 146495393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 16277266 ≠ iter k 146495393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 220: u = 35 + 220*256 = 56355, B = 32460562, arrivals 63/63. -/
theorem cell7_arrivals :
    iter 63 32460562 = 1 ∧ iter 63 292145057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32460562 ↔ P 292145057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3249722. -/
theorem cell7_meet : iter 16 32460562 = iter 16 292145057 := by
  decide +kernel
/-- Cell 8 at j = 220: u = 419 + 220*512 = 113059, B = 65122066, arrivals 153/153. -/
theorem cell8_arrivals :
    iter 153 65122066 = 1 ∧ iter 153 586098593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65122066 ↔ P 586098593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 41, value 103259. -/
theorem cell8_meet : iter 41 65122066 = iter 41 586098593 := by
  decide +kernel
/-- Cell 9 at j = 220: u = 675 + 220*1024 = 225955, B = 130150162, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 130150162 = 1 ∧ iter 135 1171351457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130150162 ↔ P 1171351457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 6957029. -/
theorem cell9_meet : iter 28 130150162 = iter 28 1171351457 := by
  decide +kernel
/-- Cell 10 at j = 220: u = 163 + 220*2048 = 450723, B = 259616530, arrivals 82/193. -/
theorem cell10_arrivals :
    iter 82 259616530 = 1 ∧ iter 193 2336548769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259616530 ↔ P 2336548769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 259616530 ≠ iter k 2336548769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 220: u = 1187 + 220*4096 = 902307, B = 519728914, arrivals 118/118. -/
theorem cell11_arrivals :
    iter 118 519728914 = 1 ∧ iter 118 4677560225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519728914 ↔ P 4677560225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 53, value 440012. -/
theorem cell11_meet : iter 53 519728914 = iter 53 4677560225 := by
  decide +kernel
/-- Cell 12 at j = 220: u = 7331 + 220*8192 = 1809571, B = 1042312978, arrivals 100/138. -/
theorem cell12_arrivals :
    iter 100 1042312978 = 1 ∧ iter 138 9380816801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1042312978 ↔ P 9380816801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 137, value 2. -/
theorem cell12_meet : iter 137 1042312978 = iter 137 9380816801 := by
  decide +kernel
/-- Cell 13 at j = 220: u = 3235 + 220*16384 = 3607715, B = 2078043922, arrivals 139/185. -/
theorem cell13_arrivals :
    iter 139 2078043922 = 1 ∧ iter 185 18702395297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2078043922 ↔ P 18702395297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 184, value 2. -/
theorem cell13_meet : iter 184 2078043922 = iter 184 18702395297 := by
  decide +kernel
/-- Cell 14 at j = 220: u = 11427 + 220*32768 = 7220387, B = 4158942994, arrivals 86/159. -/
theorem cell14_arrivals :
    iter 86 4158942994 = 1 ∧ iter 159 37430486945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4158942994 ↔ P 37430486945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 4158942994 ≠ iter k 37430486945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 220: u = 27811 + 220*131072 = 28863651, B = 16625463058, arrivals 88/88. -/
theorem cell16_arrivals :
    iter 88 16625463058 = 1 ∧ iter 88 149629167521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16625463058 ↔ P 149629167521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 195491. -/
theorem cell16_meet : iter 56 16625463058 = iter 56 149629167521 := by
  decide +kernel
/-- Cell 17 at j = 220: u = 224419 + 220*262144 = 57896099, B = 33348153106, arrivals 105/143. -/
theorem cell17_arrivals :
    iter 105 33348153106 = 1 ∧ iter 143 300133377953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33348153106 ↔ P 300133377953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 142, value 2. -/
theorem cell17_meet : iter 142 33348153106 = iter 142 300133377953 := by
  decide +kernel
/-- Cell 18 at j = 220: u = 93347 + 220*524288 = 115436707, B = 66491543314, arrivals 190/128. -/
theorem cell18_arrivals :
    iter 190 66491543314 = 1 ∧ iter 128 598423889825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66491543314 ↔ P 598423889825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 189, value 2. -/
theorem cell18_meet : iter 189 66491543314 = iter 189 598423889825 := by
  decide +kernel
/-- Cell 28 at j = 220: u = 409824419 + 220*452984832 = 100066487459, B = 57638296776466, arrivals 149/149. -/
theorem cell28_arrivals :
    iter 149 57638296776466 = 1 ∧ iter 149 518744670988193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57638296776466 ↔ P 518744670988193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 130, value 200. -/
theorem cell28_meet : iter 130 57638296776466 = iter 130 518744670988193 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 220: [1, 2, 4, 6, 10, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 507538 ≠ iter k 4567841 ∧
    iter k 1017874 ≠ iter k 9160865 ∧
    iter k 4066066 ≠ iter k 36594593 ∧
    iter k 16277266 ≠ iter k 146495393 ∧
    iter k 259616530 ≠ iter k 2336548769 ∧
    iter k 4158942994 ≠ iter k 37430486945 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ220
