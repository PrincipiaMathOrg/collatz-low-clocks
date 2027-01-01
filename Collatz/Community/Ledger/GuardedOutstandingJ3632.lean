set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3632.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3632, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3632 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3632.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3632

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










/-- Cell 0 at j = 3632: u = 0 + 3632*2 = 7264, B = 4184146, arrivals 92/195. -/
theorem cell0_arrivals :
    iter 92 4184146 = 1 ∧ iter 195 37657313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4184146 ↔ P 37657313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4184146 ≠ iter k 37657313 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3632: u = 1 + 3632*4 = 14529, B = 8368786, arrivals 150/93. -/
theorem cell1_arrivals :
    iter 150 8368786 = 1 ∧ iter 93 75319073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8368786 ↔ P 75319073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8368786 ≠ iter k 75319073 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3632: u = 7 + 3632*8 = 29063, B = 16740370, arrivals 75/94. -/
theorem cell2_arrivals :
    iter 75 16740370 = 1 ∧ iter 94 150663329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16740370 ↔ P 150663329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16740370 ≠ iter k 150663329 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3632: u = 11 + 3632*16 = 58123, B = 33478930, arrivals 95/171. -/
theorem cell3_arrivals :
    iter 95 33478930 = 1 ∧ iter 171 301310369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33478930 ↔ P 301310369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 170, value 2. -/
theorem cell3_meet : iter 170 33478930 = iter 170 301310369 := by
  decide +kernel
/-- Cell 4 at j = 3632: u = 19 + 3632*32 = 116243, B = 66956050, arrivals 199/126. -/
theorem cell4_arrivals :
    iter 199 66956050 = 1 ∧ iter 126 602604449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66956050 ↔ P 602604449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 66956050 ≠ iter k 602604449 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3632: u = 3 + 3632*64 = 232451, B = 133891858, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 133891858 = 1 ∧ iter 97 1205026721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133891858 ↔ P 1205026721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 8482412. -/
theorem cell5_meet : iter 23 133891858 = iter 23 1205026721 := by
  decide +kernel
/-- Cell 6 at j = 3632: u = 99 + 3632*128 = 464995, B = 267837202, arrivals 98/101. -/
theorem cell6_arrivals :
    iter 98 267837202 = 1 ∧ iter 101 2410534817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267837202 ↔ P 2410534817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 267837202 ≠ iter k 2410534817 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3632: u = 35 + 3632*256 = 929827, B = 535580434, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 535580434 = 1 ∧ iter 145 4820223905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 535580434 ↔ P 4820223905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 53618519. -/
theorem cell7_meet : iter 16 535580434 = iter 16 4820223905 := by
  decide +kernel
/-- Cell 8 at j = 3632: u = 419 + 3632*512 = 1860003, B = 1071361810, arrivals 222/222. -/
theorem cell8_arrivals :
    iter 222 1071361810 = 1 ∧ iter 222 9642256289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1071361810 ↔ P 9642256289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 80442866. -/
theorem cell8_meet : iter 18 1071361810 = iter 18 9642256289 := by
  decide +kernel
/-- Cell 9 at j = 3632: u = 675 + 3632*1024 = 3719843, B = 2142629650, arrivals 120/177. -/
theorem cell9_arrivals :
    iter 120 2142629650 = 1 ∧ iter 177 19283666849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2142629650 ↔ P 19283666849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2142629650 ≠ iter k 19283666849 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3632: u = 163 + 3632*2048 = 7438499, B = 4284575506, arrivals 178/186. -/
theorem cell10_arrivals :
    iter 178 4284575506 = 1 ∧ iter 186 38561179553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4284575506 ↔ P 38561179553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 185, value 2. -/
theorem cell10_meet : iter 185 4284575506 = iter 185 38561179553 := by
  decide +kernel
/-- Cell 11 at j = 3632: u = 1187 + 3632*4096 = 14877859, B = 8569646866, arrivals 160/225. -/
theorem cell11_arrivals :
    iter 160 8569646866 = 1 ∧ iter 225 77126821793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8569646866 ↔ P 77126821793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8569646866 ≠ iter k 77126821793 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3632: u = 7331 + 3632*8192 = 29760675, B = 17142148882, arrivals 118/180. -/
theorem cell12_arrivals :
    iter 118 17142148882 = 1 ∧ iter 180 154279339937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17142148882 ↔ P 154279339937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 17142148882 = iter 179 154279339937 := by
  decide +kernel
/-- Cell 13 at j = 3632: u = 3235 + 3632*16384 = 59509923, B = 34277715730, arrivals 246/246. -/
theorem cell13_arrivals :
    iter 246 34277715730 = 1 ∧ iter 246 308499441569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34277715730 ↔ P 308499441569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 36728318. -/
theorem cell13_meet : iter 59 34277715730 = iter 59 308499441569 := by
  decide +kernel
/-- Cell 14 at j = 3632: u = 11427 + 3632*32768 = 119024803, B = 68558286610, arrivals 247/247. -/
theorem cell14_arrivals :
    iter 247 68558286610 = 1 ∧ iter 247 617024579489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68558286610 ↔ P 617024579489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 60, value 36729848. -/
theorem cell14_meet : iter 60 68558286610 = iter 60 617024579489 := by
  decide +kernel
/-- Cell 16 at j = 3632: u = 27811 + 3632*131072 = 476081315, B = 274222837522, arrivals 219/184. -/
theorem cell16_arrivals :
    iter 219 274222837522 = 1 ∧ iter 184 2468005537697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274222837522 ↔ P 2468005537697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 274222837522 ≠ iter k 2468005537697 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3632: u = 224419 + 3632*262144 = 952331427, B = 548542902034, arrivals 185/185. -/
theorem cell17_arrivals :
    iter 185 548542902034 = 1 ∧ iter 185 4936886118305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 548542902034 ↔ P 4936886118305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 110, value 8201. -/
theorem cell17_meet : iter 110 548542902034 = iter 110 4936886118305 := by
  decide +kernel
/-- Cell 18 at j = 3632: u = 93347 + 3632*524288 = 1904307363, B = 1096881041170, arrivals 186/221. -/
theorem cell18_arrivals :
    iter 186 1096881041170 = 1 ∧ iter 221 9871929370529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1096881041170 ↔ P 9871929370529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1096881041170 ≠ iter k 9871929370529 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3632: u = 409824419 + 3632*452984832 = 1645650734243, B = 947894822924050, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 947894822924050 = 1 ∧ iter 199 8531053406316449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 947894822924050 ↔ P 8531053406316449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 138, value 2269802. -/
theorem cell28_meet : iter 138 947894822924050 = iter 138 8531053406316449 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3632: [0, 1, 2, 4, 6, 9, 11, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4184146 ≠ iter k 37657313 ∧
    iter k 8368786 ≠ iter k 75319073 ∧
    iter k 16740370 ≠ iter k 150663329 ∧
    iter k 66956050 ≠ iter k 602604449 ∧
    iter k 267837202 ≠ iter k 2410534817 ∧
    iter k 2142629650 ≠ iter k 19283666849 ∧
    iter k 8569646866 ≠ iter k 77126821793 ∧
    iter k 274222837522 ≠ iter k 2468005537697 ∧
    iter k 1096881041170 ≠ iter k 9871929370529 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3632
