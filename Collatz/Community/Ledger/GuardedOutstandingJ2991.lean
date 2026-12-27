set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2991.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2991, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2991 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2991.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2991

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










/-- Cell 0 at j = 2991: u = 0 + 2991*2 = 5982, B = 3445714, arrivals 71/117. -/
theorem cell0_arrivals :
    iter 71 3445714 = 1 ∧ iter 117 31011425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3445714 ↔ P 31011425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 116, value 2. -/
theorem cell0_meet : iter 116 3445714 = iter 116 31011425 := by
  decide +kernel
/-- Cell 1 at j = 2991: u = 1 + 2991*4 = 11965, B = 6891922, arrivals 107/107. -/
theorem cell1_arrivals :
    iter 107 6891922 = 1 ∧ iter 107 62027297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6891922 ↔ P 62027297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 80, value 209. -/
theorem cell1_meet : iter 80 6891922 = iter 80 62027297 := by
  decide +kernel
/-- Cell 2 at j = 2991: u = 7 + 2991*8 = 23935, B = 13786642, arrivals 81/127. -/
theorem cell2_arrivals :
    iter 81 13786642 = 1 ∧ iter 127 124079777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13786642 ↔ P 124079777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13786642 = iter 126 124079777 := by
  decide +kernel
/-- Cell 3 at j = 2991: u = 11 + 2991*16 = 47867, B = 27571474, arrivals 109/109. -/
theorem cell3_arrivals :
    iter 109 27571474 = 1 ∧ iter 109 248143265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27571474 ↔ P 248143265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 73, value 1316. -/
theorem cell3_meet : iter 73 27571474 = iter 73 248143265 := by
  decide +kernel
/-- Cell 4 at j = 2991: u = 19 + 2991*32 = 95731, B = 55141138, arrivals 110/83. -/
theorem cell4_arrivals :
    iter 110 55141138 = 1 ∧ iter 83 496270241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55141138 ↔ P 496270241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 55141138 ≠ iter k 496270241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2991: u = 3 + 2991*64 = 191427, B = 110262034, arrivals 209/195. -/
theorem cell5_arrivals :
    iter 209 110262034 = 1 ∧ iter 195 992358305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110262034 ↔ P 992358305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 208, value 2. -/
theorem cell5_meet : iter 208 110262034 = iter 208 992358305 := by
  decide +kernel
/-- Cell 6 at j = 2991: u = 99 + 2991*128 = 382947, B = 220577554, arrivals 150/150. -/
theorem cell6_arrivals :
    iter 150 220577554 = 1 ∧ iter 150 1985197985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220577554 ↔ P 1985197985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 100, value 30356. -/
theorem cell6_meet : iter 100 220577554 = iter 100 1985197985 := by
  decide +kernel
/-- Cell 7 at j = 2991: u = 35 + 2991*256 = 765731, B = 441061138, arrivals 86/86. -/
theorem cell7_arrivals :
    iter 86 441061138 = 1 ∧ iter 86 3969550241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 441061138 ↔ P 3969550241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 99350813. -/
theorem cell7_meet : iter 18 441061138 = iter 18 3969550241 := by
  decide +kernel
/-- Cell 8 at j = 2991: u = 419 + 2991*512 = 1531811, B = 882323218, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 882323218 = 1 ∧ iter 114 7940908961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 882323218 ↔ P 7940908961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 699509. -/
theorem cell8_meet : iter 42 882323218 = iter 42 7940908961 := by
  decide +kernel
/-- Cell 9 at j = 2991: u = 675 + 2991*1024 = 3063459, B = 1764552466, arrivals 134/191. -/
theorem cell9_arrivals :
    iter 134 1764552466 = 1 ∧ iter 191 15880972193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1764552466 ↔ P 15880972193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1764552466 ≠ iter k 15880972193 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2991: u = 163 + 2991*2048 = 6125731, B = 3528421138, arrivals 127/154. -/
theorem cell10_arrivals :
    iter 127 3528421138 = 1 ∧ iter 154 31755790241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3528421138 ↔ P 31755790241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3528421138 ≠ iter k 31755790241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2991: u = 1187 + 2991*4096 = 12252323, B = 7057338130, arrivals 239/193. -/
theorem cell11_arrivals :
    iter 239 7057338130 = 1 ∧ iter 193 63516043169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7057338130 ↔ P 63516043169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 238, value 2. -/
theorem cell11_meet : iter 238 7057338130 = iter 238 63516043169 := by
  decide +kernel
/-- Cell 12 at j = 2991: u = 7331 + 2991*8192 = 24509603, B = 14117531410, arrivals 91/91. -/
theorem cell12_arrivals :
    iter 91 14117531410 = 1 ∧ iter 91 127057782689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14117531410 ↔ P 127057782689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 59, value 186752. -/
theorem cell12_meet : iter 59 14117531410 = iter 59 127057782689 := by
  decide +kernel
/-- Cell 13 at j = 2991: u = 3235 + 2991*16384 = 49007779, B = 28228480786, arrivals 84/168. -/
theorem cell13_arrivals :
    iter 84 28228480786 = 1 ∧ iter 168 254056327073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28228480786 ↔ P 254056327073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 167, value 2. -/
theorem cell13_meet : iter 167 28228480786 = iter 167 254056327073 := by
  decide +kernel
/-- Cell 14 at j = 2991: u = 11427 + 2991*32768 = 98020515, B = 56459816722, arrivals 120/204. -/
theorem cell14_arrivals :
    iter 120 56459816722 = 1 ∧ iter 204 508138350497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56459816722 ↔ P 508138350497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 203, value 2. -/
theorem cell14_meet : iter 203 56459816722 = iter 203 508138350497 := by
  decide +kernel
/-- Cell 16 at j = 2991: u = 27811 + 2991*131072 = 392064163, B = 225828957970, arrivals 122/225. -/
theorem cell16_arrivals :
    iter 122 225828957970 = 1 ∧ iter 225 2032460621729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 225828957970 ↔ P 2032460621729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 225828957970 ≠ iter k 2032460621729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2991: u = 224419 + 2991*262144 = 784297123, B = 451755142930, arrivals 142/142. -/
theorem cell17_arrivals :
    iter 142 451755142930 = 1 ∧ iter 142 4065796286369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 451755142930 ↔ P 4065796286369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 93, value 404291. -/
theorem cell17_meet : iter 93 451755142930 = iter 93 4065796286369 := by
  decide +kernel
/-- Cell 18 at j = 2991: u = 93347 + 2991*524288 = 1568238755, B = 903305522962, arrivals 143/143. -/
theorem cell18_arrivals :
    iter 143 903305522962 = 1 ∧ iter 143 8129749706657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 903305522962 ↔ P 8129749706657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 77, value 897203. -/
theorem cell18_meet : iter 77 903305522962 = iter 77 8129749706657 := by
  decide +kernel
/-- Cell 28 at j = 2991: u = 409824419 + 2991*452984832 = 1355287456931, B = 780645575192338, arrivals 175/259. -/
theorem cell28_arrivals :
    iter 175 780645575192338 = 1 ∧ iter 259 7025810176731041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 780645575192338 ↔ P 7025810176731041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 258, value 2. -/
theorem cell28_meet : iter 258 780645575192338 = iter 258 7025810176731041 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2991: [4, 9, 10, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 55141138 ≠ iter k 496270241 ∧
    iter k 1764552466 ≠ iter k 15880972193 ∧
    iter k 3528421138 ≠ iter k 31755790241 ∧
    iter k 225828957970 ≠ iter k 2032460621729 :=
  ⟨cell4_never_meet k, cell9_never_meet k, cell10_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2991
