set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2659.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2659, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2659 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2659.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2659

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










/-- Cell 0 at j = 2659: u = 0 + 2659*2 = 5318, B = 3063250, arrivals 212/120. -/
theorem cell0_arrivals :
    iter 212 3063250 = 1 ∧ iter 120 27569249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3063250 ↔ P 27569249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 211, value 2. -/
theorem cell0_meet : iter 211 3063250 = iter 211 27569249 := by
  decide +kernel
/-- Cell 1 at j = 2659: u = 1 + 2659*4 = 10637, B = 6126994, arrivals 110/83. -/
theorem cell1_arrivals :
    iter 110 6126994 = 1 ∧ iter 83 55142945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6126994 ↔ P 55142945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6126994 ≠ iter k 55142945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2659: u = 7 + 2659*8 = 21279, B = 12256786, arrivals 111/76. -/
theorem cell2_arrivals :
    iter 111 12256786 = 1 ∧ iter 76 110311073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12256786 ↔ P 110311073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12256786 ≠ iter k 110311073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2659: u = 11 + 2659*16 = 42555, B = 24511762, arrivals 280/272. -/
theorem cell3_arrivals :
    iter 280 24511762 = 1 ∧ iter 272 220605857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24511762 ↔ P 220605857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 279, value 2. -/
theorem cell3_meet : iter 279 24511762 = iter 279 220605857 := by
  decide +kernel
/-- Cell 4 at j = 2659: u = 19 + 2659*32 = 85107, B = 49021714, arrivals 113/113. -/
theorem cell4_arrivals :
    iter 113 49021714 = 1 ∧ iter 113 441195425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49021714 ↔ P 441195425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 71, value 252416. -/
theorem cell4_meet : iter 71 49021714 = iter 71 441195425 := by
  decide +kernel
/-- Cell 5 at j = 2659: u = 3 + 2659*64 = 170179, B = 98023186, arrivals 190/133. -/
theorem cell5_arrivals :
    iter 190 98023186 = 1 ∧ iter 133 882208673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 98023186 ↔ P 882208673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 98023186 ≠ iter k 882208673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2659: u = 99 + 2659*128 = 340451, B = 196099858, arrivals 115/115. -/
theorem cell6_arrivals :
    iter 115 196099858 = 1 ∧ iter 115 1764898721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196099858 ↔ P 1764898721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 3930860. -/
theorem cell6_meet : iter 31 196099858 = iter 31 1764898721 := by
  decide +kernel
/-- Cell 7 at j = 2659: u = 35 + 2659*256 = 680739, B = 392105746, arrivals 219/116. -/
theorem cell7_arrivals :
    iter 219 392105746 = 1 ∧ iter 116 3528951713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 392105746 ↔ P 3528951713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 392105746 ≠ iter k 3528951713 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2659: u = 419 + 2659*512 = 1361827, B = 784412434, arrivals 117/117. -/
theorem cell8_arrivals :
    iter 117 784412434 = 1 ∧ iter 117 7059711905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784412434 ↔ P 7059711905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 77, value 7013. -/
theorem cell8_meet : iter 77 784412434 = iter 77 7059711905 := by
  decide +kernel
/-- Cell 9 at j = 2659: u = 675 + 2659*1024 = 2723491, B = 1568730898, arrivals 156/194. -/
theorem cell9_arrivals :
    iter 156 1568730898 = 1 ∧ iter 194 14118578081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1568730898 ↔ P 14118578081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 193, value 2. -/
theorem cell9_meet : iter 193 1568730898 = iter 193 14118578081 := by
  decide +kernel
/-- Cell 10 at j = 2659: u = 163 + 2659*2048 = 5445795, B = 3136778002, arrivals 92/92. -/
theorem cell10_arrivals :
    iter 92 3136778002 = 1 ∧ iter 92 28231002017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3136778002 ↔ P 28231002017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 43, value 1243424. -/
theorem cell10_meet : iter 43 3136778002 = iter 43 28231002017 := by
  decide +kernel
/-- Cell 11 at j = 2659: u = 1187 + 2659*4096 = 10892451, B = 6274051858, arrivals 139/196. -/
theorem cell11_arrivals :
    iter 139 6274051858 = 1 ∧ iter 196 56466466721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6274051858 ↔ P 56466466721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6274051858 ≠ iter k 56466466721 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2659: u = 7331 + 2659*8192 = 21789859, B = 12550958866, arrivals 94/151. -/
theorem cell12_arrivals :
    iter 94 12550958866 = 1 ∧ iter 151 112958629793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12550958866 ↔ P 112958629793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12550958866 ≠ iter k 112958629793 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2659: u = 3235 + 2659*16384 = 43568291, B = 25095335698, arrivals 198/225. -/
theorem cell13_arrivals :
    iter 198 25095335698 = 1 ∧ iter 225 225858021281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25095335698 ↔ P 225858021281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25095335698 ≠ iter k 225858021281 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2659: u = 11427 + 2659*32768 = 87141539, B = 50193526546, arrivals 161/245. -/
theorem cell14_arrivals :
    iter 161 50193526546 = 1 ∧ iter 245 451741738913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50193526546 ↔ P 451741738913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 244, value 2. -/
theorem cell14_meet : iter 244 50193526546 = iter 244 451741738913 := by
  decide +kernel
/-- Cell 16 at j = 2659: u = 27811 + 2659*131072 = 348548259, B = 200763797266, arrivals 201/201. -/
theorem cell16_arrivals :
    iter 201 200763797266 = 1 ∧ iter 201 1806874175393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200763797266 ↔ P 1806874175393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 596199818. -/
theorem cell16_meet : iter 29 200763797266 = iter 29 1806874175393 := by
  decide +kernel
/-- Cell 17 at j = 2659: u = 224419 + 2659*262144 = 697265315, B = 401624821522, arrivals 126/286. -/
theorem cell17_arrivals :
    iter 126 401624821522 = 1 ∧ iter 286 3614623393697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401624821522 ↔ P 3614623393697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 285, value 2. -/
theorem cell17_meet : iter 285 401624821522 = iter 285 3614623393697 := by
  decide +kernel
/-- Cell 18 at j = 2659: u = 93347 + 2659*524288 = 1394175139, B = 803044880146, arrivals 146/184. -/
theorem cell18_arrivals :
    iter 146 803044880146 = 1 ∧ iter 184 7227403921313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803044880146 ↔ P 7227403921313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 803044880146 = iter 183 7227403921313 := by
  decide +kernel
/-- Cell 28 at j = 2659: u = 409824419 + 2659*452984832 = 1204896492707, B = 694020379799314, arrivals 178/216. -/
theorem cell28_arrivals :
    iter 178 694020379799314 = 1 ∧ iter 216 6246183418193825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 694020379799314 ↔ P 6246183418193825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 694020379799314 = iter 215 6246183418193825 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2659: [1, 2, 5, 7, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6126994 ≠ iter k 55142945 ∧
    iter k 12256786 ≠ iter k 110311073 ∧
    iter k 98023186 ≠ iter k 882208673 ∧
    iter k 392105746 ≠ iter k 3528951713 ∧
    iter k 6274051858 ≠ iter k 56466466721 ∧
    iter k 12550958866 ≠ iter k 112958629793 ∧
    iter k 25095335698 ≠ iter k 225858021281 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ2659
