set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 974.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 974, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 974 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 974.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ974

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










/-- Cell 0 at j = 974: u = 0 + 974*2 = 1948, B = 1122130, arrivals 201/144. -/
theorem cell0_arrivals :
    iter 201 1122130 = 1 ∧ iter 144 10099169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122130 ↔ P 10099169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1122130 ≠ iter k 10099169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 974: u = 1 + 974*4 = 3897, B = 2244754, arrivals 156/53. -/
theorem cell1_arrivals :
    iter 156 2244754 = 1 ∧ iter 53 20202785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2244754 ↔ P 20202785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2244754 ≠ iter k 20202785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 974: u = 7 + 974*8 = 7799, B = 4492306, arrivals 146/108. -/
theorem cell2_arrivals :
    iter 146 4492306 = 1 ∧ iter 108 40430753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4492306 ↔ P 40430753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 4492306 = iter 145 40430753 := by
  decide +kernel
/-- Cell 3 at j = 974: u = 11 + 974*16 = 15595, B = 8982802, arrivals 166/101. -/
theorem cell3_arrivals :
    iter 166 8982802 = 1 ∧ iter 101 80845217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8982802 ↔ P 80845217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8982802 ≠ iter k 80845217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 974: u = 19 + 974*32 = 31187, B = 17963794, arrivals 94/110. -/
theorem cell4_arrivals :
    iter 94 17963794 = 1 ∧ iter 110 161674145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17963794 ↔ P 161674145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 109, value 2. -/
theorem cell4_meet : iter 109 17963794 = iter 109 161674145 := by
  decide +kernel
/-- Cell 5 at j = 974: u = 3 + 974*64 = 62339, B = 35907346, arrivals 84/114. -/
theorem cell5_arrivals :
    iter 84 35907346 = 1 ∧ iter 114 323166113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35907346 ↔ P 323166113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 113, value 2. -/
theorem cell5_meet : iter 113 35907346 = iter 113 323166113 := by
  decide +kernel
/-- Cell 6 at j = 974: u = 99 + 974*128 = 124771, B = 71868178, arrivals 80/112. -/
theorem cell6_arrivals :
    iter 80 71868178 = 1 ∧ iter 112 646813601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71868178 ↔ P 646813601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 111, value 2. -/
theorem cell6_meet : iter 111 71868178 = iter 111 646813601 := by
  decide +kernel
/-- Cell 7 at j = 974: u = 35 + 974*256 = 249379, B = 143642386, arrivals 81/81. -/
theorem cell7_arrivals :
    iter 81 143642386 = 1 ∧ iter 81 1292781473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143642386 ↔ P 1292781473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 54, value 20270. -/
theorem cell7_meet : iter 54 143642386 = iter 54 1292781473 := by
  decide +kernel
/-- Cell 8 at j = 974: u = 419 + 974*512 = 499107, B = 287485714, arrivals 182/182. -/
theorem cell8_arrivals :
    iter 182 287485714 = 1 ∧ iter 182 2587371425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287485714 ↔ P 2587371425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 32378663. -/
theorem cell8_meet : iter 19 287485714 = iter 19 2587371425 := by
  decide +kernel
/-- Cell 9 at j = 974: u = 675 + 974*1024 = 998051, B = 574877458, arrivals 145/183. -/
theorem cell9_arrivals :
    iter 145 574877458 = 1 ∧ iter 183 5173897121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574877458 ↔ P 5173897121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 182, value 2. -/
theorem cell9_meet : iter 182 574877458 = iter 182 5173897121 := by
  decide +kernel
/-- Cell 10 at j = 974: u = 163 + 974*2048 = 1994915, B = 1149071122, arrivals 146/100. -/
theorem cell10_arrivals :
    iter 146 1149071122 = 1 ∧ iter 100 10341640097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149071122 ↔ P 10341640097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 145, value 2. -/
theorem cell10_meet : iter 145 1149071122 = iter 145 10341640097 := by
  decide +kernel
/-- Cell 11 at j = 974: u = 1187 + 974*4096 = 3990691, B = 2298638098, arrivals 212/85. -/
theorem cell11_arrivals :
    iter 212 2298638098 = 1 ∧ iter 85 20687742881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2298638098 ↔ P 20687742881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2298638098 ≠ iter k 20687742881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 974: u = 7331 + 974*8192 = 7986339, B = 4600131346, arrivals 156/118. -/
theorem cell12_arrivals :
    iter 156 4600131346 = 1 ∧ iter 118 41401182113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4600131346 ↔ P 41401182113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 155, value 2. -/
theorem cell12_meet : iter 155 4600131346 = iter 155 41401182113 := by
  decide +kernel
/-- Cell 13 at j = 974: u = 3235 + 974*16384 = 15961251, B = 9193680658, arrivals 87/176. -/
theorem cell13_arrivals :
    iter 87 9193680658 = 1 ∧ iter 176 82743125921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9193680658 ↔ P 82743125921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 9193680658 ≠ iter k 82743125921 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 974: u = 11427 + 974*32768 = 31927459, B = 18390216466, arrivals 88/242. -/
theorem cell14_arrivals :
    iter 88 18390216466 = 1 ∧ iter 242 165511948193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18390216466 ↔ P 165511948193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 241, value 2. -/
theorem cell14_meet : iter 241 18390216466 = iter 241 165511948193 := by
  decide +kernel
/-- Cell 16 at j = 974: u = 27811 + 974*131072 = 127691939, B = 73550556946, arrivals 244/122. -/
theorem cell16_arrivals :
    iter 244 73550556946 = 1 ∧ iter 122 661955012513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73550556946 ↔ P 661955012513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 243, value 2. -/
theorem cell16_meet : iter 243 73550556946 = iter 243 661955012513 := by
  decide +kernel
/-- Cell 17 at j = 974: u = 224419 + 974*262144 = 255552675, B = 147198340882, arrivals 123/175. -/
theorem cell17_arrivals :
    iter 123 147198340882 = 1 ∧ iter 175 1324785067937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147198340882 ↔ P 1324785067937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 174, value 2. -/
theorem cell17_meet : iter 174 147198340882 = iter 174 1324785067937 := by
  decide +kernel
/-- Cell 18 at j = 974: u = 93347 + 974*524288 = 510749859, B = 294191918866, arrivals 200/181. -/
theorem cell18_arrivals :
    iter 200 294191918866 = 1 ∧ iter 181 2647727269793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294191918866 ↔ P 2647727269793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 294191918866 ≠ iter k 2647727269793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 974: u = 409824419 + 974*452984832 = 441617050787, B = 254371421253394, arrivals 186/113. -/
theorem cell28_arrivals :
    iter 186 254371421253394 = 1 ∧ iter 113 2289342791280545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254371421253394 ↔ P 2289342791280545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 254371421253394 ≠ iter k 2289342791280545 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 974: [0, 1, 3, 11, 13, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1122130 ≠ iter k 10099169 ∧
    iter k 2244754 ≠ iter k 20202785 ∧
    iter k 8982802 ≠ iter k 80845217 ∧
    iter k 2298638098 ≠ iter k 20687742881 ∧
    iter k 9193680658 ≠ iter k 82743125921 ∧
    iter k 294191918866 ≠ iter k 2647727269793 ∧
    iter k 254371421253394 ≠ iter k 2289342791280545 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ974
