set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2574.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2574, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2574 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2574.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2574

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










/-- Cell 0 at j = 2574: u = 0 + 2574*2 = 5148, B = 2965330, arrivals 128/101. -/
theorem cell0_arrivals :
    iter 128 2965330 = 1 ∧ iter 101 26687969 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2965330 ↔ P 26687969 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2965330 ≠ iter k 26687969 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2574: u = 1 + 2574*4 = 10297, B = 5931154, arrivals 97/129. -/
theorem cell1_arrivals :
    iter 97 5931154 = 1 ∧ iter 129 53380385 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5931154 ↔ P 53380385 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 5931154 = iter 128 53380385 := by
  decide +kernel
/-- Cell 2 at j = 2574: u = 7 + 2574*8 = 20599, B = 11865106, arrivals 130/114. -/
theorem cell2_arrivals :
    iter 130 11865106 = 1 ∧ iter 114 106785953 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11865106 ↔ P 106785953 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 11865106 = iter 129 106785953 := by
  decide +kernel
/-- Cell 3 at j = 2574: u = 11 + 2574*16 = 41195, B = 23728402, arrivals 131/99. -/
theorem cell3_arrivals :
    iter 131 23728402 = 1 ∧ iter 99 213555617 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23728402 ↔ P 213555617 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 23728402 = iter 130 213555617 := by
  decide +kernel
/-- Cell 4 at j = 2574: u = 19 + 2574*32 = 82387, B = 47454994, arrivals 116/273. -/
theorem cell4_arrivals :
    iter 116 47454994 = 1 ∧ iter 273 427094945 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47454994 ↔ P 427094945 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47454994 ≠ iter k 427094945 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2574: u = 3 + 2574*64 = 164739, B = 94889746, arrivals 101/101. -/
theorem cell5_arrivals :
    iter 101 94889746 = 1 ∧ iter 101 854007713 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94889746 ↔ P 854007713 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 3804167. -/
theorem cell5_meet : iter 30 94889746 = iter 30 854007713 := by
  decide +kernel
/-- Cell 6 at j = 2574: u = 99 + 2574*128 = 329571, B = 189832978, arrivals 134/275. -/
theorem cell6_arrivals :
    iter 134 189832978 = 1 ∧ iter 275 1708496801 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189832978 ↔ P 1708496801 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 189832978 ≠ iter k 1708496801 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2574: u = 35 + 2574*256 = 658979, B = 379571986, arrivals 103/165. -/
theorem cell7_arrivals :
    iter 103 379571986 = 1 ∧ iter 165 3416147873 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 379571986 ↔ P 3416147873 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 379571986 = iter 164 3416147873 := by
  decide +kernel
/-- Cell 8 at j = 2574: u = 419 + 2574*512 = 1318307, B = 759344914, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 759344914 = 1 ∧ iter 120 6834104225 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 759344914 ↔ P 6834104225 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 85522763. -/
theorem cell8_meet : iter 19 759344914 = iter 19 6834104225 := by
  decide +kernel
/-- Cell 9 at j = 2574: u = 675 + 2574*1024 = 2636451, B = 1518595858, arrivals 110/110. -/
theorem cell9_arrivals :
    iter 110 1518595858 = 1 ∧ iter 110 13667362721 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1518595858 ↔ P 13667362721 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 2892737. -/
theorem cell9_meet : iter 55 1518595858 = iter 55 13667362721 := by
  decide +kernel
/-- Cell 10 at j = 2574: u = 163 + 2574*2048 = 5271715, B = 3036507922, arrivals 138/106. -/
theorem cell10_arrivals :
    iter 138 3036507922 = 1 ∧ iter 106 27328571297 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3036507922 ↔ P 27328571297 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3036507922 = iter 137 27328571297 := by
  decide +kernel
/-- Cell 11 at j = 2574: u = 1187 + 2574*4096 = 10544291, B = 6073511698, arrivals 93/107. -/
theorem cell11_arrivals :
    iter 93 6073511698 = 1 ∧ iter 107 54661605281 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6073511698 ↔ P 54661605281 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 106, value 2. -/
theorem cell11_meet : iter 106 6073511698 = iter 106 54661605281 := by
  decide +kernel
/-- Cell 12 at j = 2574: u = 7331 + 2574*8192 = 21093539, B = 12149878546, arrivals 140/124. -/
theorem cell12_arrivals :
    iter 140 12149878546 = 1 ∧ iter 124 109348906913 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12149878546 ↔ P 109348906913 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 12149878546 = iter 139 109348906913 := by
  decide +kernel
/-- Cell 13 at j = 2574: u = 3235 + 2574*16384 = 42175651, B = 24293175058, arrivals 171/236. -/
theorem cell13_arrivals :
    iter 171 24293175058 = 1 ∧ iter 236 218638575521 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24293175058 ↔ P 218638575521 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24293175058 ≠ iter k 218638575521 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2574: u = 11427 + 2574*32768 = 84356259, B = 48589205266, arrivals 180/115. -/
theorem cell14_arrivals :
    iter 180 48589205266 = 1 ∧ iter 115 437302847393 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48589205266 ↔ P 437302847393 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 48589205266 ≠ iter k 437302847393 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2574: u = 27811 + 2574*131072 = 337407139, B = 194346512146, arrivals 117/117. -/
theorem cell16_arrivals :
    iter 117 194346512146 = 1 ∧ iter 117 1749118609313 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194346512146 ↔ P 1749118609313 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 40, value 616313981. -/
theorem cell16_meet : iter 40 194346512146 = iter 40 1749118609313 := by
  decide +kernel
/-- Cell 17 at j = 2574: u = 224419 + 2574*262144 = 674983075, B = 388790251282, arrivals 129/202. -/
theorem cell17_arrivals :
    iter 129 388790251282 = 1 ∧ iter 202 3499112261537 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388790251282 ↔ P 3499112261537 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 388790251282 ≠ iter k 3499112261537 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2574: u = 93347 + 2574*524288 = 1349610659, B = 777375739666, arrivals 241/241. -/
theorem cell18_arrivals :
    iter 241 777375739666 = 1 ∧ iter 241 6996381656993 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 777375739666 ↔ P 6996381656993 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 67, value 1084574. -/
theorem cell18_meet : iter 67 777375739666 = iter 67 6996381656993 := by
  decide +kernel
/-- Cell 28 at j = 2574: u = 409824419 + 2574*452984832 = 1166392781987, B = 671842242424594, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 671842242424594 = 1 ∧ iter 216 6046580181821345 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671842242424594 ↔ P 6046580181821345 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 266319267533. -/
theorem cell28_meet : iter 43 671842242424594 = iter 43 6046580181821345 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2574: [0, 4, 6, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2965330 ≠ iter k 26687969 ∧
    iter k 47454994 ≠ iter k 427094945 ∧
    iter k 189832978 ≠ iter k 1708496801 ∧
    iter k 24293175058 ≠ iter k 218638575521 ∧
    iter k 48589205266 ≠ iter k 437302847393 ∧
    iter k 388790251282 ≠ iter k 3499112261537 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2574
