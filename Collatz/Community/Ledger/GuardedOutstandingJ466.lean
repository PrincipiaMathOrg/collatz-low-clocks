set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 466.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 466, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 466 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 466.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ466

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










/-- Cell 0 at j = 466: u = 0 + 466*2 = 932, B = 536914, arrivals 108/100. -/
theorem cell0_arrivals :
    iter 108 536914 = 1 ∧ iter 100 4832225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536914 ↔ P 4832225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 536914 = iter 107 4832225 := by
  decide +kernel
/-- Cell 1 at j = 466: u = 1 + 466*4 = 1865, B = 1074322, arrivals 82/98. -/
theorem cell1_arrivals :
    iter 82 1074322 = 1 ∧ iter 98 9668897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074322 ↔ P 9668897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 97, value 2. -/
theorem cell1_meet : iter 97 1074322 = iter 97 9668897 := by
  decide +kernel
/-- Cell 2 at j = 466: u = 7 + 466*8 = 3735, B = 2151442, arrivals 53/156. -/
theorem cell2_arrivals :
    iter 53 2151442 = 1 ∧ iter 156 19362977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2151442 ↔ P 19362977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2151442 ≠ iter k 19362977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 466: u = 11 + 466*16 = 7467, B = 4301074, arrivals 130/130. -/
theorem cell3_arrivals :
    iter 130 4301074 = 1 ∧ iter 130 38709665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4301074 ↔ P 38709665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 22, value 544970. -/
theorem cell3_meet : iter 22 4301074 = iter 22 38709665 := by
  decide +kernel
/-- Cell 4 at j = 466: u = 19 + 466*32 = 14931, B = 8600338, arrivals 55/158. -/
theorem cell4_arrivals :
    iter 55 8600338 = 1 ∧ iter 158 77403041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8600338 ↔ P 77403041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8600338 ≠ iter k 77403041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 466: u = 3 + 466*64 = 29827, B = 17180434, arrivals 159/86. -/
theorem cell5_arrivals :
    iter 159 17180434 = 1 ∧ iter 86 154623905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17180434 ↔ P 154623905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 17180434 ≠ iter k 154623905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 466: u = 99 + 466*128 = 59747, B = 34414354, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 34414354 = 1 ∧ iter 133 309729185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34414354 ↔ P 309729185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 689843. -/
theorem cell6_meet : iter 31 34414354 = iter 31 309729185 := by
  decide +kernel
/-- Cell 7 at j = 466: u = 35 + 466*256 = 119331, B = 68734738, arrivals 104/180. -/
theorem cell7_arrivals :
    iter 104 68734738 = 1 ∧ iter 180 618612641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68734738 ↔ P 618612641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 179, value 2. -/
theorem cell7_meet : iter 179 68734738 = iter 179 618612641 := by
  decide +kernel
/-- Cell 8 at j = 466: u = 419 + 466*512 = 239011, B = 137670418, arrivals 143/143. -/
theorem cell8_arrivals :
    iter 143 137670418 = 1 ∧ iter 143 1239033761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137670418 ↔ P 1239033761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 23258117. -/
theorem cell8_meet : iter 20 137670418 = iter 20 1239033761 := by
  decide +kernel
/-- Cell 9 at j = 466: u = 675 + 466*1024 = 477859, B = 275246866, arrivals 98/98. -/
theorem cell9_arrivals :
    iter 98 275246866 = 1 ∧ iter 98 2477221793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 275246866 ↔ P 2477221793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 13078226. -/
theorem cell9_meet : iter 25 275246866 = iter 25 2477221793 := by
  decide +kernel
/-- Cell 10 at j = 466: u = 163 + 466*2048 = 954531, B = 549809938, arrivals 110/164. -/
theorem cell10_arrivals :
    iter 110 549809938 = 1 ∧ iter 164 4948289441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549809938 ↔ P 4948289441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 549809938 = iter 163 4948289441 := by
  decide +kernel
/-- Cell 11 at j = 466: u = 1187 + 466*4096 = 1909923, B = 1100115730, arrivals 108/146. -/
theorem cell11_arrivals :
    iter 108 1100115730 = 1 ∧ iter 146 9901041569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1100115730 ↔ P 9901041569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 145, value 2. -/
theorem cell11_meet : iter 145 1100115730 = iter 145 9901041569 := by
  decide +kernel
/-- Cell 12 at j = 466: u = 7331 + 466*8192 = 3824803, B = 2203086610, arrivals 166/204. -/
theorem cell12_arrivals :
    iter 166 2203086610 = 1 ∧ iter 204 19827779489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2203086610 ↔ P 19827779489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 2203086610 = iter 203 19827779489 := by
  decide +kernel
/-- Cell 13 at j = 466: u = 3235 + 466*16384 = 7638179, B = 4399591186, arrivals 148/148. -/
theorem cell13_arrivals :
    iter 148 4399591186 = 1 ∧ iter 148 39596320673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4399591186 ↔ P 39596320673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 9301358. -/
theorem cell13_meet : iter 39 4399591186 = iter 39 39596320673 := by
  decide +kernel
/-- Cell 14 at j = 466: u = 11427 + 466*32768 = 15281315, B = 8802037522, arrivals 149/149. -/
theorem cell14_arrivals :
    iter 149 8802037522 = 1 ∧ iter 149 79218337697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8802037522 ↔ P 79218337697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 91, value 3503. -/
theorem cell14_meet : iter 91 8802037522 = iter 91 79218337697 := by
  decide +kernel
/-- Cell 16 at j = 466: u = 27811 + 466*131072 = 61107363, B = 35197841170, arrivals 151/116. -/
theorem cell16_arrivals :
    iter 151 35197841170 = 1 ∧ iter 116 316780570529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35197841170 ↔ P 316780570529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 35197841170 ≠ iter k 316780570529 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 466: u = 224419 + 466*262144 = 122383523, B = 70492909330, arrivals 152/190. -/
theorem cell17_arrivals :
    iter 152 70492909330 = 1 ∧ iter 190 634436183969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70492909330 ↔ P 634436183969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 189, value 2. -/
theorem cell17_meet : iter 189 70492909330 = iter 189 634436183969 := by
  decide +kernel
/-- Cell 18 at j = 466: u = 93347 + 466*524288 = 244411555, B = 140781055762, arrivals 302/153. -/
theorem cell18_arrivals :
    iter 302 140781055762 = 1 ∧ iter 153 1267029501857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140781055762 ↔ P 1267029501857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 140781055762 ≠ iter k 1267029501857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 466: u = 409824419 + 466*452984832 = 211500756131, B = 121824435531538, arrivals 188/158. -/
theorem cell28_arrivals :
    iter 188 121824435531538 = 1 ∧ iter 158 1096419919783841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121824435531538 ↔ P 1096419919783841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 187, value 2. -/
theorem cell28_meet : iter 187 121824435531538 = iter 187 1096419919783841 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 466: [2, 4, 5, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2151442 ≠ iter k 19362977 ∧
    iter k 8600338 ≠ iter k 77403041 ∧
    iter k 17180434 ≠ iter k 154623905 ∧
    iter k 35197841170 ≠ iter k 316780570529 ∧
    iter k 140781055762 ≠ iter k 1267029501857 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ466
