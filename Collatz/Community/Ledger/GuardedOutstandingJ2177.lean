set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2177.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2177, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2177 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2177.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2177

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










/-- Cell 0 at j = 2177: u = 0 + 2177*2 = 4354, B = 2507986, arrivals 104/123. -/
theorem cell0_arrivals :
    iter 104 2507986 = 1 ∧ iter 123 22571873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2507986 ↔ P 22571873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2507986 ≠ iter k 22571873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2177: u = 1 + 2177*4 = 8709, B = 5016466, arrivals 105/181. -/
theorem cell1_arrivals :
    iter 105 5016466 = 1 ∧ iter 181 45148193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5016466 ↔ P 45148193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 180, value 2. -/
theorem cell1_meet : iter 180 5016466 = iter 180 45148193 := by
  decide +kernel
/-- Cell 2 at j = 2177: u = 7 + 2177*8 = 17423, B = 10035730, arrivals 136/136. -/
theorem cell2_arrivals :
    iter 136 10035730 = 1 ∧ iter 136 90321569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10035730 ↔ P 90321569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 60, value 1793. -/
theorem cell2_meet : iter 60 10035730 = iter 60 90321569 := by
  decide +kernel
/-- Cell 3 at j = 2177: u = 11 + 2177*16 = 34843, B = 20069650, arrivals 126/126. -/
theorem cell3_arrivals :
    iter 126 20069650 = 1 ∧ iter 126 180626849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20069650 ↔ P 180626849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 40826. -/
theorem cell3_meet : iter 66 20069650 = iter 66 180626849 := by
  decide +kernel
/-- Cell 4 at j = 2177: u = 19 + 2177*32 = 69683, B = 40137490, arrivals 108/108. -/
theorem cell4_arrivals :
    iter 108 40137490 = 1 ∧ iter 108 361237409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40137490 ↔ P 361237409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 1430336. -/
theorem cell4_meet : iter 27 40137490 = iter 27 361237409 := by
  decide +kernel
/-- Cell 5 at j = 2177: u = 3 + 2177*64 = 139331, B = 80254738, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 80254738 = 1 ∧ iter 109 722292641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80254738 ↔ P 722292641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 8948. -/
theorem cell5_meet : iter 48 80254738 = iter 48 722292641 := by
  decide +kernel
/-- Cell 6 at j = 2177: u = 99 + 2177*128 = 278755, B = 160562962, arrivals 121/159. -/
theorem cell6_arrivals :
    iter 121 160562962 = 1 ∧ iter 159 1445066657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 160562962 ↔ P 1445066657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 158, value 2. -/
theorem cell6_meet : iter 158 160562962 = iter 158 1445066657 := by
  decide +kernel
/-- Cell 7 at j = 2177: u = 35 + 2177*256 = 557347, B = 321031954, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 321031954 = 1 ∧ iter 141 2889287585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 321031954 ↔ P 2889287585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 48209168. -/
theorem cell7_meet : iter 17 321031954 = iter 17 2889287585 := by
  decide +kernel
/-- Cell 8 at j = 2177: u = 419 + 2177*512 = 1115043, B = 642264850, arrivals 188/131. -/
theorem cell8_arrivals :
    iter 188 642264850 = 1 ∧ iter 131 5780383649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 642264850 ↔ P 5780383649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 642264850 ≠ iter k 5780383649 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2177: u = 675 + 2177*1024 = 2229923, B = 1284435730, arrivals 162/162. -/
theorem cell9_arrivals :
    iter 162 1284435730 = 1 ∧ iter 162 11559921569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1284435730 ↔ P 11559921569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 59, value 1376264. -/
theorem cell9_meet : iter 59 1284435730 = iter 59 11559921569 := by
  decide +kernel
/-- Cell 10 at j = 2177: u = 163 + 2177*2048 = 4458659, B = 2568187666, arrivals 133/190. -/
theorem cell10_arrivals :
    iter 133 2568187666 = 1 ∧ iter 190 23113688993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2568187666 ↔ P 23113688993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2568187666 ≠ iter k 23113688993 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2177: u = 1187 + 2177*4096 = 8918179, B = 5136871186, arrivals 202/191. -/
theorem cell11_arrivals :
    iter 202 5136871186 = 1 ∧ iter 191 46231840673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5136871186 ↔ P 46231840673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5136871186 ≠ iter k 46231840673 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2177: u = 7331 + 2177*8192 = 17841315, B = 10276597522, arrivals 119/135. -/
theorem cell12_arrivals :
    iter 119 10276597522 = 1 ∧ iter 135 92489377697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10276597522 ↔ P 92489377697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 134, value 2. -/
theorem cell12_meet : iter 134 10276597522 = iter 134 92489377697 := by
  decide +kernel
/-- Cell 13 at j = 2177: u = 3235 + 2177*16384 = 35671203, B = 20546613010, arrivals 193/128. -/
theorem cell13_arrivals :
    iter 193 20546613010 = 1 ∧ iter 128 184919517089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20546613010 ↔ P 184919517089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 20546613010 ≠ iter k 184919517089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2177: u = 11427 + 2177*32768 = 71347363, B = 41096081170, arrivals 194/194. -/
theorem cell14_arrivals :
    iter 194 41096081170 = 1 ∧ iter 194 369864730529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41096081170 ↔ P 369864730529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 117, value 389. -/
theorem cell14_meet : iter 117 41096081170 = iter 117 369864730529 := by
  decide +kernel
/-- Cell 16 at j = 2177: u = 27811 + 2177*131072 = 285371555, B = 164374015762, arrivals 223/177. -/
theorem cell16_arrivals :
    iter 223 164374015762 = 1 ∧ iter 177 1479366141857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 164374015762 ↔ P 1479366141857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 222, value 2. -/
theorem cell16_meet : iter 222 164374015762 = iter 222 1479366141857 := by
  decide +kernel
/-- Cell 17 at j = 2177: u = 224419 + 2177*262144 = 570911907, B = 328845258514, arrivals 124/243. -/
theorem cell17_arrivals :
    iter 124 328845258514 = 1 ∧ iter 243 2959607326625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 328845258514 ↔ P 2959607326625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 328845258514 ≠ iter k 2959607326625 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2177: u = 93347 + 2177*524288 = 1141468323, B = 657485754130, arrivals 255/133. -/
theorem cell18_arrivals :
    iter 255 657485754130 = 1 ∧ iter 133 5917371787169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657485754130 ↔ P 5917371787169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 254, value 2. -/
theorem cell18_meet : iter 254 657485754130 = iter 254 5917371787169 := by
  decide +kernel
/-- Cell 28 at j = 2177: u = 409824419 + 2177*452984832 = 986557803683, B = 568257294921490, arrivals 187/187. -/
theorem cell28_arrivals :
    iter 187 568257294921490 = 1 ∧ iter 187 5114315654293409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568257294921490 ↔ P 5114315654293409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 8909131457. -/
theorem cell28_meet : iter 54 568257294921490 = iter 54 5114315654293409 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2177: [0, 8, 10, 11, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2507986 ≠ iter k 22571873 ∧
    iter k 642264850 ≠ iter k 5780383649 ∧
    iter k 2568187666 ≠ iter k 23113688993 ∧
    iter k 5136871186 ≠ iter k 46231840673 ∧
    iter k 20546613010 ≠ iter k 184919517089 ∧
    iter k 328845258514 ≠ iter k 2959607326625 :=
  ⟨cell0_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2177
