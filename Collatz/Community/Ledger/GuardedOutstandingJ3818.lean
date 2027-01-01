set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3818.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3818, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3818 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3818.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3818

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










/-- Cell 0 at j = 3818: u = 0 + 3818*2 = 7636, B = 4398418, arrivals 157/130. -/
theorem cell0_arrivals :
    iter 157 4398418 = 1 ∧ iter 130 39585761 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4398418 ↔ P 39585761 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4398418 ≠ iter k 39585761 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3818: u = 1 + 3818*4 = 15273, B = 8797330, arrivals 120/128. -/
theorem cell1_arrivals :
    iter 120 8797330 = 1 ∧ iter 128 79175969 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8797330 ↔ P 79175969 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 127, value 2. -/
theorem cell1_meet : iter 127 8797330 = iter 127 79175969 := by
  decide +kernel
/-- Cell 2 at j = 3818: u = 7 + 3818*8 = 30551, B = 17597458, arrivals 121/205. -/
theorem cell2_arrivals :
    iter 121 17597458 = 1 ∧ iter 205 158377121 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17597458 ↔ P 158377121 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 204, value 2. -/
theorem cell2_meet : iter 204 17597458 = iter 204 158377121 := by
  decide +kernel
/-- Cell 3 at j = 3818: u = 11 + 3818*16 = 61099, B = 35193106, arrivals 130/206. -/
theorem cell3_arrivals :
    iter 130 35193106 = 1 ∧ iter 206 316737953 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35193106 ↔ P 316737953 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 205, value 2. -/
theorem cell3_meet : iter 205 35193106 = iter 205 316737953 := by
  decide +kernel
/-- Cell 4 at j = 3818: u = 19 + 3818*32 = 122195, B = 70384402, arrivals 104/161. -/
theorem cell4_arrivals :
    iter 104 70384402 = 1 ∧ iter 161 633459617 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70384402 ↔ P 633459617 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70384402 ≠ iter k 633459617 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3818: u = 3 + 3818*64 = 244355, B = 140748562, arrivals 105/208. -/
theorem cell5_arrivals :
    iter 105 140748562 = 1 ∧ iter 208 1266737057 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140748562 ↔ P 1266737057 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 140748562 ≠ iter k 1266737057 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3818: u = 99 + 3818*128 = 488803, B = 281550610, arrivals 87/87. -/
theorem cell6_arrivals :
    iter 87 281550610 = 1 ∧ iter 87 2533955489 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281550610 ↔ P 2533955489 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 35673986. -/
theorem cell6_meet : iter 22 281550610 = iter 22 2533955489 := by
  decide +kernel
/-- Cell 7 at j = 3818: u = 35 + 3818*256 = 977443, B = 563007250, arrivals 210/134. -/
theorem cell7_arrivals :
    iter 210 563007250 = 1 ∧ iter 134 5067065249 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563007250 ↔ P 5067065249 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 209, value 2. -/
theorem cell7_meet : iter 209 563007250 = iter 209 5067065249 := by
  decide +kernel
/-- Cell 8 at j = 3818: u = 419 + 3818*512 = 1955235, B = 1126215442, arrivals 211/211. -/
theorem cell8_arrivals :
    iter 211 1126215442 = 1 ∧ iter 211 10135938977 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1126215442 ↔ P 10135938977 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 285395177. -/
theorem cell8_meet : iter 21 1126215442 = iter 21 10135938977 := by
  decide +kernel
/-- Cell 9 at j = 3818: u = 675 + 3818*1024 = 3910307, B = 2252336914, arrivals 212/212. -/
theorem cell9_arrivals :
    iter 212 2252336914 = 1 ∧ iter 212 20271032225 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2252336914 ↔ P 20271032225 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 19047035. -/
theorem cell9_meet : iter 37 2252336914 = iter 37 20271032225 := by
  decide +kernel
/-- Cell 10 at j = 3818: u = 163 + 3818*2048 = 7819427, B = 4503990034, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4503990034 = 1 ∧ iter 148 40535910305 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4503990034 ↔ P 40535910305 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 48, value 1506422. -/
theorem cell10_meet : iter 48 4503990034 = iter 48 40535910305 := by
  decide +kernel
/-- Cell 11 at j = 3818: u = 1187 + 3818*4096 = 15639715, B = 9008475922, arrivals 214/214. -/
theorem cell11_arrivals :
    iter 214 9008475922 = 1 ∧ iter 214 81076283297 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9008475922 ↔ P 81076283297 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 77483. -/
theorem cell11_meet : iter 104 9008475922 = iter 104 81076283297 := by
  decide +kernel
/-- Cell 12 at j = 3818: u = 7331 + 3818*8192 = 31284387, B = 18019806994, arrivals 139/215. -/
theorem cell12_arrivals :
    iter 139 18019806994 = 1 ∧ iter 215 162178262945 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18019806994 ↔ P 162178262945 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 18019806994 = iter 214 162178262945 := by
  decide +kernel
/-- Cell 13 at j = 3818: u = 3235 + 3818*16384 = 62557347, B = 36033031954, arrivals 140/216. -/
theorem cell13_arrivals :
    iter 140 36033031954 = 1 ∧ iter 216 324297287585 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36033031954 ↔ P 324297287585 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 36033031954 = iter 215 324297287585 := by
  decide +kernel
/-- Cell 14 at j = 3818: u = 11427 + 3818*32768 = 125119651, B = 72068919058, arrivals 160/198. -/
theorem cell14_arrivals :
    iter 160 72068919058 = 1 ∧ iter 198 648620271521 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72068919058 ↔ P 648620271521 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 197, value 2. -/
theorem cell14_meet : iter 197 72068919058 = iter 197 648620271521 := by
  decide +kernel
/-- Cell 16 at j = 3818: u = 27811 + 3818*131072 = 500460707, B = 288265367314, arrivals 219/219. -/
theorem cell16_arrivals :
    iter 219 288265367314 = 1 ∧ iter 219 2594388305825 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288265367314 ↔ P 2594388305825 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 15253049. -/
theorem cell16_meet : iter 57 288265367314 = iter 57 2594388305825 := by
  decide +kernel
/-- Cell 17 at j = 3818: u = 224419 + 3818*262144 = 1001090211, B = 576627961618, arrivals 144/220. -/
theorem cell17_arrivals :
    iter 144 576627961618 = 1 ∧ iter 220 5189651654561 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576627961618 ↔ P 5189651654561 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 219, value 2. -/
theorem cell17_meet : iter 219 576627961618 = iter 219 5189651654561 := by
  decide +kernel
/-- Cell 18 at j = 3818: u = 93347 + 3818*524288 = 2001824931, B = 1153051160338, arrivals 221/202. -/
theorem cell18_arrivals :
    iter 221 1153051160338 = 1 ∧ iter 202 10377460443041 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1153051160338 ↔ P 10377460443041 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1153051160338 ≠ iter k 10377460443041 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3818: u = 409824419 + 3818*452984832 = 1729905912995, B = 996425805885202, arrivals 226/283. -/
theorem cell28_arrivals :
    iter 226 996425805885202 = 1 ∧ iter 283 8967832252966817 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996425805885202 ↔ P 8967832252966817 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 996425805885202 ≠ iter k 8967832252966817 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3818: [0, 4, 5, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4398418 ≠ iter k 39585761 ∧
    iter k 70384402 ≠ iter k 633459617 ∧
    iter k 140748562 ≠ iter k 1266737057 ∧
    iter k 1153051160338 ≠ iter k 10377460443041 ∧
    iter k 996425805885202 ≠ iter k 8967832252966817 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3818
