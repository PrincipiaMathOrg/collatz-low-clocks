set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3369.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3369, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3369 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3369.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3369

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










/-- Cell 0 at j = 3369: u = 0 + 3369*2 = 6738, B = 3881170, arrivals 141/201. -/
theorem cell0_arrivals :
    iter 141 3881170 = 1 ∧ iter 201 34930529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3881170 ↔ P 34930529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 200, value 2. -/
theorem cell0_meet : iter 200 3881170 = iter 200 34930529 := by
  decide +kernel
/-- Cell 1 at j = 3369: u = 1 + 3369*4 = 13477, B = 7762834, arrivals 142/142. -/
theorem cell1_arrivals :
    iter 142 7762834 = 1 ∧ iter 142 69865505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7762834 ↔ P 69865505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 136, value 20. -/
theorem cell1_meet : iter 136 7762834 = iter 136 69865505 := by
  decide +kernel
/-- Cell 2 at j = 3369: u = 7 + 3369*8 = 26959, B = 15528466, arrivals 189/119. -/
theorem cell2_arrivals :
    iter 189 15528466 = 1 ∧ iter 119 139756193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15528466 ↔ P 139756193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 188, value 2. -/
theorem cell2_meet : iter 188 15528466 = iter 188 139756193 := by
  decide +kernel
/-- Cell 3 at j = 3369: u = 11 + 3369*16 = 53915, B = 31055122, arrivals 106/87. -/
theorem cell3_arrivals :
    iter 106 31055122 = 1 ∧ iter 87 279496097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31055122 ↔ P 279496097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31055122 ≠ iter k 279496097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3369: u = 19 + 3369*32 = 107827, B = 62108434, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 62108434 = 1 ∧ iter 99 558975905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62108434 ↔ P 558975905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 23, value 11804213. -/
theorem cell4_meet : iter 23 62108434 = iter 23 558975905 := by
  decide +kernel
/-- Cell 5 at j = 3369: u = 3 + 3369*64 = 215619, B = 124196626, arrivals 146/73. -/
theorem cell5_arrivals :
    iter 146 124196626 = 1 ∧ iter 73 1117769633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124196626 ↔ P 1117769633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 124196626 ≠ iter k 1117769633 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3369: u = 99 + 3369*128 = 431331, B = 248446738, arrivals 204/212. -/
theorem cell6_arrivals :
    iter 204 248446738 = 1 ∧ iter 212 2236020641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248446738 ↔ P 2236020641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 211, value 2. -/
theorem cell6_meet : iter 211 248446738 = iter 211 2236020641 := by
  decide +kernel
/-- Cell 7 at j = 3369: u = 35 + 3369*256 = 862499, B = 496799506, arrivals 194/194. -/
theorem cell7_arrivals :
    iter 194 496799506 = 1 ∧ iter 194 4471195553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496799506 ↔ P 4471195553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 74604071. -/
theorem cell7_meet : iter 17 496799506 = iter 17 4471195553 := by
  decide +kernel
/-- Cell 8 at j = 3369: u = 419 + 3369*512 = 1725347, B = 993799954, arrivals 125/125. -/
theorem cell8_arrivals :
    iter 125 993799954 = 1 ∧ iter 125 8944199585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993799954 ↔ P 8944199585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 55964369. -/
theorem cell8_meet : iter 20 993799954 = iter 20 8944199585 := by
  decide +kernel
/-- Cell 9 at j = 3369: u = 675 + 3369*1024 = 3450531, B = 1987505938, arrivals 188/188. -/
theorem cell9_arrivals :
    iter 188 1987505938 = 1 ∧ iter 188 17887553441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1987505938 ↔ P 17887553441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 55961723. -/
theorem cell9_meet : iter 21 1987505938 = iter 21 17887553441 := by
  decide +kernel
/-- Cell 10 at j = 3369: u = 163 + 3369*2048 = 6899875, B = 3974328082, arrivals 211/127. -/
theorem cell10_arrivals :
    iter 211 3974328082 = 1 ∧ iter 127 35768952737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3974328082 ↔ P 35768952737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 3974328082 = iter 210 35768952737 := by
  decide +kernel
/-- Cell 11 at j = 3369: u = 1187 + 3369*4096 = 13800611, B = 7949152018, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 7949152018 = 1 ∧ iter 106 71542368161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7949152018 ↔ P 71542368161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 19917785. -/
theorem cell11_meet : iter 34 7949152018 = iter 34 71542368161 := by
  decide +kernel
/-- Cell 12 at j = 3369: u = 7331 + 3369*8192 = 27606179, B = 15901159186, arrivals 107/134. -/
theorem cell12_arrivals :
    iter 107 15901159186 = 1 ∧ iter 134 143110432673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15901159186 ↔ P 143110432673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15901159186 ≠ iter k 143110432673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3369: u = 3235 + 3369*16384 = 55200931, B = 31795736338, arrivals 192/116. -/
theorem cell13_arrivals :
    iter 192 31795736338 = 1 ∧ iter 116 286161627041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31795736338 ↔ P 286161627041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 191, value 2. -/
theorem cell13_meet : iter 191 31795736338 = iter 191 286161627041 := by
  decide +kernel
/-- Cell 14 at j = 3369: u = 11427 + 3369*32768 = 110406819, B = 63594327826, arrivals 220/220. -/
theorem cell14_arrivals :
    iter 220 63594327826 = 1 ∧ iter 220 572348950433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63594327826 ↔ P 572348950433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 75626660. -/
theorem cell14_meet : iter 43 63594327826 = iter 43 572348950433 := by
  decide +kernel
/-- Cell 16 at j = 3369: u = 27811 + 3369*131072 = 441609379, B = 254367002386, arrivals 111/111. -/
theorem cell16_arrivals :
    iter 111 254367002386 = 1 ∧ iter 111 2289303021473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254367002386 ↔ P 2289303021473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 124625. -/
theorem cell16_meet : iter 59 254367002386 = iter 59 2289303021473 := by
  decide +kernel
/-- Cell 17 at j = 3369: u = 224419 + 3369*262144 = 883387555, B = 508831231762, arrivals 134/134. -/
theorem cell17_arrivals :
    iter 134 508831231762 = 1 ∧ iter 134 4579481085857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508831231762 ↔ P 4579481085857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 93, value 16868. -/
theorem cell17_meet : iter 93 508831231762 = iter 93 4579481085857 := by
  decide +kernel
/-- Cell 18 at j = 3369: u = 93347 + 3369*524288 = 1766419619, B = 1017457700626, arrivals 170/224. -/
theorem cell18_arrivals :
    iter 170 1017457700626 = 1 ∧ iter 224 9157119305633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1017457700626 ↔ P 9157119305633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 223, value 2. -/
theorem cell18_meet : iter 223 1017457700626 = iter 223 9157119305633 := by
  decide +kernel
/-- Cell 28 at j = 3369: u = 409824419 + 3369*452984832 = 1526515723427, B = 879273056694034, arrivals 267/267. -/
theorem cell28_arrivals :
    iter 267 879273056694034 = 1 ∧ iter 267 7913457510246305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879273056694034 ↔ P 7913457510246305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 275393700245. -/
theorem cell28_meet : iter 37 879273056694034 = iter 37 7913457510246305 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 3369: [3, 5, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 31055122 ≠ iter k 279496097 ∧
    iter k 124196626 ≠ iter k 1117769633 ∧
    iter k 15901159186 ≠ iter k 143110432673 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3369
