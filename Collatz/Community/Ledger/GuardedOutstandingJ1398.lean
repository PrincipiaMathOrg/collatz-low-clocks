set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1398.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1398, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1398 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1398.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1398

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










/-- Cell 0 at j = 1398: u = 0 + 1398*2 = 2796, B = 1610578, arrivals 81/97. -/
theorem cell0_arrivals :
    iter 81 1610578 = 1 ∧ iter 97 14495201 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1610578 ↔ P 14495201 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 1610578 = iter 96 14495201 := by
  decide +kernel
/-- Cell 1 at j = 1398: u = 1 + 1398*4 = 5593, B = 3221650, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 3221650 = 1 ∧ iter 101 28994849 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3221650 ↔ P 28994849 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 19, value 362846. -/
theorem cell1_meet : iter 19 3221650 = iter 19 28994849 := by
  decide +kernel
/-- Cell 2 at j = 1398: u = 7 + 1398*8 = 11191, B = 6446098, arrivals 99/99. -/
theorem cell2_arrivals :
    iter 99 6446098 = 1 ∧ iter 99 58014881 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6446098 ↔ P 58014881 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 75, value 692. -/
theorem cell2_meet : iter 75 6446098 = iter 75 58014881 := by
  decide +kernel
/-- Cell 3 at j = 1398: u = 11 + 1398*16 = 22379, B = 12890386, arrivals 100/241. -/
theorem cell3_arrivals :
    iter 100 12890386 = 1 ∧ iter 241 116013473 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12890386 ↔ P 116013473 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12890386 ≠ iter k 116013473 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1398: u = 19 + 1398*32 = 44755, B = 25778962, arrivals 101/104. -/
theorem cell4_arrivals :
    iter 101 25778962 = 1 ∧ iter 104 232010657 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25778962 ↔ P 232010657 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25778962 ≠ iter k 232010657 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1398: u = 3 + 1398*64 = 89475, B = 51537682, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 51537682 = 1 ∧ iter 159 463839137 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51537682 ↔ P 463839137 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 93, value 47. -/
theorem cell5_meet : iter 93 51537682 = iter 93 463839137 := by
  decide +kernel
/-- Cell 6 at j = 1398: u = 99 + 1398*128 = 179043, B = 103128850, arrivals 87/244. -/
theorem cell6_arrivals :
    iter 87 103128850 = 1 ∧ iter 244 928159649 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103128850 ↔ P 928159649 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 103128850 ≠ iter k 928159649 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1398: u = 35 + 1398*256 = 357923, B = 206163730, arrivals 142/142. -/
theorem cell7_arrivals :
    iter 142 206163730 = 1 ∧ iter 142 1855473569 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 206163730 ↔ P 1855473569 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 124, value 101. -/
theorem cell7_meet : iter 124 206163730 = iter 124 1855473569 := by
  decide +kernel
/-- Cell 8 at j = 1398: u = 419 + 1398*512 = 716195, B = 412528402, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 412528402 = 1 ∧ iter 105 3712755617 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 412528402 ↔ P 3712755617 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 1033652. -/
theorem cell8_meet : iter 34 412528402 = iter 34 3712755617 := by
  decide +kernel
/-- Cell 9 at j = 1398: u = 675 + 1398*1024 = 1432227, B = 824962834, arrivals 144/109. -/
theorem cell9_arrivals :
    iter 144 824962834 = 1 ∧ iter 109 7424665505 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 824962834 ↔ P 7424665505 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 824962834 ≠ iter k 7424665505 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1398: u = 163 + 1398*2048 = 2863267, B = 1649241874, arrivals 145/145. -/
theorem cell10_arrivals :
    iter 145 1649241874 = 1 ∧ iter 145 14843176865 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1649241874 ↔ P 14843176865 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 79, value 99515. -/
theorem cell10_meet : iter 79 1649241874 = iter 79 14843176865 := by
  decide +kernel
/-- Cell 11 at j = 1398: u = 1187 + 1398*4096 = 5727395, B = 3298979602, arrivals 165/173. -/
theorem cell11_arrivals :
    iter 165 3298979602 = 1 ∧ iter 173 29690816417 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3298979602 ↔ P 29690816417 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 172, value 2. -/
theorem cell11_meet : iter 172 3298979602 = iter 172 29690816417 := by
  decide +kernel
/-- Cell 12 at j = 1398: u = 7331 + 1398*8192 = 11459747, B = 6600814354, arrivals 212/212. -/
theorem cell12_arrivals :
    iter 212 6600814354 = 1 ∧ iter 212 59407329185 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6600814354 ↔ P 59407329185 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 47, value 13246400. -/
theorem cell12_meet : iter 47 6600814354 = iter 47 59407329185 := by
  decide +kernel
/-- Cell 13 at j = 1398: u = 3235 + 1398*16384 = 22908067, B = 13195046674, arrivals 167/175. -/
theorem cell13_arrivals :
    iter 167 13195046674 = 1 ∧ iter 175 118755420065 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13195046674 ↔ P 118755420065 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 174, value 2. -/
theorem cell13_meet : iter 174 13195046674 = iter 174 118755420065 := by
  decide +kernel
/-- Cell 14 at j = 1398: u = 11427 + 1398*32768 = 45821091, B = 26392948498, arrivals 79/176. -/
theorem cell14_arrivals :
    iter 79 26392948498 = 1 ∧ iter 176 237536536481 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26392948498 ↔ P 237536536481 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 26392948498 ≠ iter k 237536536481 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1398: u = 27811 + 1398*131072 = 183266467, B = 105561485074, arrivals 116/116. -/
theorem cell16_arrivals :
    iter 116 105561485074 = 1 ∧ iter 116 950053365665 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105561485074 ↔ P 950053365665 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 88166675. -/
theorem cell16_meet : iter 34 105561485074 = iter 34 950053365665 := by
  decide +kernel
/-- Cell 17 at j = 1398: u = 224419 + 1398*262144 = 366701731, B = 211220197138, arrivals 114/236. -/
theorem cell17_arrivals :
    iter 114 211220197138 = 1 ∧ iter 236 1900981774241 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211220197138 ↔ P 1900981774241 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 235, value 2. -/
theorem cell17_meet : iter 235 211220197138 = iter 235 1900981774241 := by
  decide +kernel
/-- Cell 18 at j = 1398: u = 93347 + 1398*524288 = 733047971, B = 422235631378, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 422235631378 = 1 ∧ iter 118 3800120682401 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422235631378 ↔ P 3800120682401 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 91, value 6221. -/
theorem cell18_meet : iter 91 422235631378 = iter 91 3800120682401 := by
  decide +kernel
/-- Cell 28 at j = 1398: u = 409824419 + 1398*452984832 = 633682619555, B = 365001188863762, arrivals 299/299. -/
theorem cell28_arrivals :
    iter 299 365001188863762 = 1 ∧ iter 299 3285010699773857 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 365001188863762 ↔ P 3285010699773857 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 58, value 28970077877. -/
theorem cell28_meet : iter 58 365001188863762 = iter 58 3285010699773857 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1398: [3, 4, 6, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12890386 ≠ iter k 116013473 ∧
    iter k 25778962 ≠ iter k 232010657 ∧
    iter k 103128850 ≠ iter k 928159649 ∧
    iter k 824962834 ≠ iter k 7424665505 ∧
    iter k 26392948498 ≠ iter k 237536536481 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1398
