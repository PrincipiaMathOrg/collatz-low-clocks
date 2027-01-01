set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3297.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3297, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3297 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3297.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3297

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










/-- Cell 0 at j = 3297: u = 0 + 3297*2 = 6594, B = 3798226, arrivals 198/155. -/
theorem cell0_arrivals :
    iter 198 3798226 = 1 ∧ iter 155 34184033 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3798226 ↔ P 34184033 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3798226 ≠ iter k 34184033 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3297: u = 1 + 3297*4 = 13189, B = 7596946, arrivals 58/199. -/
theorem cell1_arrivals :
    iter 58 7596946 = 1 ∧ iter 199 68372513 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7596946 ↔ P 68372513 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7596946 ≠ iter k 68372513 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3297: u = 7 + 3297*8 = 26383, B = 15196690, arrivals 62/189. -/
theorem cell2_arrivals :
    iter 62 15196690 = 1 ∧ iter 189 136770209 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15196690 ↔ P 136770209 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15196690 ≠ iter k 136770209 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3297: u = 11 + 3297*16 = 52763, B = 30391570, arrivals 190/190. -/
theorem cell3_arrivals :
    iter 190 30391570 = 1 ∧ iter 190 273524129 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30391570 ↔ P 273524129 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 1624547. -/
theorem cell3_meet : iter 28 30391570 = iter 28 273524129 := by
  decide +kernel
/-- Cell 4 at j = 3297: u = 19 + 3297*32 = 105523, B = 60781330, arrivals 99/75. -/
theorem cell4_arrivals :
    iter 99 60781330 = 1 ∧ iter 75 547031969 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60781330 ↔ P 547031969 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 98, value 2. -/
theorem cell4_meet : iter 98 60781330 = iter 98 547031969 := by
  decide +kernel
/-- Cell 5 at j = 3297: u = 3 + 3297*64 = 211011, B = 121542418, arrivals 138/160. -/
theorem cell5_arrivals :
    iter 138 121542418 = 1 ∧ iter 160 1093881761 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121542418 ↔ P 1093881761 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 159, value 2. -/
theorem cell5_meet : iter 159 121542418 = iter 159 1093881761 := by
  decide +kernel
/-- Cell 6 at j = 3297: u = 99 + 3297*128 = 422115, B = 243138322, arrivals 93/204. -/
theorem cell6_arrivals :
    iter 93 243138322 = 1 ∧ iter 204 2188244897 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243138322 ↔ P 2188244897 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 243138322 ≠ iter k 2188244897 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3297: u = 35 + 3297*256 = 844067, B = 486182674, arrivals 270/270. -/
theorem cell7_arrivals :
    iter 270 486182674 = 1 ∧ iter 270 4375644065 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486182674 ↔ P 4375644065 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 73009748. -/
theorem cell7_meet : iter 17 486182674 = iter 17 4375644065 := by
  decide +kernel
/-- Cell 8 at j = 3297: u = 419 + 3297*512 = 1688483, B = 972566290, arrivals 130/206. -/
theorem cell8_arrivals :
    iter 130 972566290 = 1 ∧ iter 206 8753096609 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972566290 ↔ P 8753096609 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 205, value 2. -/
theorem cell8_meet : iter 205 972566290 = iter 205 8753096609 := by
  decide +kernel
/-- Cell 9 at j = 3297: u = 675 + 3297*1024 = 3376803, B = 1945038610, arrivals 134/134. -/
theorem cell9_arrivals :
    iter 134 1945038610 = 1 ∧ iter 134 17505347489 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1945038610 ↔ P 17505347489 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 123223457. -/
theorem cell9_meet : iter 23 1945038610 = iter 23 17505347489 := by
  decide +kernel
/-- Cell 10 at j = 3297: u = 163 + 3297*2048 = 6752419, B = 3889393426, arrivals 143/208. -/
theorem cell10_arrivals :
    iter 143 3889393426 = 1 ∧ iter 208 35004540833 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3889393426 ↔ P 35004540833 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3889393426 ≠ iter k 35004540833 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3297: u = 1187 + 3297*4096 = 13505699, B = 7779282706, arrivals 106/136. -/
theorem cell11_arrivals :
    iter 106 7779282706 = 1 ∧ iter 136 70013544353 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7779282706 ↔ P 70013544353 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 135, value 2. -/
theorem cell11_meet : iter 135 7779282706 = iter 135 70013544353 := by
  decide +kernel
/-- Cell 12 at j = 3297: u = 7331 + 3297*8192 = 27016355, B = 15561420562, arrivals 99/191. -/
theorem cell12_arrivals :
    iter 99 15561420562 = 1 ∧ iter 191 140052785057 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15561420562 ↔ P 140052785057 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 190, value 2. -/
theorem cell12_meet : iter 190 15561420562 = iter 190 140052785057 := by
  decide +kernel
/-- Cell 13 at j = 3297: u = 3235 + 3297*16384 = 54021283, B = 31116259090, arrivals 119/119. -/
theorem cell13_arrivals :
    iter 119 31116259090 = 1 ∧ iter 119 280046331809 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31116259090 ↔ P 280046331809 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 26343380. -/
theorem cell13_meet : iter 53 31116259090 = iter 53 280046331809 := by
  decide +kernel
/-- Cell 14 at j = 3297: u = 11427 + 3297*32768 = 108047523, B = 62235373330, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 62235373330 = 1 ∧ iter 139 560118359969 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62235373330 ↔ P 560118359969 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 65, value 1041950. -/
theorem cell14_meet : iter 65 62235373330 = iter 65 560118359969 := by
  decide +kernel
/-- Cell 16 at j = 3297: u = 27811 + 3297*131072 = 432172195, B = 248931184402, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 248931184402 = 1 ∧ iter 214 2240380659617 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248931184402 ↔ P 2240380659617 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 207911387. -/
theorem cell16_meet : iter 34 248931184402 = iter 34 2240380659617 := by
  decide +kernel
/-- Cell 17 at j = 3297: u = 224419 + 3297*262144 = 864513187, B = 497959595794, arrivals 112/112. -/
theorem cell17_arrivals :
    iter 112 497959595794 = 1 ∧ iter 112 4481636362145 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 497959595794 ↔ P 4481636362145 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 44, value 32898656. -/
theorem cell17_meet : iter 44 497959595794 = iter 44 4481636362145 := by
  decide +kernel
/-- Cell 18 at j = 3297: u = 93347 + 3297*524288 = 1728670883, B = 995714428690, arrivals 178/189. -/
theorem cell18_arrivals :
    iter 178 995714428690 = 1 ∧ iter 189 8961429858209 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 995714428690 ↔ P 8961429858209 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 995714428690 ≠ iter k 8961429858209 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3297: u = 409824419 + 3297*452984832 = 1493900815523, B = 860486869741330, arrivals 210/178. -/
theorem cell28_arrivals :
    iter 210 860486869741330 = 1 ∧ iter 178 7744381827671969 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860486869741330 ↔ P 7744381827671969 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 2. -/
theorem cell28_meet : iter 209 860486869741330 = iter 209 7744381827671969 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3297: [0, 1, 2, 6, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3798226 ≠ iter k 34184033 ∧
    iter k 7596946 ≠ iter k 68372513 ∧
    iter k 15196690 ≠ iter k 136770209 ∧
    iter k 243138322 ≠ iter k 2188244897 ∧
    iter k 3889393426 ≠ iter k 35004540833 ∧
    iter k 995714428690 ≠ iter k 8961429858209 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3297
