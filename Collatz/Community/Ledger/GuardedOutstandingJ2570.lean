set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2570.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2570, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2570 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2570.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2570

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










/-- Cell 0 at j = 2570: u = 0 + 2570*2 = 5140, B = 2960722, arrivals 112/82. -/
theorem cell0_arrivals :
    iter 112 2960722 = 1 ∧ iter 82 26646497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2960722 ↔ P 26646497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 111, value 2. -/
theorem cell0_meet : iter 111 2960722 = iter 111 26646497 := by
  decide +kernel
/-- Cell 1 at j = 2570: u = 1 + 2570*4 = 10281, B = 5921938, arrivals 113/251. -/
theorem cell1_arrivals :
    iter 113 5921938 = 1 ∧ iter 251 53297441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5921938 ↔ P 53297441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 250, value 2. -/
theorem cell1_meet : iter 250 5921938 = iter 250 53297441 := by
  decide +kernel
/-- Cell 2 at j = 2570: u = 7 + 2570*8 = 20567, B = 11846674, arrivals 114/87. -/
theorem cell2_arrivals :
    iter 114 11846674 = 1 ∧ iter 87 106620065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11846674 ↔ P 106620065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11846674 ≠ iter k 106620065 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2570: u = 11 + 2570*16 = 41131, B = 23691538, arrivals 115/131. -/
theorem cell3_arrivals :
    iter 115 23691538 = 1 ∧ iter 131 213223841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23691538 ↔ P 213223841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 23691538 = iter 130 213223841 := by
  decide +kernel
/-- Cell 4 at j = 2570: u = 19 + 2570*32 = 82259, B = 47381266, arrivals 116/151. -/
theorem cell4_arrivals :
    iter 116 47381266 = 1 ∧ iter 151 426431393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47381266 ↔ P 426431393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47381266 ≠ iter k 426431393 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2570: u = 3 + 2570*64 = 164483, B = 94742290, arrivals 228/144. -/
theorem cell5_arrivals :
    iter 228 94742290 = 1 ∧ iter 144 852680609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94742290 ↔ P 852680609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 227, value 2. -/
theorem cell5_meet : iter 227 94742290 = iter 227 852680609 := by
  decide +kernel
/-- Cell 6 at j = 2570: u = 99 + 2570*128 = 329059, B = 189538066, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 189538066 = 1 ∧ iter 118 1705842593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189538066 ↔ P 1705842593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 3377180. -/
theorem cell6_meet : iter 28 189538066 = iter 28 1705842593 := by
  decide +kernel
/-- Cell 7 at j = 2570: u = 35 + 2570*256 = 657955, B = 378982162, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 378982162 = 1 ∧ iter 119 3410839457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378982162 ↔ P 3410839457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 34, value 2848790. -/
theorem cell7_meet : iter 34 378982162 = iter 34 3410839457 := by
  decide +kernel
/-- Cell 8 at j = 2570: u = 419 + 2570*512 = 1316259, B = 758165266, arrivals 90/90. -/
theorem cell8_arrivals :
    iter 90 758165266 = 1 ∧ iter 90 6823487393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 758165266 ↔ P 6823487393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 28, value 40526849. -/
theorem cell8_meet : iter 28 758165266 = iter 28 6823487393 := by
  decide +kernel
/-- Cell 9 at j = 2570: u = 675 + 2570*1024 = 2632355, B = 1516236562, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 1516236562 = 1 ∧ iter 94 13646129057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1516236562 ↔ P 13646129057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 81048674. -/
theorem cell9_meet : iter 28 1516236562 = iter 28 13646129057 := by
  decide +kernel
/-- Cell 10 at j = 2570: u = 163 + 2570*2048 = 5263523, B = 3031789330, arrivals 106/168. -/
theorem cell10_arrivals :
    iter 106 3031789330 = 1 ∧ iter 168 27286103969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3031789330 ↔ P 27286103969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 167, value 2. -/
theorem cell10_meet : iter 167 3031789330 = iter 167 27286103969 := by
  decide +kernel
/-- Cell 11 at j = 2570: u = 1187 + 2570*4096 = 10527907, B = 6064074514, arrivals 131/191. -/
theorem cell11_arrivals :
    iter 131 6064074514 = 1 ∧ iter 191 54576670625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6064074514 ↔ P 54576670625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 6064074514 = iter 190 54576670625 := by
  decide +kernel
/-- Cell 12 at j = 2570: u = 7331 + 2570*8192 = 21060771, B = 12131004178, arrivals 140/97. -/
theorem cell12_arrivals :
    iter 140 12131004178 = 1 ∧ iter 97 109179037601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12131004178 ↔ P 109179037601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12131004178 ≠ iter k 109179037601 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2570: u = 3235 + 2570*16384 = 42110115, B = 24255426322, arrivals 95/236. -/
theorem cell13_arrivals :
    iter 95 24255426322 = 1 ∧ iter 236 218298836897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24255426322 ↔ P 218298836897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24255426322 ≠ iter k 218298836897 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2570: u = 11427 + 2570*32768 = 84225187, B = 48513707794, arrivals 302/164. -/
theorem cell14_arrivals :
    iter 302 48513707794 = 1 ∧ iter 164 436623370145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48513707794 ↔ P 436623370145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 301, value 2. -/
theorem cell14_meet : iter 301 48513707794 = iter 301 436623370145 := by
  decide +kernel
/-- Cell 16 at j = 2570: u = 27811 + 2570*131072 = 336882851, B = 194044522258, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 194044522258 = 1 ∧ iter 163 1746400700321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194044522258 ↔ P 1746400700321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 58, value 138611513. -/
theorem cell16_meet : iter 58 194044522258 = iter 58 1746400700321 := by
  decide +kernel
/-- Cell 17 at j = 2570: u = 224419 + 2570*262144 = 673934499, B = 388186271506, arrivals 102/267. -/
theorem cell17_arrivals :
    iter 102 388186271506 = 1 ∧ iter 267 3493676443553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 388186271506 ↔ P 3493676443553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 388186271506 ≠ iter k 3493676443553 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2570: u = 93347 + 2570*524288 = 1347513507, B = 776167780114, arrivals 168/119. -/
theorem cell18_arrivals :
    iter 168 776167780114 = 1 ∧ iter 119 6985510021025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 776167780114 ↔ P 6985510021025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 776167780114 ≠ iter k 6985510021025 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2570: u = 409824419 + 2570*452984832 = 1164580842659, B = 670798565371666, arrivals 173/235. -/
theorem cell28_arrivals :
    iter 173 670798565371666 = 1 ∧ iter 235 6037187088344993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670798565371666 ↔ P 6037187088344993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 234, value 2. -/
theorem cell28_meet : iter 234 670798565371666 = iter 234 6037187088344993 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2570: [2, 4, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11846674 ≠ iter k 106620065 ∧
    iter k 47381266 ≠ iter k 426431393 ∧
    iter k 12131004178 ≠ iter k 109179037601 ∧
    iter k 24255426322 ≠ iter k 218298836897 ∧
    iter k 388186271506 ≠ iter k 3493676443553 ∧
    iter k 776167780114 ≠ iter k 6985510021025 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2570
