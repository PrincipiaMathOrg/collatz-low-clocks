set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1110.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1110, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1110 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1110.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1110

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










/-- Cell 0 at j = 1110: u = 0 + 1110*2 = 2220, B = 1278802, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 1278802 = 1 ∧ iter 84 11509217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1278802 ↔ P 11509217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 164243. -/
theorem cell0_meet : iter 41 1278802 = iter 41 11509217 := by
  decide +kernel
/-- Cell 1 at j = 1110: u = 1 + 1110*4 = 4441, B = 2558098, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 2558098 = 1 ∧ iter 77 23022881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2558098 ↔ P 23022881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 17, value 384149. -/
theorem cell1_meet : iter 17 2558098 = iter 17 23022881 := by
  decide +kernel
/-- Cell 2 at j = 1110: u = 7 + 1110*8 = 8887, B = 5118994, arrivals 54/154. -/
theorem cell2_arrivals :
    iter 54 5118994 = 1 ∧ iter 154 46070945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5118994 ↔ P 46070945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 153, value 2. -/
theorem cell2_meet : iter 153 5118994 = iter 153 46070945 := by
  decide +kernel
/-- Cell 3 at j = 1110: u = 11 + 1110*16 = 17771, B = 10236178, arrivals 71/117. -/
theorem cell3_arrivals :
    iter 71 10236178 = 1 ∧ iter 117 92125601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10236178 ↔ P 92125601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 10236178 = iter 116 92125601 := by
  decide +kernel
/-- Cell 4 at j = 1110: u = 19 + 1110*32 = 35539, B = 20470546, arrivals 72/164. -/
theorem cell4_arrivals :
    iter 72 20470546 = 1 ∧ iter 164 184234913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20470546 ↔ P 184234913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 163, value 2. -/
theorem cell4_meet : iter 163 20470546 = iter 163 184234913 := by
  decide +kernel
/-- Cell 5 at j = 1110: u = 3 + 1110*64 = 71043, B = 40920850, arrivals 146/81. -/
theorem cell5_arrivals :
    iter 146 40920850 = 1 ∧ iter 81 368287649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40920850 ↔ P 368287649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 40920850 ≠ iter k 368287649 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1110: u = 99 + 1110*128 = 142179, B = 81895186, arrivals 74/166. -/
theorem cell6_arrivals :
    iter 74 81895186 = 1 ∧ iter 166 737056673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81895186 ↔ P 737056673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 165, value 2. -/
theorem cell6_meet : iter 165 81895186 = iter 165 737056673 := by
  decide +kernel
/-- Cell 7 at j = 1110: u = 35 + 1110*256 = 284195, B = 163696402, arrivals 94/148. -/
theorem cell7_arrivals :
    iter 94 163696402 = 1 ∧ iter 148 1473267617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163696402 ↔ P 1473267617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 147, value 2. -/
theorem cell7_meet : iter 147 163696402 = iter 147 1473267617 := by
  decide +kernel
/-- Cell 8 at j = 1110: u = 419 + 1110*512 = 568739, B = 327593746, arrivals 160/76. -/
theorem cell8_arrivals :
    iter 160 327593746 = 1 ∧ iter 76 2948343713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 327593746 ↔ P 2948343713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 327593746 = iter 159 2948343713 := by
  decide +kernel
/-- Cell 9 at j = 1110: u = 675 + 1110*1024 = 1137315, B = 655093522, arrivals 169/161. -/
theorem cell9_arrivals :
    iter 169 655093522 = 1 ∧ iter 161 5895841697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655093522 ↔ P 5895841697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 655093522 = iter 168 5895841697 := by
  decide +kernel
/-- Cell 10 at j = 1110: u = 163 + 1110*2048 = 2273443, B = 1309503250, arrivals 94/189. -/
theorem cell10_arrivals :
    iter 94 1309503250 = 1 ∧ iter 189 11785529249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1309503250 ↔ P 11785529249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1309503250 ≠ iter k 11785529249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1110: u = 1187 + 1110*4096 = 4547747, B = 2619502354, arrivals 152/147. -/
theorem cell11_arrivals :
    iter 152 2619502354 = 1 ∧ iter 147 23575521185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2619502354 ↔ P 23575521185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2619502354 ≠ iter k 23575521185 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1110: u = 7331 + 1110*8192 = 9100451, B = 5241859858, arrivals 172/145. -/
theorem cell12_arrivals :
    iter 172 5241859858 = 1 ∧ iter 145 47176738721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5241859858 ↔ P 47176738721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5241859858 ≠ iter k 47176738721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1110: u = 3235 + 1110*16384 = 18189475, B = 10477137682, arrivals 149/173. -/
theorem cell13_arrivals :
    iter 149 10477137682 = 1 ∧ iter 173 94294239137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10477137682 ↔ P 94294239137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 172, value 2. -/
theorem cell13_meet : iter 172 10477137682 = iter 172 94294239137 := by
  decide +kernel
/-- Cell 14 at j = 1110: u = 11427 + 1110*32768 = 36383907, B = 20957130514, arrivals 150/193. -/
theorem cell14_arrivals :
    iter 150 20957130514 = 1 ∧ iter 193 188614174625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20957130514 ↔ P 188614174625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20957130514 ≠ iter k 188614174625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1110: u = 27811 + 1110*131072 = 145517731, B = 83818213138, arrivals 152/195. -/
theorem cell16_arrivals :
    iter 152 83818213138 = 1 ∧ iter 195 754363918241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83818213138 ↔ P 754363918241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 83818213138 ≠ iter k 754363918241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1110: u = 224419 + 1110*262144 = 291204259, B = 167733653266, arrivals 158/242. -/
theorem cell17_arrivals :
    iter 158 167733653266 = 1 ∧ iter 242 1509602879393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167733653266 ↔ P 1509602879393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 167733653266 = iter 241 1509602879393 := by
  decide +kernel
/-- Cell 18 at j = 1110: u = 93347 + 1110*524288 = 582053027, B = 335262543634, arrivals 105/170. -/
theorem cell18_arrivals :
    iter 105 335262543634 = 1 ∧ iter 170 3017362892705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335262543634 ↔ P 3017362892705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 335262543634 ≠ iter k 3017362892705 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1110: u = 409824419 + 1110*452984832 = 503222987939, B = 289856441052946, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 289856441052946 = 1 ∧ iter 159 2608707969476513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289856441052946 ↔ P 2608707969476513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 6816549017. -/
theorem cell28_meet : iter 55 289856441052946 = iter 55 2608707969476513 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1110: [5, 10, 11, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 40920850 ≠ iter k 368287649 ∧
    iter k 1309503250 ≠ iter k 11785529249 ∧
    iter k 2619502354 ≠ iter k 23575521185 ∧
    iter k 5241859858 ≠ iter k 47176738721 ∧
    iter k 20957130514 ≠ iter k 188614174625 ∧
    iter k 83818213138 ≠ iter k 754363918241 ∧
    iter k 335262543634 ≠ iter k 3017362892705 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1110
