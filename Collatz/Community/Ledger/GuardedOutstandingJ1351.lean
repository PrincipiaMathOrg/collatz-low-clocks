set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1351.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1351, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1351 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1351.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1351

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










/-- Cell 0 at j = 1351: u = 0 + 1351*2 = 2702, B = 1556434, arrivals 54/173. -/
theorem cell0_arrivals :
    iter 54 1556434 = 1 ∧ iter 173 14007905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1556434 ↔ P 14007905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1556434 ≠ iter k 14007905 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1351: u = 1 + 1351*4 = 5405, B = 3113362, arrivals 52/139. -/
theorem cell1_arrivals :
    iter 52 3113362 = 1 ∧ iter 139 28020257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3113362 ↔ P 28020257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3113362 ≠ iter k 28020257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1351: u = 7 + 1351*8 = 10815, B = 6229522, arrivals 121/121. -/
theorem cell2_arrivals :
    iter 121 6229522 = 1 ∧ iter 121 56065697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6229522 ↔ P 56065697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 33338. -/
theorem cell2_meet : iter 44 6229522 = iter 44 56065697 := by
  decide +kernel
/-- Cell 3 at j = 1351: u = 11 + 1351*16 = 21627, B = 12457234, arrivals 130/149. -/
theorem cell3_arrivals :
    iter 130 12457234 = 1 ∧ iter 149 112115105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12457234 ↔ P 112115105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12457234 ≠ iter k 112115105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1351: u = 19 + 1351*32 = 43251, B = 24912658, arrivals 196/85. -/
theorem cell4_arrivals :
    iter 196 24912658 = 1 ∧ iter 85 224213921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24912658 ↔ P 224213921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 24912658 ≠ iter k 224213921 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1351: u = 3 + 1351*64 = 86467, B = 49805074, arrivals 140/113. -/
theorem cell5_arrivals :
    iter 140 49805074 = 1 ∧ iter 113 448245665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49805074 ↔ P 448245665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 49805074 ≠ iter k 448245665 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1351: u = 99 + 1351*128 = 173027, B = 99663634, arrivals 87/109. -/
theorem cell6_arrivals :
    iter 87 99663634 = 1 ∧ iter 109 896972705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99663634 ↔ P 896972705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 108, value 2. -/
theorem cell6_meet : iter 108 99663634 = iter 108 896972705 := by
  decide +kernel
/-- Cell 7 at j = 1351: u = 35 + 1351*256 = 345891, B = 199233298, arrivals 96/172. -/
theorem cell7_arrivals :
    iter 96 199233298 = 1 ∧ iter 172 1793099681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 199233298 ↔ P 1793099681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 171, value 2. -/
theorem cell7_meet : iter 171 199233298 = iter 171 1793099681 := by
  decide +kernel
/-- Cell 8 at j = 1351: u = 419 + 1351*512 = 692131, B = 398667538, arrivals 135/173. -/
theorem cell8_arrivals :
    iter 135 398667538 = 1 ∧ iter 173 3588007841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 398667538 ↔ P 3588007841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 172, value 2. -/
theorem cell8_meet : iter 172 398667538 = iter 172 3588007841 := by
  decide +kernel
/-- Cell 9 at j = 1351: u = 675 + 1351*1024 = 1384099, B = 797241106, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 797241106 = 1 ∧ iter 144 7175169953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 797241106 ↔ P 7175169953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 7990427. -/
theorem cell9_meet : iter 32 797241106 = iter 32 7175169953 := by
  decide +kernel
/-- Cell 10 at j = 1351: u = 163 + 1351*2048 = 2767011, B = 1593798418, arrivals 99/183. -/
theorem cell10_arrivals :
    iter 99 1593798418 = 1 ∧ iter 183 14344185761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1593798418 ↔ P 14344185761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 182, value 2. -/
theorem cell10_meet : iter 182 1593798418 = iter 182 14344185761 := by
  decide +kernel
/-- Cell 11 at j = 1351: u = 1187 + 1351*4096 = 5534883, B = 3188092690, arrivals 184/184. -/
theorem cell11_arrivals :
    iter 184 3188092690 = 1 ∧ iter 184 28692834209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3188092690 ↔ P 28692834209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 14201318. -/
theorem cell11_meet : iter 30 3188092690 = iter 30 28692834209 := by
  decide +kernel
/-- Cell 12 at j = 1351: u = 7331 + 1351*8192 = 11074723, B = 6379040530, arrivals 131/231. -/
theorem cell12_arrivals :
    iter 131 6379040530 = 1 ∧ iter 231 57411364769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6379040530 ↔ P 57411364769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 230, value 2. -/
theorem cell12_meet : iter 230 6379040530 = iter 230 57411364769 := by
  decide +kernel
/-- Cell 13 at j = 1351: u = 3235 + 1351*16384 = 22138019, B = 12751499026, arrivals 116/167. -/
theorem cell13_arrivals :
    iter 116 12751499026 = 1 ∧ iter 167 114763491233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12751499026 ↔ P 114763491233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12751499026 ≠ iter k 114763491233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1351: u = 11427 + 1351*32768 = 44280995, B = 25505853202, arrivals 198/149. -/
theorem cell14_arrivals :
    iter 198 25505853202 = 1 ∧ iter 149 229552678817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25505853202 ↔ P 229552678817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25505853202 ≠ iter k 229552678817 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1351: u = 27811 + 1351*131072 = 177106083, B = 102013103890, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 102013103890 = 1 ∧ iter 192 918117935009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102013103890 ↔ P 918117935009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 1725360932. -/
theorem cell16_meet : iter 36 102013103890 = iter 36 918117935009 := by
  decide +kernel
/-- Cell 17 at j = 1351: u = 224419 + 1351*262144 = 354380963, B = 204123434770, arrivals 98/228. -/
theorem cell17_arrivals :
    iter 98 204123434770 = 1 ∧ iter 228 1837110912929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204123434770 ↔ P 1837110912929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 227, value 2. -/
theorem cell17_meet : iter 227 204123434770 = iter 227 1837110912929 := by
  decide +kernel
/-- Cell 18 at j = 1351: u = 93347 + 1351*524288 = 708406435, B = 408042106642, arrivals 153/153. -/
theorem cell18_arrivals :
    iter 153 408042106642 = 1 ∧ iter 153 3672378959777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 408042106642 ↔ P 3672378959777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 55, value 1066214. -/
theorem cell18_meet : iter 55 408042106642 = iter 55 3672378959777 := by
  decide +kernel
/-- Cell 28 at j = 1351: u = 409824419 + 1351*452984832 = 612392332451, B = 352737983491858, arrivals 242/215. -/
theorem cell28_arrivals :
    iter 242 352737983491858 = 1 ∧ iter 215 3174641851426721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352737983491858 ↔ P 3174641851426721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 352737983491858 ≠ iter k 3174641851426721 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 1351: [0, 1, 3, 4, 5, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1556434 ≠ iter k 14007905 ∧
    iter k 3113362 ≠ iter k 28020257 ∧
    iter k 12457234 ≠ iter k 112115105 ∧
    iter k 24912658 ≠ iter k 224213921 ∧
    iter k 49805074 ≠ iter k 448245665 ∧
    iter k 12751499026 ≠ iter k 114763491233 ∧
    iter k 25505853202 ≠ iter k 229552678817 ∧
    iter k 352737983491858 ≠ iter k 3174641851426721 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1351
