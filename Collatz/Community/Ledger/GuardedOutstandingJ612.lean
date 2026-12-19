set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 612.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 612, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 612 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 612.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ612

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










/-- Cell 0 at j = 612: u = 0 + 612*2 = 1224, B = 705106, arrivals 194/72. -/
theorem cell0_arrivals :
    iter 194 705106 = 1 ∧ iter 72 6345953 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705106 ↔ P 6345953 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 193, value 2. -/
theorem cell0_meet : iter 193 705106 = iter 193 6345953 := by
  decide +kernel
/-- Cell 1 at j = 612: u = 1 + 612*4 = 2449, B = 1410706, arrivals 100/103. -/
theorem cell1_arrivals :
    iter 100 1410706 = 1 ∧ iter 103 12696353 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1410706 ↔ P 12696353 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1410706 ≠ iter k 12696353 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 612: u = 7 + 612*8 = 4903, B = 2824210, arrivals 101/120. -/
theorem cell2_arrivals :
    iter 101 2824210 = 1 ∧ iter 120 25417889 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2824210 ↔ P 25417889 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2824210 ≠ iter k 25417889 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 612: u = 11 + 612*16 = 9803, B = 5646610, arrivals 105/121. -/
theorem cell3_arrivals :
    iter 105 5646610 = 1 ∧ iter 121 50819489 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5646610 ↔ P 50819489 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 2. -/
theorem cell3_meet : iter 120 5646610 = iter 120 50819489 := by
  decide +kernel
/-- Cell 4 at j = 612: u = 19 + 612*32 = 19603, B = 11291410, arrivals 133/103. -/
theorem cell4_arrivals :
    iter 133 11291410 = 1 ∧ iter 103 101622689 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11291410 ↔ P 101622689 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 11291410 = iter 132 101622689 := by
  decide +kernel
/-- Cell 5 at j = 612: u = 3 + 612*64 = 39171, B = 22562578, arrivals 123/123. -/
theorem cell5_arrivals :
    iter 123 22562578 = 1 ∧ iter 123 203063201 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22562578 ↔ P 203063201 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 3216152. -/
theorem cell5_meet : iter 25 22562578 = iter 25 203063201 := by
  decide +kernel
/-- Cell 6 at j = 612: u = 99 + 612*128 = 78435, B = 45178642, arrivals 162/162. -/
theorem cell6_arrivals :
    iter 162 45178642 = 1 ∧ iter 162 406607777 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45178642 ↔ P 406607777 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 40, value 1289441. -/
theorem cell6_meet : iter 40 45178642 = iter 40 406607777 := by
  decide +kernel
/-- Cell 7 at j = 612: u = 35 + 612*256 = 156707, B = 90263314, arrivals 98/98. -/
theorem cell7_arrivals :
    iter 98 90263314 = 1 ∧ iter 98 812369825 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90263314 ↔ P 812369825 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 9036524. -/
theorem cell7_meet : iter 16 90263314 = iter 16 812369825 := by
  decide +kernel
/-- Cell 8 at j = 612: u = 419 + 612*512 = 313763, B = 180727570, arrivals 110/229. -/
theorem cell8_arrivals :
    iter 110 180727570 = 1 ∧ iter 229 1626548129 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180727570 ↔ P 1626548129 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 180727570 ≠ iter k 1626548129 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 612: u = 675 + 612*1024 = 627363, B = 361361170, arrivals 127/119. -/
theorem cell9_arrivals :
    iter 127 361361170 = 1 ∧ iter 119 3252250529 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361361170 ↔ P 3252250529 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 126, value 2. -/
theorem cell9_meet : iter 126 361361170 = iter 126 3252250529 := by
  decide +kernel
/-- Cell 10 at j = 612: u = 163 + 612*2048 = 1253539, B = 722038546, arrivals 82/204. -/
theorem cell10_arrivals :
    iter 82 722038546 = 1 ∧ iter 204 6498346913 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722038546 ↔ P 6498346913 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 203, value 2. -/
theorem cell10_meet : iter 203 722038546 = iter 203 6498346913 := by
  decide +kernel
/-- Cell 11 at j = 612: u = 1187 + 612*4096 = 2507939, B = 1444572946, arrivals 186/110. -/
theorem cell11_arrivals :
    iter 186 1444572946 = 1 ∧ iter 110 13001156513 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1444572946 ↔ P 13001156513 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 1444572946 = iter 185 13001156513 := by
  decide +kernel
/-- Cell 12 at j = 612: u = 7331 + 612*8192 = 5020835, B = 2892001042, arrivals 111/233. -/
theorem cell12_arrivals :
    iter 111 2892001042 = 1 ∧ iter 233 26028009377 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2892001042 ↔ P 26028009377 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 232, value 2. -/
theorem cell12_meet : iter 232 2892001042 = iter 232 26028009377 := by
  decide +kernel
/-- Cell 13 at j = 612: u = 3235 + 612*16384 = 10030243, B = 5777420050, arrivals 131/169. -/
theorem cell13_arrivals :
    iter 131 5777420050 = 1 ∧ iter 169 51996780449 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5777420050 ↔ P 51996780449 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 168, value 2. -/
theorem cell13_meet : iter 168 5777420050 = iter 168 51996780449 := by
  decide +kernel
/-- Cell 14 at j = 612: u = 11427 + 612*32768 = 20065443, B = 11557695250, arrivals 132/273. -/
theorem cell14_arrivals :
    iter 132 11557695250 = 1 ∧ iter 273 104019257249 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11557695250 ↔ P 104019257249 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11557695250 ≠ iter k 104019257249 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 612: u = 27811 + 612*131072 = 80243875, B = 46220472082, arrivals 172/172. -/
theorem cell16_arrivals :
    iter 172 46220472082 = 1 ∧ iter 172 415984248737 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46220472082 ↔ P 415984248737 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 206588. -/
theorem cell16_meet : iter 78 46220472082 = iter 78 415984248737 := by
  decide +kernel
/-- Cell 17 at j = 612: u = 224419 + 612*262144 = 160656547, B = 92538171154, arrivals 146/192. -/
theorem cell17_arrivals :
    iter 146 92538171154 = 1 ∧ iter 192 832843540385 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92538171154 ↔ P 832843540385 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 191, value 2. -/
theorem cell17_meet : iter 191 92538171154 = iter 191 832843540385 := by
  decide +kernel
/-- Cell 18 at j = 612: u = 93347 + 612*524288 = 320957603, B = 184871579410, arrivals 174/136. -/
theorem cell18_arrivals :
    iter 174 184871579410 = 1 ∧ iter 136 1663844214689 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184871579410 ↔ P 1663844214689 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 173, value 2. -/
theorem cell18_meet : iter 173 184871579410 = iter 173 1663844214689 := by
  decide +kernel
/-- Cell 28 at j = 612: u = 409824419 + 612*452984832 = 277636541603, B = 159918647963410, arrivals 255/255. -/
theorem cell28_arrivals :
    iter 255 159918647963410 = 1 ∧ iter 255 1439267831670689 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159918647963410 ↔ P 1439267831670689 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 30086433092. -/
theorem cell28_meet : iter 52 159918647963410 = iter 52 1439267831670689 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 612: [1, 2, 8, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1410706 ≠ iter k 12696353 ∧
    iter k 2824210 ≠ iter k 25417889 ∧
    iter k 180727570 ≠ iter k 1626548129 ∧
    iter k 11557695250 ≠ iter k 104019257249 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ612
