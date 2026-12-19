set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 482.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 482, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 482 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 482.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ482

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










/-- Cell 0 at j = 482: u = 0 + 482*2 = 964, B = 555346, arrivals 81/78. -/
theorem cell0_arrivals :
    iter 81 555346 = 1 ∧ iter 78 4998113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555346 ↔ P 4998113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 555346 ≠ iter k 4998113 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 482: u = 1 + 482*4 = 1929, B = 1111186, arrivals 79/182. -/
theorem cell1_arrivals :
    iter 79 1111186 = 1 ∧ iter 182 10000673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1111186 ↔ P 10000673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1111186 ≠ iter k 10000673 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 482: u = 7 + 482*8 = 3863, B = 2225170, arrivals 137/91. -/
theorem cell2_arrivals :
    iter 137 2225170 = 1 ∧ iter 91 20026529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2225170 ↔ P 20026529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 136, value 2. -/
theorem cell2_meet : iter 136 2225170 = iter 136 20026529 := by
  decide +kernel
/-- Cell 3 at j = 482: u = 11 + 482*16 = 7723, B = 4448530, arrivals 203/119. -/
theorem cell3_arrivals :
    iter 203 4448530 = 1 ∧ iter 119 40036769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4448530 ↔ P 40036769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 202, value 2. -/
theorem cell3_meet : iter 202 4448530 = iter 202 40036769 := by
  decide +kernel
/-- Cell 4 at j = 482: u = 19 + 482*32 = 15443, B = 8895250, arrivals 82/112. -/
theorem cell4_arrivals :
    iter 82 8895250 = 1 ∧ iter 112 80057249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8895250 ↔ P 80057249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 111, value 2. -/
theorem cell4_meet : iter 111 8895250 = iter 111 80057249 := by
  decide +kernel
/-- Cell 5 at j = 482: u = 3 + 482*64 = 30851, B = 17770258, arrivals 113/83. -/
theorem cell5_arrivals :
    iter 113 17770258 = 1 ∧ iter 83 159932321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17770258 ↔ P 159932321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 112, value 2. -/
theorem cell5_meet : iter 112 17770258 = iter 112 159932321 := by
  decide +kernel
/-- Cell 6 at j = 482: u = 99 + 482*128 = 61795, B = 35594002, arrivals 114/114. -/
theorem cell6_arrivals :
    iter 114 35594002 = 1 ∧ iter 114 320346017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35594002 ↔ P 320346017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 5707910. -/
theorem cell6_meet : iter 28 35594002 = iter 28 320346017 := by
  decide +kernel
/-- Cell 7 at j = 482: u = 35 + 482*256 = 123427, B = 71094034, arrivals 99/188. -/
theorem cell7_arrivals :
    iter 99 71094034 = 1 ∧ iter 188 639846305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71094034 ↔ P 639846305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 71094034 ≠ iter k 639846305 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 482: u = 419 + 482*512 = 247203, B = 142389010, arrivals 216/189. -/
theorem cell8_arrivals :
    iter 216 142389010 = 1 ∧ iter 189 1281501089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142389010 ↔ P 1281501089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 142389010 ≠ iter k 1281501089 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 482: u = 675 + 482*1024 = 494243, B = 284684050, arrivals 133/133. -/
theorem cell9_arrivals :
    iter 133 284684050 = 1 ∧ iter 133 2562156449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284684050 ↔ P 2562156449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 53561. -/
theorem cell9_meet : iter 52 284684050 = iter 52 2562156449 := by
  decide +kernel
/-- Cell 10 at j = 482: u = 163 + 482*2048 = 987299, B = 568684306, arrivals 118/91. -/
theorem cell10_arrivals :
    iter 118 568684306 = 1 ∧ iter 91 5118158753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568684306 ↔ P 5118158753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 568684306 ≠ iter k 5118158753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 482: u = 1187 + 482*4096 = 1975459, B = 1137864466, arrivals 192/119. -/
theorem cell11_arrivals :
    iter 192 1137864466 = 1 ∧ iter 119 10240780193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1137864466 ↔ P 10240780193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1137864466 ≠ iter k 10240780193 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 482: u = 7331 + 482*8192 = 3955875, B = 2278584082, arrivals 90/104. -/
theorem cell12_arrivals :
    iter 90 2278584082 = 1 ∧ iter 104 20507256737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2278584082 ↔ P 20507256737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 103, value 2. -/
theorem cell12_meet : iter 103 2278584082 = iter 103 20507256737 := by
  decide +kernel
/-- Cell 13 at j = 482: u = 3235 + 482*16384 = 7900323, B = 4550586130, arrivals 175/137. -/
theorem cell13_arrivals :
    iter 175 4550586130 = 1 ∧ iter 137 40955275169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4550586130 ↔ P 40955275169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 174, value 2. -/
theorem cell13_meet : iter 174 4550586130 = iter 174 40955275169 := by
  decide +kernel
/-- Cell 14 at j = 482: u = 11427 + 482*32768 = 15805603, B = 9104027410, arrivals 157/195. -/
theorem cell14_arrivals :
    iter 157 9104027410 = 1 ∧ iter 195 81936246689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9104027410 ↔ P 81936246689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 194, value 2. -/
theorem cell14_meet : iter 194 9104027410 = iter 194 81936246689 := by
  decide +kernel
/-- Cell 16 at j = 482: u = 27811 + 482*131072 = 63204515, B = 36405800722, arrivals 94/94. -/
theorem cell16_arrivals :
    iter 94 36405800722 = 1 ∧ iter 94 327652206497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36405800722 ↔ P 327652206497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 81084584. -/
theorem cell16_meet : iter 31 36405800722 = iter 31 327652206497 := by
  decide +kernel
/-- Cell 17 at j = 482: u = 224419 + 482*262144 = 126577827, B = 72908828434, arrivals 125/339. -/
theorem cell17_arrivals :
    iter 125 72908828434 = 1 ∧ iter 339 656179455905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72908828434 ↔ P 656179455905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 338, value 2. -/
theorem cell17_meet : iter 338 72908828434 = iter 338 656179455905 := by
  decide +kernel
/-- Cell 18 at j = 482: u = 93347 + 482*524288 = 252800163, B = 145612893970, arrivals 126/180. -/
theorem cell18_arrivals :
    iter 126 145612893970 = 1 ∧ iter 180 1310516045729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145612893970 ↔ P 1310516045729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 179, value 2. -/
theorem cell18_meet : iter 179 145612893970 = iter 179 1310516045729 := by
  decide +kernel
/-- Cell 28 at j = 482: u = 409824419 + 482*452984832 = 218748513443, B = 125999143743250, arrivals 215/215. -/
theorem cell28_arrivals :
    iter 215 125999143743250 = 1 ∧ iter 215 1133992293689249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125999143743250 ↔ P 1133992293689249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 142, value 169715. -/
theorem cell28_meet : iter 142 125999143743250 = iter 142 1133992293689249 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 482: [0, 1, 7, 8, 10, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 555346 ≠ iter k 4998113 ∧
    iter k 1111186 ≠ iter k 10000673 ∧
    iter k 71094034 ≠ iter k 639846305 ∧
    iter k 142389010 ≠ iter k 1281501089 ∧
    iter k 568684306 ≠ iter k 5118158753 ∧
    iter k 1137864466 ≠ iter k 10240780193 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell7_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ482
