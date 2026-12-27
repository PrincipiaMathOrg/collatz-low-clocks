set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1244.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1244, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1244 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1244.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1244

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










/-- Cell 0 at j = 1244: u = 0 + 1244*2 = 2488, B = 1433170, arrivals 111/138. -/
theorem cell0_arrivals :
    iter 111 1433170 = 1 ∧ iter 138 12898529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1433170 ↔ P 12898529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1433170 ≠ iter k 12898529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1244: u = 1 + 1244*4 = 4977, B = 2866834, arrivals 93/69. -/
theorem cell1_arrivals :
    iter 93 2866834 = 1 ∧ iter 69 25801505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2866834 ↔ P 25801505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 92, value 2. -/
theorem cell1_meet : iter 92 2866834 = iter 92 25801505 := by
  decide +kernel
/-- Cell 2 at j = 1244: u = 7 + 1244*8 = 9959, B = 5736466, arrivals 121/94. -/
theorem cell2_arrivals :
    iter 121 5736466 = 1 ∧ iter 94 51628193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5736466 ↔ P 51628193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 5736466 ≠ iter k 51628193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1244: u = 11 + 1244*16 = 19915, B = 11471122, arrivals 87/95. -/
theorem cell3_arrivals :
    iter 87 11471122 = 1 ∧ iter 95 103240097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11471122 ↔ P 103240097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 94, value 2. -/
theorem cell3_meet : iter 94 11471122 = iter 94 103240097 := by
  decide +kernel
/-- Cell 4 at j = 1244: u = 19 + 1244*32 = 39827, B = 22940434, arrivals 142/123. -/
theorem cell4_arrivals :
    iter 142 22940434 = 1 ∧ iter 123 206463905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22940434 ↔ P 206463905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22940434 ≠ iter k 206463905 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1244: u = 3 + 1244*64 = 79619, B = 45860626, arrivals 89/143. -/
theorem cell5_arrivals :
    iter 89 45860626 = 1 ∧ iter 143 412745633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45860626 ↔ P 412745633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 142, value 2. -/
theorem cell5_meet : iter 142 45860626 = iter 142 412745633 := by
  decide +kernel
/-- Cell 6 at j = 1244: u = 99 + 1244*128 = 159331, B = 91774738, arrivals 201/171. -/
theorem cell6_arrivals :
    iter 201 91774738 = 1 ∧ iter 171 825972641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91774738 ↔ P 825972641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 200, value 2. -/
theorem cell6_meet : iter 200 91774738 = iter 200 825972641 := by
  decide +kernel
/-- Cell 7 at j = 1244: u = 35 + 1244*256 = 318499, B = 183455506, arrivals 164/164. -/
theorem cell7_arrivals :
    iter 164 183455506 = 1 ∧ iter 164 1651099553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183455506 ↔ P 1651099553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18366266. -/
theorem cell7_meet : iter 16 183455506 = iter 16 1651099553 := by
  decide +kernel
/-- Cell 8 at j = 1244: u = 419 + 1244*512 = 637347, B = 367111954, arrivals 119/138. -/
theorem cell8_arrivals :
    iter 119 367111954 = 1 ∧ iter 138 3304007585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367111954 ↔ P 3304007585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 367111954 ≠ iter k 3304007585 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1244: u = 675 + 1244*1024 = 1274531, B = 734129938, arrivals 101/101. -/
theorem cell9_arrivals :
    iter 101 734129938 = 1 ∧ iter 101 6607169441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 734129938 ↔ P 6607169441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 132441986. -/
theorem cell9_meet : iter 31 734129938 = iter 31 6607169441 := by
  decide +kernel
/-- Cell 10 at j = 1244: u = 163 + 1244*2048 = 2547875, B = 1467576082, arrivals 148/167. -/
theorem cell10_arrivals :
    iter 148 1467576082 = 1 ∧ iter 167 13208184737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1467576082 ↔ P 13208184737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1467576082 ≠ iter k 13208184737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1244: u = 1187 + 1244*4096 = 5096611, B = 2935648018, arrivals 141/233. -/
theorem cell11_arrivals :
    iter 141 2935648018 = 1 ∧ iter 233 26420832161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2935648018 ↔ P 26420832161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 232, value 2. -/
theorem cell11_meet : iter 232 2935648018 = iter 232 26420832161 := by
  decide +kernel
/-- Cell 12 at j = 1244: u = 7331 + 1244*8192 = 10198179, B = 5874151186, arrivals 131/253. -/
theorem cell12_arrivals :
    iter 131 5874151186 = 1 ∧ iter 253 52867360673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5874151186 ↔ P 52867360673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 252, value 2. -/
theorem cell12_meet : iter 252 5874151186 = iter 252 52867360673 := by
  decide +kernel
/-- Cell 13 at j = 1244: u = 3235 + 1244*16384 = 20384931, B = 11741720338, arrivals 178/151. -/
theorem cell13_arrivals :
    iter 178 11741720338 = 1 ∧ iter 151 105675483041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11741720338 ↔ P 105675483041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 11741720338 ≠ iter k 105675483041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1244: u = 11427 + 1244*32768 = 40774819, B = 23486295826, arrivals 209/152. -/
theorem cell14_arrivals :
    iter 209 23486295826 = 1 ∧ iter 152 211376662433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23486295826 ↔ P 211376662433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 23486295826 ≠ iter k 211376662433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1244: u = 27811 + 1244*131072 = 163081379, B = 93934874386, arrivals 192/154. -/
theorem cell16_arrivals :
    iter 192 93934874386 = 1 ∧ iter 154 845413869473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93934874386 ↔ P 845413869473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 93934874386 = iter 191 845413869473 := by
  decide +kernel
/-- Cell 17 at j = 1244: u = 224419 + 1244*262144 = 326331555, B = 187966975762, arrivals 101/120. -/
theorem cell17_arrivals :
    iter 101 187966975762 = 1 ∧ iter 120 1691702781857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187966975762 ↔ P 1691702781857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 187966975762 ≠ iter k 1691702781857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1244: u = 93347 + 1244*524288 = 652307619, B = 375729188626, arrivals 156/175. -/
theorem cell18_arrivals :
    iter 156 375729188626 = 1 ∧ iter 175 3381562697633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375729188626 ↔ P 3381562697633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 375729188626 ≠ iter k 3381562697633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1244: u = 409824419 + 1244*452984832 = 563922955427, B = 324819622326034, arrivals 226/226. -/
theorem cell28_arrivals :
    iter 226 324819622326034 = 1 ∧ iter 226 2923376600934305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 324819622326034 ↔ P 2923376600934305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 30555110234. -/
theorem cell28_meet : iter 53 324819622326034 = iter 53 2923376600934305 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1244: [0, 2, 4, 8, 10, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1433170 ≠ iter k 12898529 ∧
    iter k 5736466 ≠ iter k 51628193 ∧
    iter k 22940434 ≠ iter k 206463905 ∧
    iter k 367111954 ≠ iter k 3304007585 ∧
    iter k 1467576082 ≠ iter k 13208184737 ∧
    iter k 11741720338 ≠ iter k 105675483041 ∧
    iter k 23486295826 ≠ iter k 211376662433 ∧
    iter k 187966975762 ≠ iter k 1691702781857 ∧
    iter k 375729188626 ≠ iter k 3381562697633 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1244
