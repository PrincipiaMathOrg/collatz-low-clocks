set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1142.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1142, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1142 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1142.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1142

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










/-- Cell 0 at j = 1142: u = 0 + 1142*2 = 2284, B = 1315666, arrivals 114/114. -/
theorem cell0_arrivals :
    iter 114 1315666 = 1 ∧ iter 114 11840993 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1315666 ↔ P 11840993 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 85, value 911. -/
theorem cell0_meet : iter 85 1315666 = iter 85 11840993 := by
  decide +kernel
/-- Cell 1 at j = 1142: u = 1 + 1142*4 = 4569, B = 2631826, arrivals 115/123. -/
theorem cell1_arrivals :
    iter 115 2631826 = 1 ∧ iter 123 23686433 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2631826 ↔ P 23686433 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 2631826 = iter 122 23686433 := by
  decide +kernel
/-- Cell 2 at j = 1142: u = 7 + 1142*8 = 9143, B = 5266450, arrivals 51/227. -/
theorem cell2_arrivals :
    iter 51 5266450 = 1 ∧ iter 227 47398049 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5266450 ↔ P 47398049 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 226, value 2. -/
theorem cell2_meet : iter 226 5266450 = iter 226 47398049 := by
  decide +kernel
/-- Cell 3 at j = 1142: u = 11 + 1142*16 = 18283, B = 10531090, arrivals 98/217. -/
theorem cell3_arrivals :
    iter 98 10531090 = 1 ∧ iter 217 94779809 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10531090 ↔ P 94779809 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10531090 ≠ iter k 94779809 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1142: u = 19 + 1142*32 = 36563, B = 21060370, arrivals 53/126. -/
theorem cell4_arrivals :
    iter 53 21060370 = 1 ∧ iter 126 189543329 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21060370 ↔ P 189543329 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21060370 ≠ iter k 189543329 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1142: u = 3 + 1142*64 = 73091, B = 42100498, arrivals 119/108. -/
theorem cell5_arrivals :
    iter 119 42100498 = 1 ∧ iter 108 378904481 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42100498 ↔ P 378904481 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 42100498 ≠ iter k 378904481 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1142: u = 99 + 1142*128 = 146275, B = 84254482, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 84254482 = 1 ∧ iter 93 758290337 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84254482 ↔ P 758290337 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 34, value 1900010. -/
theorem cell6_meet : iter 34 84254482 = iter 34 758290337 := by
  decide +kernel
/-- Cell 7 at j = 1142: u = 35 + 1142*256 = 292387, B = 168414994, arrivals 167/121. -/
theorem cell7_arrivals :
    iter 167 168414994 = 1 ∧ iter 121 1515734945 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168414994 ↔ P 1515734945 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 168414994 = iter 166 1515734945 := by
  decide +kernel
/-- Cell 8 at j = 1142: u = 419 + 1142*512 = 585123, B = 337030930, arrivals 195/92. -/
theorem cell8_arrivals :
    iter 195 337030930 = 1 ∧ iter 92 3033278369 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337030930 ↔ P 3033278369 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 337030930 ≠ iter k 3033278369 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1142: u = 675 + 1142*1024 = 1170083, B = 673967890, arrivals 93/139. -/
theorem cell9_arrivals :
    iter 93 673967890 = 1 ∧ iter 139 6065711009 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 673967890 ↔ P 6065711009 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 138, value 2. -/
theorem cell9_meet : iter 138 673967890 = iter 138 6065711009 := by
  decide +kernel
/-- Cell 10 at j = 1142: u = 163 + 1142*2048 = 2338979, B = 1347251986, arrivals 197/197. -/
theorem cell10_arrivals :
    iter 197 1347251986 = 1 ∧ iter 197 12125267873 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1347251986 ↔ P 12125267873 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 131, value 47. -/
theorem cell10_meet : iter 131 1347251986 = iter 131 12125267873 := by
  decide +kernel
/-- Cell 11 at j = 1142: u = 1187 + 1142*4096 = 4678819, B = 2694999826, arrivals 133/163. -/
theorem cell11_arrivals :
    iter 133 2694999826 = 1 ∧ iter 163 24254998433 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2694999826 ↔ P 24254998433 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 162, value 2. -/
theorem cell11_meet : iter 162 2694999826 = iter 162 24254998433 := by
  decide +kernel
/-- Cell 12 at j = 1142: u = 7331 + 1142*8192 = 9362595, B = 5392854802, arrivals 96/237. -/
theorem cell12_arrivals :
    iter 96 5392854802 = 1 ∧ iter 237 48535693217 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5392854802 ↔ P 48535693217 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5392854802 ≠ iter k 48535693217 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1142: u = 3235 + 1142*16384 = 18713763, B = 10779127570, arrivals 127/116. -/
theorem cell13_arrivals :
    iter 127 10779127570 = 1 ∧ iter 116 97012148129 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10779127570 ↔ P 97012148129 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10779127570 ≠ iter k 97012148129 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1142: u = 11427 + 1142*32768 = 37432483, B = 21561110290, arrivals 98/166. -/
theorem cell14_arrivals :
    iter 98 21561110290 = 1 ∧ iter 166 194049992609 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21561110290 ↔ P 194049992609 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 21561110290 = iter 165 194049992609 := by
  decide +kernel
/-- Cell 16 at j = 1142: u = 27811 + 1142*131072 = 149712035, B = 86234132242, arrivals 198/149. -/
theorem cell16_arrivals :
    iter 198 86234132242 = 1 ∧ iter 149 776107190177 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86234132242 ↔ P 776107190177 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 86234132242 ≠ iter k 776107190177 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1142: u = 224419 + 1142*262144 = 299592867, B = 172565491474, arrivals 101/104. -/
theorem cell17_arrivals :
    iter 101 172565491474 = 1 ∧ iter 104 1553089423265 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172565491474 ↔ P 1553089423265 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 172565491474 ≠ iter k 1553089423265 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1142: u = 93347 + 1142*524288 = 598830243, B = 344926220050, arrivals 132/243. -/
theorem cell18_arrivals :
    iter 132 344926220050 = 1 ∧ iter 243 3104335980449 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 344926220050 ↔ P 3104335980449 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 344926220050 ≠ iter k 3104335980449 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1142: u = 409824419 + 1142*452984832 = 517718502563, B = 298205857476370, arrivals 248/313. -/
theorem cell28_arrivals :
    iter 248 298205857476370 = 1 ∧ iter 313 2683852717287329 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298205857476370 ↔ P 2683852717287329 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 298205857476370 ≠ iter k 2683852717287329 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 1142: [3, 4, 5, 8, 12, 13, 16, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10531090 ≠ iter k 94779809 ∧
    iter k 21060370 ≠ iter k 189543329 ∧
    iter k 42100498 ≠ iter k 378904481 ∧
    iter k 337030930 ≠ iter k 3033278369 ∧
    iter k 5392854802 ≠ iter k 48535693217 ∧
    iter k 10779127570 ≠ iter k 97012148129 ∧
    iter k 86234132242 ≠ iter k 776107190177 ∧
    iter k 172565491474 ≠ iter k 1553089423265 ∧
    iter k 344926220050 ≠ iter k 3104335980449 ∧
    iter k 298205857476370 ≠ iter k 2683852717287329 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1142
