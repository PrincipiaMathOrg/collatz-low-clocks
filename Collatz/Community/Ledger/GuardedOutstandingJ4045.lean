set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4045.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4045, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4045 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4045.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4045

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










/-- Cell 0 at j = 4045: u = 0 + 4045*2 = 8090, B = 4659922, arrivals 173/192. -/
theorem cell0_arrivals :
    iter 173 4659922 = 1 ∧ iter 192 41939297 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4659922 ↔ P 41939297 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4659922 ≠ iter k 41939297 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4045: u = 1 + 4045*4 = 16181, B = 9320338, arrivals 90/193. -/
theorem cell1_arrivals :
    iter 90 9320338 = 1 ∧ iter 193 83883041 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9320338 ↔ P 83883041 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9320338 ≠ iter k 83883041 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4045: u = 7 + 4045*8 = 32367, B = 18643474, arrivals 167/91. -/
theorem cell2_arrivals :
    iter 167 18643474 = 1 ∧ iter 91 167791265 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18643474 ↔ P 167791265 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 166, value 2. -/
theorem cell2_meet : iter 166 18643474 = iter 166 167791265 := by
  decide +kernel
/-- Cell 3 at j = 4045: u = 11 + 4045*16 = 64731, B = 37285138, arrivals 141/195. -/
theorem cell3_arrivals :
    iter 141 37285138 = 1 ∧ iter 195 335566241 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37285138 ↔ P 335566241 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 37285138 = iter 194 335566241 := by
  decide +kernel
/-- Cell 4 at j = 4045: u = 19 + 4045*32 = 129459, B = 74568466, arrivals 177/169. -/
theorem cell4_arrivals :
    iter 177 74568466 = 1 ∧ iter 169 671116193 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74568466 ↔ P 671116193 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 176, value 2. -/
theorem cell4_meet : iter 176 74568466 = iter 176 671116193 := by
  decide +kernel
/-- Cell 5 at j = 4045: u = 3 + 4045*64 = 258883, B = 149116690, arrivals 170/143. -/
theorem cell5_arrivals :
    iter 170 149116690 = 1 ∧ iter 143 1342050209 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149116690 ↔ P 1342050209 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 149116690 ≠ iter k 1342050209 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 4045: u = 99 + 4045*128 = 517859, B = 298286866, arrivals 179/255. -/
theorem cell6_arrivals :
    iter 179 298286866 = 1 ∧ iter 255 2684581793 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298286866 ↔ P 2684581793 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 254, value 2. -/
theorem cell6_meet : iter 254 298286866 = iter 254 2684581793 := by
  decide +kernel
/-- Cell 7 at j = 4045: u = 35 + 4045*256 = 1035555, B = 596479762, arrivals 199/180. -/
theorem cell7_arrivals :
    iter 199 596479762 = 1 ∧ iter 180 5368317857 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596479762 ↔ P 5368317857 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 596479762 ≠ iter k 5368317857 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 4045: u = 419 + 4045*512 = 2071459, B = 1193160466, arrivals 173/173. -/
theorem cell8_arrivals :
    iter 173 1193160466 = 1 ∧ iter 173 10738444193 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193160466 ↔ P 10738444193 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 74, value 3161. -/
theorem cell8_meet : iter 74 1193160466 = iter 74 10738444193 := by
  decide +kernel
/-- Cell 9 at j = 4045: u = 675 + 4045*1024 = 4142755, B = 2386226962, arrivals 201/201. -/
theorem cell9_arrivals :
    iter 201 2386226962 = 1 ∧ iter 201 21476042657 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2386226962 ↔ P 21476042657 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 91, value 8543. -/
theorem cell9_meet : iter 91 2386226962 = iter 91 21476042657 := by
  decide +kernel
/-- Cell 10 at j = 4045: u = 163 + 4045*2048 = 8284323, B = 4771770130, arrivals 156/156. -/
theorem cell10_arrivals :
    iter 156 4771770130 = 1 ∧ iter 156 42945931169 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4771770130 ↔ P 42945931169 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 72, value 454997. -/
theorem cell10_meet : iter 72 4771770130 = iter 72 42945931169 := by
  decide +kernel
/-- Cell 11 at j = 4045: u = 1187 + 4045*4096 = 16569507, B = 9544036114, arrivals 203/198. -/
theorem cell11_arrivals :
    iter 203 9544036114 = 1 ∧ iter 198 85896325025 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9544036114 ↔ P 85896325025 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 9544036114 ≠ iter k 85896325025 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 4045: u = 7331 + 4045*8192 = 33143971, B = 19090927378, arrivals 177/223. -/
theorem cell12_arrivals :
    iter 177 19090927378 = 1 ∧ iter 223 171818346401 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19090927378 ↔ P 171818346401 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 19090927378 = iter 222 171818346401 := by
  decide +kernel
/-- Cell 13 at j = 4045: u = 3235 + 4045*16384 = 66276515, B = 38175272722, arrivals 205/232. -/
theorem cell13_arrivals :
    iter 205 38175272722 = 1 ∧ iter 232 343577454497 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38175272722 ↔ P 343577454497 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 38175272722 ≠ iter k 343577454497 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4045: u = 11427 + 4045*32768 = 132557987, B = 76353400594, arrivals 274/149. -/
theorem cell14_arrivals :
    iter 274 76353400594 = 1 ∧ iter 149 687180605345 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76353400594 ↔ P 687180605345 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 76353400594 ≠ iter k 687180605345 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 4045: u = 27811 + 4045*131072 = 530214051, B = 305403293458, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 305403293458 = 1 ∧ iter 181 2748629641121 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 305403293458 ↔ P 2748629641121 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 54, value 4788110. -/
theorem cell16_meet : iter 54 305403293458 = iter 54 2748629641121 := by
  decide +kernel
/-- Cell 17 at j = 4045: u = 224419 + 4045*262144 = 1060596899, B = 610903813906, arrivals 247/204. -/
theorem cell17_arrivals :
    iter 247 610903813906 = 1 ∧ iter 204 5498134325153 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 610903813906 ↔ P 5498134325153 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 610903813906 ≠ iter k 5498134325153 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4045: u = 93347 + 4045*524288 = 2120838307, B = 1221602864914, arrivals 210/229. -/
theorem cell18_arrivals :
    iter 210 1221602864914 = 1 ∧ iter 229 10994425784225 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1221602864914 ↔ P 10994425784225 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1221602864914 ≠ iter k 10994425784225 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4045: u = 409824419 + 4045*452984832 = 1832733469859, B = 1055654478638866, arrivals 234/210. -/
theorem cell28_arrivals :
    iter 234 1055654478638866 = 1 ∧ iter 210 9500890307749793 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055654478638866 ↔ P 9500890307749793 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 233, value 2. -/
theorem cell28_meet : iter 233 1055654478638866 = iter 233 9500890307749793 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 4045: [0, 1, 5, 7, 11, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4659922 ≠ iter k 41939297 ∧
    iter k 9320338 ≠ iter k 83883041 ∧
    iter k 149116690 ≠ iter k 1342050209 ∧
    iter k 596479762 ≠ iter k 5368317857 ∧
    iter k 9544036114 ≠ iter k 85896325025 ∧
    iter k 38175272722 ≠ iter k 343577454497 ∧
    iter k 76353400594 ≠ iter k 687180605345 ∧
    iter k 610903813906 ≠ iter k 5498134325153 ∧
    iter k 1221602864914 ≠ iter k 10994425784225 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell7_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4045
