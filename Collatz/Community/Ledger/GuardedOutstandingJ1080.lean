set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1080.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1080, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1080 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1080.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1080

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










/-- Cell 0 at j = 1080: u = 0 + 1080*2 = 2160, B = 1244242, arrivals 179/125. -/
theorem cell0_arrivals :
    iter 179 1244242 = 1 ∧ iter 125 11198177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1244242 ↔ P 11198177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 178, value 2. -/
theorem cell0_meet : iter 178 1244242 = iter 178 11198177 := by
  decide +kernel
/-- Cell 1 at j = 1080: u = 1 + 1080*4 = 4321, B = 2488978, arrivals 77/77. -/
theorem cell1_arrivals :
    iter 77 2488978 = 1 ∧ iter 77 22400801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2488978 ↔ P 22400801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 20, value 420491. -/
theorem cell1_meet : iter 20 2488978 = iter 20 22400801 := by
  decide +kernel
/-- Cell 2 at j = 1080: u = 7 + 1080*8 = 8647, B = 4980754, arrivals 70/92. -/
theorem cell2_arrivals :
    iter 70 4980754 = 1 ∧ iter 92 44826785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4980754 ↔ P 44826785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 91, value 2. -/
theorem cell2_meet : iter 91 4980754 = iter 91 44826785 := by
  decide +kernel
/-- Cell 3 at j = 1080: u = 11 + 1080*16 = 17291, B = 9959698, arrivals 163/201. -/
theorem cell3_arrivals :
    iter 163 9959698 = 1 ∧ iter 201 89637281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9959698 ↔ P 89637281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 200, value 2. -/
theorem cell3_meet : iter 200 9959698 = iter 200 89637281 := by
  decide +kernel
/-- Cell 4 at j = 1080: u = 19 + 1080*32 = 34579, B = 19917586, arrivals 110/118. -/
theorem cell4_arrivals :
    iter 110 19917586 = 1 ∧ iter 118 179258273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19917586 ↔ P 179258273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 117, value 2. -/
theorem cell4_meet : iter 117 19917586 = iter 117 179258273 := by
  decide +kernel
/-- Cell 5 at j = 1080: u = 3 + 1080*64 = 69123, B = 39814930, arrivals 184/157. -/
theorem cell5_arrivals :
    iter 184 39814930 = 1 ∧ iter 157 358334369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39814930 ↔ P 358334369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 39814930 ≠ iter k 358334369 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1080: u = 99 + 1080*128 = 138339, B = 79683346, arrivals 166/196. -/
theorem cell6_arrivals :
    iter 166 79683346 = 1 ∧ iter 196 717150113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79683346 ↔ P 717150113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 195, value 2. -/
theorem cell6_meet : iter 195 79683346 = iter 195 717150113 := by
  decide +kernel
/-- Cell 7 at j = 1080: u = 35 + 1080*256 = 276515, B = 159272722, arrivals 186/186. -/
theorem cell7_arrivals :
    iter 186 159272722 = 1 ∧ iter 186 1433454497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 159272722 ↔ P 1433454497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 15945257. -/
theorem cell7_meet : iter 16 159272722 = iter 16 1433454497 := by
  decide +kernel
/-- Cell 8 at j = 1080: u = 419 + 1080*512 = 553379, B = 318746386, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 318746386 = 1 ∧ iter 98 2868717473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318746386 ↔ P 2868717473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 23932973. -/
theorem cell8_meet : iter 18 318746386 = iter 18 2868717473 := by
  decide +kernel
/-- Cell 9 at j = 1080: u = 675 + 1080*1024 = 1106595, B = 637398802, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 637398802 = 1 ∧ iter 123 5736589217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 637398802 ↔ P 5736589217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 81, value 3206. -/
theorem cell9_meet : iter 81 637398802 = iter 81 5736589217 := by
  decide +kernel
/-- Cell 10 at j = 1080: u = 163 + 1080*2048 = 2212003, B = 1274113810, arrivals 162/132. -/
theorem cell10_arrivals :
    iter 162 1274113810 = 1 ∧ iter 132 11467024289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1274113810 ↔ P 11467024289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 161, value 2. -/
theorem cell10_meet : iter 161 1274113810 = iter 161 11467024289 := by
  decide +kernel
/-- Cell 11 at j = 1080: u = 1187 + 1080*4096 = 4424867, B = 2548723474, arrivals 209/247. -/
theorem cell11_arrivals :
    iter 209 2548723474 = 1 ∧ iter 247 22938511265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2548723474 ↔ P 22938511265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 246, value 2. -/
theorem cell11_meet : iter 246 2548723474 = iter 246 22938511265 := by
  decide +kernel
/-- Cell 12 at j = 1080: u = 7331 + 1080*8192 = 8854691, B = 5100302098, arrivals 107/229. -/
theorem cell12_arrivals :
    iter 107 5100302098 = 1 ∧ iter 229 45902718881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5100302098 ↔ P 45902718881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 228, value 2. -/
theorem cell12_meet : iter 228 5100302098 = iter 228 45902718881 := by
  decide +kernel
/-- Cell 13 at j = 1080: u = 3235 + 1080*16384 = 17697955, B = 10194022162, arrivals 192/230. -/
theorem cell13_arrivals :
    iter 192 10194022162 = 1 ∧ iter 230 91746199457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10194022162 ↔ P 91746199457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 229, value 2. -/
theorem cell13_meet : iter 229 10194022162 = iter 229 91746199457 := by
  decide +kernel
/-- Cell 14 at j = 1080: u = 11427 + 1080*32768 = 35400867, B = 20390899474, arrivals 104/258. -/
theorem cell14_arrivals :
    iter 104 20390899474 = 1 ∧ iter 258 183518095265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20390899474 ↔ P 183518095265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 257, value 2. -/
theorem cell14_meet : iter 257 20390899474 = iter 257 183518095265 := by
  decide +kernel
/-- Cell 16 at j = 1080: u = 27811 + 1080*131072 = 141585571, B = 81553288978, arrivals 233/233. -/
theorem cell16_arrivals :
    iter 233 81553288978 = 1 ∧ iter 233 733979600801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81553288978 ↔ P 733979600801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 151, value 470. -/
theorem cell16_meet : iter 151 81553288978 = iter 151 733979600801 := by
  decide +kernel
/-- Cell 17 at j = 1080: u = 224419 + 1080*262144 = 283339939, B = 163203804946, arrivals 196/253. -/
theorem cell17_arrivals :
    iter 196 163203804946 = 1 ∧ iter 253 1468834244513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163203804946 ↔ P 1468834244513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 163203804946 ≠ iter k 1468834244513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1080: u = 93347 + 1080*524288 = 566324387, B = 326202846994, arrivals 170/216. -/
theorem cell18_arrivals :
    iter 170 326202846994 = 1 ∧ iter 216 2935825622945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326202846994 ↔ P 2935825622945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 215, value 2. -/
theorem cell18_meet : iter 215 326202846994 = iter 215 2935825622945 := by
  decide +kernel
/-- Cell 28 at j = 1080: u = 409824419 + 1080*452984832 = 489633442979, B = 282028863155986, arrivals 148/240. -/
theorem cell28_arrivals :
    iter 148 282028863155986 = 1 ∧ iter 240 2538259768403873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282028863155986 ↔ P 2538259768403873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 282028863155986 = iter 239 2538259768403873 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1080: [5, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 39814930 ≠ iter k 358334369 ∧
    iter k 163203804946 ≠ iter k 1468834244513 :=
  ⟨cell5_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1080
