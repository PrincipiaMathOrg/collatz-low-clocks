set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1078.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1078, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1078 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1078.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1078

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










/-- Cell 0 at j = 1078: u = 0 + 1078*2 = 2156, B = 1241938, arrivals 114/152. -/
theorem cell0_arrivals :
    iter 114 1241938 = 1 ∧ iter 152 11177441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1241938 ↔ P 11177441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 1241938 = iter 151 11177441 := by
  decide +kernel
/-- Cell 1 at j = 1078: u = 1 + 1078*4 = 4313, B = 2484370, arrivals 96/153. -/
theorem cell1_arrivals :
    iter 96 2484370 = 1 ∧ iter 153 22359329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2484370 ↔ P 22359329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2484370 ≠ iter k 22359329 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1078: u = 7 + 1078*8 = 8631, B = 4971538, arrivals 78/78. -/
theorem cell2_arrivals :
    iter 78 4971538 = 1 ∧ iter 78 44743841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4971538 ↔ P 44743841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 68, value 11. -/
theorem cell2_meet : iter 68 4971538 = iter 68 44743841 := by
  decide +kernel
/-- Cell 3 at j = 1078: u = 11 + 1078*16 = 17259, B = 9941266, arrivals 60/182. -/
theorem cell3_arrivals :
    iter 60 9941266 = 1 ∧ iter 182 89471393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9941266 ↔ P 89471393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 181, value 2. -/
theorem cell3_meet : iter 181 9941266 = iter 181 89471393 := by
  decide +kernel
/-- Cell 4 at j = 1078: u = 19 + 1078*32 = 34515, B = 19880722, arrivals 110/126. -/
theorem cell4_arrivals :
    iter 110 19880722 = 1 ∧ iter 126 178926497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19880722 ↔ P 178926497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 125, value 2. -/
theorem cell4_meet : iter 125 19880722 = iter 125 178926497 := by
  decide +kernel
/-- Cell 5 at j = 1078: u = 3 + 1078*64 = 68995, B = 39741202, arrivals 157/111. -/
theorem cell5_arrivals :
    iter 157 39741202 = 1 ∧ iter 111 357670817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39741202 ↔ P 357670817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 156, value 2. -/
theorem cell5_meet : iter 156 39741202 = iter 156 357670817 := by
  decide +kernel
/-- Cell 6 at j = 1078: u = 99 + 1078*128 = 138083, B = 79535890, arrivals 139/139. -/
theorem cell6_arrivals :
    iter 139 79535890 = 1 ∧ iter 139 715823009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 79535890 ↔ P 715823009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 283754. -/
theorem cell6_meet : iter 43 79535890 = iter 43 715823009 := by
  decide +kernel
/-- Cell 7 at j = 1078: u = 35 + 1078*256 = 276003, B = 158977810, arrivals 167/129. -/
theorem cell7_arrivals :
    iter 167 158977810 = 1 ∧ iter 129 1430800289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158977810 ↔ P 1430800289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 166, value 2. -/
theorem cell7_meet : iter 166 158977810 = iter 166 1430800289 := by
  decide +kernel
/-- Cell 8 at j = 1078: u = 419 + 1078*512 = 552355, B = 318156562, arrivals 122/122. -/
theorem cell8_arrivals :
    iter 122 318156562 = 1 ∧ iter 122 2863409057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 318156562 ↔ P 2863409057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 42, value 252236. -/
theorem cell8_meet : iter 42 318156562 = iter 42 2863409057 := by
  decide +kernel
/-- Cell 9 at j = 1078: u = 675 + 1078*1024 = 1104547, B = 636219154, arrivals 104/169. -/
theorem cell9_arrivals :
    iter 104 636219154 = 1 ∧ iter 169 5725972385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 636219154 ↔ P 5725972385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 636219154 ≠ iter k 5725972385 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1078: u = 163 + 1078*2048 = 2207907, B = 1271754514, arrivals 200/189. -/
theorem cell10_arrivals :
    iter 200 1271754514 = 1 ∧ iter 189 11445790625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1271754514 ↔ P 11445790625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1271754514 ≠ iter k 11445790625 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1078: u = 1187 + 1078*4096 = 4416675, B = 2544004882, arrivals 106/106. -/
theorem cell11_arrivals :
    iter 106 2544004882 = 1 ∧ iter 106 22896043937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2544004882 ↔ P 22896043937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 31, value 16998356. -/
theorem cell11_meet : iter 31 2544004882 = iter 31 22896043937 := by
  decide +kernel
/-- Cell 12 at j = 1078: u = 7331 + 1078*8192 = 8838307, B = 5090864914, arrivals 186/191. -/
theorem cell12_arrivals :
    iter 186 5090864914 = 1 ∧ iter 191 45817784225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5090864914 ↔ P 45817784225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5090864914 ≠ iter k 45817784225 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1078: u = 3235 + 1078*16384 = 17665187, B = 10175147794, arrivals 108/127. -/
theorem cell13_arrivals :
    iter 108 10175147794 = 1 ∧ iter 127 91576330145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10175147794 ↔ P 91576330145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 10175147794 ≠ iter k 91576330145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1078: u = 11427 + 1078*32768 = 35335331, B = 20353150738, arrivals 109/166. -/
theorem cell14_arrivals :
    iter 109 20353150738 = 1 ∧ iter 166 183178356641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20353150738 ↔ P 183178356641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 20353150738 ≠ iter k 183178356641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1078: u = 27811 + 1078*131072 = 141323427, B = 81402294034, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 81402294034 = 1 ∧ iter 214 732620646305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81402294034 ↔ P 732620646305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 305948360. -/
theorem cell16_meet : iter 35 81402294034 = iter 35 732620646305 := by
  decide +kernel
/-- Cell 17 at j = 1078: u = 224419 + 1078*262144 = 282815651, B = 162901815058, arrivals 207/142. -/
theorem cell17_arrivals :
    iter 207 162901815058 = 1 ∧ iter 142 1466116335521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162901815058 ↔ P 1466116335521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 162901815058 ≠ iter k 1466116335521 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1078: u = 93347 + 1078*524288 = 565275811, B = 325598867218, arrivals 197/216. -/
theorem cell18_arrivals :
    iter 197 325598867218 = 1 ∧ iter 216 2930389804961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 325598867218 ↔ P 2930389804961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 325598867218 ≠ iter k 2930389804961 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1078: u = 409824419 + 1078*452984832 = 488727473315, B = 281507024629522, arrivals 213/229. -/
theorem cell28_arrivals :
    iter 213 281507024629522 = 1 ∧ iter 229 2533563221665697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281507024629522 ↔ P 2533563221665697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 228, value 2. -/
theorem cell28_meet : iter 228 281507024629522 = iter 228 2533563221665697 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1078: [1, 9, 10, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2484370 ≠ iter k 22359329 ∧
    iter k 636219154 ≠ iter k 5725972385 ∧
    iter k 1271754514 ≠ iter k 11445790625 ∧
    iter k 5090864914 ≠ iter k 45817784225 ∧
    iter k 10175147794 ≠ iter k 91576330145 ∧
    iter k 20353150738 ≠ iter k 183178356641 ∧
    iter k 162901815058 ≠ iter k 1466116335521 ∧
    iter k 325598867218 ≠ iter k 2930389804961 :=
  ⟨cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1078
