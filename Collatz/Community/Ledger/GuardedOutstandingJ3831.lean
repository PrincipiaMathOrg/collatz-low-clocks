set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3831.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3831, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3831 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3831.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3831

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










/-- Cell 0 at j = 3831: u = 0 + 3831*2 = 7662, B = 4413394, arrivals 103/65. -/
theorem cell0_arrivals :
    iter 103 4413394 = 1 ∧ iter 65 39720545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4413394 ↔ P 39720545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 4413394 = iter 102 39720545 := by
  decide +kernel
/-- Cell 1 at j = 3831: u = 1 + 3831*4 = 15325, B = 8827282, arrivals 101/128. -/
theorem cell1_arrivals :
    iter 101 8827282 = 1 ∧ iter 128 79445537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8827282 ↔ P 79445537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8827282 ≠ iter k 79445537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3831: u = 7 + 3831*8 = 30655, B = 17657362, arrivals 197/129. -/
theorem cell2_arrivals :
    iter 197 17657362 = 1 ∧ iter 129 158916257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17657362 ↔ P 158916257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 196, value 2. -/
theorem cell2_meet : iter 196 17657362 = iter 196 158916257 := by
  decide +kernel
/-- Cell 3 at j = 3831: u = 11 + 3831*16 = 61307, B = 35312914, arrivals 103/160. -/
theorem cell3_arrivals :
    iter 103 35312914 = 1 ∧ iter 160 317816225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35312914 ↔ P 317816225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35312914 ≠ iter k 317816225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3831: u = 19 + 3831*32 = 122611, B = 70624018, arrivals 107/104. -/
theorem cell4_arrivals :
    iter 107 70624018 = 1 ∧ iter 104 635616161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70624018 ↔ P 635616161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70624018 ≠ iter k 635616161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3831: u = 3 + 3831*64 = 245187, B = 141227794, arrivals 108/132. -/
theorem cell5_arrivals :
    iter 108 141227794 = 1 ∧ iter 132 1271050145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141227794 ↔ P 1271050145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 131, value 2. -/
theorem cell5_meet : iter 131 141227794 = iter 131 1271050145 := by
  decide +kernel
/-- Cell 6 at j = 3831: u = 99 + 3831*128 = 490467, B = 282509074, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 282509074 = 1 ∧ iter 106 2542581665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282509074 ↔ P 2542581665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 59, value 33635. -/
theorem cell6_meet : iter 59 282509074 = iter 59 2542581665 := by
  decide +kernel
/-- Cell 7 at j = 3831: u = 35 + 3831*256 = 980771, B = 564924178, arrivals 110/210. -/
theorem cell7_arrivals :
    iter 110 564924178 = 1 ∧ iter 210 5084317601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 564924178 ↔ P 5084317601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 209, value 2. -/
theorem cell7_meet : iter 209 564924178 = iter 209 5084317601 := by
  decide +kernel
/-- Cell 8 at j = 3831: u = 419 + 3831*512 = 1961891, B = 1130049298, arrivals 146/108. -/
theorem cell8_arrivals :
    iter 146 1130049298 = 1 ∧ iter 108 10170443681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130049298 ↔ P 10170443681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1130049298 = iter 145 10170443681 := by
  decide +kernel
/-- Cell 9 at j = 3831: u = 675 + 3831*1024 = 3923619, B = 2260004626, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2260004626 = 1 ∧ iter 136 20340041633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2260004626 ↔ P 20340041633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 35794352. -/
theorem cell9_meet : iter 25 2260004626 = iter 25 20340041633 := by
  decide +kernel
/-- Cell 10 at j = 3831: u = 163 + 3831*2048 = 7846051, B = 4519325458, arrivals 129/205. -/
theorem cell10_arrivals :
    iter 129 4519325458 = 1 ∧ iter 205 40673929121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4519325458 ↔ P 40673929121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 4519325458 = iter 204 40673929121 := by
  decide +kernel
/-- Cell 11 at j = 3831: u = 1187 + 3831*4096 = 15692963, B = 9039146770, arrivals 138/138. -/
theorem cell11_arrivals :
    iter 138 9039146770 = 1 ∧ iter 138 81352320929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9039146770 ↔ P 81352320929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 70, value 1149194. -/
theorem cell11_meet : iter 70 9039146770 = iter 70 81352320929 := by
  decide +kernel
/-- Cell 12 at j = 3831: u = 7331 + 3831*8192 = 31390883, B = 18081148690, arrivals 112/169. -/
theorem cell12_arrivals :
    iter 112 18081148690 = 1 ∧ iter 169 162730338209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18081148690 ↔ P 162730338209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18081148690 ≠ iter k 162730338209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3831: u = 3235 + 3831*16384 = 62770339, B = 36155715346, arrivals 140/208. -/
theorem cell13_arrivals :
    iter 140 36155715346 = 1 ∧ iter 208 325401438113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36155715346 ↔ P 325401438113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 207, value 2. -/
theorem cell13_meet : iter 207 36155715346 = iter 207 325401438113 := by
  decide +kernel
/-- Cell 14 at j = 3831: u = 11427 + 3831*32768 = 125545635, B = 72314285842, arrivals 114/114. -/
theorem cell14_arrivals :
    iter 114 72314285842 = 1 ∧ iter 114 650828572577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72314285842 ↔ P 650828572577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 257989418. -/
theorem cell14_meet : iter 43 72314285842 = iter 43 650828572577 := by
  decide +kernel
/-- Cell 16 at j = 3831: u = 27811 + 3831*131072 = 502164643, B = 289246834450, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 289246834450 = 1 ∧ iter 181 2603221510049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289246834450 ↔ P 2603221510049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 38, value 407672453. -/
theorem cell16_meet : iter 38 289246834450 = iter 38 2603221510049 := by
  decide +kernel
/-- Cell 17 at j = 3831: u = 224419 + 3831*262144 = 1004498083, B = 578590895890, arrivals 174/182. -/
theorem cell17_arrivals :
    iter 174 578590895890 = 1 ∧ iter 182 5207318063009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578590895890 ↔ P 5207318063009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 578590895890 = iter 181 5207318063009 := by
  decide +kernel
/-- Cell 18 at j = 3831: u = 93347 + 3831*524288 = 2008640675, B = 1156977028882, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 1156977028882 = 1 ∧ iter 145 10412793259937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1156977028882 ↔ P 10412793259937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 86, value 6734. -/
theorem cell18_meet : iter 86 1156977028882 = iter 86 10412793259937 := by
  decide +kernel
/-- Cell 28 at j = 3831: u = 409824419 + 3831*452984832 = 1735794715811, B = 999817756307218, arrivals 337/310. -/
theorem cell28_arrivals :
    iter 337 999817756307218 = 1 ∧ iter 310 8998359806764961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 999817756307218 ↔ P 8998359806764961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 999817756307218 ≠ iter k 8998359806764961 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3831: [1, 3, 4, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8827282 ≠ iter k 79445537 ∧
    iter k 35312914 ≠ iter k 317816225 ∧
    iter k 70624018 ≠ iter k 635616161 ∧
    iter k 18081148690 ≠ iter k 162730338209 ∧
    iter k 999817756307218 ≠ iter k 8998359806764961 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3831
