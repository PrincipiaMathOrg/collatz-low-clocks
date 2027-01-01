set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3872.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3872, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3872 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3872.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3872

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










/-- Cell 0 at j = 3872: u = 0 + 3872*2 = 7744, B = 4460626, arrivals 138/111. -/
theorem cell0_arrivals :
    iter 138 4460626 = 1 ∧ iter 111 40145633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4460626 ↔ P 40145633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4460626 ≠ iter k 40145633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3872: u = 1 + 3872*4 = 15489, B = 8921746, arrivals 120/112. -/
theorem cell1_arrivals :
    iter 120 8921746 = 1 ∧ iter 112 80295713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8921746 ↔ P 80295713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 119, value 2. -/
theorem cell1_meet : iter 119 8921746 = iter 119 80295713 := by
  decide +kernel
/-- Cell 2 at j = 3872: u = 7 + 3872*8 = 30983, B = 17846290, arrivals 83/67. -/
theorem cell2_arrivals :
    iter 83 17846290 = 1 ∧ iter 67 160616609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17846290 ↔ P 160616609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 82, value 2. -/
theorem cell2_meet : iter 82 17846290 = iter 82 160616609 := by
  decide +kernel
/-- Cell 3 at j = 3872: u = 11 + 3872*16 = 61963, B = 35690770, arrivals 114/114. -/
theorem cell3_arrivals :
    iter 114 35690770 = 1 ∧ iter 114 321216929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35690770 ↔ P 321216929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 2861714. -/
theorem cell3_meet : iter 29 35690770 = iter 29 321216929 := by
  decide +kernel
/-- Cell 4 at j = 3872: u = 19 + 3872*32 = 123923, B = 71379730, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 71379730 = 1 ∧ iter 112 642417569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71379730 ↔ P 642417569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 36, value 402419. -/
theorem cell4_meet : iter 36 71379730 = iter 36 642417569 := by
  decide +kernel
/-- Cell 5 at j = 3872: u = 3 + 3872*64 = 247811, B = 142739218, arrivals 143/70. -/
theorem cell5_arrivals :
    iter 143 142739218 = 1 ∧ iter 70 1284652961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142739218 ↔ P 1284652961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 142739218 ≠ iter k 1284652961 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3872: u = 99 + 3872*128 = 495715, B = 285531922, arrivals 144/171. -/
theorem cell6_arrivals :
    iter 144 285531922 = 1 ∧ iter 171 2569787297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285531922 ↔ P 2569787297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 285531922 ≠ iter k 2569787297 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3872: u = 35 + 3872*256 = 991267, B = 570969874, arrivals 172/172. -/
theorem cell7_arrivals :
    iter 172 570969874 = 1 ∧ iter 172 5138728865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570969874 ↔ P 5138728865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 57161459. -/
theorem cell7_meet : iter 16 570969874 = iter 16 5138728865 := by
  decide +kernel
/-- Cell 8 at j = 3872: u = 419 + 3872*512 = 1982883, B = 1142140690, arrivals 192/192. -/
theorem cell8_arrivals :
    iter 192 1142140690 = 1 ∧ iter 192 10279266209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1142140690 ↔ P 10279266209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 85757276. -/
theorem cell8_meet : iter 18 1142140690 = iter 18 10279266209 := by
  decide +kernel
/-- Cell 9 at j = 3872: u = 675 + 3872*1024 = 3965603, B = 2284187410, arrivals 147/128. -/
theorem cell9_arrivals :
    iter 147 2284187410 = 1 ∧ iter 128 20557686689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2284187410 ↔ P 20557686689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2284187410 ≠ iter k 20557686689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3872: u = 163 + 3872*2048 = 7930019, B = 4567691026, arrivals 118/251. -/
theorem cell10_arrivals :
    iter 118 4567691026 = 1 ∧ iter 251 41109219233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4567691026 ↔ P 41109219233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4567691026 ≠ iter k 41109219233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3872: u = 1187 + 3872*4096 = 15860899, B = 9135877906, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 9135877906 = 1 ∧ iter 149 82222901153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9135877906 ↔ P 82222901153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 30521738. -/
theorem cell11_meet : iter 32 9135877906 = iter 32 82222901153 := by
  decide +kernel
/-- Cell 12 at j = 3872: u = 7331 + 3872*8192 = 31726755, B = 18274610962, arrivals 188/131. -/
theorem cell12_arrivals :
    iter 188 18274610962 = 1 ∧ iter 131 164471498657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18274610962 ↔ P 164471498657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18274610962 ≠ iter k 164471498657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3872: u = 3235 + 3872*16384 = 63442083, B = 36542639890, arrivals 254/254. -/
theorem cell13_arrivals :
    iter 254 36542639890 = 1 ∧ iter 254 328883759009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36542639890 ↔ P 328883759009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 85, value 25115933. -/
theorem cell13_meet : iter 85 36542639890 = iter 85 328883759009 := by
  decide +kernel
/-- Cell 14 at j = 3872: u = 11427 + 3872*32768 = 126889123, B = 73088134930, arrivals 141/160. -/
theorem cell14_arrivals :
    iter 141 73088134930 = 1 ∧ iter 160 657793214369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73088134930 ↔ P 657793214369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 73088134930 ≠ iter k 657793214369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3872: u = 27811 + 3872*131072 = 507538595, B = 292342230802, arrivals 257/181. -/
theorem cell16_arrivals :
    iter 257 292342230802 = 1 ∧ iter 181 2631080077217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292342230802 ↔ P 2631080077217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 256, value 2. -/
theorem cell16_meet : iter 256 292342230802 = iter 256 2631080077217 := by
  decide +kernel
/-- Cell 17 at j = 3872: u = 224419 + 3872*262144 = 1015245987, B = 584781688594, arrivals 155/182. -/
theorem cell17_arrivals :
    iter 155 584781688594 = 1 ∧ iter 182 5263035197345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 584781688594 ↔ P 5263035197345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 584781688594 ≠ iter k 5263035197345 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3872: u = 93347 + 3872*524288 = 2030136483, B = 1169358614290, arrivals 145/183. -/
theorem cell18_arrivals :
    iter 145 1169358614290 = 1 ∧ iter 183 10524227528609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1169358614290 ↔ P 10524227528609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1169358614290 = iter 182 10524227528609 := by
  decide +kernel
/-- Cell 28 at j = 3872: u = 409824419 + 3872*452984832 = 1754367093923, B = 1010515446099730, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 1010515446099730 = 1 ∧ iter 188 9094639014897569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1010515446099730 ↔ P 9094639014897569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 83, value 3810875492. -/
theorem cell28_meet : iter 83 1010515446099730 = iter 83 9094639014897569 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3872: [0, 5, 6, 9, 10, 12, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4460626 ≠ iter k 40145633 ∧
    iter k 142739218 ≠ iter k 1284652961 ∧
    iter k 285531922 ≠ iter k 2569787297 ∧
    iter k 2284187410 ≠ iter k 20557686689 ∧
    iter k 4567691026 ≠ iter k 41109219233 ∧
    iter k 18274610962 ≠ iter k 164471498657 ∧
    iter k 73088134930 ≠ iter k 657793214369 ∧
    iter k 584781688594 ≠ iter k 5263035197345 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3872
