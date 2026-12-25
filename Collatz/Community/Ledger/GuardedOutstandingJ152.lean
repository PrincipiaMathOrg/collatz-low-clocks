set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 152.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 152, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 152 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 152.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ152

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










/-- Cell 0 at j = 152: u = 0 + 152*2 = 304, B = 175186, arrivals 154/84. -/
theorem cell0_arrivals :
    iter 154 175186 = 1 ∧ iter 84 1576673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175186 ↔ P 1576673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 153, value 2. -/
theorem cell0_meet : iter 153 175186 = iter 153 1576673 := by
  decide +kernel
/-- Cell 1 at j = 152: u = 1 + 152*4 = 609, B = 350866, arrivals 128/85. -/
theorem cell1_arrivals :
    iter 128 350866 = 1 ∧ iter 85 3157793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350866 ↔ P 3157793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 350866 ≠ iter k 3157793 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 152: u = 7 + 152*8 = 1223, B = 704530, arrivals 72/110. -/
theorem cell2_arrivals :
    iter 72 704530 = 1 ∧ iter 110 6340769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 704530 ↔ P 6340769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 109, value 2. -/
theorem cell2_meet : iter 109 704530 = iter 109 6340769 := by
  decide +kernel
/-- Cell 3 at j = 152: u = 11 + 152*16 = 2443, B = 1407250, arrivals 103/195. -/
theorem cell3_arrivals :
    iter 103 1407250 = 1 ∧ iter 195 12665249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1407250 ↔ P 12665249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 194, value 2. -/
theorem cell3_meet : iter 194 1407250 = iter 194 12665249 := by
  decide +kernel
/-- Cell 4 at j = 152: u = 19 + 152*32 = 4883, B = 2812690, arrivals 112/112. -/
theorem cell4_arrivals :
    iter 112 2812690 = 1 ∧ iter 112 25314209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2812690 ↔ P 25314209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 158393. -/
theorem cell4_meet : iter 20 2812690 = iter 20 25314209 := by
  decide +kernel
/-- Cell 5 at j = 152: u = 3 + 152*64 = 9731, B = 5605138, arrivals 67/105. -/
theorem cell5_arrivals :
    iter 67 5605138 = 1 ∧ iter 105 50446241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5605138 ↔ P 50446241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 104, value 2. -/
theorem cell5_meet : iter 104 5605138 = iter 104 50446241 := by
  decide +kernel
/-- Cell 6 at j = 152: u = 99 + 152*128 = 19555, B = 11263762, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 11263762 = 1 ∧ iter 90 101373857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11263762 ↔ P 101373857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 28, value 602093. -/
theorem cell6_meet : iter 28 11263762 = iter 28 101373857 := by
  decide +kernel
/-- Cell 7 at j = 152: u = 35 + 152*256 = 38947, B = 22433554, arrivals 161/161. -/
theorem cell7_arrivals :
    iter 161 22433554 = 1 ∧ iter 161 201901985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22433554 ↔ P 201901985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 2245889. -/
theorem cell7_meet : iter 16 22433554 = iter 16 201901985 := by
  decide +kernel
/-- Cell 8 at j = 152: u = 419 + 152*512 = 78243, B = 45068050, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 45068050 = 1 ∧ iter 108 405612449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45068050 ↔ P 405612449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 3383921. -/
theorem cell8_meet : iter 18 45068050 = iter 18 405612449 := by
  decide +kernel
/-- Cell 9 at j = 152: u = 675 + 152*1024 = 156323, B = 90042130, arrivals 147/147. -/
theorem cell9_arrivals :
    iter 147 90042130 = 1 ∧ iter 147 810379169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90042130 ↔ P 810379169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 10829477. -/
theorem cell9_meet : iter 30 90042130 = iter 30 810379169 := by
  decide +kernel
/-- Cell 10 at j = 152: u = 163 + 152*2048 = 311459, B = 179400466, arrivals 94/126. -/
theorem cell10_arrivals :
    iter 94 179400466 = 1 ∧ iter 126 1614604193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 179400466 ↔ P 1614604193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 125, value 2. -/
theorem cell10_meet : iter 125 179400466 = iter 125 1614604193 := by
  decide +kernel
/-- Cell 11 at j = 152: u = 1187 + 152*4096 = 623779, B = 359296786, arrivals 111/138. -/
theorem cell11_arrivals :
    iter 111 359296786 = 1 ∧ iter 138 3233671073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 359296786 ↔ P 3233671073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 359296786 ≠ iter k 3233671073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 152: u = 7331 + 152*8192 = 1252515, B = 721448722, arrivals 66/250. -/
theorem cell12_arrivals :
    iter 66 721448722 = 1 ∧ iter 250 6493038497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 721448722 ↔ P 6493038497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 249, value 2. -/
theorem cell12_meet : iter 249 721448722 = iter 249 6493038497 := by
  decide +kernel
/-- Cell 13 at j = 152: u = 3235 + 152*16384 = 2493603, B = 1436315410, arrivals 129/148. -/
theorem cell13_arrivals :
    iter 129 1436315410 = 1 ∧ iter 148 12926838689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1436315410 ↔ P 12926838689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 1436315410 ≠ iter k 12926838689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 152: u = 11427 + 152*32768 = 4992163, B = 2875485970, arrivals 114/168. -/
theorem cell14_arrivals :
    iter 114 2875485970 = 1 ∧ iter 168 25879373729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2875485970 ↔ P 25879373729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 2875485970 = iter 167 25879373729 := by
  decide +kernel
/-- Cell 16 at j = 152: u = 27811 + 152*131072 = 19950755, B = 11491634962, arrivals 162/151. -/
theorem cell16_arrivals :
    iter 162 11491634962 = 1 ∧ iter 151 103424714657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11491634962 ↔ P 103424714657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 11491634962 ≠ iter k 103424714657 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 152: u = 224419 + 152*262144 = 40070307, B = 23080496914, arrivals 133/190. -/
theorem cell17_arrivals :
    iter 133 23080496914 = 1 ∧ iter 190 207724472225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23080496914 ↔ P 207724472225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 23080496914 ≠ iter k 207724472225 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 152: u = 93347 + 152*524288 = 79785123, B = 45956230930, arrivals 107/145. -/
theorem cell18_arrivals :
    iter 107 45956230930 = 1 ∧ iter 145 413606078369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45956230930 ↔ P 413606078369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 144, value 2. -/
theorem cell18_meet : iter 144 45956230930 = iter 144 413606078369 := by
  decide +kernel
/-- Cell 28 at j = 152: u = 409824419 + 152*452984832 = 69263518883, B = 39895786876690, arrivals 139/204. -/
theorem cell28_arrivals :
    iter 139 39895786876690 = 1 ∧ iter 204 359062081890209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39895786876690 ↔ P 359062081890209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 39895786876690 ≠ iter k 359062081890209 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 152: [1, 11, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 350866 ≠ iter k 3157793 ∧
    iter k 359296786 ≠ iter k 3233671073 ∧
    iter k 1436315410 ≠ iter k 12926838689 ∧
    iter k 11491634962 ≠ iter k 103424714657 ∧
    iter k 23080496914 ≠ iter k 207724472225 ∧
    iter k 39895786876690 ≠ iter k 359062081890209 :=
  ⟨cell1_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ152
