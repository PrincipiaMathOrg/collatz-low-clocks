set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 494.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 494, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 494 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 494.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ494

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










/-- Cell 0 at j = 494: u = 0 + 494*2 = 988, B = 569170, arrivals 86/97. -/
theorem cell0_arrivals :
    iter 86 569170 = 1 ∧ iter 97 5122529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 569170 ↔ P 5122529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 569170 ≠ iter k 5122529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 494: u = 1 + 494*4 = 1977, B = 1138834, arrivals 117/125. -/
theorem cell1_arrivals :
    iter 117 1138834 = 1 ∧ iter 125 10249505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1138834 ↔ P 10249505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 124, value 2. -/
theorem cell1_meet : iter 124 1138834 = iter 124 10249505 := by
  decide +kernel
/-- Cell 2 at j = 494: u = 7 + 494*8 = 3959, B = 2280466, arrivals 145/91. -/
theorem cell2_arrivals :
    iter 145 2280466 = 1 ∧ iter 91 20524193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2280466 ↔ P 20524193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 144, value 2. -/
theorem cell2_meet : iter 144 2280466 = iter 144 20524193 := by
  decide +kernel
/-- Cell 3 at j = 494: u = 11 + 494*16 = 7915, B = 4559122, arrivals 127/127. -/
theorem cell3_arrivals :
    iter 127 4559122 = 1 ∧ iter 127 41032097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4559122 ↔ P 41032097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 117, value 11. -/
theorem cell3_meet : iter 117 4559122 = iter 117 41032097 := by
  decide +kernel
/-- Cell 4 at j = 494: u = 19 + 494*32 = 15827, B = 9116434, arrivals 120/120. -/
theorem cell4_arrivals :
    iter 120 9116434 = 1 ∧ iter 120 82047905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9116434 ↔ P 82047905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 54146. -/
theorem cell4_meet : iter 28 9116434 = iter 28 82047905 := by
  decide +kernel
/-- Cell 5 at j = 494: u = 3 + 494*64 = 31619, B = 18212626, arrivals 159/159. -/
theorem cell5_arrivals :
    iter 159 18212626 = 1 ∧ iter 159 163913633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18212626 ↔ P 163913633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 1947071. -/
theorem cell5_meet : iter 27 18212626 = iter 27 163913633 := by
  decide +kernel
/-- Cell 6 at j = 494: u = 99 + 494*128 = 63331, B = 36478738, arrivals 111/130. -/
theorem cell6_arrivals :
    iter 111 36478738 = 1 ∧ iter 130 328308641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36478738 ↔ P 328308641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 36478738 ≠ iter k 328308641 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 494: u = 35 + 494*256 = 126499, B = 72863506, arrivals 161/77. -/
theorem cell7_arrivals :
    iter 161 72863506 = 1 ∧ iter 77 655771553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72863506 ↔ P 655771553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 160, value 2. -/
theorem cell7_meet : iter 160 72863506 = iter 160 655771553 := by
  decide +kernel
/-- Cell 8 at j = 494: u = 419 + 494*512 = 253347, B = 145927954, arrivals 113/113. -/
theorem cell8_arrivals :
    iter 113 145927954 = 1 ∧ iter 113 1313351585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145927954 ↔ P 1313351585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 16435433. -/
theorem cell8_meet : iter 19 145927954 = iter 19 1313351585 := by
  decide +kernel
/-- Cell 9 at j = 494: u = 675 + 494*1024 = 506531, B = 291761938, arrivals 133/133. -/
theorem cell9_arrivals :
    iter 133 291761938 = 1 ∧ iter 133 2625857441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291761938 ↔ P 2625857441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 5198600. -/
theorem cell9_meet : iter 28 291761938 = iter 28 2625857441 := by
  decide +kernel
/-- Cell 10 at j = 494: u = 163 + 494*2048 = 1011875, B = 582840082, arrivals 96/164. -/
theorem cell10_arrivals :
    iter 96 582840082 = 1 ∧ iter 164 5245560737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582840082 ↔ P 5245560737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 582840082 = iter 163 5245560737 := by
  decide +kernel
/-- Cell 11 at j = 494: u = 1187 + 494*4096 = 2024611, B = 1166176018, arrivals 238/97. -/
theorem cell11_arrivals :
    iter 238 1166176018 = 1 ∧ iter 97 10495584161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1166176018 ↔ P 10495584161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1166176018 ≠ iter k 10495584161 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 494: u = 7331 + 494*8192 = 4054179, B = 2335207186, arrivals 155/174. -/
theorem cell12_arrivals :
    iter 155 2335207186 = 1 ∧ iter 174 21016864673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2335207186 ↔ P 21016864673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2335207186 ≠ iter k 21016864673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 494: u = 3235 + 494*16384 = 8096931, B = 4663832338, arrivals 167/140. -/
theorem cell13_arrivals :
    iter 167 4663832338 = 1 ∧ iter 140 41974491041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4663832338 ↔ P 41974491041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4663832338 ≠ iter k 41974491041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 494: u = 11427 + 494*32768 = 16198819, B = 9330519826, arrivals 68/168. -/
theorem cell14_arrivals :
    iter 68 9330519826 = 1 ∧ iter 168 83974678433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9330519826 ↔ P 83974678433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 167, value 2. -/
theorem cell14_meet : iter 167 9330519826 = iter 167 83974678433 := by
  decide +kernel
/-- Cell 16 at j = 494: u = 27811 + 494*131072 = 64777379, B = 37311770386, arrivals 143/151. -/
theorem cell16_arrivals :
    iter 143 37311770386 = 1 ∧ iter 151 335805933473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37311770386 ↔ P 335805933473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 150, value 2. -/
theorem cell16_meet : iter 150 37311770386 = iter 150 335805933473 := by
  decide +kernel
/-- Cell 17 at j = 494: u = 224419 + 494*262144 = 129723555, B = 74720767762, arrivals 160/244. -/
theorem cell17_arrivals :
    iter 160 74720767762 = 1 ∧ iter 244 672486909857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74720767762 ↔ P 672486909857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 243, value 2. -/
theorem cell17_meet : iter 243 74720767762 = iter 243 672486909857 := by
  decide +kernel
/-- Cell 18 at j = 494: u = 93347 + 494*524288 = 259091619, B = 149236772626, arrivals 145/145. -/
theorem cell18_arrivals :
    iter 145 149236772626 = 1 ∧ iter 145 1343130953633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149236772626 ↔ P 1343130953633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 50, value 12478574. -/
theorem cell18_meet : iter 50 149236772626 = iter 50 1343130953633 := by
  decide +kernel
/-- Cell 28 at j = 494: u = 409824419 + 494*452984832 = 224184331427, B = 129130174902034, arrivals 161/161. -/
theorem cell28_arrivals :
    iter 161 129130174902034 = 1 ∧ iter 161 1162171574118305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129130174902034 ↔ P 1162171574118305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 139, value 1910. -/
theorem cell28_meet : iter 139 129130174902034 = iter 139 1162171574118305 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 494: [0, 6, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 569170 ≠ iter k 5122529 ∧
    iter k 36478738 ≠ iter k 328308641 ∧
    iter k 1166176018 ≠ iter k 10495584161 ∧
    iter k 2335207186 ≠ iter k 21016864673 ∧
    iter k 4663832338 ≠ iter k 41974491041 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ494
