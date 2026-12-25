set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1759.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1759, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1759 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1759.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1759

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










/-- Cell 0 at j = 1759: u = 0 + 1759*2 = 3518, B = 2026450, arrivals 167/94. -/
theorem cell0_arrivals :
    iter 167 2026450 = 1 ∧ iter 94 18238049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2026450 ↔ P 18238049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2026450 ≠ iter k 18238049 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1759: u = 1 + 1759*4 = 7037, B = 4053394, arrivals 60/111. -/
theorem cell1_arrivals :
    iter 60 4053394 = 1 ∧ iter 111 36480545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4053394 ↔ P 36480545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4053394 ≠ iter k 36480545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1759: u = 7 + 1759*8 = 14079, B = 8109586, arrivals 150/150. -/
theorem cell2_arrivals :
    iter 150 8109586 = 1 ∧ iter 150 72986273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8109586 ↔ P 72986273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 650234. -/
theorem cell2_meet : iter 29 8109586 = iter 29 72986273 := by
  decide +kernel
/-- Cell 3 at j = 1759: u = 11 + 1759*16 = 28155, B = 16217362, arrivals 151/151. -/
theorem cell3_arrivals :
    iter 151 16217362 = 1 ∧ iter 151 145956257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16217362 ↔ P 145956257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 85, value 47. -/
theorem cell3_meet : iter 85 16217362 = iter 85 145956257 := by
  decide +kernel
/-- Cell 4 at j = 1759: u = 19 + 1759*32 = 56307, B = 32432914, arrivals 98/98. -/
theorem cell4_arrivals :
    iter 98 32432914 = 1 ∧ iter 98 291896225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32432914 ↔ P 291896225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 185348. -/
theorem cell4_meet : iter 55 32432914 = iter 55 291896225 := by
  decide +kernel
/-- Cell 5 at j = 1759: u = 3 + 1759*64 = 112579, B = 64845586, arrivals 99/99. -/
theorem cell5_arrivals :
    iter 99 64845586 = 1 ∧ iter 99 583610273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64845586 ↔ P 583610273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 15598109. -/
theorem cell5_meet : iter 29 64845586 = iter 29 583610273 := by
  decide +kernel
/-- Cell 6 at j = 1759: u = 99 + 1759*128 = 225251, B = 129744658, arrivals 181/135. -/
theorem cell6_arrivals :
    iter 181 129744658 = 1 ∧ iter 135 1167701921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129744658 ↔ P 1167701921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 129744658 = iter 180 1167701921 := by
  decide +kernel
/-- Cell 7 at j = 1759: u = 35 + 1759*256 = 450339, B = 259395346, arrivals 155/155. -/
theorem cell7_arrivals :
    iter 155 259395346 = 1 ∧ iter 155 2334558113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259395346 ↔ P 2334558113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 58429856. -/
theorem cell7_meet : iter 18 259395346 = iter 18 2334558113 := by
  decide +kernel
/-- Cell 8 at j = 1759: u = 419 + 1759*512 = 901027, B = 518991634, arrivals 99/156. -/
theorem cell8_arrivals :
    iter 99 518991634 = 1 ∧ iter 156 4670924705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518991634 ↔ P 4670924705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 518991634 ≠ iter k 4670924705 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1759: u = 675 + 1759*1024 = 1801891, B = 1037889298, arrivals 168/168. -/
theorem cell9_arrivals :
    iter 168 1037889298 = 1 ∧ iter 168 9341003681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1037889298 ↔ P 9341003681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 12328706. -/
theorem cell9_meet : iter 27 1037889298 = iter 27 9341003681 := by
  decide +kernel
/-- Cell 10 at j = 1759: u = 163 + 1759*2048 = 3602595, B = 2075094802, arrivals 177/139. -/
theorem cell10_arrivals :
    iter 177 2075094802 = 1 ∧ iter 139 18675853217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2075094802 ↔ P 18675853217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 2075094802 = iter 176 18675853217 := by
  decide +kernel
/-- Cell 11 at j = 1759: u = 1187 + 1759*4096 = 7206051, B = 4150685458, arrivals 186/178. -/
theorem cell11_arrivals :
    iter 186 4150685458 = 1 ∧ iter 178 37356169121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4150685458 ↔ P 37356169121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 4150685458 = iter 185 37356169121 := by
  decide +kernel
/-- Cell 12 at j = 1759: u = 7331 + 1759*8192 = 14417059, B = 8304226066, arrivals 155/244. -/
theorem cell12_arrivals :
    iter 155 8304226066 = 1 ∧ iter 244 74738034593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8304226066 ↔ P 74738034593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8304226066 ≠ iter k 74738034593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1759: u = 3235 + 1759*16384 = 28822691, B = 16601870098, arrivals 123/123. -/
theorem cell13_arrivals :
    iter 123 16601870098 = 1 ∧ iter 123 149416830881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16601870098 ↔ P 149416830881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 86, value 70436. -/
theorem cell13_meet : iter 86 16601870098 = iter 86 149416830881 := by
  decide +kernel
/-- Cell 14 at j = 1759: u = 11427 + 1759*32768 = 57650339, B = 33206595346, arrivals 157/265. -/
theorem cell14_arrivals :
    iter 157 33206595346 = 1 ∧ iter 265 298859358113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33206595346 ↔ P 298859358113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 264, value 2. -/
theorem cell14_meet : iter 264 33206595346 = iter 264 298859358113 := by
  decide +kernel
/-- Cell 16 at j = 1759: u = 27811 + 1759*131072 = 230583459, B = 132816072466, arrivals 175/175. -/
theorem cell16_arrivals :
    iter 175 132816072466 = 1 ∧ iter 175 1195344652193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132816072466 ↔ P 1195344652193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 247070. -/
theorem cell16_meet : iter 65 132816072466 = iter 65 1195344652193 := by
  decide +kernel
/-- Cell 17 at j = 1759: u = 224419 + 1759*262144 = 461335715, B = 265729371922, arrivals 176/165. -/
theorem cell17_arrivals :
    iter 176 265729371922 = 1 ∧ iter 165 2391564347297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265729371922 ↔ P 2391564347297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 265729371922 ≠ iter k 2391564347297 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1759: u = 93347 + 1759*524288 = 922315939, B = 531253980946, arrivals 185/223. -/
theorem cell18_arrivals :
    iter 185 531253980946 = 1 ∧ iter 223 4781285828513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531253980946 ↔ P 4781285828513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 531253980946 = iter 222 4781285828513 := by
  decide +kernel
/-- Cell 28 at j = 1759: u = 409824419 + 1759*452984832 = 797210143907, B = 459193042890514, arrivals 255/198. -/
theorem cell28_arrivals :
    iter 255 459193042890514 = 1 ∧ iter 198 4132737386014625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459193042890514 ↔ P 4132737386014625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 459193042890514 ≠ iter k 4132737386014625 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1759: [0, 1, 8, 12, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2026450 ≠ iter k 18238049 ∧
    iter k 4053394 ≠ iter k 36480545 ∧
    iter k 518991634 ≠ iter k 4670924705 ∧
    iter k 8304226066 ≠ iter k 74738034593 ∧
    iter k 265729371922 ≠ iter k 2391564347297 ∧
    iter k 459193042890514 ≠ iter k 4132737386014625 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell8_never_meet k, cell12_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1759
