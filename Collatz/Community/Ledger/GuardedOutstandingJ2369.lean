set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2369.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2369, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2369 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2369.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2369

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










/-- Cell 0 at j = 2369: u = 0 + 2369*2 = 4738, B = 2729170, arrivals 131/74. -/
theorem cell0_arrivals :
    iter 131 2729170 = 1 ∧ iter 74 24562529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2729170 ↔ P 24562529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2729170 ≠ iter k 24562529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2369: u = 1 + 2369*4 = 9477, B = 5458834, arrivals 105/78. -/
theorem cell1_arrivals :
    iter 105 5458834 = 1 ∧ iter 78 49129505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5458834 ↔ P 49129505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5458834 ≠ iter k 49129505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2369: u = 7 + 2369*8 = 18959, B = 10920466, arrivals 76/152. -/
theorem cell2_arrivals :
    iter 76 10920466 = 1 ∧ iter 152 98284193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10920466 ↔ P 98284193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 10920466 = iter 151 98284193 := by
  decide +kernel
/-- Cell 3 at j = 2369: u = 11 + 2369*16 = 37915, B = 21839122, arrivals 153/153. -/
theorem cell3_arrivals :
    iter 153 21839122 = 1 ∧ iter 153 196552097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21839122 ↔ P 196552097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 87, value 47. -/
theorem cell3_meet : iter 87 21839122 = iter 87 196552097 := by
  decide +kernel
/-- Cell 4 at j = 2369: u = 19 + 2369*32 = 75827, B = 43676434, arrivals 200/116. -/
theorem cell4_arrivals :
    iter 200 43676434 = 1 ∧ iter 116 393087905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43676434 ↔ P 393087905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 199, value 2. -/
theorem cell4_meet : iter 199 43676434 = iter 199 393087905 := by
  decide +kernel
/-- Cell 5 at j = 2369: u = 3 + 2369*64 = 151619, B = 87332626, arrivals 82/82. -/
theorem cell5_arrivals :
    iter 82 87332626 = 1 ∧ iter 82 785993633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87332626 ↔ P 785993633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 9336530. -/
theorem cell5_meet : iter 27 87332626 = iter 27 785993633 := by
  decide +kernel
/-- Cell 6 at j = 2369: u = 99 + 2369*128 = 303331, B = 174718738, arrivals 83/232. -/
theorem cell6_arrivals :
    iter 83 174718738 = 1 ∧ iter 232 1572468641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174718738 ↔ P 1572468641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 174718738 ≠ iter k 1572468641 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2369: u = 35 + 2369*256 = 606499, B = 349343506, arrivals 195/195. -/
theorem cell7_arrivals :
    iter 195 349343506 = 1 ∧ iter 195 3144091553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349343506 ↔ P 3144091553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 52460696. -/
theorem cell7_meet : iter 17 349343506 = iter 17 3144091553 := by
  decide +kernel
/-- Cell 8 at j = 2369: u = 419 + 2369*512 = 1213347, B = 698887954, arrivals 134/134. -/
theorem cell8_arrivals :
    iter 134 698887954 = 1 ∧ iter 134 6289991585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698887954 ↔ P 6289991585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 132829328. -/
theorem cell8_meet : iter 23 698887954 = iter 23 6289991585 := by
  decide +kernel
/-- Cell 9 at j = 2369: u = 675 + 2369*1024 = 2426531, B = 1397681938, arrivals 186/186. -/
theorem cell9_arrivals :
    iter 186 1397681938 = 1 ∧ iter 186 12579137441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1397681938 ↔ P 12579137441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 448268843. -/
theorem cell9_meet : iter 27 1397681938 = iter 27 12579137441 := by
  decide +kernel
/-- Cell 10 at j = 2369: u = 163 + 2369*2048 = 4851875, B = 2794680082, arrivals 87/168. -/
theorem cell10_arrivals :
    iter 87 2794680082 = 1 ∧ iter 168 25152120737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2794680082 ↔ P 25152120737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2794680082 ≠ iter k 25152120737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2369: u = 1187 + 2369*4096 = 9704611, B = 5589856018, arrivals 123/169. -/
theorem cell11_arrivals :
    iter 123 5589856018 = 1 ∧ iter 169 50308704161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5589856018 ↔ P 50308704161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 168, value 2. -/
theorem cell11_meet : iter 168 5589856018 = iter 168 50308704161 := by
  decide +kernel
/-- Cell 12 at j = 2369: u = 7331 + 2369*8192 = 19414179, B = 11182567186, arrivals 86/208. -/
theorem cell12_arrivals :
    iter 86 11182567186 = 1 ∧ iter 208 100643104673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11182567186 ↔ P 100643104673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 207, value 2. -/
theorem cell12_meet : iter 207 11182567186 = iter 207 100643104673 := by
  decide +kernel
/-- Cell 13 at j = 2369: u = 3235 + 2369*16384 = 38816931, B = 22358552338, arrivals 171/171. -/
theorem cell13_arrivals :
    iter 171 22358552338 = 1 ∧ iter 171 201226971041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22358552338 ↔ P 201226971041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 7985675. -/
theorem cell13_meet : iter 59 22358552338 = iter 59 201226971041 := by
  decide +kernel
/-- Cell 14 at j = 2369: u = 11427 + 2369*32768 = 77638819, B = 44719959826, arrivals 202/229. -/
theorem cell14_arrivals :
    iter 202 44719959826 = 1 ∧ iter 229 402479638433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44719959826 ↔ P 402479638433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44719959826 ≠ iter k 402479638433 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2369: u = 27811 + 2369*131072 = 310537379, B = 178869530386, arrivals 142/174. -/
theorem cell16_arrivals :
    iter 142 178869530386 = 1 ∧ iter 174 1609825773473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178869530386 ↔ P 1609825773473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 178869530386 = iter 173 1609825773473 := by
  decide +kernel
/-- Cell 17 at j = 2369: u = 224419 + 2369*262144 = 621243555, B = 357836287762, arrivals 175/175. -/
theorem cell17_arrivals :
    iter 175 357836287762 = 1 ∧ iter 175 3220526589857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357836287762 ↔ P 3220526589857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 138, value 7715. -/
theorem cell17_meet : iter 138 357836287762 = iter 138 3220526589857 := by
  decide +kernel
/-- Cell 18 at j = 2369: u = 93347 + 2369*524288 = 1242131619, B = 715467812626, arrivals 144/168. -/
theorem cell18_arrivals :
    iter 144 715467812626 = 1 ∧ iter 168 6439210313633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715467812626 ↔ P 6439210313633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 167, value 2. -/
theorem cell18_meet : iter 167 715467812626 = iter 167 6439210313633 := by
  decide +kernel
/-- Cell 28 at j = 2369: u = 409824419 + 2369*452984832 = 1073530891427, B = 618353793462034, arrivals 200/249. -/
theorem cell28_arrivals :
    iter 200 618353793462034 = 1 ∧ iter 249 5565184141158305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 618353793462034 ↔ P 5565184141158305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 618353793462034 ≠ iter k 5565184141158305 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2369: [0, 1, 6, 10, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2729170 ≠ iter k 24562529 ∧
    iter k 5458834 ≠ iter k 49129505 ∧
    iter k 174718738 ≠ iter k 1572468641 ∧
    iter k 2794680082 ≠ iter k 25152120737 ∧
    iter k 44719959826 ≠ iter k 402479638433 ∧
    iter k 618353793462034 ≠ iter k 5565184141158305 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2369
