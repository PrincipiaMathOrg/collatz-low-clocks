set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1917.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1917, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1917 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1917.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1917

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










/-- Cell 0 at j = 1917: u = 0 + 1917*2 = 3834, B = 2208466, arrivals 64/202. -/
theorem cell0_arrivals :
    iter 64 2208466 = 1 ∧ iter 202 19876193 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2208466 ↔ P 19876193 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 201, value 2. -/
theorem cell0_meet : iter 201 2208466 = iter 201 19876193 := by
  decide +kernel
/-- Cell 1 at j = 1917: u = 1 + 1917*4 = 7669, B = 4417426, arrivals 127/184. -/
theorem cell1_arrivals :
    iter 127 4417426 = 1 ∧ iter 184 39756833 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4417426 ↔ P 39756833 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4417426 ≠ iter k 39756833 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1917: u = 7 + 1917*8 = 15343, B = 8837650, arrivals 120/120. -/
theorem cell2_arrivals :
    iter 120 8837650 = 1 ∧ iter 120 79538849 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8837650 ↔ P 79538849 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 448418. -/
theorem cell2_meet : iter 36 8837650 = iter 36 79538849 := by
  decide +kernel
/-- Cell 3 at j = 1917: u = 11 + 1917*16 = 30683, B = 17673490, arrivals 121/121. -/
theorem cell3_arrivals :
    iter 121 17673490 = 1 ∧ iter 121 159061409 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17673490 ↔ P 159061409 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 44, value 31529. -/
theorem cell3_meet : iter 44 17673490 = iter 44 159061409 := by
  decide +kernel
/-- Cell 4 at j = 1917: u = 19 + 1917*32 = 61363, B = 35345170, arrivals 141/130. -/
theorem cell4_arrivals :
    iter 141 35345170 = 1 ∧ iter 130 318106529 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35345170 ↔ P 318106529 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35345170 ≠ iter k 318106529 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1917: u = 3 + 1917*64 = 122691, B = 70670098, arrivals 104/104. -/
theorem cell5_arrivals :
    iter 104 70670098 = 1 ∧ iter 104 636030881 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70670098 ↔ P 636030881 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 53, value 538472. -/
theorem cell5_meet : iter 53 70670098 = iter 53 636030881 := by
  decide +kernel
/-- Cell 6 at j = 1917: u = 99 + 1917*128 = 245475, B = 141393682, arrivals 189/189. -/
theorem cell6_arrivals :
    iter 189 141393682 = 1 ∧ iter 189 1272543137 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141393682 ↔ P 1272543137 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 20154764. -/
theorem cell6_meet : iter 25 141393682 = iter 25 1272543137 := by
  decide +kernel
/-- Cell 7 at j = 1917: u = 35 + 1917*256 = 490787, B = 282693394, arrivals 144/144. -/
theorem cell7_arrivals :
    iter 144 282693394 = 1 ∧ iter 144 2544240545 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282693394 ↔ P 2544240545 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 1679006. -/
theorem cell7_meet : iter 28 282693394 = iter 28 2544240545 := by
  decide +kernel
/-- Cell 8 at j = 1917: u = 419 + 1917*512 = 981923, B = 565587730, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 565587730 = 1 ∧ iter 126 5090289569 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565587730 ↔ P 5090289569 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 4251494. -/
theorem cell8_meet : iter 34 565587730 = iter 34 5090289569 := by
  decide +kernel
/-- Cell 9 at j = 1917: u = 675 + 1917*1024 = 1963683, B = 1131081490, arrivals 173/173. -/
theorem cell9_arrivals :
    iter 173 1131081490 = 1 ∧ iter 173 10179733409 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131081490 ↔ P 10179733409 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 11336375. -/
theorem cell9_meet : iter 32 1131081490 = iter 32 10179733409 := by
  decide +kernel
/-- Cell 10 at j = 1917: u = 163 + 1917*2048 = 3926179, B = 2261479186, arrivals 155/155. -/
theorem cell10_arrivals :
    iter 155 2261479186 = 1 ∧ iter 155 20353312673 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2261479186 ↔ P 20353312673 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 46, value 27229790. -/
theorem cell10_meet : iter 46 2261479186 = iter 46 20353312673 := by
  decide +kernel
/-- Cell 11 at j = 1917: u = 1187 + 1917*4096 = 7853219, B = 4523454226, arrivals 175/175. -/
theorem cell11_arrivals :
    iter 175 4523454226 = 1 ∧ iter 175 40711088033 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4523454226 ↔ P 40711088033 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 30, value 181347014. -/
theorem cell11_meet : iter 30 4523454226 = iter 30 40711088033 := by
  decide +kernel
/-- Cell 12 at j = 1917: u = 7331 + 1917*8192 = 15711395, B = 9049763602, arrivals 130/206. -/
theorem cell12_arrivals :
    iter 130 9049763602 = 1 ∧ iter 206 81447872417 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9049763602 ↔ P 81447872417 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 205, value 2. -/
theorem cell12_meet : iter 205 9049763602 = iter 205 81447872417 := by
  decide +kernel
/-- Cell 13 at j = 1917: u = 3235 + 1917*16384 = 31411363, B = 18092945170, arrivals 169/112. -/
theorem cell13_arrivals :
    iter 169 18092945170 = 1 ∧ iter 112 162836506529 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18092945170 ↔ P 162836506529 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18092945170 ≠ iter k 162836506529 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1917: u = 11427 + 1917*32768 = 62827683, B = 36188745490, arrivals 132/208. -/
theorem cell14_arrivals :
    iter 132 36188745490 = 1 ∧ iter 208 325698709409 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36188745490 ↔ P 325698709409 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 207, value 2. -/
theorem cell14_meet : iter 207 36188745490 = iter 207 325698709409 := by
  decide +kernel
/-- Cell 16 at j = 1917: u = 27811 + 1917*131072 = 251292835, B = 144744673042, arrivals 142/210. -/
theorem cell16_arrivals :
    iter 142 144744673042 = 1 ∧ iter 210 1302702057377 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144744673042 ↔ P 1302702057377 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 209, value 2. -/
theorem cell16_meet : iter 209 144744673042 = iter 209 1302702057377 := by
  decide +kernel
/-- Cell 17 at j = 1917: u = 224419 + 1917*262144 = 502754467, B = 289586573074, arrivals 116/173. -/
theorem cell17_arrivals :
    iter 116 289586573074 = 1 ∧ iter 173 2606279157665 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289586573074 ↔ P 2606279157665 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 289586573074 ≠ iter k 2606279157665 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1917: u = 93347 + 1917*524288 = 1005153443, B = 578968383250, arrivals 285/174. -/
theorem cell18_arrivals :
    iter 285 578968383250 = 1 ∧ iter 174 5210715449249 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578968383250 ↔ P 5210715449249 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 578968383250 ≠ iter k 5210715449249 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1917: u = 409824419 + 1917*452984832 = 868781747363, B = 500418286481170, arrivals 217/271. -/
theorem cell28_arrivals :
    iter 217 500418286481170 = 1 ∧ iter 271 4503764578330529 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 500418286481170 ↔ P 4503764578330529 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 270, value 2. -/
theorem cell28_meet : iter 270 500418286481170 = iter 270 4503764578330529 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1917: [1, 4, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4417426 ≠ iter k 39756833 ∧
    iter k 35345170 ≠ iter k 318106529 ∧
    iter k 18092945170 ≠ iter k 162836506529 ∧
    iter k 289586573074 ≠ iter k 2606279157665 ∧
    iter k 578968383250 ≠ iter k 5210715449249 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1917
