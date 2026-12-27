set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 869.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 869, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 869 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 869.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ869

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










/-- Cell 0 at j = 869: u = 0 + 869*2 = 1738, B = 1001170, arrivals 93/166. -/
theorem cell0_arrivals :
    iter 93 1001170 = 1 ∧ iter 166 9010529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1001170 ↔ P 9010529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1001170 ≠ iter k 9010529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 869: u = 1 + 869*4 = 3477, B = 2002834, arrivals 167/110. -/
theorem cell1_arrivals :
    iter 167 2002834 = 1 ∧ iter 110 18025505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2002834 ↔ P 18025505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2002834 ≠ iter k 18025505 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 869: u = 7 + 869*8 = 6959, B = 4008466, arrivals 168/195. -/
theorem cell2_arrivals :
    iter 168 4008466 = 1 ∧ iter 195 36076193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4008466 ↔ P 36076193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4008466 ≠ iter k 36076193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 869: u = 11 + 869*16 = 13915, B = 8015122, arrivals 66/66. -/
theorem cell3_arrivals :
    iter 66 8015122 = 1 ∧ iter 66 72136097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8015122 ↔ P 72136097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 19, value 902720. -/
theorem cell3_meet : iter 19 8015122 = iter 19 72136097 := by
  decide +kernel
/-- Cell 4 at j = 869: u = 19 + 869*32 = 27827, B = 16028434, arrivals 189/143. -/
theorem cell4_arrivals :
    iter 189 16028434 = 1 ∧ iter 143 144255905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16028434 ↔ P 144255905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 16028434 = iter 188 144255905 := by
  decide +kernel
/-- Cell 5 at j = 869: u = 3 + 869*64 = 55619, B = 32036626, arrivals 133/171. -/
theorem cell5_arrivals :
    iter 133 32036626 = 1 ∧ iter 171 288329633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32036626 ↔ P 288329633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 170, value 2. -/
theorem cell5_meet : iter 170 32036626 = iter 170 288329633 := by
  decide +kernel
/-- Cell 6 at j = 869: u = 99 + 869*128 = 111331, B = 64126738, arrivals 191/69. -/
theorem cell6_arrivals :
    iter 191 64126738 = 1 ∧ iter 69 577140641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64126738 ↔ P 577140641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 190, value 2. -/
theorem cell6_meet : iter 190 64126738 = iter 190 577140641 := by
  decide +kernel
/-- Cell 7 at j = 869: u = 35 + 869*256 = 222499, B = 128159506, arrivals 173/173. -/
theorem cell7_arrivals :
    iter 173 128159506 = 1 ∧ iter 173 1153435553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128159506 ↔ P 1153435553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 26, value 3044720. -/
theorem cell7_meet : iter 26 128159506 = iter 26 1153435553 := by
  decide +kernel
/-- Cell 8 at j = 869: u = 419 + 869*512 = 445347, B = 256519954, arrivals 155/185. -/
theorem cell8_arrivals :
    iter 155 256519954 = 1 ∧ iter 185 2308679585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256519954 ↔ P 2308679585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 184, value 2. -/
theorem cell8_meet : iter 184 256519954 = iter 184 2308679585 := by
  decide +kernel
/-- Cell 9 at j = 869: u = 675 + 869*1024 = 890531, B = 512945938, arrivals 175/175. -/
theorem cell9_arrivals :
    iter 175 512945938 = 1 ∧ iter 175 4616513441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 512945938 ↔ P 4616513441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 18279290. -/
theorem cell9_meet : iter 27 512945938 = iter 27 4616513441 := by
  decide +kernel
/-- Cell 10 at j = 869: u = 163 + 869*2048 = 1779875, B = 1025208082, arrivals 214/214. -/
theorem cell10_arrivals :
    iter 214 1025208082 = 1 ∧ iter 214 9226872737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1025208082 ↔ P 9226872737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 80, value 92792. -/
theorem cell10_meet : iter 80 1025208082 = iter 80 9226872737 := by
  decide +kernel
/-- Cell 11 at j = 869: u = 1187 + 869*4096 = 3560611, B = 2050912018, arrivals 77/77. -/
theorem cell11_arrivals :
    iter 77 2050912018 = 1 ∧ iter 77 18458208161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2050912018 ↔ P 18458208161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 10277732. -/
theorem cell11_meet : iter 33 2050912018 = iter 33 18458208161 := by
  decide +kernel
/-- Cell 12 at j = 869: u = 7331 + 869*8192 = 7126179, B = 4104679186, arrivals 186/197. -/
theorem cell12_arrivals :
    iter 186 4104679186 = 1 ∧ iter 197 36942112673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4104679186 ↔ P 36942112673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4104679186 ≠ iter k 36942112673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 869: u = 3235 + 869*16384 = 14240931, B = 8202776338, arrivals 79/160. -/
theorem cell13_arrivals :
    iter 79 8202776338 = 1 ∧ iter 160 73824987041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8202776338 ↔ P 73824987041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8202776338 ≠ iter k 73824987041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 869: u = 11427 + 869*32768 = 28486819, B = 16408407826, arrivals 142/142. -/
theorem cell14_arrivals :
    iter 142 16408407826 = 1 ∧ iter 142 147675670433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16408407826 ↔ P 147675670433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 1248828941. -/
theorem cell14_meet : iter 37 16408407826 = iter 37 147675670433 := by
  decide +kernel
/-- Cell 16 at j = 869: u = 27811 + 869*131072 = 113929379, B = 65623322386, arrivals 144/147. -/
theorem cell16_arrivals :
    iter 144 65623322386 = 1 ∧ iter 147 590609901473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65623322386 ↔ P 590609901473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 65623322386 ≠ iter k 590609901473 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 869: u = 224419 + 869*262144 = 228027555, B = 131343871762, arrivals 94/164. -/
theorem cell17_arrivals :
    iter 94 131343871762 = 1 ∧ iter 164 1182094845857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131343871762 ↔ P 1182094845857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 131343871762 = iter 163 1182094845857 := by
  decide +kernel
/-- Cell 18 at j = 869: u = 93347 + 869*524288 = 455699619, B = 262482980626, arrivals 222/192. -/
theorem cell18_arrivals :
    iter 222 262482980626 = 1 ∧ iter 192 2362346825633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262482980626 ↔ P 2362346825633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 221, value 2. -/
theorem cell18_meet : iter 221 262482980626 = iter 221 2362346825633 := by
  decide +kernel
/-- Cell 28 at j = 869: u = 409824419 + 869*452984832 = 394053643427, B = 226974898614034, arrivals 200/216. -/
theorem cell28_arrivals :
    iter 200 226974898614034 = 1 ∧ iter 216 2042774087526305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226974898614034 ↔ P 2042774087526305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 226974898614034 = iter 215 2042774087526305 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 869: [0, 1, 2, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1001170 ≠ iter k 9010529 ∧
    iter k 2002834 ≠ iter k 18025505 ∧
    iter k 4008466 ≠ iter k 36076193 ∧
    iter k 4104679186 ≠ iter k 36942112673 ∧
    iter k 8202776338 ≠ iter k 73824987041 ∧
    iter k 65623322386 ≠ iter k 590609901473 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ869
