set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2320.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2320, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2320 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2320.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2320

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










/-- Cell 0 at j = 2320: u = 0 + 2320*2 = 4640, B = 2672722, arrivals 66/169. -/
theorem cell0_arrivals :
    iter 66 2672722 = 1 ∧ iter 169 24054497 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2672722 ↔ P 24054497 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2672722 ≠ iter k 24054497 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2320: u = 1 + 2320*4 = 9281, B = 5345938, arrivals 81/97. -/
theorem cell1_arrivals :
    iter 81 5345938 = 1 ∧ iter 97 48113441 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5345938 ↔ P 48113441 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 96, value 2. -/
theorem cell1_meet : iter 96 5345938 = iter 96 48113441 := by
  decide +kernel
/-- Cell 2 at j = 2320: u = 7 + 2320*8 = 18567, B = 10694674, arrivals 98/114. -/
theorem cell2_arrivals :
    iter 98 10694674 = 1 ∧ iter 114 96252065 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10694674 ↔ P 96252065 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 113, value 2. -/
theorem cell2_meet : iter 113 10694674 = iter 113 96252065 := by
  decide +kernel
/-- Cell 3 at j = 2320: u = 11 + 2320*16 = 37131, B = 21387538, arrivals 191/83. -/
theorem cell3_arrivals :
    iter 191 21387538 = 1 ∧ iter 83 192487841 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21387538 ↔ P 192487841 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 190, value 2. -/
theorem cell3_meet : iter 190 21387538 = iter 190 192487841 := by
  decide +kernel
/-- Cell 4 at j = 2320: u = 19 + 2320*32 = 74259, B = 42773266, arrivals 70/146. -/
theorem cell4_arrivals :
    iter 70 42773266 = 1 ∧ iter 146 384959393 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42773266 ↔ P 384959393 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 42773266 = iter 145 384959393 := by
  decide +kernel
/-- Cell 5 at j = 2320: u = 3 + 2320*64 = 148483, B = 85526290, arrivals 90/90. -/
theorem cell5_arrivals :
    iter 90 85526290 = 1 ∧ iter 90 769736609 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85526290 ↔ P 769736609 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 3047807. -/
theorem cell5_meet : iter 27 85526290 = iter 27 769736609 := by
  decide +kernel
/-- Cell 6 at j = 2320: u = 99 + 2320*128 = 297059, B = 171106066, arrivals 194/194. -/
theorem cell6_arrivals :
    iter 194 171106066 = 1 ∧ iter 194 1539954593 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171106066 ↔ P 1539954593 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 2572391. -/
theorem cell6_meet : iter 33 171106066 = iter 33 1539954593 := by
  decide +kernel
/-- Cell 7 at j = 2320: u = 35 + 2320*256 = 593955, B = 342118162, arrivals 214/214. -/
theorem cell7_arrivals :
    iter 214 342118162 = 1 ∧ iter 214 3079063457 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342118162 ↔ P 3079063457 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 34250447. -/
theorem cell7_meet : iter 16 342118162 = iter 16 3079063457 := by
  decide +kernel
/-- Cell 8 at j = 2320: u = 419 + 2320*512 = 1188259, B = 684437266, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 684437266 = 1 ∧ iter 104 6159935393 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 684437266 ↔ P 6159935393 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 51390758. -/
theorem cell8_meet : iter 18 684437266 = iter 18 6159935393 := by
  decide +kernel
/-- Cell 9 at j = 2320: u = 675 + 2320*1024 = 2376355, B = 1368780562, arrivals 89/189. -/
theorem cell9_arrivals :
    iter 89 1368780562 = 1 ∧ iter 189 12319025057 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1368780562 ↔ P 12319025057 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 2. -/
theorem cell9_meet : iter 188 1368780562 = iter 188 12319025057 := by
  decide +kernel
/-- Cell 10 at j = 2320: u = 163 + 2320*2048 = 4751523, B = 2736877330, arrivals 122/160. -/
theorem cell10_arrivals :
    iter 122 2736877330 = 1 ∧ iter 160 24631895969 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2736877330 ↔ P 24631895969 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 159, value 2. -/
theorem cell10_meet : iter 159 2736877330 = iter 159 24631895969 := by
  decide +kernel
/-- Cell 11 at j = 2320: u = 1187 + 2320*4096 = 9503907, B = 5474250514, arrivals 91/91. -/
theorem cell11_arrivals :
    iter 91 5474250514 = 1 ∧ iter 91 49268254625 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5474250514 ↔ P 49268254625 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 69, value 1910. -/
theorem cell11_meet : iter 69 5474250514 = iter 69 49268254625 := by
  decide +kernel
/-- Cell 12 at j = 2320: u = 7331 + 2320*8192 = 19012771, B = 10951356178, arrivals 189/189. -/
theorem cell12_arrivals :
    iter 189 10951356178 = 1 ∧ iter 189 98562205601 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10951356178 ↔ P 98562205601 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 125, value 7958. -/
theorem cell12_meet : iter 125 10951356178 = iter 125 98562205601 := by
  decide +kernel
/-- Cell 13 at j = 2320: u = 3235 + 2320*16384 = 38014115, B = 21896130322, arrivals 190/266. -/
theorem cell13_arrivals :
    iter 190 21896130322 = 1 ∧ iter 266 197065172897 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21896130322 ↔ P 197065172897 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 265, value 2. -/
theorem cell13_meet : iter 265 21896130322 = iter 265 197065172897 := by
  decide +kernel
/-- Cell 14 at j = 2320: u = 11427 + 2320*32768 = 76033187, B = 43795115794, arrivals 126/183. -/
theorem cell14_arrivals :
    iter 126 43795115794 = 1 ∧ iter 183 394156042145 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43795115794 ↔ P 394156042145 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 43795115794 ≠ iter k 394156042145 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2320: u = 27811 + 2320*131072 = 304114851, B = 175170154258, arrivals 185/193. -/
theorem cell16_arrivals :
    iter 185 175170154258 = 1 ∧ iter 193 1576531388321 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175170154258 ↔ P 1576531388321 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 192, value 2. -/
theorem cell16_meet : iter 192 175170154258 = iter 192 1576531388321 := by
  decide +kernel
/-- Cell 17 at j = 2320: u = 224419 + 2320*262144 = 608398499, B = 350437535506, arrivals 224/224. -/
theorem cell17_arrivals :
    iter 224 350437535506 = 1 ∧ iter 224 3153937819553 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350437535506 ↔ P 3153937819553 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 79, value 21145232. -/
theorem cell17_meet : iter 79 350437535506 = iter 79 3153937819553 := by
  decide +kernel
/-- Cell 18 at j = 2320: u = 93347 + 2320*524288 = 1216441507, B = 700670308114, arrivals 187/195. -/
theorem cell18_arrivals :
    iter 187 700670308114 = 1 ∧ iter 195 6306032773025 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 700670308114 ↔ P 6306032773025 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 700670308114 = iter 194 6306032773025 := by
  decide +kernel
/-- Cell 28 at j = 2320: u = 409824419 + 2320*452984832 = 1051334634659, B = 605568749563666, arrivals 268/230. -/
theorem cell28_arrivals :
    iter 268 605568749563666 = 1 ∧ iter 230 5450118746072993 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 605568749563666 ↔ P 5450118746072993 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 267, value 2. -/
theorem cell28_meet : iter 267 605568749563666 = iter 267 5450118746072993 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 2320: [0, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2672722 ≠ iter k 24054497 ∧
    iter k 43795115794 ≠ iter k 394156042145 :=
  ⟨cell0_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2320
