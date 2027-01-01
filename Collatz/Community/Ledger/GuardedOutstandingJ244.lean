set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 244.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 244, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 244 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 244.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ244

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










/-- Cell 0 at j = 244: u = 0 + 244*2 = 488, B = 281170, arrivals 161/104. -/
theorem cell0_arrivals :
    iter 161 281170 = 1 ∧ iter 104 2530529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281170 ↔ P 2530529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 281170 ≠ iter k 2530529 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 244: u = 1 + 244*4 = 977, B = 562834, arrivals 59/105. -/
theorem cell1_arrivals :
    iter 59 562834 = 1 ∧ iter 105 5065505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562834 ↔ P 5065505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 104, value 2. -/
theorem cell1_meet : iter 104 562834 = iter 104 5065505 := by
  decide +kernel
/-- Cell 2 at j = 244: u = 7 + 244*8 = 1959, B = 1128466, arrivals 201/144. -/
theorem cell2_arrivals :
    iter 201 1128466 = 1 ∧ iter 144 10156193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1128466 ↔ P 10156193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1128466 ≠ iter k 10156193 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 244: u = 11 + 244*16 = 3915, B = 2255122, arrivals 164/107. -/
theorem cell3_arrivals :
    iter 164 2255122 = 1 ∧ iter 107 20296097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2255122 ↔ P 20296097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 2255122 ≠ iter k 20296097 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 244: u = 19 + 244*32 = 7827, B = 4508434, arrivals 62/76. -/
theorem cell4_arrivals :
    iter 62 4508434 = 1 ∧ iter 76 40575905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4508434 ↔ P 40575905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 75, value 2. -/
theorem cell4_meet : iter 75 4508434 = iter 75 40575905 := by
  decide +kernel
/-- Cell 5 at j = 244: u = 3 + 244*64 = 15619, B = 8996626, arrivals 109/77. -/
theorem cell5_arrivals :
    iter 109 8996626 = 1 ∧ iter 77 80969633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8996626 ↔ P 80969633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 108, value 2. -/
theorem cell5_meet : iter 108 8996626 = iter 108 80969633 := by
  decide +kernel
/-- Cell 6 at j = 244: u = 99 + 244*128 = 31331, B = 18046738, arrivals 78/205. -/
theorem cell6_arrivals :
    iter 78 18046738 = 1 ∧ iter 205 162420641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18046738 ↔ P 162420641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 18046738 ≠ iter k 162420641 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 244: u = 35 + 244*256 = 62499, B = 35999506, arrivals 79/79. -/
theorem cell7_arrivals :
    iter 79 35999506 = 1 ∧ iter 79 323995553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35999506 ↔ P 323995553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 3604016. -/
theorem cell7_meet : iter 16 35999506 = iter 16 323995553 := by
  decide +kernel
/-- Cell 8 at j = 244: u = 419 + 244*512 = 125347, B = 72199954, arrivals 245/96. -/
theorem cell8_arrivals :
    iter 245 72199954 = 1 ∧ iter 96 649799585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72199954 ↔ P 649799585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 72199954 ≠ iter k 649799585 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 244: u = 675 + 244*1024 = 250531, B = 144305938, arrivals 170/170. -/
theorem cell9_arrivals :
    iter 170 144305938 = 1 ∧ iter 170 1298753441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144305938 ↔ P 1298753441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 46, value 193061. -/
theorem cell9_meet : iter 46 144305938 = iter 46 1298753441 := by
  decide +kernel
/-- Cell 10 at j = 244: u = 163 + 244*2048 = 499875, B = 287928082, arrivals 98/171. -/
theorem cell10_arrivals :
    iter 98 287928082 = 1 ∧ iter 171 2591352737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287928082 ↔ P 2591352737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 287928082 ≠ iter k 2591352737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 244: u = 1187 + 244*4096 = 1000611, B = 576352018, arrivals 107/107. -/
theorem cell11_arrivals :
    iter 107 576352018 = 1 ∧ iter 107 5187168161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576352018 ↔ P 5187168161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 6085577. -/
theorem cell11_meet : iter 24 576352018 = iter 24 5187168161 := by
  decide +kernel
/-- Cell 12 at j = 244: u = 7331 + 244*8192 = 2006179, B = 1155559186, arrivals 211/184. -/
theorem cell12_arrivals :
    iter 211 1155559186 = 1 ∧ iter 184 10400032673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1155559186 ↔ P 10400032673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1155559186 ≠ iter k 10400032673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 244: u = 3235 + 244*16384 = 4000931, B = 2304536338, arrivals 239/258. -/
theorem cell13_arrivals :
    iter 239 2304536338 = 1 ∧ iter 258 20740827041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2304536338 ↔ P 20740827041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2304536338 ≠ iter k 20740827041 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 244: u = 11427 + 244*32768 = 8006819, B = 4611927826, arrivals 202/140. -/
theorem cell14_arrivals :
    iter 202 4611927826 = 1 ∧ iter 140 41507350433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4611927826 ↔ P 41507350433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 201, value 2. -/
theorem cell14_meet : iter 201 4611927826 = iter 201 41507350433 := by
  decide +kernel
/-- Cell 16 at j = 244: u = 27811 + 244*131072 = 32009379, B = 18437402386, arrivals 123/123. -/
theorem cell16_arrivals :
    iter 123 18437402386 = 1 ∧ iter 123 165936621473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18437402386 ↔ P 165936621473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 65, value 308681. -/
theorem cell16_meet : iter 65 18437402386 = iter 65 165936621473 := by
  decide +kernel
/-- Cell 17 at j = 244: u = 224419 + 244*262144 = 64187555, B = 36972031762, arrivals 132/254. -/
theorem cell17_arrivals :
    iter 132 36972031762 = 1 ∧ iter 254 332748285857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36972031762 ↔ P 332748285857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 253, value 2. -/
theorem cell17_meet : iter 253 36972031762 = iter 253 332748285857 := by
  decide +kernel
/-- Cell 18 at j = 244: u = 93347 + 244*524288 = 128019619, B = 73739300626, arrivals 160/179. -/
theorem cell18_arrivals :
    iter 160 73739300626 = 1 ∧ iter 179 663653705633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73739300626 ↔ P 663653705633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 73739300626 ≠ iter k 663653705633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 244: u = 409824419 + 244*452984832 = 110938123427, B = 63900359094034, arrivals 249/249. -/
theorem cell28_arrivals :
    iter 249 63900359094034 = 1 ∧ iter 249 575103231846305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63900359094034 ↔ P 575103231846305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 8975. -/
theorem cell28_meet : iter 215 63900359094034 = iter 215 575103231846305 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 244: [0, 2, 3, 6, 8, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 281170 ≠ iter k 2530529 ∧
    iter k 1128466 ≠ iter k 10156193 ∧
    iter k 2255122 ≠ iter k 20296097 ∧
    iter k 18046738 ≠ iter k 162420641 ∧
    iter k 72199954 ≠ iter k 649799585 ∧
    iter k 287928082 ≠ iter k 2591352737 ∧
    iter k 1155559186 ≠ iter k 10400032673 ∧
    iter k 2304536338 ≠ iter k 20740827041 ∧
    iter k 73739300626 ≠ iter k 663653705633 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ244
