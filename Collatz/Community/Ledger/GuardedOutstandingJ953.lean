set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 953.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 953, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 953 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 953.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ953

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










/-- Cell 0 at j = 953: u = 0 + 953*2 = 1906, B = 1097938, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 1097938 = 1 ∧ iter 82 9881441 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1097938 ↔ P 9881441 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 61, value 2648. -/
theorem cell0_meet : iter 61 1097938 = iter 61 9881441 := by
  decide +kernel
/-- Cell 1 at j = 953: u = 1 + 953*4 = 3813, B = 2196370, arrivals 145/83. -/
theorem cell1_arrivals :
    iter 145 2196370 = 1 ∧ iter 83 19767329 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2196370 ↔ P 19767329 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 144, value 2. -/
theorem cell1_meet : iter 144 2196370 = iter 144 19767329 := by
  decide +kernel
/-- Cell 2 at j = 953: u = 7 + 953*8 = 7631, B = 4395538, arrivals 81/100. -/
theorem cell2_arrivals :
    iter 81 4395538 = 1 ∧ iter 100 39559841 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4395538 ↔ P 39559841 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4395538 ≠ iter k 39559841 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 953: u = 11 + 953*16 = 15259, B = 8789266, arrivals 139/82. -/
theorem cell3_arrivals :
    iter 139 8789266 = 1 ∧ iter 82 79103393 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8789266 ↔ P 79103393 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8789266 ≠ iter k 79103393 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 953: u = 19 + 953*32 = 30515, B = 17576722, arrivals 86/86. -/
theorem cell4_arrivals :
    iter 86 17576722 = 1 ∧ iter 86 158190497 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17576722 ↔ P 158190497 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 61, value 4709. -/
theorem cell4_meet : iter 61 17576722 = iter 61 158190497 := by
  decide +kernel
/-- Cell 5 at j = 953: u = 3 + 953*64 = 60995, B = 35133202, arrivals 103/103. -/
theorem cell5_arrivals :
    iter 103 35133202 = 1 ∧ iter 103 316198817 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35133202 ↔ P 316198817 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 28, value 16902047. -/
theorem cell5_meet : iter 28 35133202 = iter 28 316198817 := by
  decide +kernel
/-- Cell 6 at j = 953: u = 99 + 953*128 = 122083, B = 70319890, arrivals 161/161. -/
theorem cell6_arrivals :
    iter 161 70319890 = 1 ∧ iter 161 632879009 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70319890 ↔ P 632879009 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 7919921. -/
theorem cell6_meet : iter 19 70319890 = iter 19 632879009 := by
  decide +kernel
/-- Cell 7 at j = 953: u = 35 + 953*256 = 244003, B = 140545810, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 140545810 = 1 ∧ iter 151 1264912289 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140545810 ↔ P 1264912289 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 21105677. -/
theorem cell7_meet : iter 17 140545810 = iter 17 1264912289 := by
  decide +kernel
/-- Cell 8 at j = 953: u = 419 + 953*512 = 488355, B = 281292562, arrivals 133/106. -/
theorem cell8_arrivals :
    iter 133 281292562 = 1 ∧ iter 106 2531633057 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281292562 ↔ P 2531633057 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 281292562 ≠ iter k 2531633057 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 953: u = 675 + 953*1024 = 976547, B = 562491154, arrivals 175/107. -/
theorem cell9_arrivals :
    iter 175 562491154 = 1 ∧ iter 107 5062420385 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562491154 ↔ P 5062420385 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 562491154 = iter 174 5062420385 := by
  decide +kernel
/-- Cell 10 at j = 953: u = 163 + 953*2048 = 1951907, B = 1124298514, arrivals 154/154. -/
theorem cell10_arrivals :
    iter 154 1124298514 = 1 ∧ iter 154 10118686625 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1124298514 ↔ P 10118686625 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 46, value 4512449. -/
theorem cell10_meet : iter 46 1124298514 = iter 46 10118686625 := by
  decide +kernel
/-- Cell 11 at j = 953: u = 1187 + 953*4096 = 3904675, B = 2249092882, arrivals 193/223. -/
theorem cell11_arrivals :
    iter 193 2249092882 = 1 ∧ iter 223 20241835937 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2249092882 ↔ P 20241835937 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 222, value 2. -/
theorem cell11_meet : iter 222 2249092882 = iter 222 20241835937 := by
  decide +kernel
/-- Cell 12 at j = 953: u = 7331 + 953*8192 = 7814307, B = 4501040914, arrivals 91/213. -/
theorem cell12_arrivals :
    iter 91 4501040914 = 1 ∧ iter 213 40509368225 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4501040914 ↔ P 40509368225 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 4501040914 = iter 212 40509368225 := by
  decide +kernel
/-- Cell 13 at j = 953: u = 3235 + 953*16384 = 15617187, B = 8995499794, arrivals 95/214. -/
theorem cell13_arrivals :
    iter 95 8995499794 = 1 ∧ iter 214 80959498145 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8995499794 ↔ P 80959498145 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8995499794 ≠ iter k 80959498145 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 953: u = 11427 + 953*32768 = 31239331, B = 17993854738, arrivals 169/150. -/
theorem cell14_arrivals :
    iter 169 17993854738 = 1 ∧ iter 150 161944692641 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17993854738 ↔ P 161944692641 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17993854738 ≠ iter k 161944692641 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 953: u = 27811 + 953*131072 = 124939427, B = 71965110034, arrivals 160/160. -/
theorem cell16_arrivals :
    iter 160 71965110034 = 1 ∧ iter 160 647685990305 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71965110034 ↔ P 647685990305 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 180319304. -/
theorem cell16_meet : iter 34 71965110034 = iter 34 647685990305 := by
  decide +kernel
/-- Cell 17 at j = 953: u = 224419 + 953*262144 = 250047651, B = 144027447058, arrivals 237/237. -/
theorem cell17_arrivals :
    iter 237 144027447058 = 1 ∧ iter 237 1296247023521 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144027447058 ↔ P 1296247023521 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 73, value 762959. -/
theorem cell17_meet : iter 73 144027447058 = iter 73 1296247023521 := by
  decide +kernel
/-- Cell 18 at j = 953: u = 93347 + 953*524288 = 499739811, B = 287850131218, arrivals 154/130. -/
theorem cell18_arrivals :
    iter 154 287850131218 = 1 ∧ iter 130 2590651180961 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287850131218 ↔ P 2590651180961 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 2. -/
theorem cell18_meet : iter 153 287850131218 = iter 153 2590651180961 := by
  decide +kernel
/-- Cell 28 at j = 953: u = 409824419 + 953*452984832 = 432104369315, B = 248892116725522, arrivals 205/232. -/
theorem cell28_arrivals :
    iter 205 248892116725522 = 1 ∧ iter 232 2240029050529697 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248892116725522 ↔ P 2240029050529697 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 248892116725522 ≠ iter k 2240029050529697 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 953: [2, 3, 8, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4395538 ≠ iter k 39559841 ∧
    iter k 8789266 ≠ iter k 79103393 ∧
    iter k 281292562 ≠ iter k 2531633057 ∧
    iter k 8995499794 ≠ iter k 80959498145 ∧
    iter k 17993854738 ≠ iter k 161944692641 ∧
    iter k 248892116725522 ≠ iter k 2240029050529697 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ953
