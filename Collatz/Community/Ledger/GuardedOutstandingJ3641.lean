set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3641.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3641, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3641 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3641.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3641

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










/-- Cell 0 at j = 3641: u = 0 + 3641*2 = 7282, B = 4194514, arrivals 92/149. -/
theorem cell0_arrivals :
    iter 92 4194514 = 1 ∧ iter 149 37750625 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4194514 ↔ P 37750625 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4194514 ≠ iter k 37750625 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3641: u = 1 + 3641*4 = 14565, B = 8389522, arrivals 177/93. -/
theorem cell1_arrivals :
    iter 177 8389522 = 1 ∧ iter 93 75505697 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8389522 ↔ P 75505697 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 176, value 2. -/
theorem cell1_meet : iter 176 8389522 = iter 176 75505697 := by
  decide +kernel
/-- Cell 2 at j = 3641: u = 7 + 3641*8 = 29135, B = 16781842, arrivals 94/94. -/
theorem cell2_arrivals :
    iter 94 16781842 = 1 ∧ iter 94 151036577 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16781842 ↔ P 151036577 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 34, value 42050. -/
theorem cell2_meet : iter 34 16781842 = iter 34 151036577 := by
  decide +kernel
/-- Cell 3 at j = 3641: u = 11 + 3641*16 = 58267, B = 33561874, arrivals 198/122. -/
theorem cell3_arrivals :
    iter 198 33561874 = 1 ∧ iter 122 302056865 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33561874 ↔ P 302056865 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 197, value 2. -/
theorem cell3_meet : iter 197 33561874 = iter 197 302056865 := by
  decide +kernel
/-- Cell 4 at j = 3641: u = 19 + 3641*32 = 116531, B = 67121938, arrivals 153/115. -/
theorem cell4_arrivals :
    iter 153 67121938 = 1 ∧ iter 115 604097441 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67121938 ↔ P 604097441 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 152, value 2. -/
theorem cell4_meet : iter 152 67121938 = iter 152 604097441 := by
  decide +kernel
/-- Cell 5 at j = 3641: u = 3 + 3641*64 = 233027, B = 134223634, arrivals 200/116. -/
theorem cell5_arrivals :
    iter 200 134223634 = 1 ∧ iter 116 1208012705 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134223634 ↔ P 1208012705 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 199, value 2. -/
theorem cell5_meet : iter 199 134223634 = iter 199 1208012705 := by
  decide +kernel
/-- Cell 6 at j = 3641: u = 99 + 3641*128 = 466147, B = 268500754, arrivals 79/79. -/
theorem cell6_arrivals :
    iter 79 268500754 = 1 ∧ iter 79 2416506785 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268500754 ↔ P 2416506785 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 30240443. -/
theorem cell6_meet : iter 19 268500754 = iter 19 2416506785 := by
  decide +kernel
/-- Cell 7 at j = 3641: u = 35 + 3641*256 = 932131, B = 536907538, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 536907538 = 1 ∧ iter 175 4832167841 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536907538 ↔ P 4832167841 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 80627069. -/
theorem cell7_meet : iter 17 536907538 = iter 17 4832167841 := by
  decide +kernel
/-- Cell 8 at j = 3641: u = 419 + 3641*512 = 1864611, B = 1074016018, arrivals 127/127. -/
theorem cell8_arrivals :
    iter 127 1074016018 = 1 ∧ iter 127 9666144161 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1074016018 ↔ P 9666144161 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 73, value 153614. -/
theorem cell8_meet : iter 73 1074016018 = iter 73 9666144161 := by
  decide +kernel
/-- Cell 9 at j = 3641: u = 675 + 3641*1024 = 3729059, B = 2147938066, arrivals 120/185. -/
theorem cell9_arrivals :
    iter 120 2147938066 = 1 ∧ iter 185 19331442593 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2147938066 ↔ P 19331442593 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2147938066 ≠ iter k 19331442593 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3641: u = 163 + 3641*2048 = 7456931, B = 4295192338, arrivals 159/159. -/
theorem cell10_arrivals :
    iter 159 4295192338 = 1 ∧ iter 159 38656731041 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4295192338 ↔ P 38656731041 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 36, value 24215051. -/
theorem cell10_meet : iter 36 4295192338 = iter 36 38656731041 := by
  decide +kernel
/-- Cell 11 at j = 3641: u = 1187 + 3641*4096 = 14914723, B = 8590880530, arrivals 179/103. -/
theorem cell11_arrivals :
    iter 179 8590880530 = 1 ∧ iter 103 77317924769 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8590880530 ↔ P 77317924769 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 8590880530 = iter 178 77317924769 := by
  decide +kernel
/-- Cell 12 at j = 3641: u = 7331 + 3641*8192 = 29834403, B = 17184616210, arrivals 188/188. -/
theorem cell12_arrivals :
    iter 188 17184616210 = 1 ∧ iter 188 154661545889 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17184616210 ↔ P 154661545889 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 91, value 2279. -/
theorem cell12_meet : iter 91 17184616210 = iter 91 154661545889 := by
  decide +kernel
/-- Cell 13 at j = 3641: u = 3235 + 3641*16384 = 59657379, B = 34362650386, arrivals 143/216. -/
theorem cell13_arrivals :
    iter 143 34362650386 = 1 ∧ iter 216 309263853473 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34362650386 ↔ P 309263853473 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34362650386 ≠ iter k 309263853473 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3641: u = 11427 + 3641*32768 = 119319715, B = 68728155922, arrivals 171/182. -/
theorem cell14_arrivals :
    iter 171 68728155922 = 1 ∧ iter 182 618553403297 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68728155922 ↔ P 618553403297 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 68728155922 ≠ iter k 618553403297 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3641: u = 27811 + 3641*131072 = 477260963, B = 274902314770, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 274902314770 = 1 ∧ iter 192 2474120832929 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274902314770 ↔ P 2474120832929 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 306137198. -/
theorem cell16_meet : iter 32 274902314770 = iter 32 2474120832929 := by
  decide +kernel
/-- Cell 17 at j = 3641: u = 224419 + 3641*262144 = 954690723, B = 549901856530, arrivals 193/193. -/
theorem cell17_arrivals :
    iter 193 549901856530 = 1 ∧ iter 193 4949116708769 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549901856530 ↔ P 4949116708769 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 111, value 1370. -/
theorem cell17_meet : iter 111 549901856530 = iter 111 4949116708769 := by
  decide +kernel
/-- Cell 18 at j = 3641: u = 93347 + 3641*524288 = 1909025955, B = 1099598950162, arrivals 148/205. -/
theorem cell18_arrivals :
    iter 148 1099598950162 = 1 ∧ iter 205 9896390551457 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099598950162 ↔ P 9896390551457 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1099598950162 ≠ iter k 9896390551457 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3641: u = 409824419 + 3641*452984832 = 1649727597731, B = 950243096293138, arrivals 172/145. -/
theorem cell28_arrivals :
    iter 172 950243096293138 = 1 ∧ iter 145 8552187866638241 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 950243096293138 ↔ P 8552187866638241 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 950243096293138 ≠ iter k 8552187866638241 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3641: [0, 9, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4194514 ≠ iter k 37750625 ∧
    iter k 2147938066 ≠ iter k 19331442593 ∧
    iter k 34362650386 ≠ iter k 309263853473 ∧
    iter k 68728155922 ≠ iter k 618553403297 ∧
    iter k 1099598950162 ≠ iter k 9896390551457 ∧
    iter k 950243096293138 ≠ iter k 8552187866638241 :=
  ⟨cell0_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3641
