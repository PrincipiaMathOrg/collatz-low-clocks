set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2307.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2307, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2307 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2307.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2307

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










/-- Cell 0 at j = 2307: u = 0 + 2307*2 = 4614, B = 2657746, arrivals 142/142. -/
theorem cell0_arrivals :
    iter 142 2657746 = 1 ∧ iter 142 23919713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2657746 ↔ P 23919713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 49, value 1334. -/
theorem cell0_meet : iter 49 2657746 = iter 49 23919713 := by
  decide +kernel
/-- Cell 1 at j = 2307: u = 1 + 2307*4 = 9229, B = 5315986, arrivals 81/86. -/
theorem cell1_arrivals :
    iter 81 5315986 = 1 ∧ iter 86 47843873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5315986 ↔ P 47843873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5315986 ≠ iter k 47843873 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2307: u = 7 + 2307*8 = 18463, B = 10634770, arrivals 87/171. -/
theorem cell2_arrivals :
    iter 87 10634770 = 1 ∧ iter 171 95712929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10634770 ↔ P 95712929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 170, value 2. -/
theorem cell2_meet : iter 170 10634770 = iter 170 95712929 := by
  decide +kernel
/-- Cell 3 at j = 2307: u = 11 + 2307*16 = 36923, B = 21267730, arrivals 145/167. -/
theorem cell3_arrivals :
    iter 145 21267730 = 1 ∧ iter 167 191409569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21267730 ↔ P 191409569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 166, value 2. -/
theorem cell3_meet : iter 166 21267730 = iter 166 191409569 := by
  decide +kernel
/-- Cell 4 at j = 2307: u = 19 + 2307*32 = 73843, B = 42533650, arrivals 116/146. -/
theorem cell4_arrivals :
    iter 116 42533650 = 1 ∧ iter 146 382802849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42533650 ↔ P 382802849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 42533650 = iter 145 382802849 := by
  decide +kernel
/-- Cell 5 at j = 2307: u = 3 + 2307*64 = 147651, B = 85047058, arrivals 147/90. -/
theorem cell5_arrivals :
    iter 147 85047058 = 1 ∧ iter 90 765423521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85047058 ↔ P 765423521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 85047058 ≠ iter k 765423521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2307: u = 99 + 2307*128 = 295395, B = 170147602, arrivals 278/186. -/
theorem cell6_arrivals :
    iter 278 170147602 = 1 ∧ iter 186 1531328417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170147602 ↔ P 1531328417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 277, value 2. -/
theorem cell6_meet : iter 277 170147602 = iter 277 1531328417 := by
  decide +kernel
/-- Cell 7 at j = 2307: u = 35 + 2307*256 = 590627, B = 340201234, arrivals 149/195. -/
theorem cell7_arrivals :
    iter 149 340201234 = 1 ∧ iter 195 3061811105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340201234 ↔ P 3061811105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 194, value 2. -/
theorem cell7_meet : iter 194 340201234 = iter 194 3061811105 := by
  decide +kernel
/-- Cell 8 at j = 2307: u = 419 + 2307*512 = 1181603, B = 680603410, arrivals 104/150. -/
theorem cell8_arrivals :
    iter 104 680603410 = 1 ∧ iter 150 6125430689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 680603410 ↔ P 6125430689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 149, value 2. -/
theorem cell8_meet : iter 149 680603410 = iter 149 6125430689 := by
  decide +kernel
/-- Cell 9 at j = 2307: u = 675 + 2307*1024 = 2363043, B = 1361112850, arrivals 151/189. -/
theorem cell9_arrivals :
    iter 151 1361112850 = 1 ∧ iter 189 12250015649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1361112850 ↔ P 12250015649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 188, value 2. -/
theorem cell9_meet : iter 188 1361112850 = iter 188 12250015649 := by
  decide +kernel
/-- Cell 10 at j = 2307: u = 163 + 2307*2048 = 4724899, B = 2721541906, arrivals 122/152. -/
theorem cell10_arrivals :
    iter 122 2721541906 = 1 ∧ iter 152 24493877153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2721541906 ↔ P 24493877153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 2721541906 = iter 151 24493877153 := by
  decide +kernel
/-- Cell 11 at j = 2307: u = 1187 + 2307*4096 = 9450659, B = 5443579666, arrivals 172/153. -/
theorem cell11_arrivals :
    iter 172 5443579666 = 1 ∧ iter 153 48992216993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5443579666 ↔ P 48992216993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5443579666 ≠ iter k 48992216993 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2307: u = 7331 + 2307*8192 = 18906275, B = 10890014482, arrivals 116/116. -/
theorem cell12_arrivals :
    iter 116 10890014482 = 1 ∧ iter 116 98010130337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10890014482 ↔ P 98010130337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 61, value 324128. -/
theorem cell12_meet : iter 61 10890014482 = iter 61 98010130337 := by
  decide +kernel
/-- Cell 13 at j = 2307: u = 3235 + 2307*16384 = 37801123, B = 21773446930, arrivals 155/201. -/
theorem cell13_arrivals :
    iter 155 21773446930 = 1 ∧ iter 201 195961022369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21773446930 ↔ P 195961022369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 200, value 2. -/
theorem cell13_meet : iter 200 21773446930 = iter 200 195961022369 := by
  decide +kernel
/-- Cell 14 at j = 2307: u = 11427 + 2307*32768 = 75607203, B = 43549749010, arrivals 126/156. -/
theorem cell14_arrivals :
    iter 126 43549749010 = 1 ∧ iter 156 391947741089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43549749010 ↔ P 391947741089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 155, value 2. -/
theorem cell14_meet : iter 155 43549749010 = iter 155 391947741089 := by
  decide +kernel
/-- Cell 16 at j = 2307: u = 27811 + 2307*131072 = 302410915, B = 174188687122, arrivals 204/128. -/
theorem cell16_arrivals :
    iter 204 174188687122 = 1 ∧ iter 128 1567698184097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174188687122 ↔ P 1567698184097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 174188687122 = iter 203 1567698184097 := by
  decide +kernel
/-- Cell 17 at j = 2307: u = 224419 + 2307*262144 = 604990627, B = 348474601234, arrivals 181/186. -/
theorem cell17_arrivals :
    iter 181 348474601234 = 1 ∧ iter 186 3136271411105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348474601234 ↔ P 3136271411105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 348474601234 ≠ iter k 3136271411105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2307: u = 93347 + 2307*524288 = 1209625763, B = 696744439570, arrivals 130/225. -/
theorem cell18_arrivals :
    iter 130 696744439570 = 1 ∧ iter 225 6270699956129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 696744439570 ↔ P 6270699956129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 696744439570 ≠ iter k 6270699956129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2307: u = 409824419 + 2307*452984832 = 1045445831843, B = 602176799141650, arrivals 203/203. -/
theorem cell28_arrivals :
    iter 203 602176799141650 = 1 ∧ iter 203 5419591192274849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602176799141650 ↔ P 5419591192274849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 104, value 2368235. -/
theorem cell28_meet : iter 104 602176799141650 = iter 104 5419591192274849 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2307: [1, 5, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5315986 ≠ iter k 47843873 ∧
    iter k 85047058 ≠ iter k 765423521 ∧
    iter k 5443579666 ≠ iter k 48992216993 ∧
    iter k 348474601234 ≠ iter k 3136271411105 ∧
    iter k 696744439570 ≠ iter k 6270699956129 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2307
