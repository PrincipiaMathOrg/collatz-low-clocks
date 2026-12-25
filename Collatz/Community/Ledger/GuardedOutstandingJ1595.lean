set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1595.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1595, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1595 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1595.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1595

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










/-- Cell 0 at j = 1595: u = 0 + 1595*2 = 3190, B = 1837522, arrivals 59/78. -/
theorem cell0_arrivals :
    iter 59 1837522 = 1 ∧ iter 78 16537697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1837522 ↔ P 16537697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1837522 ≠ iter k 16537697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1595: u = 1 + 1595*4 = 6381, B = 3675538, arrivals 114/79. -/
theorem cell1_arrivals :
    iter 114 3675538 = 1 ∧ iter 79 33079841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3675538 ↔ P 33079841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3675538 ≠ iter k 33079841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1595: u = 7 + 1595*8 = 12767, B = 7353874, arrivals 80/142. -/
theorem cell2_arrivals :
    iter 80 7353874 = 1 ∧ iter 142 66184865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7353874 ↔ P 66184865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 141, value 2. -/
theorem cell2_meet : iter 141 7353874 = iter 141 66184865 := by
  decide +kernel
/-- Cell 3 at j = 1595: u = 11 + 1595*16 = 25531, B = 14705938, arrivals 116/81. -/
theorem cell3_arrivals :
    iter 116 14705938 = 1 ∧ iter 81 132353441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14705938 ↔ P 132353441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 14705938 ≠ iter k 132353441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1595: u = 19 + 1595*32 = 51059, B = 29410066, arrivals 82/182. -/
theorem cell4_arrivals :
    iter 82 29410066 = 1 ∧ iter 182 264690593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29410066 ↔ P 264690593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 181, value 2. -/
theorem cell4_meet : iter 181 29410066 = iter 181 264690593 := by
  decide +kernel
/-- Cell 5 at j = 1595: u = 3 + 1595*64 = 102083, B = 58799890, arrivals 156/145. -/
theorem cell5_arrivals :
    iter 156 58799890 = 1 ∧ iter 145 529199009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58799890 ↔ P 529199009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 58799890 ≠ iter k 529199009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1595: u = 99 + 1595*128 = 204259, B = 117653266, arrivals 157/222. -/
theorem cell6_arrivals :
    iter 157 117653266 = 1 ∧ iter 222 1058879393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117653266 ↔ P 1058879393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 117653266 ≠ iter k 1058879393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1595: u = 35 + 1595*256 = 408355, B = 235212562, arrivals 147/185. -/
theorem cell7_arrivals :
    iter 147 235212562 = 1 ∧ iter 185 2116913057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235212562 ↔ P 2116913057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 184, value 2. -/
theorem cell7_meet : iter 184 235212562 = iter 184 2116913057 := by
  decide +kernel
/-- Cell 8 at j = 1595: u = 419 + 1595*512 = 817059, B = 470626066, arrivals 346/140. -/
theorem cell8_arrivals :
    iter 346 470626066 = 1 ∧ iter 140 4235634593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 470626066 ↔ P 4235634593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 345, value 2. -/
theorem cell8_meet : iter 345 470626066 = iter 345 4235634593 := by
  decide +kernel
/-- Cell 9 at j = 1595: u = 675 + 1595*1024 = 1633955, B = 941158162, arrivals 206/206. -/
theorem cell9_arrivals :
    iter 206 941158162 = 1 ∧ iter 206 8470423457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 941158162 ↔ P 8470423457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 55, value 1792793. -/
theorem cell9_meet : iter 55 941158162 = iter 55 8470423457 := by
  decide +kernel
/-- Cell 10 at j = 1595: u = 163 + 1595*2048 = 3266723, B = 1881632530, arrivals 77/264. -/
theorem cell10_arrivals :
    iter 77 1881632530 = 1 ∧ iter 264 16934692769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1881632530 ↔ P 16934692769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1881632530 ≠ iter k 16934692769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1595: u = 1187 + 1595*4096 = 6534307, B = 3763760914, arrivals 181/143. -/
theorem cell11_arrivals :
    iter 181 3763760914 = 1 ∧ iter 143 33873848225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3763760914 ↔ P 33873848225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 180, value 2. -/
theorem cell11_meet : iter 180 3763760914 = iter 180 33873848225 := by
  decide +kernel
/-- Cell 12 at j = 1595: u = 7331 + 1595*8192 = 13073571, B = 7530376978, arrivals 152/152. -/
theorem cell12_arrivals :
    iter 152 7530376978 = 1 ∧ iter 152 67773392801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7530376978 ↔ P 67773392801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 59, value 896528. -/
theorem cell12_meet : iter 59 7530376978 = iter 59 67773392801 := by
  decide +kernel
/-- Cell 13 at j = 1595: u = 3235 + 1595*16384 = 26135715, B = 15054171922, arrivals 153/126. -/
theorem cell13_arrivals :
    iter 153 15054171922 = 1 ∧ iter 126 135487547297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15054171922 ↔ P 135487547297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15054171922 ≠ iter k 135487547297 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1595: u = 11427 + 1595*32768 = 52276387, B = 30111198994, arrivals 138/138. -/
theorem cell14_arrivals :
    iter 138 30111198994 = 1 ∧ iter 138 271000790945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30111198994 ↔ P 271000790945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 68, value 189047. -/
theorem cell14_meet : iter 68 30111198994 = iter 68 271000790945 := by
  decide +kernel
/-- Cell 16 at j = 1595: u = 27811 + 1595*131072 = 209087651, B = 120434487058, arrivals 129/129. -/
theorem cell16_arrivals :
    iter 129 120434487058 = 1 ∧ iter 129 1083910383521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120434487058 ↔ P 1083910383521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 28, value 238432826. -/
theorem cell16_meet : iter 28 120434487058 = iter 28 1083910383521 := by
  decide +kernel
/-- Cell 17 at j = 1595: u = 224419 + 1595*262144 = 418344099, B = 240966201106, arrivals 214/149. -/
theorem cell17_arrivals :
    iter 214 240966201106 = 1 ∧ iter 149 2168695809953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240966201106 ↔ P 2168695809953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 240966201106 ≠ iter k 2168695809953 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1595: u = 93347 + 1595*524288 = 836332707, B = 481727639314, arrivals 131/234. -/
theorem cell18_arrivals :
    iter 131 481727639314 = 1 ∧ iter 234 4335548753825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481727639314 ↔ P 4335548753825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 481727639314 ≠ iter k 4335548753825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1595: u = 409824419 + 1595*452984832 = 722920631459, B = 416402283720466, arrivals 239/155. -/
theorem cell28_arrivals :
    iter 239 416402283720466 = 1 ∧ iter 155 3747620553484193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 416402283720466 ↔ P 3747620553484193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 238, value 2. -/
theorem cell28_meet : iter 238 416402283720466 = iter 238 3747620553484193 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1595: [0, 1, 3, 5, 6, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1837522 ≠ iter k 16537697 ∧
    iter k 3675538 ≠ iter k 33079841 ∧
    iter k 14705938 ≠ iter k 132353441 ∧
    iter k 58799890 ≠ iter k 529199009 ∧
    iter k 117653266 ≠ iter k 1058879393 ∧
    iter k 1881632530 ≠ iter k 16934692769 ∧
    iter k 15054171922 ≠ iter k 135487547297 ∧
    iter k 240966201106 ≠ iter k 2168695809953 ∧
    iter k 481727639314 ≠ iter k 4335548753825 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1595
