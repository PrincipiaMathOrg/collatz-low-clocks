set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 909.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 909, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 909 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 909.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ909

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










/-- Cell 0 at j = 909: u = 0 + 909*2 = 1818, B = 1047250, arrivals 109/90. -/
theorem cell0_arrivals :
    iter 109 1047250 = 1 ∧ iter 90 9425249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1047250 ↔ P 9425249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1047250 ≠ iter k 9425249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 909: u = 1 + 909*4 = 3637, B = 2094994, arrivals 91/148. -/
theorem cell1_arrivals :
    iter 91 2094994 = 1 ∧ iter 148 18854945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2094994 ↔ P 18854945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2094994 ≠ iter k 18854945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 909: u = 7 + 909*8 = 7279, B = 4192786, arrivals 176/130. -/
theorem cell2_arrivals :
    iter 176 4192786 = 1 ∧ iter 130 37735073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4192786 ↔ P 37735073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 175, value 2. -/
theorem cell2_meet : iter 175 4192786 = iter 175 37735073 := by
  decide +kernel
/-- Cell 3 at j = 909: u = 11 + 909*16 = 14555, B = 8383762, arrivals 150/93. -/
theorem cell3_arrivals :
    iter 150 8383762 = 1 ∧ iter 93 75453857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8383762 ↔ P 75453857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8383762 ≠ iter k 75453857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 909: u = 19 + 909*32 = 29107, B = 16765714, arrivals 121/159. -/
theorem cell4_arrivals :
    iter 121 16765714 = 1 ∧ iter 159 150891425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16765714 ↔ P 150891425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 158, value 2. -/
theorem cell4_meet : iter 158 16765714 = iter 158 150891425 := by
  decide +kernel
/-- Cell 5 at j = 909: u = 3 + 909*64 = 58179, B = 33511186, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 33511186 = 1 ∧ iter 122 301600673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33511186 ↔ P 301600673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 7165208. -/
theorem cell5_meet : iter 26 33511186 = iter 26 301600673 := by
  decide +kernel
/-- Cell 6 at j = 909: u = 99 + 909*128 = 116451, B = 67075858, arrivals 123/180. -/
theorem cell6_arrivals :
    iter 123 67075858 = 1 ∧ iter 180 603682721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67075858 ↔ P 603682721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 67075858 ≠ iter k 603682721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 909: u = 35 + 909*256 = 232739, B = 134057746, arrivals 97/62. -/
theorem cell7_arrivals :
    iter 97 134057746 = 1 ∧ iter 62 1206519713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134057746 ↔ P 1206519713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 134057746 ≠ iter k 1206519713 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 909: u = 419 + 909*512 = 465827, B = 268316434, arrivals 136/117. -/
theorem cell8_arrivals :
    iter 136 268316434 = 1 ∧ iter 117 2414847905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 268316434 ↔ P 2414847905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 268316434 ≠ iter k 2414847905 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 909: u = 675 + 909*1024 = 931491, B = 536538898, arrivals 126/178. -/
theorem cell9_arrivals :
    iter 126 536538898 = 1 ∧ iter 178 4828850081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 536538898 ↔ P 4828850081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 177, value 2. -/
theorem cell9_meet : iter 177 536538898 = iter 177 4828850081 := by
  decide +kernel
/-- Cell 10 at j = 909: u = 163 + 909*2048 = 1861795, B = 1072394002, arrivals 103/103. -/
theorem cell10_arrivals :
    iter 103 1072394002 = 1 ∧ iter 103 9651546017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1072394002 ↔ P 9651546017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 88, value 3413. -/
theorem cell10_meet : iter 88 1072394002 = iter 88 9651546017 := by
  decide +kernel
/-- Cell 11 at j = 909: u = 1187 + 909*4096 = 3724451, B = 2145283858, arrivals 364/204. -/
theorem cell11_arrivals :
    iter 364 2145283858 = 1 ∧ iter 204 19307554721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2145283858 ↔ P 19307554721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 363, value 2. -/
theorem cell11_meet : iter 363 2145283858 = iter 363 19307554721 := by
  decide +kernel
/-- Cell 12 at j = 909: u = 7331 + 909*8192 = 7453859, B = 4293422866, arrivals 129/159. -/
theorem cell12_arrivals :
    iter 129 4293422866 = 1 ∧ iter 159 38640805793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4293422866 ↔ P 38640805793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 158, value 2. -/
theorem cell12_meet : iter 158 4293422866 = iter 158 38640805793 := by
  decide +kernel
/-- Cell 13 at j = 909: u = 3235 + 909*16384 = 14896291, B = 8580263698, arrivals 130/252. -/
theorem cell13_arrivals :
    iter 130 8580263698 = 1 ∧ iter 252 77222373281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8580263698 ↔ P 77222373281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 251, value 2. -/
theorem cell13_meet : iter 251 8580263698 = iter 251 77222373281 := by
  decide +kernel
/-- Cell 14 at j = 909: u = 11427 + 909*32768 = 29797539, B = 17163382546, arrivals 107/104. -/
theorem cell14_arrivals :
    iter 107 17163382546 = 1 ∧ iter 104 154470442913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17163382546 ↔ P 154470442913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17163382546 ≠ iter k 154470442913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 909: u = 27811 + 909*131072 = 119172259, B = 68643221266, arrivals 125/293. -/
theorem cell16_arrivals :
    iter 125 68643221266 = 1 ∧ iter 293 617788991393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68643221266 ↔ P 617788991393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 292, value 2. -/
theorem cell16_meet : iter 292 68643221266 = iter 292 617788991393 := by
  decide +kernel
/-- Cell 17 at j = 909: u = 224419 + 909*262144 = 238513315, B = 137383669522, arrivals 191/191. -/
theorem cell17_arrivals :
    iter 191 137383669522 = 1 ∧ iter 191 1236453025697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137383669522 ↔ P 1236453025697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 81, value 690806. -/
theorem cell17_meet : iter 81 137383669522 = iter 81 1236453025697 := by
  decide +kernel
/-- Cell 18 at j = 909: u = 93347 + 909*524288 = 476671139, B = 274562576146, arrivals 211/173. -/
theorem cell18_arrivals :
    iter 211 274562576146 = 1 ∧ iter 173 2471063185313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274562576146 ↔ P 2471063185313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 210, value 2. -/
theorem cell18_meet : iter 210 274562576146 = iter 210 2471063185313 := by
  decide +kernel
/-- Cell 28 at j = 909: u = 409824419 + 909*452984832 = 412173036707, B = 237411669143314, arrivals 216/192. -/
theorem cell28_arrivals :
    iter 216 237411669143314 = 1 ∧ iter 192 2136705022289825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237411669143314 ↔ P 2136705022289825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 215, value 2. -/
theorem cell28_meet : iter 215 237411669143314 = iter 215 2136705022289825 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 909: [0, 1, 3, 6, 7, 8, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1047250 ≠ iter k 9425249 ∧
    iter k 2094994 ≠ iter k 18854945 ∧
    iter k 8383762 ≠ iter k 75453857 ∧
    iter k 67075858 ≠ iter k 603682721 ∧
    iter k 134057746 ≠ iter k 1206519713 ∧
    iter k 268316434 ≠ iter k 2414847905 ∧
    iter k 17163382546 ≠ iter k 154470442913 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ909
