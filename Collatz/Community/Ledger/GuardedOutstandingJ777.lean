set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 777.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 777, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 777 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 777.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ777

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










/-- Cell 0 at j = 777: u = 0 + 777*2 = 1554, B = 895186, arrivals 123/123. -/
theorem cell0_arrivals :
    iter 123 895186 = 1 ∧ iter 123 8056673 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895186 ↔ P 8056673 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 37, value 7571. -/
theorem cell0_meet : iter 37 895186 = iter 37 8056673 := by
  decide +kernel
/-- Cell 1 at j = 777: u = 1 + 777*4 = 3109, B = 1790866, arrivals 124/208. -/
theorem cell1_arrivals :
    iter 124 1790866 = 1 ∧ iter 208 16117793 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1790866 ↔ P 16117793 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 207, value 2. -/
theorem cell1_meet : iter 207 1790866 = iter 207 16117793 := by
  decide +kernel
/-- Cell 2 at j = 777: u = 7 + 777*8 = 6223, B = 3584530, arrivals 68/133. -/
theorem cell2_arrivals :
    iter 68 3584530 = 1 ∧ iter 133 32260769 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3584530 ↔ P 32260769 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3584530 ≠ iter k 32260769 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 777: u = 11 + 777*16 = 12443, B = 7167250, arrivals 264/96. -/
theorem cell3_arrivals :
    iter 264 7167250 = 1 ∧ iter 96 64505249 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7167250 ↔ P 64505249 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 263, value 2. -/
theorem cell3_meet : iter 263 7167250 = iter 263 64505249 := by
  decide +kernel
/-- Cell 4 at j = 777: u = 19 + 777*32 = 24883, B = 14332690, arrivals 97/135. -/
theorem cell4_arrivals :
    iter 97 14332690 = 1 ∧ iter 135 128994209 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14332690 ↔ P 128994209 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 14332690 = iter 134 128994209 := by
  decide +kernel
/-- Cell 5 at j = 777: u = 3 + 777*64 = 49731, B = 28645138, arrivals 109/109. -/
theorem cell5_arrivals :
    iter 109 28645138 = 1 ∧ iter 109 257806241 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28645138 ↔ P 257806241 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 4839326. -/
theorem cell5_meet : iter 20 28645138 = iter 20 257806241 := by
  decide +kernel
/-- Cell 6 at j = 777: u = 99 + 777*128 = 99555, B = 57343762, arrivals 175/156. -/
theorem cell6_arrivals :
    iter 175 57343762 = 1 ∧ iter 156 516093857 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57343762 ↔ P 516093857 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 57343762 ≠ iter k 516093857 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 777: u = 35 + 777*256 = 198947, B = 114593554, arrivals 103/103. -/
theorem cell7_arrivals :
    iter 103 114593554 = 1 ∧ iter 103 1031341985 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114593554 ↔ P 1031341985 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 17208443. -/
theorem cell7_meet : iter 17 114593554 = iter 17 1031341985 := by
  decide +kernel
/-- Cell 8 at j = 777: u = 419 + 777*512 = 398243, B = 229388050, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 229388050 = 1 ∧ iter 101 2064492449 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229388050 ↔ P 2064492449 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 12917648. -/
theorem cell8_meet : iter 20 229388050 = iter 20 2064492449 := by
  decide +kernel
/-- Cell 9 at j = 777: u = 675 + 777*1024 = 796323, B = 458682130, arrivals 216/216. -/
theorem cell9_arrivals :
    iter 216 458682130 = 1 ∧ iter 216 4128139169 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 458682130 ↔ P 4128139169 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 12915002. -/
theorem cell9_meet : iter 21 458682130 = iter 21 4128139169 := by
  decide +kernel
/-- Cell 10 at j = 777: u = 163 + 777*2048 = 1591459, B = 916680466, arrivals 152/217. -/
theorem cell10_arrivals :
    iter 152 916680466 = 1 ∧ iter 217 8250124193 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 916680466 ↔ P 8250124193 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 916680466 ≠ iter k 8250124193 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 777: u = 1187 + 777*4096 = 3183779, B = 1833856786, arrivals 77/264. -/
theorem cell11_arrivals :
    iter 77 1833856786 = 1 ∧ iter 264 16504711073 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1833856786 ↔ P 16504711073 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1833856786 ≠ iter k 16504711073 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 777: u = 7331 + 777*8192 = 6372515, B = 3670568722, arrivals 97/181. -/
theorem cell12_arrivals :
    iter 97 3670568722 = 1 ∧ iter 181 33035118497 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3670568722 ↔ P 33035118497 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 3670568722 = iter 180 33035118497 := by
  decide +kernel
/-- Cell 13 at j = 777: u = 3235 + 777*16384 = 12733603, B = 7334555410, arrivals 163/106. -/
theorem cell13_arrivals :
    iter 163 7334555410 = 1 ∧ iter 106 66010998689 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7334555410 ↔ P 66010998689 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7334555410 ≠ iter k 66010998689 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 777: u = 11427 + 777*32768 = 25472163, B = 14671965970, arrivals 202/183. -/
theorem cell14_arrivals :
    iter 202 14671965970 = 1 ∧ iter 183 132047693729 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14671965970 ↔ P 132047693729 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14671965970 ≠ iter k 132047693729 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 777: u = 27811 + 777*131072 = 101870755, B = 58677554962, arrivals 204/204. -/
theorem cell16_arrivals :
    iter 204 58677554962 = 1 ∧ iter 204 528097994657 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58677554962 ↔ P 528097994657 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 114, value 119765. -/
theorem cell16_meet : iter 114 58677554962 = iter 114 528097994657 := by
  decide +kernel
/-- Cell 17 at j = 777: u = 224419 + 777*262144 = 203910307, B = 117452336914, arrivals 113/205. -/
theorem cell17_arrivals :
    iter 113 117452336914 = 1 ∧ iter 205 1057071032225 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117452336914 ↔ P 1057071032225 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 117452336914 = iter 204 1057071032225 := by
  decide +kernel
/-- Cell 18 at j = 777: u = 93347 + 777*524288 = 407465123, B = 234699910930, arrivals 122/122. -/
theorem cell18_arrivals :
    iter 122 234699910930 = 1 ∧ iter 122 2112299198369 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234699910930 ↔ P 2112299198369 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 89, value 41492. -/
theorem cell18_meet : iter 89 234699910930 = iter 89 2112299198369 := by
  decide +kernel
/-- Cell 28 at j = 777: u = 409824419 + 777*452984832 = 352379038883, B = 202970326396690, arrivals 230/230. -/
theorem cell28_arrivals :
    iter 230 202970326396690 = 1 ∧ iter 230 1826732937570209 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202970326396690 ↔ P 1826732937570209 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 46, value 10057217537. -/
theorem cell28_meet : iter 46 202970326396690 = iter 46 1826732937570209 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 777: [2, 6, 10, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3584530 ≠ iter k 32260769 ∧
    iter k 57343762 ≠ iter k 516093857 ∧
    iter k 916680466 ≠ iter k 8250124193 ∧
    iter k 1833856786 ≠ iter k 16504711073 ∧
    iter k 7334555410 ≠ iter k 66010998689 ∧
    iter k 14671965970 ≠ iter k 132047693729 :=
  ⟨cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ777
