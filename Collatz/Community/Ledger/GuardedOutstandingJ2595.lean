set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2595.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2595, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2595 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2595.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2595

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










/-- Cell 0 at j = 2595: u = 0 + 2595*2 = 5190, B = 2989522, arrivals 139/120. -/
theorem cell0_arrivals :
    iter 139 2989522 = 1 ∧ iter 120 26905697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2989522 ↔ P 26905697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2989522 ≠ iter k 26905697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2595: u = 1 + 2595*4 = 10381, B = 5979538, arrivals 94/140. -/
theorem cell1_arrivals :
    iter 94 5979538 = 1 ∧ iter 140 53815841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5979538 ↔ P 53815841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 139, value 2. -/
theorem cell1_meet : iter 139 5979538 = iter 139 53815841 := by
  decide +kernel
/-- Cell 2 at j = 2595: u = 7 + 2595*8 = 20767, B = 11961874, arrivals 149/206. -/
theorem cell2_arrivals :
    iter 149 11961874 = 1 ∧ iter 206 107656865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11961874 ↔ P 107656865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11961874 ≠ iter k 107656865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2595: u = 11 + 2595*16 = 41531, B = 23921938, arrivals 226/161. -/
theorem cell3_arrivals :
    iter 226 23921938 = 1 ∧ iter 161 215297441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23921938 ↔ P 215297441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23921938 ≠ iter k 215297441 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2595: u = 19 + 2595*32 = 83059, B = 47842066, arrivals 143/197. -/
theorem cell4_arrivals :
    iter 143 47842066 = 1 ∧ iter 197 430578593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47842066 ↔ P 430578593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 196, value 2. -/
theorem cell4_meet : iter 196 47842066 = iter 196 430578593 := by
  decide +kernel
/-- Cell 5 at j = 2595: u = 3 + 2595*64 = 166083, B = 95663890, arrivals 247/190. -/
theorem cell5_arrivals :
    iter 247 95663890 = 1 ∧ iter 190 860975009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95663890 ↔ P 860975009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 95663890 ≠ iter k 860975009 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2595: u = 99 + 2595*128 = 332259, B = 191381266, arrivals 145/83. -/
theorem cell6_arrivals :
    iter 145 191381266 = 1 ∧ iter 83 1722431393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191381266 ↔ P 1722431393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 191381266 = iter 144 1722431393 := by
  decide +kernel
/-- Cell 7 at j = 2595: u = 35 + 2595*256 = 664355, B = 382668562, arrivals 211/173. -/
theorem cell7_arrivals :
    iter 211 382668562 = 1 ∧ iter 173 3444017057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382668562 ↔ P 3444017057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 210, value 2. -/
theorem cell7_meet : iter 210 382668562 = iter 210 3444017057 := by
  decide +kernel
/-- Cell 8 at j = 2595: u = 419 + 2595*512 = 1329059, B = 765538066, arrivals 109/90. -/
theorem cell8_arrivals :
    iter 109 765538066 = 1 ∧ iter 90 6889842593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 765538066 ↔ P 6889842593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 765538066 ≠ iter k 6889842593 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2595: u = 675 + 2595*1024 = 2657955, B = 1530982162, arrivals 175/194. -/
theorem cell9_arrivals :
    iter 175 1530982162 = 1 ∧ iter 194 13778839457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1530982162 ↔ P 13778839457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1530982162 ≠ iter k 13778839457 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2595: u = 163 + 2595*2048 = 5314723, B = 3061280530, arrivals 122/119. -/
theorem cell10_arrivals :
    iter 122 3061280530 = 1 ∧ iter 119 27551524769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3061280530 ↔ P 27551524769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3061280530 ≠ iter k 27551524769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2595: u = 1187 + 2595*4096 = 10630307, B = 6123056914, arrivals 215/196. -/
theorem cell11_arrivals :
    iter 215 6123056914 = 1 ∧ iter 196 55107512225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6123056914 ↔ P 55107512225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6123056914 ≠ iter k 55107512225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2595: u = 7331 + 2595*8192 = 21265571, B = 12248968978, arrivals 151/151. -/
theorem cell12_arrivals :
    iter 151 12248968978 = 1 ∧ iter 151 110240720801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12248968978 ↔ P 110240720801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 145, value 20. -/
theorem cell12_meet : iter 145 12248968978 = iter 145 110240720801 := by
  decide +kernel
/-- Cell 13 at j = 2595: u = 3235 + 2595*16384 = 42519715, B = 24491355922, arrivals 198/198. -/
theorem cell13_arrivals :
    iter 198 24491355922 = 1 ∧ iter 198 220422203297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24491355922 ↔ P 220422203297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 132, value 47. -/
theorem cell13_meet : iter 132 24491355922 = iter 132 220422203297 := by
  decide +kernel
/-- Cell 14 at j = 2595: u = 11427 + 2595*32768 = 85044387, B = 48985566994, arrivals 218/180. -/
theorem cell14_arrivals :
    iter 218 48985566994 = 1 ∧ iter 180 440870102945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48985566994 ↔ P 440870102945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 217, value 2. -/
theorem cell14_meet : iter 217 48985566994 = iter 217 440870102945 := by
  decide +kernel
/-- Cell 16 at j = 2595: u = 27811 + 2595*131072 = 340159651, B = 195931959058, arrivals 220/220. -/
theorem cell16_arrivals :
    iter 220 195931959058 = 1 ∧ iter 220 1763387631521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195931959058 ↔ P 1763387631521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 581850911. -/
theorem cell16_meet : iter 29 195931959058 = iter 29 1763387631521 := by
  decide +kernel
/-- Cell 17 at j = 2595: u = 224419 + 2595*262144 = 680488099, B = 391961145106, arrivals 118/202. -/
theorem cell17_arrivals :
    iter 118 391961145106 = 1 ∧ iter 202 3527650305953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391961145106 ↔ P 3527650305953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 391961145106 = iter 201 3527650305953 := by
  decide +kernel
/-- Cell 18 at j = 2595: u = 93347 + 2595*524288 = 1360620707, B = 783717527314, arrivals 138/211. -/
theorem cell18_arrivals :
    iter 138 783717527314 = 1 ∧ iter 211 7053457745825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783717527314 ↔ P 7053457745825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 783717527314 ≠ iter k 7053457745825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2595: u = 409824419 + 2595*452984832 = 1175905463459, B = 677321546952466, arrivals 200/292. -/
theorem cell28_arrivals :
    iter 200 677321546952466 = 1 ∧ iter 292 6095893922572193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 677321546952466 ↔ P 6095893922572193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 677321546952466 = iter 291 6095893922572193 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2595: [0, 2, 3, 5, 8, 9, 10, 11, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2989522 ≠ iter k 26905697 ∧
    iter k 11961874 ≠ iter k 107656865 ∧
    iter k 23921938 ≠ iter k 215297441 ∧
    iter k 95663890 ≠ iter k 860975009 ∧
    iter k 765538066 ≠ iter k 6889842593 ∧
    iter k 1530982162 ≠ iter k 13778839457 ∧
    iter k 3061280530 ≠ iter k 27551524769 ∧
    iter k 6123056914 ≠ iter k 55107512225 ∧
    iter k 783717527314 ≠ iter k 7053457745825 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2595
