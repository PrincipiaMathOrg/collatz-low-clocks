set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1741.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1741, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1741 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1741.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1741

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










/-- Cell 0 at j = 1741: u = 0 + 1741*2 = 3482, B = 2005714, arrivals 110/78. -/
theorem cell0_arrivals :
    iter 110 2005714 = 1 ∧ iter 78 18051425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2005714 ↔ P 18051425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 109, value 2. -/
theorem cell0_meet : iter 109 2005714 = iter 109 18051425 := by
  decide +kernel
/-- Cell 1 at j = 1741: u = 1 + 1741*4 = 6965, B = 4011922, arrivals 122/103. -/
theorem cell1_arrivals :
    iter 122 4011922 = 1 ∧ iter 103 36107297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4011922 ↔ P 36107297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4011922 ≠ iter k 36107297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1741: u = 7 + 1741*8 = 13935, B = 8026642, arrivals 112/188. -/
theorem cell2_arrivals :
    iter 112 8026642 = 1 ∧ iter 188 72239777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8026642 ↔ P 72239777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 187, value 2. -/
theorem cell2_meet : iter 187 8026642 = iter 187 72239777 := by
  decide +kernel
/-- Cell 3 at j = 1741: u = 11 + 1741*16 = 27867, B = 16051474, arrivals 81/97. -/
theorem cell3_arrivals :
    iter 81 16051474 = 1 ∧ iter 97 144463265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16051474 ↔ P 144463265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 2. -/
theorem cell3_meet : iter 96 16051474 = iter 96 144463265 := by
  decide +kernel
/-- Cell 4 at j = 1741: u = 19 + 1741*32 = 55731, B = 32101138, arrivals 182/198. -/
theorem cell4_arrivals :
    iter 182 32101138 = 1 ∧ iter 198 288910241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32101138 ↔ P 288910241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 197, value 2. -/
theorem cell4_meet : iter 197 32101138 = iter 197 288910241 := by
  decide +kernel
/-- Cell 5 at j = 1741: u = 3 + 1741*64 = 111427, B = 64182034, arrivals 202/83. -/
theorem cell5_arrivals :
    iter 202 64182034 = 1 ∧ iter 83 577638305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64182034 ↔ P 577638305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64182034 ≠ iter k 577638305 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1741: u = 99 + 1741*128 = 222947, B = 128417554, arrivals 154/154. -/
theorem cell6_arrivals :
    iter 154 128417554 = 1 ∧ iter 154 1155757985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128417554 ↔ P 1155757985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 43, value 37109684. -/
theorem cell6_meet : iter 43 128417554 = iter 43 1155757985 := by
  decide +kernel
/-- Cell 7 at j = 1741: u = 35 + 1741*256 = 445731, B = 256741138, arrivals 85/117. -/
theorem cell7_arrivals :
    iter 85 256741138 = 1 ∧ iter 117 2310670241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256741138 ↔ P 2310670241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 116, value 2. -/
theorem cell7_meet : iter 116 256741138 = iter 116 2310670241 := by
  decide +kernel
/-- Cell 8 at j = 1741: u = 419 + 1741*512 = 891811, B = 513683218, arrivals 118/213. -/
theorem cell8_arrivals :
    iter 118 513683218 = 1 ∧ iter 213 4623148961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513683218 ↔ P 4623148961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 513683218 ≠ iter k 4623148961 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1741: u = 675 + 1741*1024 = 1783459, B = 1027272466, arrivals 187/187. -/
theorem cell9_arrivals :
    iter 187 1027272466 = 1 ∧ iter 187 9245452193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1027272466 ↔ P 9245452193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 70, value 43535. -/
theorem cell9_meet : iter 70 1027272466 = iter 70 9245452193 := by
  decide +kernel
/-- Cell 10 at j = 1741: u = 163 + 1741*2048 = 3565731, B = 2053861138, arrivals 142/142. -/
theorem cell10_arrivals :
    iter 142 2053861138 = 1 ∧ iter 142 18484750241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2053861138 ↔ P 18484750241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 35, value 7719383. -/
theorem cell10_meet : iter 35 2053861138 = iter 35 18484750241 := by
  decide +kernel
/-- Cell 11 at j = 1741: u = 1187 + 1741*4096 = 7132323, B = 4108218130, arrivals 189/189. -/
theorem cell11_arrivals :
    iter 189 4108218130 = 1 ∧ iter 189 36973963169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4108218130 ↔ P 36973963169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 59, value 39617327. -/
theorem cell11_meet : iter 59 4108218130 = iter 59 36973963169 := by
  decide +kernel
/-- Cell 12 at j = 1741: u = 7331 + 1741*8192 = 14269603, B = 8219291410, arrivals 198/160. -/
theorem cell12_arrivals :
    iter 198 8219291410 = 1 ∧ iter 160 73973622689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8219291410 ↔ P 73973622689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 197, value 2. -/
theorem cell12_meet : iter 197 8219291410 = iter 197 73973622689 := by
  decide +kernel
/-- Cell 13 at j = 1741: u = 3235 + 1741*16384 = 28527779, B = 16432000786, arrivals 123/123. -/
theorem cell13_arrivals :
    iter 123 16432000786 = 1 ∧ iter 123 147888007073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16432000786 ↔ P 147888007073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 53, value 1545725. -/
theorem cell13_meet : iter 53 16432000786 = iter 53 147888007073 := by
  decide +kernel
/-- Cell 14 at j = 1741: u = 11427 + 1741*32768 = 57060515, B = 32866856722, arrivals 162/200. -/
theorem cell14_arrivals :
    iter 162 32866856722 = 1 ∧ iter 200 295801710497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32866856722 ↔ P 295801710497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 199, value 2. -/
theorem cell14_meet : iter 199 32866856722 = iter 199 295801710497 := by
  decide +kernel
/-- Cell 16 at j = 1741: u = 27811 + 1741*131072 = 228224163, B = 131457117970, arrivals 126/126. -/
theorem cell16_arrivals :
    iter 126 131457117970 = 1 ∧ iter 126 1183114061729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131457117970 ↔ P 1183114061729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 36, value 82346348. -/
theorem cell16_meet : iter 36 131457117970 = iter 36 1183114061729 := by
  decide +kernel
/-- Cell 17 at j = 1741: u = 224419 + 1741*262144 = 456617123, B = 263011462930, arrivals 95/165. -/
theorem cell17_arrivals :
    iter 95 263011462930 = 1 ∧ iter 165 2367103166369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263011462930 ↔ P 2367103166369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 164, value 2. -/
theorem cell17_meet : iter 164 263011462930 = iter 164 2367103166369 := by
  decide +kernel
/-- Cell 18 at j = 1741: u = 93347 + 1741*524288 = 912878755, B = 525818162962, arrivals 128/261. -/
theorem cell18_arrivals :
    iter 128 525818162962 = 1 ∧ iter 261 4732363466657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525818162962 ↔ P 4732363466657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 525818162962 ≠ iter k 4732363466657 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1741: u = 409824419 + 1741*452984832 = 789056416931, B = 454496496152338, arrivals 201/201. -/
theorem cell28_arrivals :
    iter 201 454496496152338 = 1 ∧ iter 201 4090468465371041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 454496496152338 ↔ P 4090468465371041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 178, value 1154. -/
theorem cell28_meet : iter 178 454496496152338 = iter 178 4090468465371041 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1741: [1, 5, 8, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4011922 ≠ iter k 36107297 ∧
    iter k 64182034 ≠ iter k 577638305 ∧
    iter k 513683218 ≠ iter k 4623148961 ∧
    iter k 525818162962 ≠ iter k 4732363466657 :=
  ⟨cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1741
