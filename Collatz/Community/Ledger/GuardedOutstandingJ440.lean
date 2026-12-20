set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 440.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 440, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 440 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 440.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ440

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










/-- Cell 0 at j = 440: u = 0 + 440*2 = 880, B = 506962, arrivals 119/119. -/
theorem cell0_arrivals :
    iter 119 506962 = 1 ∧ iter 119 4562657 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 506962 ↔ P 4562657 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 96353. -/
theorem cell0_meet : iter 23 506962 = iter 23 4562657 := by
  decide +kernel
/-- Cell 1 at j = 440: u = 1 + 440*4 = 1761, B = 1014418, arrivals 47/90. -/
theorem cell1_arrivals :
    iter 47 1014418 = 1 ∧ iter 90 9129761 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1014418 ↔ P 9129761 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1014418 ≠ iter k 9129761 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 440: u = 7 + 440*8 = 3527, B = 2031634, arrivals 59/129. -/
theorem cell2_arrivals :
    iter 59 2031634 = 1 ∧ iter 129 18284705 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2031634 ↔ P 18284705 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 128, value 2. -/
theorem cell2_meet : iter 128 2031634 = iter 128 18284705 := by
  decide +kernel
/-- Cell 3 at j = 440: u = 11 + 440*16 = 7051, B = 4061458, arrivals 60/111. -/
theorem cell3_arrivals :
    iter 60 4061458 = 1 ∧ iter 111 36553121 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4061458 ↔ P 36553121 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 4061458 ≠ iter k 36553121 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 440: u = 19 + 440*32 = 14099, B = 8121106, arrivals 112/93. -/
theorem cell4_arrivals :
    iter 112 8121106 = 1 ∧ iter 93 73089953 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8121106 ↔ P 73089953 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 8121106 ≠ iter k 73089953 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 440: u = 3 + 440*64 = 28163, B = 16221970, arrivals 113/162. -/
theorem cell5_arrivals :
    iter 113 16221970 = 1 ∧ iter 162 145997729 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16221970 ↔ P 145997729 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 16221970 ≠ iter k 145997729 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 440: u = 99 + 440*128 = 56419, B = 32497426, arrivals 95/125. -/
theorem cell6_arrivals :
    iter 95 32497426 = 1 ∧ iter 125 292476833 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32497426 ↔ P 292476833 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 32497426 = iter 124 292476833 := by
  decide +kernel
/-- Cell 7 at j = 440: u = 35 + 440*256 = 112675, B = 64900882, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 64900882 = 1 ∧ iter 118 584107937 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64900882 ↔ P 584107937 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 6497417. -/
theorem cell7_meet : iter 16 64900882 = iter 16 584107937 := by
  decide +kernel
/-- Cell 8 at j = 440: u = 419 + 440*512 = 225699, B = 130002706, arrivals 116/116. -/
theorem cell8_arrivals :
    iter 116 130002706 = 1 ∧ iter 116 1170024353 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130002706 ↔ P 1170024353 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 9761213. -/
theorem cell8_meet : iter 18 130002706 = iter 18 1170024353 := by
  decide +kernel
/-- Cell 9 at j = 440: u = 675 + 440*1024 = 451235, B = 259911442, arrivals 201/155. -/
theorem cell9_arrivals :
    iter 201 259911442 = 1 ∧ iter 155 2339202977 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259911442 ↔ P 2339202977 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 259911442 = iter 200 2339202977 := by
  decide +kernel
/-- Cell 10 at j = 440: u = 163 + 440*2048 = 901283, B = 519139090, arrivals 129/240. -/
theorem cell10_arrivals :
    iter 129 519139090 = 1 ∧ iter 240 4672251809 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519139090 ↔ P 4672251809 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 519139090 ≠ iter k 4672251809 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 440: u = 1187 + 440*4096 = 1803427, B = 1038774034, arrivals 184/122. -/
theorem cell11_arrivals :
    iter 184 1038774034 = 1 ∧ iter 122 9348966305 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038774034 ↔ P 9348966305 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 183, value 2. -/
theorem cell11_meet : iter 183 1038774034 = iter 183 9348966305 := by
  decide +kernel
/-- Cell 12 at j = 440: u = 7331 + 440*8192 = 3611811, B = 2080403218, arrivals 158/158. -/
theorem cell12_arrivals :
    iter 158 2080403218 = 1 ∧ iter 158 18723628961 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2080403218 ↔ P 18723628961 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 62, value 30962. -/
theorem cell12_meet : iter 62 2080403218 = iter 62 18723628961 := by
  decide +kernel
/-- Cell 13 at j = 440: u = 3235 + 440*16384 = 7212195, B = 4154224402, arrivals 159/251. -/
theorem cell13_arrivals :
    iter 159 4154224402 = 1 ∧ iter 251 37388019617 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4154224402 ↔ P 37388019617 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 250, value 2. -/
theorem cell13_meet : iter 250 4154224402 = iter 250 37388019617 := by
  decide +kernel
/-- Cell 14 at j = 440: u = 11427 + 440*32768 = 14429347, B = 8311303954, arrivals 160/160. -/
theorem cell14_arrivals :
    iter 160 8311303954 = 1 ∧ iter 160 74801735585 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8311303954 ↔ P 74801735585 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 61, value 247376. -/
theorem cell14_meet : iter 61 8311303954 = iter 61 74801735585 := by
  decide +kernel
/-- Cell 16 at j = 440: u = 27811 + 440*131072 = 57699491, B = 33234906898, arrivals 124/189. -/
theorem cell16_arrivals :
    iter 124 33234906898 = 1 ∧ iter 189 299114162081 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33234906898 ↔ P 299114162081 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 33234906898 ≠ iter k 299114162081 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 440: u = 224419 + 440*262144 = 115567779, B = 66567040786, arrivals 182/182. -/
theorem cell17_arrivals :
    iter 182 66567040786 = 1 ∧ iter 182 599103367073 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66567040786 ↔ P 599103367073 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 62, value 990641. -/
theorem cell17_meet : iter 62 66567040786 = iter 62 599103367073 := by
  decide +kernel
/-- Cell 18 at j = 440: u = 93347 + 440*524288 = 230780067, B = 132929318674, arrivals 137/248. -/
theorem cell18_arrivals :
    iter 137 132929318674 = 1 ∧ iter 248 1196363868065 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132929318674 ↔ P 1196363868065 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 132929318674 ≠ iter k 1196363868065 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 440: u = 409824419 + 440*452984832 = 199723150499, B = 115040534687506, arrivals 150/150. -/
theorem cell28_arrivals :
    iter 150 115040534687506 = 1 ∧ iter 150 1035364812187553 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115040534687506 ↔ P 1035364812187553 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 63, value 285335822. -/
theorem cell28_meet : iter 63 115040534687506 = iter 63 1035364812187553 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 440: [1, 3, 4, 5, 10, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1014418 ≠ iter k 9129761 ∧
    iter k 4061458 ≠ iter k 36553121 ∧
    iter k 8121106 ≠ iter k 73089953 ∧
    iter k 16221970 ≠ iter k 145997729 ∧
    iter k 519139090 ≠ iter k 4672251809 ∧
    iter k 33234906898 ≠ iter k 299114162081 ∧
    iter k 132929318674 ≠ iter k 1196363868065 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell10_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ440
