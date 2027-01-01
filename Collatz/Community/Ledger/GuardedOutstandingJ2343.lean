set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2343.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2343, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2343 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2343.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2343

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










/-- Cell 0 at j = 2343: u = 0 + 2343*2 = 4686, B = 2699218, arrivals 96/142. -/
theorem cell0_arrivals :
    iter 96 2699218 = 1 ∧ iter 142 24292961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2699218 ↔ P 24292961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 141, value 2. -/
theorem cell0_meet : iter 141 2699218 = iter 141 24292961 := by
  decide +kernel
/-- Cell 1 at j = 2343: u = 1 + 2343*4 = 9373, B = 5398930, arrivals 124/124. -/
theorem cell1_arrivals :
    iter 124 5398930 = 1 ∧ iter 124 48590369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5398930 ↔ P 48590369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 41, value 2855. -/
theorem cell1_meet : iter 41 5398930 = iter 41 48590369 := by
  decide +kernel
/-- Cell 2 at j = 2343: u = 7 + 2343*8 = 18751, B = 10800658, arrivals 79/79. -/
theorem cell2_arrivals :
    iter 79 10800658 = 1 ∧ iter 79 97205921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10800658 ↔ P 97205921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 27, value 1154675. -/
theorem cell2_meet : iter 27 10800658 = iter 27 97205921 := by
  decide +kernel
/-- Cell 3 at j = 2343: u = 11 + 2343*16 = 37499, B = 21599506, arrivals 88/237. -/
theorem cell3_arrivals :
    iter 88 21599506 = 1 ∧ iter 237 194395553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21599506 ↔ P 194395553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21599506 ≠ iter k 194395553 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2343: u = 19 + 2343*32 = 74995, B = 43197202, arrivals 97/135. -/
theorem cell4_arrivals :
    iter 97 43197202 = 1 ∧ iter 135 388774817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43197202 ↔ P 388774817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 134, value 2. -/
theorem cell4_meet : iter 134 43197202 = iter 134 388774817 := by
  decide +kernel
/-- Cell 5 at j = 2343: u = 3 + 2343*64 = 149955, B = 86374162, arrivals 117/101. -/
theorem cell5_arrivals :
    iter 117 86374162 = 1 ∧ iter 101 777367457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86374162 ↔ P 777367457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 116, value 2. -/
theorem cell5_meet : iter 116 86374162 = iter 116 777367457 := by
  decide +kernel
/-- Cell 6 at j = 2343: u = 99 + 2343*128 = 300003, B = 172801810, arrivals 151/129. -/
theorem cell6_arrivals :
    iter 151 172801810 = 1 ∧ iter 129 1555216289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172801810 ↔ P 1555216289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 150, value 2. -/
theorem cell6_meet : iter 150 172801810 = iter 150 1555216289 := by
  decide +kernel
/-- Cell 7 at j = 2343: u = 35 + 2343*256 = 599843, B = 345509650, arrivals 141/149. -/
theorem cell7_arrivals :
    iter 141 345509650 = 1 ∧ iter 149 3109586849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 345509650 ↔ P 3109586849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 148, value 2. -/
theorem cell7_meet : iter 148 345509650 = iter 148 3109586849 := by
  decide +kernel
/-- Cell 8 at j = 2343: u = 419 + 2343*512 = 1200035, B = 691220242, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 691220242 = 1 ∧ iter 131 6220982177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 691220242 ↔ P 6220982177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 52, value 4817. -/
theorem cell8_meet : iter 52 691220242 = iter 52 6220982177 := by
  decide +kernel
/-- Cell 9 at j = 2343: u = 675 + 2343*1024 = 2399907, B = 1382346514, arrivals 94/102. -/
theorem cell9_arrivals :
    iter 94 1382346514 = 1 ∧ iter 102 12441118625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1382346514 ↔ P 12441118625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 101, value 2. -/
theorem cell9_meet : iter 101 1382346514 = iter 101 12441118625 := by
  decide +kernel
/-- Cell 10 at j = 2343: u = 163 + 2343*2048 = 4798627, B = 2764009234, arrivals 171/171. -/
theorem cell10_arrivals :
    iter 171 2764009234 = 1 ∧ iter 171 24876083105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2764009234 ↔ P 24876083105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 47, value 1848926. -/
theorem cell10_meet : iter 47 2764009234 = iter 47 24876083105 := by
  decide +kernel
/-- Cell 11 at j = 2343: u = 1187 + 2343*4096 = 9598115, B = 5528514322, arrivals 115/188. -/
theorem cell11_arrivals :
    iter 115 5528514322 = 1 ∧ iter 188 49756628897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5528514322 ↔ P 49756628897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5528514322 ≠ iter k 49756628897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2343: u = 7331 + 2343*8192 = 19201187, B = 11059883794, arrivals 157/189. -/
theorem cell12_arrivals :
    iter 157 11059883794 = 1 ∧ iter 189 99538954145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11059883794 ↔ P 99538954145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11059883794 = iter 188 99538954145 := by
  decide +kernel
/-- Cell 13 at j = 2343: u = 3235 + 2343*16384 = 38390947, B = 22113185554, arrivals 285/247. -/
theorem cell13_arrivals :
    iter 285 22113185554 = 1 ∧ iter 247 199018669985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22113185554 ↔ P 199018669985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 284, value 2. -/
theorem cell13_meet : iter 284 22113185554 = iter 284 199018669985 := by
  decide +kernel
/-- Cell 14 at j = 2343: u = 11427 + 2343*32768 = 76786851, B = 44229226258, arrivals 248/175. -/
theorem cell14_arrivals :
    iter 248 44229226258 = 1 ∧ iter 175 398063036321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44229226258 ↔ P 398063036321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44229226258 ≠ iter k 398063036321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2343: u = 27811 + 2343*131072 = 307129507, B = 176906596114, arrivals 193/193. -/
theorem cell16_arrivals :
    iter 193 176906596114 = 1 ∧ iter 193 1592159365025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176906596114 ↔ P 1592159365025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 262676045. -/
theorem cell16_meet : iter 30 176906596114 = iter 30 1592159365025 := by
  decide +kernel
/-- Cell 17 at j = 2343: u = 224419 + 2343*262144 = 614427811, B = 353910419218, arrivals 140/186. -/
theorem cell17_arrivals :
    iter 140 353910419218 = 1 ∧ iter 186 3185193772961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 353910419218 ↔ P 3185193772961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 185, value 2. -/
theorem cell17_meet : iter 185 353910419218 = iter 185 3185193772961 := by
  decide +kernel
/-- Cell 18 at j = 2343: u = 93347 + 2343*524288 = 1228500131, B = 707616075538, arrivals 149/195. -/
theorem cell18_arrivals :
    iter 149 707616075538 = 1 ∧ iter 195 6368544679841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707616075538 ↔ P 6368544679841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 194, value 2. -/
theorem cell18_meet : iter 194 707616075538 = iter 194 6368544679841 := by
  decide +kernel
/-- Cell 28 at j = 2343: u = 409824419 + 2343*452984832 = 1061753285795, B = 611569892618002, arrivals 154/154. -/
theorem cell28_arrivals :
    iter 154 611569892618002 = 1 ∧ iter 154 5504129033562017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 611569892618002 ↔ P 5504129033562017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 40404536354. -/
theorem cell28_meet : iter 44 611569892618002 = iter 44 5504129033562017 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 2343: [3, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 21599506 ≠ iter k 194395553 ∧
    iter k 5528514322 ≠ iter k 49756628897 ∧
    iter k 44229226258 ≠ iter k 398063036321 :=
  ⟨cell3_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2343
