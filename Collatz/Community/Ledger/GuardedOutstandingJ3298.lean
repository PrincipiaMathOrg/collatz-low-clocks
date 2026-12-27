set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3298.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3298, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3298 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3298.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3298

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










/-- Cell 0 at j = 3298: u = 0 + 3298*2 = 6596, B = 3799378, arrivals 103/106. -/
theorem cell0_arrivals :
    iter 103 3799378 = 1 ∧ iter 106 34194401 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3799378 ↔ P 34194401 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3799378 ≠ iter k 34194401 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3298: u = 1 + 3298*4 = 13193, B = 7599250, arrivals 161/161. -/
theorem cell1_arrivals :
    iter 161 7599250 = 1 ∧ iter 161 68393249 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7599250 ↔ P 68393249 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 43, value 81335. -/
theorem cell1_meet : iter 43 7599250 = iter 43 68393249 := by
  decide +kernel
/-- Cell 2 at j = 3298: u = 7 + 3298*8 = 26391, B = 15201298, arrivals 105/124. -/
theorem cell2_arrivals :
    iter 105 15201298 = 1 ∧ iter 124 136811681 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15201298 ↔ P 136811681 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15201298 ≠ iter k 136811681 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3298: u = 11 + 3298*16 = 52779, B = 30400786, arrivals 190/190. -/
theorem cell3_arrivals :
    iter 190 30400786 = 1 ∧ iter 190 273607073 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30400786 ↔ P 273607073 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 63, value 494723. -/
theorem cell3_meet : iter 63 30400786 = iter 63 273607073 := by
  decide +kernel
/-- Cell 4 at j = 3298: u = 19 + 3298*32 = 105555, B = 60799762, arrivals 191/164. -/
theorem cell4_arrivals :
    iter 191 60799762 = 1 ∧ iter 164 547197857 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60799762 ↔ P 547197857 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 60799762 ≠ iter k 547197857 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3298: u = 3 + 3298*64 = 211075, B = 121579282, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 121579282 = 1 ∧ iter 108 1094213537 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121579282 ↔ P 1094213537 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 59, value 4826. -/
theorem cell5_meet : iter 59 121579282 = iter 59 1094213537 := by
  decide +kernel
/-- Cell 6 at j = 3298: u = 99 + 3298*128 = 422243, B = 243212050, arrivals 166/93. -/
theorem cell6_arrivals :
    iter 166 243212050 = 1 ∧ iter 93 2188908449 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243212050 ↔ P 2188908449 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 243212050 ≠ iter k 2188908449 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3298: u = 35 + 3298*256 = 844323, B = 486330130, arrivals 132/102. -/
theorem cell7_arrivals :
    iter 132 486330130 = 1 ∧ iter 102 4376971169 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486330130 ↔ P 4376971169 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 131, value 2. -/
theorem cell7_meet : iter 131 486330130 = iter 131 4376971169 := by
  decide +kernel
/-- Cell 8 at j = 3298: u = 419 + 3298*512 = 1688995, B = 972861202, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 972861202 = 1 ∧ iter 111 8755750817 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972861202 ↔ P 8755750817 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 33, value 14625893. -/
theorem cell8_meet : iter 33 972861202 = iter 33 8755750817 := by
  decide +kernel
/-- Cell 9 at j = 3298: u = 675 + 3298*1024 = 3377827, B = 1945628434, arrivals 169/134. -/
theorem cell9_arrivals :
    iter 169 1945628434 = 1 ∧ iter 134 17510655905 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1945628434 ↔ P 17510655905 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1945628434 ≠ iter k 17510655905 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3298: u = 163 + 3298*2048 = 6754467, B = 3890573074, arrivals 116/181. -/
theorem cell10_arrivals :
    iter 116 3890573074 = 1 ∧ iter 181 35015157665 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3890573074 ↔ P 35015157665 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3890573074 ≠ iter k 35015157665 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3298: u = 1187 + 3298*4096 = 13509795, B = 7781642002, arrivals 136/182. -/
theorem cell11_arrivals :
    iter 136 7781642002 = 1 ∧ iter 182 70034778017 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7781642002 ↔ P 70034778017 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 7781642002 = iter 181 70034778017 := by
  decide +kernel
/-- Cell 12 at j = 3298: u = 7331 + 3298*8192 = 27024547, B = 15566139154, arrivals 172/172. -/
theorem cell12_arrivals :
    iter 172 15566139154 = 1 ∧ iter 172 140095252385 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15566139154 ↔ P 140095252385 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 50, value 3904733. -/
theorem cell12_meet : iter 50 15566139154 = iter 50 140095252385 := by
  decide +kernel
/-- Cell 13 at j = 3298: u = 3235 + 3298*16384 = 54037667, B = 31125696274, arrivals 173/257. -/
theorem cell13_arrivals :
    iter 173 31125696274 = 1 ∧ iter 257 280131266465 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31125696274 ↔ P 280131266465 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 256, value 2. -/
theorem cell13_meet : iter 256 31125696274 = iter 256 280131266465 := by
  decide +kernel
/-- Cell 14 at j = 3298: u = 11427 + 3298*32768 = 108080291, B = 62254247698, arrivals 174/269. -/
theorem cell14_arrivals :
    iter 174 62254247698 = 1 ∧ iter 269 560288229281 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62254247698 ↔ P 560288229281 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62254247698 ≠ iter k 560288229281 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3298: u = 27811 + 3298*131072 = 432303267, B = 249006681874, arrivals 176/176. -/
theorem cell16_arrivals :
    iter 176 249006681874 = 1 ∧ iter 176 2241060136865 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249006681874 ↔ P 2241060136865 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 554598515. -/
theorem cell16_meet : iter 31 249006681874 = iter 31 2241060136865 := by
  decide +kernel
/-- Cell 17 at j = 3298: u = 224419 + 3298*262144 = 864775331, B = 498110590738, arrivals 272/204. -/
theorem cell17_arrivals :
    iter 272 498110590738 = 1 ∧ iter 204 4482995316641 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498110590738 ↔ P 4482995316641 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 271, value 2. -/
theorem cell17_meet : iter 271 498110590738 = iter 271 4482995316641 := by
  decide +kernel
/-- Cell 18 at j = 3298: u = 93347 + 3298*524288 = 1729195171, B = 996016418578, arrivals 270/143. -/
theorem cell18_arrivals :
    iter 270 996016418578 = 1 ∧ iter 143 8964147767201 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996016418578 ↔ P 8964147767201 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 996016418578 ≠ iter k 8964147767201 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3298: u = 409824419 + 3298*452984832 = 1494353800355, B = 860747789004562, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 860747789004562 = 1 ∧ iter 210 7746730101041057 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 860747789004562 ↔ P 7746730101041057 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 81, value 4328091722. -/
theorem cell28_meet : iter 81 860747789004562 = iter 81 7746730101041057 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3298: [0, 2, 4, 6, 9, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3799378 ≠ iter k 34194401 ∧
    iter k 15201298 ≠ iter k 136811681 ∧
    iter k 60799762 ≠ iter k 547197857 ∧
    iter k 243212050 ≠ iter k 2188908449 ∧
    iter k 1945628434 ≠ iter k 17510655905 ∧
    iter k 3890573074 ≠ iter k 35015157665 ∧
    iter k 62254247698 ≠ iter k 560288229281 ∧
    iter k 996016418578 ≠ iter k 8964147767201 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3298
