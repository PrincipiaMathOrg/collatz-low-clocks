set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2366.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2366, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2366 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2366.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2366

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










/-- Cell 0 at j = 2366: u = 0 + 2366*2 = 4732, B = 2725714, arrivals 104/150. -/
theorem cell0_arrivals :
    iter 104 2725714 = 1 ∧ iter 150 24531425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2725714 ↔ P 24531425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 149, value 2. -/
theorem cell0_meet : iter 149 2725714 = iter 149 24531425 := by
  decide +kernel
/-- Cell 1 at j = 2366: u = 1 + 2366*4 = 9465, B = 5451922, arrivals 67/75. -/
theorem cell1_arrivals :
    iter 67 5451922 = 1 ∧ iter 75 49067297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5451922 ↔ P 49067297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 74, value 2. -/
theorem cell1_meet : iter 74 5451922 = iter 74 49067297 := by
  decide +kernel
/-- Cell 2 at j = 2366: u = 7 + 2366*8 = 18935, B = 10906642, arrivals 79/133. -/
theorem cell2_arrivals :
    iter 79 10906642 = 1 ∧ iter 133 98159777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10906642 ↔ P 98159777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 10906642 = iter 132 98159777 := by
  decide +kernel
/-- Cell 3 at j = 2366: u = 11 + 2366*16 = 37867, B = 21811474, arrivals 115/115. -/
theorem cell3_arrivals :
    iter 115 21811474 = 1 ∧ iter 115 196303265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21811474 ↔ P 196303265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 60, value 35057. -/
theorem cell3_meet : iter 60 21811474 = iter 60 196303265 := by
  decide +kernel
/-- Cell 4 at j = 2366: u = 19 + 2366*32 = 75731, B = 43621138, arrivals 78/154. -/
theorem cell4_arrivals :
    iter 78 43621138 = 1 ∧ iter 154 392590241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43621138 ↔ P 392590241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 43621138 = iter 153 392590241 := by
  decide +kernel
/-- Cell 5 at j = 2366: u = 3 + 2366*64 = 151427, B = 87222034, arrivals 201/201. -/
theorem cell5_arrivals :
    iter 201 87222034 = 1 ∧ iter 201 784998305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87222034 ↔ P 784998305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 80, value 7895. -/
theorem cell5_meet : iter 80 87222034 = iter 80 784998305 := by
  decide +kernel
/-- Cell 6 at j = 2366: u = 99 + 2366*128 = 302947, B = 174497554, arrivals 118/110. -/
theorem cell6_arrivals :
    iter 118 174497554 = 1 ∧ iter 110 1570477985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174497554 ↔ P 1570477985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 117, value 2. -/
theorem cell6_meet : iter 117 174497554 = iter 117 1570477985 := by
  decide +kernel
/-- Cell 7 at j = 2366: u = 35 + 2366*256 = 605731, B = 348901138, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 348901138 = 1 ∧ iter 119 3140110241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 348901138 ↔ P 3140110241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 29, value 1036118. -/
theorem cell7_meet : iter 29 348901138 = iter 29 3140110241 := by
  decide +kernel
/-- Cell 8 at j = 2366: u = 419 + 2366*512 = 1211811, B = 698003218, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 698003218 = 1 ∧ iter 112 6282028961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698003218 ↔ P 6282028961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 78614030. -/
theorem cell8_meet : iter 19 698003218 = iter 19 6282028961 := by
  decide +kernel
/-- Cell 9 at j = 2366: u = 675 + 2366*1024 = 2423459, B = 1395912466, arrivals 121/197. -/
theorem cell9_arrivals :
    iter 121 1395912466 = 1 ∧ iter 197 12563212193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1395912466 ↔ P 12563212193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 196, value 2. -/
theorem cell9_meet : iter 196 1395912466 = iter 196 12563212193 := by
  decide +kernel
/-- Cell 10 at j = 2366: u = 163 + 2366*2048 = 4845731, B = 2791141138, arrivals 114/198. -/
theorem cell10_arrivals :
    iter 114 2791141138 = 1 ∧ iter 198 25120270241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2791141138 ↔ P 25120270241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 197, value 2. -/
theorem cell10_meet : iter 197 2791141138 = iter 197 25120270241 := by
  decide +kernel
/-- Cell 11 at j = 2366: u = 1187 + 2366*4096 = 9692323, B = 5582778130, arrivals 77/226. -/
theorem cell11_arrivals :
    iter 77 5582778130 = 1 ∧ iter 226 50245003169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5582778130 ↔ P 50245003169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5582778130 ≠ iter k 50245003169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2366: u = 7331 + 2366*8192 = 19389603, B = 11168411410, arrivals 154/116. -/
theorem cell12_arrivals :
    iter 154 11168411410 = 1 ∧ iter 116 100515702689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11168411410 ↔ P 100515702689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 11168411410 = iter 153 100515702689 := by
  decide +kernel
/-- Cell 13 at j = 2366: u = 3235 + 2366*16384 = 38767779, B = 22330240786, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 22330240786 = 1 ∧ iter 163 200972167073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22330240786 ↔ P 200972167073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 902. -/
theorem cell13_meet : iter 126 22330240786 = iter 126 200972167073 := by
  decide +kernel
/-- Cell 14 at j = 2366: u = 11427 + 2366*32768 = 77540515, B = 44663336722, arrivals 145/118. -/
theorem cell14_arrivals :
    iter 145 44663336722 = 1 ∧ iter 118 401970030497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44663336722 ↔ P 401970030497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 44663336722 ≠ iter k 401970030497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2366: u = 27811 + 2366*131072 = 310144163, B = 178643037970, arrivals 226/142. -/
theorem cell16_arrivals :
    iter 226 178643037970 = 1 ∧ iter 142 1607787341729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178643037970 ↔ P 1607787341729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 225, value 2. -/
theorem cell16_meet : iter 225 178643037970 = iter 225 1607787341729 := by
  decide +kernel
/-- Cell 17 at j = 2366: u = 224419 + 2366*262144 = 620457123, B = 357383302930, arrivals 94/270. -/
theorem cell17_arrivals :
    iter 94 357383302930 = 1 ∧ iter 270 3216449726369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357383302930 ↔ P 3216449726369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 269, value 2. -/
theorem cell17_meet : iter 269 357383302930 = iter 269 3216449726369 := by
  decide +kernel
/-- Cell 18 at j = 2366: u = 93347 + 2366*524288 = 1240558755, B = 714561842962, arrivals 144/144. -/
theorem cell18_arrivals :
    iter 144 714561842962 = 1 ∧ iter 144 6431056586657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 714561842962 ↔ P 6431056586657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 65, value 3987749. -/
theorem cell18_meet : iter 65 714561842962 = iter 65 6431056586657 := by
  decide +kernel
/-- Cell 28 at j = 2366: u = 409824419 + 2366*452984832 = 1072171936931, B = 617571035672338, arrivals 295/268. -/
theorem cell28_arrivals :
    iter 295 617571035672338 = 1 ∧ iter 268 5558139321051041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617571035672338 ↔ P 5558139321051041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 617571035672338 ≠ iter k 5558139321051041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 2366: [11, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5582778130 ≠ iter k 50245003169 ∧
    iter k 44663336722 ≠ iter k 401970030497 ∧
    iter k 617571035672338 ≠ iter k 5558139321051041 :=
  ⟨cell11_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2366
