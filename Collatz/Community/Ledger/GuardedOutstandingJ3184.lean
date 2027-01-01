set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3184.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3184, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3184 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3184.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3184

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










/-- Cell 0 at j = 3184: u = 0 + 3184*2 = 6368, B = 3668050, arrivals 68/152. -/
theorem cell0_arrivals :
    iter 68 3668050 = 1 ∧ iter 152 33012449 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3668050 ↔ P 33012449 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 151, value 2. -/
theorem cell0_meet : iter 151 3668050 = iter 151 33012449 := by
  decide +kernel
/-- Cell 1 at j = 3184: u = 1 + 3184*4 = 12737, B = 7336594, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 7336594 = 1 ∧ iter 115 66029345 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7336594 ↔ P 66029345 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 533. -/
theorem cell1_meet : iter 93 7336594 = iter 93 66029345 := by
  decide +kernel
/-- Cell 2 at j = 3184: u = 7 + 3184*8 = 25479, B = 14675986, arrivals 162/116. -/
theorem cell2_arrivals :
    iter 162 14675986 = 1 ∧ iter 116 132083873 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14675986 ↔ P 132083873 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 14675986 = iter 161 132083873 := by
  decide +kernel
/-- Cell 3 at j = 3184: u = 11 + 3184*16 = 50955, B = 29350162, arrivals 136/193. -/
theorem cell3_arrivals :
    iter 136 29350162 = 1 ∧ iter 193 264151457 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29350162 ↔ P 264151457 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29350162 ≠ iter k 264151457 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3184: u = 19 + 3184*32 = 101907, B = 58698514, arrivals 80/202. -/
theorem cell4_arrivals :
    iter 80 58698514 = 1 ∧ iter 202 528286625 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58698514 ↔ P 528286625 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 201, value 2. -/
theorem cell4_meet : iter 201 58698514 = iter 201 528286625 := by
  decide +kernel
/-- Cell 5 at j = 3184: u = 3 + 3184*64 = 203779, B = 117376786, arrivals 138/138. -/
theorem cell5_arrivals :
    iter 138 117376786 = 1 ∧ iter 138 1056391073 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117376786 ↔ P 1056391073 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 31, value 7058522. -/
theorem cell5_meet : iter 31 117376786 = iter 31 1056391073 := by
  decide +kernel
/-- Cell 6 at j = 3184: u = 99 + 3184*128 = 407651, B = 234807058, arrivals 120/150. -/
theorem cell6_arrivals :
    iter 120 234807058 = 1 ∧ iter 150 2113263521 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 234807058 ↔ P 2113263521 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 149, value 2. -/
theorem cell6_meet : iter 149 234807058 = iter 149 2113263521 := by
  decide +kernel
/-- Cell 7 at j = 3184: u = 35 + 3184*256 = 815139, B = 469520146, arrivals 151/151. -/
theorem cell7_arrivals :
    iter 151 469520146 = 1 ∧ iter 151 4225681313 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469520146 ↔ P 4225681313 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47005031. -/
theorem cell7_meet : iter 16 469520146 = iter 16 4225681313 := by
  decide +kernel
/-- Cell 8 at j = 3184: u = 419 + 3184*512 = 1630627, B = 939241234, arrivals 160/160. -/
theorem cell8_arrivals :
    iter 160 939241234 = 1 ∧ iter 160 8453171105 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 939241234 ↔ P 8453171105 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 70522634. -/
theorem cell8_meet : iter 18 939241234 = iter 18 8453171105 := by
  decide +kernel
/-- Cell 9 at j = 3184: u = 675 + 3184*1024 = 3261091, B = 1878388498, arrivals 142/226. -/
theorem cell9_arrivals :
    iter 142 1878388498 = 1 ∧ iter 226 16905496481 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1878388498 ↔ P 16905496481 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 225, value 2. -/
theorem cell9_meet : iter 225 1878388498 = iter 225 16905496481 := by
  decide +kernel
/-- Cell 10 at j = 3184: u = 163 + 3184*2048 = 6520995, B = 3756093202, arrivals 143/154. -/
theorem cell10_arrivals :
    iter 143 3756093202 = 1 ∧ iter 154 33804838817 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3756093202 ↔ P 33804838817 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3756093202 ≠ iter k 33804838817 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3184: u = 1187 + 3184*4096 = 13042851, B = 7512682258, arrivals 163/228. -/
theorem cell11_arrivals :
    iter 163 7512682258 = 1 ∧ iter 228 67614140321 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7512682258 ↔ P 67614140321 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7512682258 ≠ iter k 67614140321 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3184: u = 7331 + 3184*8192 = 26090659, B = 15028219666, arrivals 145/237. -/
theorem cell12_arrivals :
    iter 145 15028219666 = 1 ∧ iter 237 135253976993 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15028219666 ↔ P 135253976993 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 236, value 2. -/
theorem cell12_meet : iter 236 15028219666 = iter 236 135253976993 := by
  decide +kernel
/-- Cell 13 at j = 3184: u = 3235 + 3184*16384 = 52169891, B = 30049857298, arrivals 211/230. -/
theorem cell13_arrivals :
    iter 211 30049857298 = 1 ∧ iter 230 270448715681 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30049857298 ↔ P 270448715681 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 30049857298 ≠ iter k 270448715681 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3184: u = 11427 + 3184*32768 = 104344739, B = 60102569746, arrivals 128/128. -/
theorem cell14_arrivals :
    iter 128 60102569746 = 1 ∧ iter 128 540923127713 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60102569746 ↔ P 540923127713 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 75297971. -/
theorem cell14_meet : iter 35 60102569746 = iter 35 540923127713 := by
  decide +kernel
/-- Cell 16 at j = 3184: u = 27811 + 3184*131072 = 417361059, B = 240399970066, arrivals 157/241. -/
theorem cell16_arrivals :
    iter 157 240399970066 = 1 ∧ iter 241 2163599730593 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240399970066 ↔ P 2163599730593 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 240, value 2. -/
theorem cell16_meet : iter 240 240399970066 = iter 240 2163599730593 := by
  decide +kernel
/-- Cell 17 at j = 3184: u = 224419 + 3184*262144 = 834890915, B = 480897167122, arrivals 161/161. -/
theorem cell17_arrivals :
    iter 161 480897167122 = 1 ∧ iter 161 4328074504097 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 480897167122 ↔ P 4328074504097 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 49, value 80421338. -/
theorem cell17_meet : iter 49 480897167122 = iter 49 4328074504097 := by
  decide +kernel
/-- Cell 18 at j = 3184: u = 93347 + 3184*524288 = 1669426339, B = 961589571346, arrivals 132/162. -/
theorem cell18_arrivals :
    iter 132 961589571346 = 1 ∧ iter 162 8654306142113 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 961589571346 ↔ P 8654306142113 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 961589571346 = iter 161 8654306142113 := by
  decide +kernel
/-- Cell 28 at j = 3184: u = 409824419 + 3184*452984832 = 1442713529507, B = 831002992996114, arrivals 248/248. -/
theorem cell28_arrivals :
    iter 248 831002992996114 = 1 ∧ iter 248 7479026936965025 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831002992996114 ↔ P 7479026936965025 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 56, value 791478674279. -/
theorem cell28_meet : iter 56 831002992996114 = iter 56 7479026936965025 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 3184: [3, 10, 11, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 29350162 ≠ iter k 264151457 ∧
    iter k 3756093202 ≠ iter k 33804838817 ∧
    iter k 7512682258 ≠ iter k 67614140321 ∧
    iter k 30049857298 ≠ iter k 270448715681 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3184
