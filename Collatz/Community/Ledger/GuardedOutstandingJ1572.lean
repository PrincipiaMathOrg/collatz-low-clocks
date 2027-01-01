set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1572.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1572, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1572 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1572.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1572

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










/-- Cell 0 at j = 1572: u = 0 + 1572*2 = 3144, B = 1811026, arrivals 78/208. -/
theorem cell0_arrivals :
    iter 78 1811026 = 1 ∧ iter 208 16299233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1811026 ↔ P 16299233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 207, value 2. -/
theorem cell0_meet : iter 207 1811026 = iter 207 16299233 := by
  decide +kernel
/-- Cell 1 at j = 1572: u = 1 + 1572*4 = 6289, B = 3622546, arrivals 76/144. -/
theorem cell1_arrivals :
    iter 76 3622546 = 1 ∧ iter 144 32602913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3622546 ↔ P 32602913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 143, value 2. -/
theorem cell1_meet : iter 143 3622546 = iter 143 32602913 := by
  decide +kernel
/-- Cell 2 at j = 1572: u = 7 + 1572*8 = 12583, B = 7247890, arrivals 80/134. -/
theorem cell2_arrivals :
    iter 80 7247890 = 1 ∧ iter 134 65231009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7247890 ↔ P 65231009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 133, value 2. -/
theorem cell2_meet : iter 133 7247890 = iter 133 65231009 := by
  decide +kernel
/-- Cell 3 at j = 1572: u = 11 + 1572*16 = 25163, B = 14493970, arrivals 127/135. -/
theorem cell3_arrivals :
    iter 127 14493970 = 1 ∧ iter 135 130445729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14493970 ↔ P 130445729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 134, value 2. -/
theorem cell3_meet : iter 134 14493970 = iter 134 130445729 := by
  decide +kernel
/-- Cell 4 at j = 1572: u = 19 + 1572*32 = 50323, B = 28986130, arrivals 136/136. -/
theorem cell4_arrivals :
    iter 136 28986130 = 1 ∧ iter 136 260875169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28986130 ↔ P 260875169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 25, value 12395369. -/
theorem cell4_meet : iter 25 28986130 = iter 25 260875169 := by
  decide +kernel
/-- Cell 5 at j = 1572: u = 3 + 1572*64 = 100611, B = 57952018, arrivals 99/137. -/
theorem cell5_arrivals :
    iter 99 57952018 = 1 ∧ iter 137 521568161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57952018 ↔ P 521568161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 136, value 2. -/
theorem cell5_meet : iter 136 57952018 = iter 136 521568161 := by
  decide +kernel
/-- Cell 6 at j = 1572: u = 99 + 1572*128 = 201315, B = 115957522, arrivals 103/157. -/
theorem cell6_arrivals :
    iter 103 115957522 = 1 ∧ iter 157 1043617697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115957522 ↔ P 1043617697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 156, value 2. -/
theorem cell6_meet : iter 156 115957522 = iter 156 1043617697 := by
  decide +kernel
/-- Cell 7 at j = 1572: u = 35 + 1572*256 = 402467, B = 231821074, arrivals 85/85. -/
theorem cell7_arrivals :
    iter 85 231821074 = 1 ∧ iter 85 2086389665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 231821074 ↔ P 2086389665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 23208284. -/
theorem cell7_meet : iter 16 231821074 = iter 16 2086389665 := by
  decide +kernel
/-- Cell 8 at j = 1572: u = 419 + 1572*512 = 805283, B = 463843090, arrivals 105/105. -/
theorem cell8_arrivals :
    iter 105 463843090 = 1 ∧ iter 105 4174587809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463843090 ↔ P 4174587809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 81, value 2333. -/
theorem cell8_meet : iter 81 463843090 = iter 81 4174587809 := by
  decide +kernel
/-- Cell 9 at j = 1572: u = 675 + 1572*1024 = 1610403, B = 927592210, arrivals 160/103. -/
theorem cell9_arrivals :
    iter 160 927592210 = 1 ∧ iter 103 8348329889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927592210 ↔ P 8348329889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 927592210 ≠ iter k 8348329889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1572: u = 163 + 1572*2048 = 3219619, B = 1854500626, arrivals 88/142. -/
theorem cell10_arrivals :
    iter 88 1854500626 = 1 ∧ iter 142 16690505633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1854500626 ↔ P 16690505633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 1854500626 = iter 141 16690505633 := by
  decide +kernel
/-- Cell 11 at j = 1572: u = 1187 + 1572*4096 = 6440099, B = 3709497106, arrivals 143/143. -/
theorem cell11_arrivals :
    iter 143 3709497106 = 1 ∧ iter 143 33385473953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3709497106 ↔ P 33385473953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 58751669. -/
theorem cell11_meet : iter 25 3709497106 = iter 25 33385473953 := by
  decide +kernel
/-- Cell 12 at j = 1572: u = 7331 + 1572*8192 = 12885155, B = 7421849362, arrivals 144/144. -/
theorem cell12_arrivals :
    iter 144 7421849362 = 1 ∧ iter 144 66796644257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7421849362 ↔ P 66796644257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 52, value 51716. -/
theorem cell12_meet : iter 52 7421849362 = iter 52 66796644257 := by
  decide +kernel
/-- Cell 13 at j = 1572: u = 3235 + 1572*16384 = 25758883, B = 14837116690, arrivals 145/145. -/
theorem cell13_arrivals :
    iter 145 14837116690 = 1 ∧ iter 145 133534050209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14837116690 ↔ P 133534050209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 82, value 1007174. -/
theorem cell13_meet : iter 82 14837116690 = iter 82 133534050209 := by
  decide +kernel
/-- Cell 14 at j = 1572: u = 11427 + 1572*32768 = 51522723, B = 29677088530, arrivals 211/146. -/
theorem cell14_arrivals :
    iter 211 29677088530 = 1 ∧ iter 146 267093796769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29677088530 ↔ P 267093796769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 29677088530 ≠ iter k 267093796769 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1572: u = 27811 + 1572*131072 = 206072995, B = 118698045202, arrivals 148/186. -/
theorem cell16_arrivals :
    iter 148 118698045202 = 1 ∧ iter 186 1068282406817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118698045202 ↔ P 1068282406817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 185, value 2. -/
theorem cell16_meet : iter 185 118698045202 = iter 185 1068282406817 := by
  decide +kernel
/-- Cell 17 at j = 1572: u = 224419 + 1572*262144 = 412314787, B = 237493317394, arrivals 168/214. -/
theorem cell17_arrivals :
    iter 168 237493317394 = 1 ∧ iter 214 2137439856545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237493317394 ↔ P 2137439856545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 213, value 2. -/
theorem cell17_meet : iter 213 237493317394 = iter 213 2137439856545 := by
  decide +kernel
/-- Cell 18 at j = 1572: u = 93347 + 1572*524288 = 824274083, B = 474781871890, arrivals 150/188. -/
theorem cell18_arrivals :
    iter 150 474781871890 = 1 ∧ iter 188 4273036847009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 474781871890 ↔ P 4273036847009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 187, value 2. -/
theorem cell18_meet : iter 187 474781871890 = iter 187 4273036847009 := by
  decide +kernel
/-- Cell 28 at j = 1572: u = 409824419 + 1572*452984832 = 712501980323, B = 410401140666130, arrivals 193/193. -/
theorem cell28_arrivals :
    iter 193 410401140666130 = 1 ∧ iter 193 3693610265995169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 410401140666130 ↔ P 3693610265995169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 71, value 2898688367. -/
theorem cell28_meet : iter 71 410401140666130 = iter 71 3693610265995169 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1572: [9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 927592210 ≠ iter k 8348329889 ∧
    iter k 29677088530 ≠ iter k 267093796769 :=
  ⟨cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1572
