set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3991.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3991, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3991 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3991.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3991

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










/-- Cell 0 at j = 3991: u = 0 + 3991*2 = 7982, B = 4597714, arrivals 192/146. -/
theorem cell0_arrivals :
    iter 192 4597714 = 1 ∧ iter 146 41379425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4597714 ↔ P 41379425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 4597714 = iter 191 41379425 := by
  decide +kernel
/-- Cell 1 at j = 3991: u = 1 + 3991*4 = 15965, B = 9195922, arrivals 128/185. -/
theorem cell1_arrivals :
    iter 128 9195922 = 1 ∧ iter 185 82763297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9195922 ↔ P 82763297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9195922 ≠ iter k 82763297 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3991: u = 7 + 3991*8 = 31935, B = 18394642, arrivals 232/64. -/
theorem cell2_arrivals :
    iter 232 18394642 = 1 ∧ iter 64 165551777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18394642 ↔ P 165551777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 231, value 2. -/
theorem cell2_meet : iter 231 18394642 = iter 231 165551777 := by
  decide +kernel
/-- Cell 3 at j = 3991: u = 11 + 3991*16 = 63867, B = 36787474, arrivals 103/157. -/
theorem cell3_arrivals :
    iter 103 36787474 = 1 ∧ iter 157 331087265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36787474 ↔ P 331087265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 156, value 2. -/
theorem cell3_meet : iter 156 36787474 = iter 156 331087265 := by
  decide +kernel
/-- Cell 4 at j = 3991: u = 19 + 3991*32 = 127731, B = 73573138, arrivals 77/188. -/
theorem cell4_arrivals :
    iter 77 73573138 = 1 ∧ iter 188 662158241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73573138 ↔ P 662158241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 73573138 ≠ iter k 662158241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3991: u = 3 + 3991*64 = 255427, B = 147126034, arrivals 113/113. -/
theorem cell5_arrivals :
    iter 113 147126034 = 1 ∧ iter 113 1324134305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147126034 ↔ P 1324134305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 24, value 41943746. -/
theorem cell5_meet : iter 24 147126034 = iter 24 1324134305 := by
  decide +kernel
/-- Cell 6 at j = 3991: u = 99 + 3991*128 = 510947, B = 294305554, arrivals 106/190. -/
theorem cell6_arrivals :
    iter 106 294305554 = 1 ∧ iter 190 2648749985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 294305554 ↔ P 2648749985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 189, value 2. -/
theorem cell6_meet : iter 189 294305554 = iter 189 2648749985 := by
  decide +kernel
/-- Cell 7 at j = 3991: u = 35 + 3991*256 = 1021731, B = 588517138, arrivals 237/199. -/
theorem cell7_arrivals :
    iter 237 588517138 = 1 ∧ iter 199 5296654241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 588517138 ↔ P 5296654241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 236, value 2. -/
theorem cell7_meet : iter 236 588517138 = iter 236 5296654241 := by
  decide +kernel
/-- Cell 8 at j = 3991: u = 419 + 3991*512 = 2043811, B = 1177235218, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1177235218 = 1 ∧ iter 154 10595116961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1177235218 ↔ P 10595116961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 26, value 27967889. -/
theorem cell8_meet : iter 26 1177235218 = iter 26 10595116961 := by
  decide +kernel
/-- Cell 9 at j = 3991: u = 675 + 3991*1024 = 4087459, B = 2354376466, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 2354376466 = 1 ∧ iter 193 21189388193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2354376466 ↔ P 21189388193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 96, value 7112. -/
theorem cell9_meet : iter 96 2354376466 = iter 96 21189388193 := by
  decide +kernel
/-- Cell 10 at j = 3991: u = 163 + 3991*2048 = 8173731, B = 4708069138, arrivals 156/148. -/
theorem cell10_arrivals :
    iter 156 4708069138 = 1 ∧ iter 148 42372622241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4708069138 ↔ P 42372622241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 155, value 2. -/
theorem cell10_meet : iter 155 4708069138 = iter 155 42372622241 := by
  decide +kernel
/-- Cell 11 at j = 3991: u = 1187 + 3991*4096 = 16348323, B = 9416634130, arrivals 203/249. -/
theorem cell11_arrivals :
    iter 203 9416634130 = 1 ∧ iter 249 84749707169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9416634130 ↔ P 84749707169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 248, value 2. -/
theorem cell11_meet : iter 248 9416634130 = iter 248 84749707169 := by
  decide +kernel
/-- Cell 12 at j = 3991: u = 7331 + 3991*8192 = 32701603, B = 18836123410, arrivals 242/196. -/
theorem cell12_arrivals :
    iter 242 18836123410 = 1 ∧ iter 196 169525110689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18836123410 ↔ P 169525110689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 241, value 2. -/
theorem cell12_meet : iter 241 18836123410 = iter 241 169525110689 := by
  decide +kernel
/-- Cell 13 at j = 3991: u = 3235 + 3991*16384 = 65391779, B = 37665664786, arrivals 205/224. -/
theorem cell13_arrivals :
    iter 205 37665664786 = 1 ∧ iter 224 338990983073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37665664786 ↔ P 338990983073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37665664786 ≠ iter k 338990983073 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3991: u = 11427 + 3991*32768 = 130788515, B = 75334184722, arrivals 152/225. -/
theorem cell14_arrivals :
    iter 152 75334184722 = 1 ∧ iter 225 678007662497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75334184722 ↔ P 678007662497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 75334184722 ≠ iter k 678007662497 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3991: u = 27811 + 3991*131072 = 523136163, B = 301326429970, arrivals 200/227. -/
theorem cell16_arrivals :
    iter 200 301326429970 = 1 ∧ iter 227 2711937869729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 301326429970 ↔ P 2711937869729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 301326429970 ≠ iter k 2711937869729 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3991: u = 224419 + 3991*262144 = 1046441123, B = 602750086930, arrivals 209/209. -/
theorem cell17_arrivals :
    iter 209 602750086930 = 1 ∧ iter 209 5424750782369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 602750086930 ↔ P 5424750782369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 76, value 133040. -/
theorem cell17_meet : iter 76 602750086930 = iter 76 5424750782369 := by
  decide +kernel
/-- Cell 18 at j = 3991: u = 93347 + 3991*524288 = 2092526755, B = 1205295410962, arrivals 126/248. -/
theorem cell18_arrivals :
    iter 126 1205295410962 = 1 ∧ iter 248 10847658698657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1205295410962 ↔ P 10847658698657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 247, value 2. -/
theorem cell18_meet : iter 247 1205295410962 = iter 247 10847658698657 := by
  decide +kernel
/-- Cell 28 at j = 3991: u = 409824419 + 3991*452984832 = 1808272288931, B = 1041564838424338, arrivals 180/229. -/
theorem cell28_arrivals :
    iter 180 1041564838424338 = 1 ∧ iter 229 9374083545819041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1041564838424338 ↔ P 9374083545819041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 1041564838424338 ≠ iter k 9374083545819041 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 3991: [1, 4, 13, 14, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9195922 ≠ iter k 82763297 ∧
    iter k 73573138 ≠ iter k 662158241 ∧
    iter k 37665664786 ≠ iter k 338990983073 ∧
    iter k 75334184722 ≠ iter k 678007662497 ∧
    iter k 301326429970 ≠ iter k 2711937869729 ∧
    iter k 1041564838424338 ≠ iter k 9374083545819041 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3991
