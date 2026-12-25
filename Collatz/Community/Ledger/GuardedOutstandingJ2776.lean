set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2776.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2776, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2776 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2776.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2776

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










/-- Cell 0 at j = 2776: u = 0 + 2776*2 = 5552, B = 3198034, arrivals 166/166. -/
theorem cell0_arrivals :
    iter 166 3198034 = 1 ∧ iter 166 28782305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3198034 ↔ P 28782305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 2051369. -/
theorem cell0_meet : iter 26 3198034 = iter 26 28782305 := by
  decide +kernel
/-- Cell 1 at j = 2776: u = 1 + 2776*4 = 11105, B = 6396562, arrivals 137/148. -/
theorem cell1_arrivals :
    iter 137 6396562 = 1 ∧ iter 148 57569057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6396562 ↔ P 57569057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6396562 ≠ iter k 57569057 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2776: u = 7 + 2776*8 = 22215, B = 12795922, arrivals 68/168. -/
theorem cell2_arrivals :
    iter 68 12795922 = 1 ∧ iter 168 115163297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12795922 ↔ P 115163297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 12795922 = iter 167 115163297 := by
  decide +kernel
/-- Cell 3 at j = 2776: u = 11 + 2776*16 = 44427, B = 25590034, arrivals 169/139. -/
theorem cell3_arrivals :
    iter 169 25590034 = 1 ∧ iter 139 230310305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25590034 ↔ P 230310305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 168, value 2. -/
theorem cell3_meet : iter 168 25590034 = iter 168 230310305 := by
  decide +kernel
/-- Cell 4 at j = 2776: u = 19 + 2776*32 = 88851, B = 51178258, arrivals 121/170. -/
theorem cell4_arrivals :
    iter 121 51178258 = 1 ∧ iter 170 460604321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51178258 ↔ P 460604321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 51178258 ≠ iter k 460604321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2776: u = 3 + 2776*64 = 177667, B = 102336274, arrivals 160/217. -/
theorem cell5_arrivals :
    iter 160 102336274 = 1 ∧ iter 217 921026465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 102336274 ↔ P 921026465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 102336274 ≠ iter k 921026465 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2776: u = 99 + 2776*128 = 355427, B = 204726034, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 204726034 = 1 ∧ iter 104 1842534305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204726034 ↔ P 1842534305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 32501. -/
theorem cell6_meet : iter 57 204726034 = iter 57 1842534305 := by
  decide +kernel
/-- Cell 7 at j = 2776: u = 35 + 2776*256 = 710691, B = 409358098, arrivals 73/73. -/
theorem cell7_arrivals :
    iter 73 409358098 = 1 ∧ iter 73 3684222881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409358098 ↔ P 3684222881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40982033. -/
theorem cell7_meet : iter 16 409358098 = iter 16 3684222881 := by
  decide +kernel
/-- Cell 8 at j = 2776: u = 419 + 2776*512 = 1421731, B = 818917138, arrivals 182/182. -/
theorem cell8_arrivals :
    iter 182 818917138 = 1 ∧ iter 182 7370254241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 818917138 ↔ P 7370254241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 61488137. -/
theorem cell8_meet : iter 18 818917138 = iter 18 7370254241 := by
  decide +kernel
/-- Cell 9 at j = 2776: u = 675 + 2776*1024 = 2843299, B = 1637740306, arrivals 175/126. -/
theorem cell9_arrivals :
    iter 175 1637740306 = 1 ∧ iter 126 14739662753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1637740306 ↔ P 14739662753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1637740306 ≠ iter k 14739662753 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2776: u = 163 + 2776*2048 = 5685411, B = 3274796818, arrivals 138/287. -/
theorem cell10_arrivals :
    iter 138 3274796818 = 1 ∧ iter 287 29473171361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3274796818 ↔ P 29473171361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3274796818 ≠ iter k 29473171361 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2776: u = 1187 + 2776*4096 = 11371683, B = 6550089490, arrivals 109/93. -/
theorem cell11_arrivals :
    iter 109 6550089490 = 1 ∧ iter 93 58950805409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6550089490 ↔ P 58950805409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 108, value 2. -/
theorem cell11_meet : iter 108 6550089490 = iter 108 58950805409 := by
  decide +kernel
/-- Cell 12 at j = 2776: u = 7331 + 2776*8192 = 22748323, B = 13103034130, arrivals 78/194. -/
theorem cell12_arrivals :
    iter 78 13103034130 = 1 ∧ iter 194 117927307169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13103034130 ↔ P 117927307169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 13103034130 = iter 193 117927307169 := by
  decide +kernel
/-- Cell 13 at j = 2776: u = 3235 + 2776*16384 = 45485219, B = 26199486226, arrivals 111/168. -/
theorem cell13_arrivals :
    iter 111 26199486226 = 1 ∧ iter 168 235795376033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26199486226 ↔ P 235795376033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 26199486226 ≠ iter k 235795376033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2776: u = 11427 + 2776*32768 = 90975395, B = 52401827602, arrivals 264/180. -/
theorem cell14_arrivals :
    iter 264 52401827602 = 1 ∧ iter 180 471616448417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52401827602 ↔ P 471616448417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 263, value 2. -/
theorem cell14_meet : iter 263 52401827602 = iter 263 471616448417 := by
  decide +kernel
/-- Cell 16 at j = 2776: u = 27811 + 2776*131072 = 363883683, B = 209597001490, arrivals 293/163. -/
theorem cell16_arrivals :
    iter 293 209597001490 = 1 ∧ iter 163 1886373013409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209597001490 ↔ P 1886373013409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 292, value 2. -/
theorem cell16_meet : iter 292 209597001490 = iter 292 1886373013409 := by
  decide +kernel
/-- Cell 17 at j = 2776: u = 224419 + 2776*262144 = 727936163, B = 419291229970, arrivals 118/199. -/
theorem cell17_arrivals :
    iter 118 419291229970 = 1 ∧ iter 199 3773621069729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 419291229970 ↔ P 3773621069729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 419291229970 ≠ iter k 3773621069729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2776: u = 93347 + 2776*524288 = 1455516835, B = 838377697042, arrivals 173/222. -/
theorem cell18_arrivals :
    iter 173 838377697042 = 1 ∧ iter 222 7545399273377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 838377697042 ↔ P 7545399273377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 838377697042 ≠ iter k 7545399273377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2776: u = 409824419 + 2776*452984832 = 1257895718051, B = 724547933597458, arrivals 205/262. -/
theorem cell28_arrivals :
    iter 205 724547933597458 = 1 ∧ iter 262 6520931402377121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 724547933597458 ↔ P 6520931402377121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 724547933597458 ≠ iter k 6520931402377121 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2776: [1, 4, 5, 9, 10, 13, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6396562 ≠ iter k 57569057 ∧
    iter k 51178258 ≠ iter k 460604321 ∧
    iter k 102336274 ≠ iter k 921026465 ∧
    iter k 1637740306 ≠ iter k 14739662753 ∧
    iter k 3274796818 ≠ iter k 29473171361 ∧
    iter k 26199486226 ≠ iter k 235795376033 ∧
    iter k 419291229970 ≠ iter k 3773621069729 ∧
    iter k 838377697042 ≠ iter k 7545399273377 ∧
    iter k 724547933597458 ≠ iter k 6520931402377121 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2776
