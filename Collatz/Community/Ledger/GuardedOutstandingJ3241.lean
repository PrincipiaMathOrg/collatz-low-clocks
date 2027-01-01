set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3241.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3241, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3241 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3241.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3241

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










/-- Cell 0 at j = 3241: u = 0 + 3241*2 = 6482, B = 3733714, arrivals 106/106. -/
theorem cell0_arrivals :
    iter 106 3733714 = 1 ∧ iter 106 33603425 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3733714 ↔ P 33603425 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 43, value 39962. -/
theorem cell0_meet : iter 43 3733714 = iter 43 33603425 := by
  decide +kernel
/-- Cell 1 at j = 3241: u = 1 + 3241*4 = 12965, B = 7467922, arrivals 161/199. -/
theorem cell1_arrivals :
    iter 161 7467922 = 1 ∧ iter 199 67211297 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7467922 ↔ P 67211297 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 198, value 2. -/
theorem cell1_meet : iter 198 7467922 = iter 198 67211297 := by
  decide +kernel
/-- Cell 2 at j = 3241: u = 7 + 3241*8 = 25935, B = 14938642, arrivals 78/181. -/
theorem cell2_arrivals :
    iter 78 14938642 = 1 ∧ iter 181 134447777 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14938642 ↔ P 134447777 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14938642 ≠ iter k 134447777 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3241: u = 11 + 3241*16 = 51867, B = 29875474, arrivals 117/71. -/
theorem cell3_arrivals :
    iter 117 29875474 = 1 ∧ iter 71 268879265 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29875474 ↔ P 268879265 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 116, value 2. -/
theorem cell3_meet : iter 116 29875474 = iter 116 268879265 := by
  decide +kernel
/-- Cell 4 at j = 3241: u = 19 + 3241*32 = 103731, B = 59749138, arrivals 221/118. -/
theorem cell4_arrivals :
    iter 221 59749138 = 1 ∧ iter 118 537742241 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59749138 ↔ P 537742241 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59749138 ≠ iter k 537742241 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3241: u = 3 + 3241*64 = 207427, B = 119478034, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 119478034 = 1 ∧ iter 157 1075302305 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119478034 ↔ P 1075302305 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 151, value 20. -/
theorem cell5_meet : iter 151 119478034 = iter 151 1075302305 := by
  decide +kernel
/-- Cell 6 at j = 3241: u = 99 + 3241*128 = 414947, B = 239009554, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 239009554 = 1 ∧ iter 120 2151085985 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239009554 ↔ P 2151085985 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 60567608. -/
theorem cell6_meet : iter 21 239009554 = iter 21 2151085985 := by
  decide +kernel
/-- Cell 7 at j = 3241: u = 35 + 3241*256 = 829731, B = 477925138, arrivals 178/178. -/
theorem cell7_arrivals :
    iter 178 477925138 = 1 ∧ iter 178 4301326241 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 477925138 ↔ P 4301326241 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 71769719. -/
theorem cell7_meet : iter 17 477925138 = iter 17 4301326241 := by
  decide +kernel
/-- Cell 8 at j = 3241: u = 419 + 3241*512 = 1659811, B = 956051218, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 956051218 = 1 ∧ iter 114 8604460961 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956051218 ↔ P 8604460961 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 53838605. -/
theorem cell8_meet : iter 20 956051218 = iter 20 8604460961 := by
  decide +kernel
/-- Cell 9 at j = 3241: u = 675 + 3241*1024 = 3319459, B = 1912008466, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 1912008466 = 1 ∧ iter 123 17208076193 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1912008466 ↔ P 17208076193 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 53835959. -/
theorem cell9_meet : iter 21 1912008466 = iter 21 17208076193 := by
  decide +kernel
/-- Cell 10 at j = 3241: u = 163 + 3241*2048 = 6637731, B = 3823333138, arrivals 105/246. -/
theorem cell10_arrivals :
    iter 105 3823333138 = 1 ∧ iter 246 34409998241 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3823333138 ↔ P 34409998241 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3823333138 ≠ iter k 34409998241 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3241: u = 1187 + 3241*4096 = 13276323, B = 7647162130, arrivals 136/125. -/
theorem cell11_arrivals :
    iter 136 7647162130 = 1 ∧ iter 125 68824459169 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7647162130 ↔ P 68824459169 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7647162130 ≠ iter k 68824459169 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3241: u = 7331 + 3241*8192 = 26557603, B = 15297179410, arrivals 102/191. -/
theorem cell12_arrivals :
    iter 102 15297179410 = 1 ∧ iter 191 137674614689 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15297179410 ↔ P 137674614689 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15297179410 ≠ iter k 137674614689 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3241: u = 3235 + 3241*16384 = 53103779, B = 30587776786, arrivals 230/230. -/
theorem cell13_arrivals :
    iter 230 30587776786 = 1 ∧ iter 230 275289991073 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30587776786 ↔ P 275289991073 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 64666883. -/
theorem cell13_meet : iter 39 30587776786 = iter 39 275289991073 := by
  decide +kernel
/-- Cell 14 at j = 3241: u = 11427 + 3241*32768 = 106212515, B = 61178408722, arrivals 212/204. -/
theorem cell14_arrivals :
    iter 212 61178408722 = 1 ∧ iter 204 550605678497 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61178408722 ↔ P 550605678497 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 211, value 2. -/
theorem cell14_meet : iter 211 61178408722 = iter 211 550605678497 := by
  decide +kernel
/-- Cell 16 at j = 3241: u = 27811 + 3241*131072 = 424832163, B = 244703325970, arrivals 106/168. -/
theorem cell16_arrivals :
    iter 106 244703325970 = 1 ∧ iter 168 2202329933729 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244703325970 ↔ P 2202329933729 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 167, value 2. -/
theorem cell16_meet : iter 167 244703325970 = iter 167 2202329933729 := by
  decide +kernel
/-- Cell 17 at j = 3241: u = 224419 + 3241*262144 = 849833123, B = 489503878930, arrivals 169/169. -/
theorem cell17_arrivals :
    iter 169 489503878930 = 1 ∧ iter 169 4405534910369 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489503878930 ↔ P 4405534910369 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 34534964. -/
theorem cell17_meet : iter 55 489503878930 = iter 55 4405534910369 := by
  decide +kernel
/-- Cell 18 at j = 3241: u = 93347 + 3241*524288 = 1699310755, B = 978802994962, arrivals 140/140. -/
theorem cell18_arrivals :
    iter 140 978802994962 = 1 ∧ iter 140 8809226954657 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 978802994962 ↔ P 8809226954657 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 53, value 276221927. -/
theorem cell18_meet : iter 53 978802994962 = iter 53 8809226954657 := by
  decide +kernel
/-- Cell 28 at j = 3241: u = 409824419 + 3241*452984832 = 1468533664931, B = 845875391000338, arrivals 197/197. -/
theorem cell28_arrivals :
    iter 197 845875391000338 = 1 ∧ iter 197 7612878519003041 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 845875391000338 ↔ P 7612878519003041 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 264933347042. -/
theorem cell28_meet : iter 37 845875391000338 = iter 37 7612878519003041 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3241: [2, 4, 10, 11, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 14938642 ≠ iter k 134447777 ∧
    iter k 59749138 ≠ iter k 537742241 ∧
    iter k 3823333138 ≠ iter k 34409998241 ∧
    iter k 7647162130 ≠ iter k 68824459169 ∧
    iter k 15297179410 ≠ iter k 137674614689 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ3241
