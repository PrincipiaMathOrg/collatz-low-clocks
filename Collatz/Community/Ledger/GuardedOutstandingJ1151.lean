set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1151.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1151, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1151 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1151.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1151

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










/-- Cell 0 at j = 1151: u = 0 + 1151*2 = 2302, B = 1326034, arrivals 49/225. -/
theorem cell0_arrivals :
    iter 49 1326034 = 1 ∧ iter 225 11934305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1326034 ↔ P 11934305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 224, value 2. -/
theorem cell0_meet : iter 224 1326034 = iter 224 11934305 := by
  decide +kernel
/-- Cell 1 at j = 1151: u = 1 + 1151*4 = 4605, B = 2652562, arrivals 112/142. -/
theorem cell1_arrivals :
    iter 112 2652562 = 1 ∧ iter 142 23873057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2652562 ↔ P 23873057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 2652562 = iter 141 23873057 := by
  decide +kernel
/-- Cell 2 at j = 1151: u = 7 + 1151*8 = 9215, B = 5307922, arrivals 105/143. -/
theorem cell2_arrivals :
    iter 105 5307922 = 1 ∧ iter 143 47771297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5307922 ↔ P 47771297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 5307922 = iter 142 47771297 := by
  decide +kernel
/-- Cell 3 at j = 1151: u = 11 + 1151*16 = 18427, B = 10614034, arrivals 125/182. -/
theorem cell3_arrivals :
    iter 125 10614034 = 1 ∧ iter 182 95526305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10614034 ↔ P 95526305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10614034 ≠ iter k 95526305 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1151: u = 19 + 1151*32 = 36851, B = 21226258, arrivals 172/191. -/
theorem cell4_arrivals :
    iter 172 21226258 = 1 ∧ iter 191 191036321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21226258 ↔ P 191036321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 21226258 ≠ iter k 191036321 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1151: u = 3 + 1151*64 = 73667, B = 42432274, arrivals 116/192. -/
theorem cell5_arrivals :
    iter 116 42432274 = 1 ∧ iter 192 381890465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42432274 ↔ P 381890465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 191, value 2. -/
theorem cell5_meet : iter 191 42432274 = iter 191 381890465 := by
  decide +kernel
/-- Cell 6 at j = 1151: u = 99 + 1151*128 = 147427, B = 84918034, arrivals 147/117. -/
theorem cell6_arrivals :
    iter 147 84918034 = 1 ∧ iter 117 764262305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84918034 ↔ P 764262305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 84918034 = iter 146 764262305 := by
  decide +kernel
/-- Cell 7 at j = 1151: u = 35 + 1151*256 = 294691, B = 169742098, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 169742098 = 1 ∧ iter 91 1527678881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169742098 ↔ P 1527678881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 38235098. -/
theorem cell7_meet : iter 18 169742098 = iter 18 1527678881 := by
  decide +kernel
/-- Cell 8 at j = 1151: u = 419 + 1151*512 = 589731, B = 339685138, arrivals 119/279. -/
theorem cell8_arrivals :
    iter 119 339685138 = 1 ∧ iter 279 3057166241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339685138 ↔ P 3057166241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 278, value 2. -/
theorem cell8_meet : iter 278 339685138 = iter 278 3057166241 := by
  decide +kernel
/-- Cell 9 at j = 1151: u = 675 + 1151*1024 = 1179299, B = 679276306, arrivals 158/120. -/
theorem cell9_arrivals :
    iter 158 679276306 = 1 ∧ iter 120 6113486753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679276306 ↔ P 6113486753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 679276306 = iter 157 6113486753 := by
  decide +kernel
/-- Cell 10 at j = 1151: u = 163 + 1151*2048 = 2357411, B = 1357868818, arrivals 159/197. -/
theorem cell10_arrivals :
    iter 159 1357868818 = 1 ∧ iter 197 12220819361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1357868818 ↔ P 12220819361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 1357868818 = iter 196 12220819361 := by
  decide +kernel
/-- Cell 11 at j = 1151: u = 1187 + 1151*4096 = 4715683, B = 2716233490, arrivals 152/152. -/
theorem cell11_arrivals :
    iter 152 2716233490 = 1 ∧ iter 152 24446101409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2716233490 ↔ P 24446101409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 146, value 20. -/
theorem cell11_meet : iter 146 2716233490 = iter 146 24446101409 := by
  decide +kernel
/-- Cell 12 at j = 1151: u = 7331 + 1151*8192 = 9436323, B = 5435322130, arrivals 123/172. -/
theorem cell12_arrivals :
    iter 123 5435322130 = 1 ∧ iter 172 48917899169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5435322130 ↔ P 48917899169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 5435322130 ≠ iter k 48917899169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1151: u = 3235 + 1151*16384 = 18861219, B = 10864062226, arrivals 154/154. -/
theorem cell13_arrivals :
    iter 154 10864062226 = 1 ∧ iter 154 97776560033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10864062226 ↔ P 97776560033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 2422424. -/
theorem cell13_meet : iter 47 10864062226 = iter 47 97776560033 := by
  decide +kernel
/-- Cell 14 at j = 1151: u = 11427 + 1151*32768 = 37727395, B = 21730979602, arrivals 247/201. -/
theorem cell14_arrivals :
    iter 247 21730979602 = 1 ∧ iter 201 195578816417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21730979602 ↔ P 195578816417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 246, value 2. -/
theorem cell14_meet : iter 246 21730979602 = iter 246 195578816417 := by
  decide +kernel
/-- Cell 16 at j = 1151: u = 27811 + 1151*131072 = 150891683, B = 86913609490, arrivals 157/203. -/
theorem cell16_arrivals :
    iter 157 86913609490 = 1 ∧ iter 203 782222485409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86913609490 ↔ P 782222485409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 202, value 2. -/
theorem cell16_meet : iter 202 86913609490 = iter 202 782222485409 := by
  decide +kernel
/-- Cell 17 at j = 1151: u = 224419 + 1151*262144 = 301952163, B = 173924445970, arrivals 158/158. -/
theorem cell17_arrivals :
    iter 158 173924445970 = 1 ∧ iter 158 1565320013729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173924445970 ↔ P 1565320013729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 45, value 51707933. -/
theorem cell17_meet : iter 45 173924445970 = iter 45 1565320013729 := by
  decide +kernel
/-- Cell 18 at j = 1151: u = 93347 + 1151*524288 = 603548835, B = 347644129042, arrivals 102/213. -/
theorem cell18_arrivals :
    iter 102 347644129042 = 1 ∧ iter 213 3128797161377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 347644129042 ↔ P 3128797161377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 347644129042 ≠ iter k 3128797161377 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1151: u = 409824419 + 1151*452984832 = 521795366051, B = 300554130845458, arrivals 164/294. -/
theorem cell28_arrivals :
    iter 164 300554130845458 = 1 ∧ iter 294 2704987177609121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 300554130845458 ↔ P 2704987177609121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 293, value 2. -/
theorem cell28_meet : iter 293 300554130845458 = iter 293 2704987177609121 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1151: [3, 4, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 10614034 ≠ iter k 95526305 ∧
    iter k 21226258 ≠ iter k 191036321 ∧
    iter k 5435322130 ≠ iter k 48917899169 ∧
    iter k 347644129042 ≠ iter k 3128797161377 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1151
