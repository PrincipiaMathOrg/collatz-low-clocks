set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1938.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1938, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1938 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1938.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1938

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










/-- Cell 0 at j = 1938: u = 0 + 1938*2 = 3876, B = 2232658, arrivals 80/183. -/
theorem cell0_arrivals :
    iter 80 2232658 = 1 ∧ iter 183 20093921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2232658 ↔ P 20093921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2232658 ≠ iter k 20093921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1938: u = 1 + 1938*4 = 7753, B = 4465810, arrivals 108/108. -/
theorem cell1_arrivals :
    iter 108 4465810 = 1 ∧ iter 108 40192289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4465810 ↔ P 40192289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 45, value 35849. -/
theorem cell1_meet : iter 45 4465810 = iter 45 40192289 := by
  decide +kernel
/-- Cell 2 at j = 1938: u = 7 + 1938*8 = 15511, B = 8934418, arrivals 82/193. -/
theorem cell2_arrivals :
    iter 82 8934418 = 1 ∧ iter 193 80409761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8934418 ↔ P 80409761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8934418 ≠ iter k 80409761 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1938: u = 11 + 1938*16 = 31019, B = 17867026, arrivals 140/140. -/
theorem cell3_arrivals :
    iter 140 17867026 = 1 ∧ iter 140 160803233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17867026 ↔ P 160803233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 31, value 3223334. -/
theorem cell3_meet : iter 31 17867026 = iter 31 160803233 := by
  decide +kernel
/-- Cell 4 at j = 1938: u = 19 + 1938*32 = 62035, B = 35732242, arrivals 141/187. -/
theorem cell4_arrivals :
    iter 141 35732242 = 1 ∧ iter 187 321590177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35732242 ↔ P 321590177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 186, value 2. -/
theorem cell4_meet : iter 186 35732242 = iter 186 321590177 := by
  decide +kernel
/-- Cell 5 at j = 1938: u = 3 + 1938*64 = 124035, B = 71444242, arrivals 115/112. -/
theorem cell5_arrivals :
    iter 115 71444242 = 1 ∧ iter 112 642998177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71444242 ↔ P 642998177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 71444242 ≠ iter k 642998177 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1938: u = 99 + 1938*128 = 248163, B = 142941970, arrivals 170/170. -/
theorem cell6_arrivals :
    iter 170 142941970 = 1 ∧ iter 170 1286477729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142941970 ↔ P 1286477729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 20375462. -/
theorem cell6_meet : iter 25 142941970 = iter 25 1286477729 := by
  decide +kernel
/-- Cell 7 at j = 1938: u = 35 + 1938*256 = 496163, B = 285789970, arrivals 87/87. -/
theorem cell7_arrivals :
    iter 87 285789970 = 1 ∧ iter 87 2572109729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 285789970 ↔ P 2572109729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 33, value 1432181. -/
theorem cell7_meet : iter 33 285789970 = iter 33 2572109729 := by
  decide +kernel
/-- Cell 8 at j = 1938: u = 419 + 1938*512 = 992675, B = 571780882, arrivals 237/237. -/
theorem cell8_arrivals :
    iter 237 571780882 = 1 ∧ iter 237 5146027937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 571780882 ↔ P 5146027937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 96596975. -/
theorem cell8_meet : iter 20 571780882 = iter 20 5146027937 := by
  decide +kernel
/-- Cell 9 at j = 1938: u = 675 + 1938*1024 = 1985187, B = 1143467794, arrivals 192/192. -/
theorem cell9_arrivals :
    iter 192 1143467794 = 1 ∧ iter 192 10291210145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143467794 ↔ P 10291210145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 36220889. -/
theorem cell9_meet : iter 24 1143467794 = iter 24 10291210145 := by
  decide +kernel
/-- Cell 10 at j = 1938: u = 163 + 1938*2048 = 3969187, B = 2286251794, arrivals 90/250. -/
theorem cell10_arrivals :
    iter 90 2286251794 = 1 ∧ iter 250 20576266145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2286251794 ↔ P 20576266145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 249, value 2. -/
theorem cell10_meet : iter 249 2286251794 = iter 249 20576266145 := by
  decide +kernel
/-- Cell 11 at j = 1938: u = 1187 + 1938*4096 = 7939235, B = 4572999442, arrivals 140/175. -/
theorem cell11_arrivals :
    iter 140 4572999442 = 1 ∧ iter 175 41156994977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4572999442 ↔ P 41156994977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4572999442 ≠ iter k 41156994977 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1938: u = 7331 + 1938*8192 = 15883427, B = 9148854034, arrivals 195/130. -/
theorem cell12_arrivals :
    iter 195 9148854034 = 1 ∧ iter 130 82339686305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9148854034 ↔ P 82339686305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 9148854034 ≠ iter k 82339686305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1938: u = 3235 + 1938*16384 = 31755427, B = 18291126034, arrivals 142/142. -/
theorem cell13_arrivals :
    iter 142 18291126034 = 1 ∧ iter 142 164620134305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18291126034 ↔ P 164620134305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 68, value 344513. -/
theorem cell13_meet : iter 68 18291126034 = iter 68 164620134305 := by
  decide +kernel
/-- Cell 14 at j = 1938: u = 11427 + 1938*32768 = 63515811, B = 36585107218, arrivals 178/178. -/
theorem cell14_arrivals :
    iter 178 36585107218 = 1 ∧ iter 178 329265964961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36585107218 ↔ P 329265964961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 56, value 11615015. -/
theorem cell14_meet : iter 56 36585107218 = iter 56 329265964961 := by
  decide +kernel
/-- Cell 16 at j = 1938: u = 27811 + 1938*131072 = 254045347, B = 146330119954, arrivals 145/145. -/
theorem cell16_arrivals :
    iter 145 146330119954 = 1 ∧ iter 145 1316971079585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 146330119954 ↔ P 1316971079585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 162956405. -/
theorem cell16_meet : iter 32 146330119954 = iter 32 1316971079585 := by
  decide +kernel
/-- Cell 17 at j = 1938: u = 224419 + 1938*262144 = 508259491, B = 292757466898, arrivals 181/146. -/
theorem cell17_arrivals :
    iter 181 292757466898 = 1 ∧ iter 146 2634817202081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 292757466898 ↔ P 2634817202081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 292757466898 ≠ iter k 2634817202081 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1938: u = 93347 + 1938*524288 = 1016163491, B = 585310170898, arrivals 201/147. -/
theorem cell18_arrivals :
    iter 201 585310170898 = 1 ∧ iter 147 5267791538081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585310170898 ↔ P 5267791538081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 200, value 2. -/
theorem cell18_meet : iter 200 585310170898 = iter 200 5267791538081 := by
  decide +kernel
/-- Cell 28 at j = 1938: u = 409824419 + 1938*452984832 = 878294428835, B = 505897591009042, arrivals 271/271. -/
theorem cell28_arrivals :
    iter 271 505897591009042 = 1 ∧ iter 271 4553078319081377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505897591009042 ↔ P 4553078319081377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 101, value 143250383. -/
theorem cell28_meet : iter 101 505897591009042 = iter 101 4553078319081377 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1938: [0, 2, 5, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2232658 ≠ iter k 20093921 ∧
    iter k 8934418 ≠ iter k 80409761 ∧
    iter k 71444242 ≠ iter k 642998177 ∧
    iter k 4572999442 ≠ iter k 41156994977 ∧
    iter k 9148854034 ≠ iter k 82339686305 ∧
    iter k 292757466898 ≠ iter k 2634817202081 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1938
