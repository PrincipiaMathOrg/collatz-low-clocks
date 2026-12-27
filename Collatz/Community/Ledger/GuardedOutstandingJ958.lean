set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 958.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 958, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 958 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 958.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ958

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










/-- Cell 0 at j = 958: u = 0 + 958*2 = 1916, B = 1103698, arrivals 63/98. -/
theorem cell0_arrivals :
    iter 63 1103698 = 1 ∧ iter 98 9933281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1103698 ↔ P 9933281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1103698 ≠ iter k 9933281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 958: u = 1 + 958*4 = 3833, B = 2207890, arrivals 118/118. -/
theorem cell1_arrivals :
    iter 118 2207890 = 1 ∧ iter 118 19871009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2207890 ↔ P 19871009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 177032. -/
theorem cell1_meet : iter 29 2207890 = iter 29 19871009 := by
  decide +kernel
/-- Cell 2 at j = 958: u = 7 + 958*8 = 7671, B = 4418578, arrivals 119/165. -/
theorem cell2_arrivals :
    iter 119 4418578 = 1 ∧ iter 165 39767201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4418578 ↔ P 39767201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 164, value 2. -/
theorem cell2_meet : iter 164 4418578 = iter 164 39767201 := by
  decide +kernel
/-- Cell 3 at j = 958: u = 11 + 958*16 = 15339, B = 8835346, arrivals 128/128. -/
theorem cell3_arrivals :
    iter 128 8835346 = 1 ∧ iter 128 79518113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8835346 ↔ P 79518113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 378254. -/
theorem cell3_meet : iter 41 8835346 = iter 41 79518113 := by
  decide +kernel
/-- Cell 4 at j = 958: u = 19 + 958*32 = 30675, B = 17668882, arrivals 102/102. -/
theorem cell4_arrivals :
    iter 102 17668882 = 1 ∧ iter 102 159019937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17668882 ↔ P 159019937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 28, value 104942. -/
theorem cell4_meet : iter 28 17668882 = iter 28 159019937 := by
  decide +kernel
/-- Cell 5 at j = 958: u = 3 + 958*64 = 61315, B = 35317522, arrivals 68/141. -/
theorem cell5_arrivals :
    iter 68 35317522 = 1 ∧ iter 141 317857697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35317522 ↔ P 317857697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 35317522 ≠ iter k 317857697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 958: u = 99 + 958*128 = 122723, B = 70688530, arrivals 104/115. -/
theorem cell6_arrivals :
    iter 104 70688530 = 1 ∧ iter 115 636196769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70688530 ↔ P 636196769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 70688530 ≠ iter k 636196769 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 958: u = 35 + 958*256 = 245283, B = 141283090, arrivals 70/70. -/
theorem cell7_arrivals :
    iter 70 141283090 = 1 ∧ iter 70 1271547809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141283090 ↔ P 1271547809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 839126. -/
theorem cell7_meet : iter 28 141283090 = iter 28 1271547809 := by
  decide +kernel
/-- Cell 8 at j = 958: u = 419 + 958*512 = 490915, B = 282767122, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 282767122 = 1 ∧ iter 136 2544904097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282767122 ↔ P 2544904097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 31847222. -/
theorem cell8_meet : iter 19 282767122 = iter 19 2544904097 := by
  decide +kernel
/-- Cell 9 at j = 958: u = 675 + 958*1024 = 981667, B = 565440274, arrivals 145/145. -/
theorem cell9_arrivals :
    iter 145 565440274 = 1 ∧ iter 145 5088962465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565440274 ↔ P 5088962465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 37, value 531299. -/
theorem cell9_meet : iter 37 565440274 = iter 37 5088962465 := by
  decide +kernel
/-- Cell 10 at j = 958: u = 163 + 958*2048 = 1962147, B = 1130196754, arrivals 211/135. -/
theorem cell10_arrivals :
    iter 211 1130196754 = 1 ∧ iter 135 10171770785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130196754 ↔ P 10171770785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 210, value 2. -/
theorem cell10_meet : iter 210 1130196754 = iter 210 10171770785 := by
  decide +kernel
/-- Cell 11 at j = 958: u = 1187 + 958*4096 = 3925155, B = 2260889362, arrivals 212/212. -/
theorem cell11_arrivals :
    iter 212 2260889362 = 1 ∧ iter 212 20348004257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2260889362 ↔ P 20348004257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 13428137. -/
theorem cell11_meet : iter 28 2260889362 = iter 28 20348004257 := by
  decide +kernel
/-- Cell 12 at j = 958: u = 7331 + 958*8192 = 7855267, B = 4524633874, arrivals 110/167. -/
theorem cell12_arrivals :
    iter 110 4524633874 = 1 ∧ iter 167 40721704865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4524633874 ↔ P 40721704865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4524633874 ≠ iter k 40721704865 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 958: u = 3235 + 958*16384 = 15699107, B = 9042685714, arrivals 111/111. -/
theorem cell13_arrivals :
    iter 111 9042685714 = 1 ∧ iter 111 81384171425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9042685714 ↔ P 81384171425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 52, value 1701254. -/
theorem cell13_meet : iter 52 9042685714 = iter 52 81384171425 := by
  decide +kernel
/-- Cell 14 at j = 958: u = 11427 + 958*32768 = 31403171, B = 18088226578, arrivals 150/196. -/
theorem cell14_arrivals :
    iter 150 18088226578 = 1 ∧ iter 196 162794039201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18088226578 ↔ P 162794039201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 18088226578 = iter 195 162794039201 := by
  decide +kernel
/-- Cell 16 at j = 958: u = 27811 + 958*131072 = 125594787, B = 72342597394, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 72342597394 = 1 ∧ iter 179 651083376545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72342597394 ↔ P 651083376545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 2910080. -/
theorem cell16_meet : iter 78 72342597394 = iter 78 651083376545 := by
  decide +kernel
/-- Cell 17 at j = 958: u = 224419 + 958*262144 = 251358371, B = 144782421778, arrivals 145/191. -/
theorem cell17_arrivals :
    iter 145 144782421778 = 1 ∧ iter 191 1303041796001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144782421778 ↔ P 1303041796001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 144782421778 = iter 190 1303041796001 := by
  decide +kernel
/-- Cell 18 at j = 958: u = 93347 + 958*524288 = 502361251, B = 289360080658, arrivals 181/173. -/
theorem cell18_arrivals :
    iter 181 289360080658 = 1 ∧ iter 173 2604240725921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289360080658 ↔ P 2604240725921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 180, value 2. -/
theorem cell18_meet : iter 180 289360080658 = iter 180 2604240725921 := by
  decide +kernel
/-- Cell 28 at j = 958: u = 409824419 + 958*452984832 = 434369293475, B = 250196713041682, arrivals 262/262. -/
theorem cell28_arrivals :
    iter 262 250196713041682 = 1 ∧ iter 262 2251770417375137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250196713041682 ↔ P 2251770417375137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 55, value 1961290622. -/
theorem cell28_meet : iter 55 250196713041682 = iter 55 2251770417375137 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 958: [0, 5, 6, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1103698 ≠ iter k 9933281 ∧
    iter k 35317522 ≠ iter k 317857697 ∧
    iter k 70688530 ≠ iter k 636196769 ∧
    iter k 4524633874 ≠ iter k 40721704865 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell6_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ958
