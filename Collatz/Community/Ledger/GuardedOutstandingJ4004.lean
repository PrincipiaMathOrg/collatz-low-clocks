set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4004.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4004, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4004 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4004.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4004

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










/-- Cell 0 at j = 4004: u = 0 + 4004*2 = 8008, B = 4612690, arrivals 127/119. -/
theorem cell0_arrivals :
    iter 127 4612690 = 1 ∧ iter 119 41514209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4612690 ↔ P 41514209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 4612690 = iter 126 41514209 := by
  decide +kernel
/-- Cell 1 at j = 4004: u = 1 + 4004*4 = 16017, B = 9225874, arrivals 63/120. -/
theorem cell1_arrivals :
    iter 63 9225874 = 1 ∧ iter 120 83032865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9225874 ↔ P 83032865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9225874 ≠ iter k 83032865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4004: u = 7 + 4004*8 = 32039, B = 18454546, arrivals 213/129. -/
theorem cell2_arrivals :
    iter 213 18454546 = 1 ∧ iter 129 166090913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18454546 ↔ P 166090913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 212, value 2. -/
theorem cell2_meet : iter 212 18454546 = iter 212 166090913 := by
  decide +kernel
/-- Cell 3 at j = 4004: u = 11 + 4004*16 = 64075, B = 36907282, arrivals 214/168. -/
theorem cell3_arrivals :
    iter 214 36907282 = 1 ∧ iter 168 332165537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36907282 ↔ P 332165537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 213, value 2. -/
theorem cell3_meet : iter 213 36907282 = iter 213 332165537 := by
  decide +kernel
/-- Cell 4 at j = 4004: u = 19 + 4004*32 = 128147, B = 73812754, arrivals 142/74. -/
theorem cell4_arrivals :
    iter 142 73812754 = 1 ∧ iter 74 664314785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73812754 ↔ P 664314785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 73812754 = iter 141 664314785 := by
  decide +kernel
/-- Cell 5 at j = 4004: u = 3 + 4004*64 = 256259, B = 147605266, arrivals 151/151. -/
theorem cell5_arrivals :
    iter 151 147605266 = 1 ∧ iter 151 1328447393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147605266 ↔ P 1328447393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 39, value 312059. -/
theorem cell5_meet : iter 39 147605266 = iter 39 1328447393 := by
  decide +kernel
/-- Cell 6 at j = 4004: u = 99 + 4004*128 = 512611, B = 295264018, arrivals 128/128. -/
theorem cell6_arrivals :
    iter 128 295264018 = 1 ∧ iter 128 2657376161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 295264018 ↔ P 2657376161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 66, value 66737. -/
theorem cell6_meet : iter 66 295264018 = iter 66 2657376161 := by
  decide +kernel
/-- Cell 7 at j = 4004: u = 35 + 4004*256 = 1025059, B = 590434066, arrivals 218/218. -/
theorem cell7_arrivals :
    iter 218 590434066 = 1 ∧ iter 218 5313906593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 590434066 ↔ P 5313906593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 59110076. -/
theorem cell7_meet : iter 16 590434066 = iter 16 5313906593 := by
  decide +kernel
/-- Cell 8 at j = 4004: u = 419 + 4004*512 = 2050467, B = 1181069074, arrivals 130/238. -/
theorem cell8_arrivals :
    iter 130 1181069074 = 1 ∧ iter 238 10629621665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1181069074 ↔ P 10629621665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 237, value 2. -/
theorem cell8_meet : iter 237 1181069074 = iter 237 10629621665 := by
  decide +kernel
/-- Cell 9 at j = 4004: u = 675 + 4004*1024 = 4100771, B = 2362044178, arrivals 128/220. -/
theorem cell9_arrivals :
    iter 128 2362044178 = 1 ∧ iter 220 21258397601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2362044178 ↔ P 21258397601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 219, value 2. -/
theorem cell9_meet : iter 219 2362044178 = iter 219 21258397601 := by
  decide +kernel
/-- Cell 10 at j = 4004: u = 163 + 4004*2048 = 8200355, B = 4723404562, arrivals 221/164. -/
theorem cell10_arrivals :
    iter 221 4723404562 = 1 ∧ iter 164 42510641057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4723404562 ↔ P 42510641057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4723404562 ≠ iter k 42510641057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4004: u = 1187 + 4004*4096 = 16401571, B = 9447304978, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 9447304978 = 1 ∧ iter 157 85025744801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9447304978 ↔ P 85025744801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 149628080. -/
theorem cell11_meet : iter 25 9447304978 = iter 25 85025744801 := by
  decide +kernel
/-- Cell 12 at j = 4004: u = 7331 + 4004*8192 = 32808099, B = 18897465106, arrivals 223/166. -/
theorem cell12_arrivals :
    iter 223 18897465106 = 1 ∧ iter 166 170077185953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18897465106 ↔ P 170077185953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18897465106 ≠ iter k 170077185953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4004: u = 3235 + 4004*16384 = 65604771, B = 37788348178, arrivals 205/178. -/
theorem cell13_arrivals :
    iter 205 37788348178 = 1 ∧ iter 178 340095133601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37788348178 ↔ P 340095133601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37788348178 ≠ iter k 340095133601 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4004: u = 11427 + 4004*32768 = 131214499, B = 75579551506, arrivals 133/225. -/
theorem cell14_arrivals :
    iter 133 75579551506 = 1 ∧ iter 225 680215963553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 75579551506 ↔ P 680215963553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 224, value 2. -/
theorem cell14_meet : iter 224 75579551506 = iter 224 680215963553 := by
  decide +kernel
/-- Cell 16 at j = 4004: u = 27811 + 4004*131072 = 524840099, B = 302307897106, arrivals 222/138. -/
theorem cell16_arrivals :
    iter 222 302307897106 = 1 ∧ iter 138 2720771073953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302307897106 ↔ P 2720771073953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 221, value 2. -/
theorem cell16_meet : iter 221 302307897106 = iter 221 2720771073953 := by
  decide +kernel
/-- Cell 17 at j = 4004: u = 224419 + 4004*262144 = 1049848995, B = 604713021202, arrivals 228/209. -/
theorem cell17_arrivals :
    iter 228 604713021202 = 1 ∧ iter 209 5442417190817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 604713021202 ↔ P 5442417190817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 604713021202 ≠ iter k 5442417190817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4004: u = 93347 + 4004*524288 = 2099342499, B = 1209221279506, arrivals 183/224. -/
theorem cell18_arrivals :
    iter 183 1209221279506 = 1 ∧ iter 224 10882991515553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1209221279506 ↔ P 10882991515553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1209221279506 ≠ iter k 10882991515553 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4004: u = 409824419 + 4004*452984832 = 1814161091747, B = 1044956788846354, arrivals 177/261. -/
theorem cell28_arrivals :
    iter 177 1044956788846354 = 1 ∧ iter 261 9404611099617185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044956788846354 ↔ P 9404611099617185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 260, value 2. -/
theorem cell28_meet : iter 260 1044956788846354 = iter 260 9404611099617185 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4004: [1, 10, 12, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 9225874 ≠ iter k 83032865 ∧
    iter k 4723404562 ≠ iter k 42510641057 ∧
    iter k 18897465106 ≠ iter k 170077185953 ∧
    iter k 37788348178 ≠ iter k 340095133601 ∧
    iter k 604713021202 ≠ iter k 5442417190817 ∧
    iter k 1209221279506 ≠ iter k 10882991515553 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4004
