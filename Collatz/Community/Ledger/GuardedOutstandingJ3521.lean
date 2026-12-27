set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3521.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3521, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3521 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3521.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3521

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










/-- Cell 0 at j = 3521: u = 0 + 3521*2 = 7042, B = 4056274, arrivals 114/114. -/
theorem cell0_arrivals :
    iter 114 4056274 = 1 ∧ iter 114 36506465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4056274 ↔ P 36506465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 91, value 3530. -/
theorem cell0_meet : iter 91 4056274 = iter 91 36506465 := by
  decide +kernel
/-- Cell 1 at j = 3521: u = 1 + 3521*4 = 14085, B = 8113042, arrivals 61/77. -/
theorem cell1_arrivals :
    iter 61 8113042 = 1 ∧ iter 77 73017377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8113042 ↔ P 73017377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 2. -/
theorem cell1_meet : iter 76 8113042 = iter 76 73017377 := by
  decide +kernel
/-- Cell 2 at j = 3521: u = 7 + 3521*8 = 28175, B = 16228882, arrivals 86/116. -/
theorem cell2_arrivals :
    iter 86 16228882 = 1 ∧ iter 116 146059937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16228882 ↔ P 146059937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 16228882 = iter 115 146059937 := by
  decide +kernel
/-- Cell 3 at j = 3521: u = 11 + 3521*16 = 56347, B = 32455954, arrivals 179/95. -/
theorem cell3_arrivals :
    iter 179 32455954 = 1 ∧ iter 95 292103585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32455954 ↔ P 292103585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 178, value 2. -/
theorem cell3_meet : iter 178 32455954 = iter 178 292103585 := by
  decide +kernel
/-- Cell 4 at j = 3521: u = 19 + 3521*32 = 112691, B = 64910098, arrivals 191/191. -/
theorem cell4_arrivals :
    iter 191 64910098 = 1 ∧ iter 191 584190881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64910098 ↔ P 584190881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 47, value 390782. -/
theorem cell4_meet : iter 47 64910098 = iter 47 584190881 := by
  decide +kernel
/-- Cell 5 at j = 3521: u = 3 + 3521*64 = 225347, B = 129799954, arrivals 211/219. -/
theorem cell5_arrivals :
    iter 211 129799954 = 1 ∧ iter 219 1168199585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129799954 ↔ P 1168199585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 218, value 2. -/
theorem cell5_meet : iter 218 129799954 = iter 218 1168199585 := by
  decide +kernel
/-- Cell 6 at j = 3521: u = 99 + 3521*128 = 450787, B = 259653394, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 259653394 = 1 ∧ iter 90 2336880545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 259653394 ↔ P 2336880545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 48, value 9650. -/
theorem cell6_meet : iter 48 259653394 = iter 48 2336880545 := by
  decide +kernel
/-- Cell 7 at j = 3521: u = 35 + 3521*256 = 901411, B = 519212818, arrivals 121/121. -/
theorem cell7_arrivals :
    iter 121 519212818 = 1 ∧ iter 121 4672915361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 519212818 ↔ P 4672915361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 77969864. -/
theorem cell7_meet : iter 17 519212818 = iter 17 4672915361 := by
  decide +kernel
/-- Cell 8 at j = 3521: u = 419 + 3521*512 = 1803171, B = 1038626578, arrivals 184/184. -/
theorem cell8_arrivals :
    iter 184 1038626578 = 1 ∧ iter 184 9347639201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1038626578 ↔ P 9347639201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 71, value 7337. -/
theorem cell8_meet : iter 71 1038626578 = iter 71 9347639201 := by
  decide +kernel
/-- Cell 9 at j = 3521: u = 675 + 3521*1024 = 3606179, B = 2077159186, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 2077159186 = 1 ∧ iter 123 18694432673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2077159186 ↔ P 18694432673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 296085719. -/
theorem cell9_meet : iter 25 2077159186 = iter 25 18694432673 := by
  decide +kernel
/-- Cell 10 at j = 3521: u = 163 + 3521*2048 = 7211171, B = 4153634578, arrivals 124/178. -/
theorem cell10_arrivals :
    iter 124 4153634578 = 1 ∧ iter 178 37382711201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4153634578 ↔ P 37382711201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 177, value 2. -/
theorem cell10_meet : iter 177 4153634578 = iter 177 37382711201 := by
  decide +kernel
/-- Cell 11 at j = 3521: u = 1187 + 3521*4096 = 14423203, B = 8307765010, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 8307765010 = 1 ∧ iter 125 74769885089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8307765010 ↔ P 74769885089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 108, value 497. -/
theorem cell11_meet : iter 108 8307765010 = iter 108 74769885089 := by
  decide +kernel
/-- Cell 12 at j = 3521: u = 7331 + 3521*8192 = 28851363, B = 16618385170, arrivals 96/245. -/
theorem cell12_arrivals :
    iter 96 16618385170 = 1 ∧ iter 245 149565466529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16618385170 ↔ P 149565466529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16618385170 ≠ iter k 149565466529 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3521: u = 3235 + 3521*16384 = 57691299, B = 33230188306, arrivals 127/265. -/
theorem cell13_arrivals :
    iter 127 33230188306 = 1 ∧ iter 265 299071694753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33230188306 ↔ P 299071694753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 264, value 2. -/
theorem cell13_meet : iter 264 33230188306 = iter 264 299071694753 := by
  decide +kernel
/-- Cell 14 at j = 3521: u = 11427 + 3521*32768 = 115387555, B = 66463231762, arrivals 128/201. -/
theorem cell14_arrivals :
    iter 128 66463231762 = 1 ∧ iter 201 598169085857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66463231762 ↔ P 598169085857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66463231762 ≠ iter k 598169085857 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3521: u = 27811 + 3521*131072 = 461532323, B = 265842618130, arrivals 230/230. -/
theorem cell16_arrivals :
    iter 230 265842618130 = 1 ∧ iter 230 2392583563169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265842618130 ↔ P 2392583563169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 78, value 10693883. -/
theorem cell16_meet : iter 78 265842618130 = iter 78 2392583563169 := by
  decide +kernel
/-- Cell 17 at j = 3521: u = 224419 + 3521*262144 = 923233443, B = 531782463250, arrivals 101/334. -/
theorem cell17_arrivals :
    iter 101 531782463250 = 1 ∧ iter 334 4786042169249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531782463250 ↔ P 4786042169249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 531782463250 ≠ iter k 4786042169249 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3521: u = 93347 + 3521*524288 = 1846111395, B = 1063360163602, arrivals 132/162. -/
theorem cell18_arrivals :
    iter 132 1063360163602 = 1 ∧ iter 162 9570241472417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1063360163602 ↔ P 9570241472417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 1063360163602 = iter 161 9570241472417 := by
  decide +kernel
/-- Cell 28 at j = 3521: u = 409824419 + 3521*452984832 = 1595369417891, B = 918932784705298, arrivals 202/183. -/
theorem cell28_arrivals :
    iter 202 918932784705298 = 1 ∧ iter 183 8270395062347681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 918932784705298 ↔ P 8270395062347681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 918932784705298 ≠ iter k 8270395062347681 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3521: [12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16618385170 ≠ iter k 149565466529 ∧
    iter k 66463231762 ≠ iter k 598169085857 ∧
    iter k 531782463250 ≠ iter k 4786042169249 ∧
    iter k 918932784705298 ≠ iter k 8270395062347681 :=
  ⟨cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3521
