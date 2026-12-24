set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2520.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2520, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2520 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2520.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2520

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










/-- Cell 0 at j = 2520: u = 0 + 2520*2 = 5040, B = 2903122, arrivals 158/158. -/
theorem cell0_arrivals :
    iter 158 2903122 = 1 ∧ iter 158 26128097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2903122 ↔ P 26128097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 34, value 589214. -/
theorem cell0_meet : iter 34 2903122 = iter 34 26128097 := by
  decide +kernel
/-- Cell 1 at j = 2520: u = 1 + 2520*4 = 10081, B = 5806738, arrivals 86/121. -/
theorem cell1_arrivals :
    iter 86 5806738 = 1 ∧ iter 121 52260641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5806738 ↔ P 52260641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5806738 ≠ iter k 52260641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2520: u = 7 + 2520*8 = 20167, B = 11616274, arrivals 84/122. -/
theorem cell2_arrivals :
    iter 84 11616274 = 1 ∧ iter 122 104546465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11616274 ↔ P 104546465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 121, value 2. -/
theorem cell2_meet : iter 121 11616274 = iter 121 104546465 := by
  decide +kernel
/-- Cell 3 at j = 2520: u = 11 + 2520*16 = 40331, B = 23230738, arrivals 123/88. -/
theorem cell3_arrivals :
    iter 123 23230738 = 1 ∧ iter 88 209076641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23230738 ↔ P 209076641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23230738 ≠ iter k 209076641 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2520: u = 19 + 2520*32 = 80659, B = 46459666, arrivals 89/189. -/
theorem cell4_arrivals :
    iter 89 46459666 = 1 ∧ iter 189 418136993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46459666 ↔ P 418136993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 188, value 2. -/
theorem cell4_meet : iter 188 46459666 = iter 188 418136993 := by
  decide +kernel
/-- Cell 5 at j = 2520: u = 3 + 2520*64 = 161283, B = 92899090, arrivals 182/182. -/
theorem cell5_arrivals :
    iter 182 92899090 = 1 ∧ iter 182 836091809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92899090 ↔ P 836091809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 42, value 1988570. -/
theorem cell5_meet : iter 42 92899090 = iter 42 836091809 := by
  decide +kernel
/-- Cell 6 at j = 2520: u = 99 + 2520*128 = 322659, B = 185851666, arrivals 229/229. -/
theorem cell6_arrivals :
    iter 229 185851666 = 1 ∧ iter 229 1672664993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185851666 ↔ P 1672664993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 75440018. -/
theorem cell6_meet : iter 33 185851666 = iter 33 1672664993 := by
  decide +kernel
/-- Cell 7 at j = 2520: u = 35 + 2520*256 = 645155, B = 371609362, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 371609362 = 1 ∧ iter 127 3344484257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371609362 ↔ P 3344484257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 37202897. -/
theorem cell7_meet : iter 16 371609362 = iter 16 3344484257 := by
  decide +kernel
/-- Cell 8 at j = 2520: u = 419 + 2520*512 = 1290659, B = 743419666, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 743419666 = 1 ∧ iter 128 6690776993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743419666 ↔ P 6690776993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 55819433. -/
theorem cell8_meet : iter 18 743419666 = iter 18 6690776993 := by
  decide +kernel
/-- Cell 9 at j = 2520: u = 675 + 2520*1024 = 2581155, B = 1486745362, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1486745362 = 1 ∧ iter 129 13380708257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1486745362 ↔ P 13380708257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 59604194. -/
theorem cell9_meet : iter 30 1486745362 = iter 30 13380708257 := by
  decide +kernel
/-- Cell 10 at j = 2520: u = 163 + 2520*2048 = 5161123, B = 2972806930, arrivals 168/271. -/
theorem cell10_arrivals :
    iter 168 2972806930 = 1 ∧ iter 271 26755262369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2972806930 ↔ P 26755262369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2972806930 ≠ iter k 26755262369 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2520: u = 1187 + 2520*4096 = 10323107, B = 5946109714, arrivals 131/207. -/
theorem cell11_arrivals :
    iter 131 5946109714 = 1 ∧ iter 207 53514987425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5946109714 ↔ P 53514987425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 5946109714 = iter 206 53514987425 := by
  decide +kernel
/-- Cell 12 at j = 2520: u = 7331 + 2520*8192 = 20651171, B = 11895074578, arrivals 132/235. -/
theorem cell12_arrivals :
    iter 132 11895074578 = 1 ∧ iter 235 107055671201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11895074578 ↔ P 107055671201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 11895074578 ≠ iter k 107055671201 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2520: u = 3235 + 2520*16384 = 41290915, B = 23783567122, arrivals 133/133. -/
theorem cell13_arrivals :
    iter 133 23783567122 = 1 ∧ iter 133 214052104097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23783567122 ↔ P 214052104097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 95456900. -/
theorem cell13_meet : iter 46 23783567122 = iter 46 214052104097 := by
  decide +kernel
/-- Cell 14 at j = 2520: u = 11427 + 2520*32768 = 82586787, B = 47569989394, arrivals 237/134. -/
theorem cell14_arrivals :
    iter 237 47569989394 = 1 ∧ iter 134 428129904545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47569989394 ↔ P 428129904545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47569989394 ≠ iter k 428129904545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2520: u = 27811 + 2520*131072 = 330329251, B = 190269648658, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 190269648658 = 1 ∧ iter 163 1712426837921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190269648658 ↔ P 1712426837921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 72, value 223985. -/
theorem cell16_meet : iter 72 190269648658 = iter 72 1712426837921 := by
  decide +kernel
/-- Cell 17 at j = 2520: u = 224419 + 2520*262144 = 660827299, B = 380636524306, arrivals 99/148. -/
theorem cell17_arrivals :
    iter 99 380636524306 = 1 ∧ iter 148 3425728718753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380636524306 ↔ P 3425728718753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 380636524306 ≠ iter k 3425728718753 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2520: u = 93347 + 2520*524288 = 1321299107, B = 761068285714, arrivals 203/203. -/
theorem cell18_arrivals :
    iter 203 761068285714 = 1 ∧ iter 203 6849614571425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761068285714 ↔ P 6849614571425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 89389217. -/
theorem cell18_meet : iter 40 761068285714 = iter 40 6849614571425 := by
  decide +kernel
/-- Cell 28 at j = 2520: u = 409824419 + 2520*452984832 = 1141931601059, B = 657752602210066, arrivals 292/143. -/
theorem cell28_arrivals :
    iter 292 657752602210066 = 1 ∧ iter 143 5919773419890593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 657752602210066 ↔ P 5919773419890593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 657752602210066 ≠ iter k 5919773419890593 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2520: [1, 3, 10, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5806738 ≠ iter k 52260641 ∧
    iter k 23230738 ≠ iter k 209076641 ∧
    iter k 2972806930 ≠ iter k 26755262369 ∧
    iter k 11895074578 ≠ iter k 107055671201 ∧
    iter k 47569989394 ≠ iter k 428129904545 ∧
    iter k 380636524306 ≠ iter k 3425728718753 ∧
    iter k 657752602210066 ≠ iter k 5919773419890593 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2520
