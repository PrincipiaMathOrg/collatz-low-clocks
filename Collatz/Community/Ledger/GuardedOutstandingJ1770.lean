set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1770.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1770, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1770 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1770.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1770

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










/-- Cell 0 at j = 1770: u = 0 + 1770*2 = 3540, B = 2039122, arrivals 129/148. -/
theorem cell0_arrivals :
    iter 129 2039122 = 1 ∧ iter 148 18352097 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2039122 ↔ P 18352097 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2039122 ≠ iter k 18352097 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1770: u = 1 + 1770*4 = 7081, B = 4078738, arrivals 76/95. -/
theorem cell1_arrivals :
    iter 76 4078738 = 1 ∧ iter 95 36708641 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4078738 ↔ P 36708641 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4078738 ≠ iter k 36708641 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1770: u = 7 + 1770*8 = 14167, B = 8160274, arrivals 150/150. -/
theorem cell2_arrivals :
    iter 150 8160274 = 1 ∧ iter 150 73442465 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8160274 ↔ P 73442465 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 104, value 5690. -/
theorem cell2_meet : iter 104 8160274 = iter 104 73442465 := by
  decide +kernel
/-- Cell 3 at j = 1770: u = 11 + 1770*16 = 28331, B = 16318738, arrivals 132/94. -/
theorem cell3_arrivals :
    iter 132 16318738 = 1 ∧ iter 94 146868641 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16318738 ↔ P 146868641 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 131, value 2. -/
theorem cell3_meet : iter 131 16318738 = iter 131 146868641 := by
  decide +kernel
/-- Cell 4 at j = 1770: u = 19 + 1770*32 = 56659, B = 32635666, arrivals 106/133. -/
theorem cell4_arrivals :
    iter 106 32635666 = 1 ∧ iter 133 293720993 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32635666 ↔ P 293720993 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32635666 ≠ iter k 293720993 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1770: u = 3 + 1770*64 = 113283, B = 65251090, arrivals 134/96. -/
theorem cell5_arrivals :
    iter 134 65251090 = 1 ∧ iter 96 587259809 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65251090 ↔ P 587259809 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 133, value 2. -/
theorem cell5_meet : iter 133 65251090 = iter 133 587259809 := by
  decide +kernel
/-- Cell 6 at j = 1770: u = 99 + 1770*128 = 226659, B = 130555666, arrivals 135/135. -/
theorem cell6_arrivals :
    iter 135 130555666 = 1 ∧ iter 135 1175000993 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130555666 ↔ P 1175000993 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 16542110. -/
theorem cell6_meet : iter 22 130555666 = iter 22 1175000993 := by
  decide +kernel
/-- Cell 7 at j = 1770: u = 35 + 1770*256 = 453155, B = 261017362, arrivals 163/98. -/
theorem cell7_arrivals :
    iter 163 261017362 = 1 ∧ iter 98 2349156257 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261017362 ↔ P 2349156257 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 261017362 ≠ iter k 2349156257 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1770: u = 419 + 1770*512 = 906659, B = 522235666, arrivals 137/137. -/
theorem cell8_arrivals :
    iter 137 522235666 = 1 ∧ iter 137 4700120993 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522235666 ↔ P 4700120993 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 132340169. -/
theorem cell8_meet : iter 21 522235666 = iter 21 4700120993 := by
  decide +kernel
/-- Cell 9 at j = 1770: u = 675 + 1770*1024 = 1813155, B = 1044377362, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 1044377362 = 1 ∧ iter 138 9399396257 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044377362 ↔ P 9399396257 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 589457. -/
theorem cell9_meet : iter 52 1044377362 = iter 52 9399396257 := by
  decide +kernel
/-- Cell 10 at j = 1770: u = 163 + 1770*2048 = 3625123, B = 2088070930, arrivals 104/288. -/
theorem cell10_arrivals :
    iter 104 2088070930 = 1 ∧ iter 288 18792638369 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2088070930 ↔ P 18792638369 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 287, value 2. -/
theorem cell10_meet : iter 287 2088070930 = iter 287 18792638369 := by
  decide +kernel
/-- Cell 11 at j = 1770: u = 1187 + 1770*4096 = 7251107, B = 4176637714, arrivals 167/281. -/
theorem cell11_arrivals :
    iter 167 4176637714 = 1 ∧ iter 281 37589739425 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4176637714 ↔ P 37589739425 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 280, value 2. -/
theorem cell11_meet : iter 280 4176637714 = iter 280 37589739425 := by
  decide +kernel
/-- Cell 12 at j = 1770: u = 7331 + 1770*8192 = 14507171, B = 8356130578, arrivals 103/187. -/
theorem cell12_arrivals :
    iter 103 8356130578 = 1 ∧ iter 187 75205175201 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8356130578 ↔ P 75205175201 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 8356130578 = iter 186 75205175201 := by
  decide +kernel
/-- Cell 13 at j = 1770: u = 3235 + 1770*16384 = 29002915, B = 16705679122, arrivals 169/245. -/
theorem cell13_arrivals :
    iter 169 16705679122 = 1 ∧ iter 245 150351112097 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16705679122 ↔ P 150351112097 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 244, value 2. -/
theorem cell13_meet : iter 244 16705679122 = iter 244 150351112097 := by
  decide +kernel
/-- Cell 14 at j = 1770: u = 11427 + 1770*32768 = 58010787, B = 33414213394, arrivals 97/246. -/
theorem cell14_arrivals :
    iter 97 33414213394 = 1 ∧ iter 246 300727920545 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33414213394 ↔ P 300727920545 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 33414213394 ≠ iter k 300727920545 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1770: u = 27811 + 1770*131072 = 232025251, B = 133646544658, arrivals 172/313. -/
theorem cell16_arrivals :
    iter 172 133646544658 = 1 ∧ iter 313 1202818901921 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 133646544658 ↔ P 1202818901921 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 133646544658 ≠ iter k 1202818901921 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1770: u = 224419 + 1770*262144 = 464219299, B = 267390316306, arrivals 165/230. -/
theorem cell17_arrivals :
    iter 165 267390316306 = 1 ∧ iter 230 2406512846753 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267390316306 ↔ P 2406512846753 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 267390316306 ≠ iter k 2406512846753 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1770: u = 93347 + 1770*524288 = 928083107, B = 534575869714, arrivals 147/261. -/
theorem cell18_arrivals :
    iter 147 534575869714 = 1 ∧ iter 261 4811182827425 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534575869714 ↔ P 4811182827425 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 260, value 2. -/
theorem cell18_meet : iter 260 534575869714 = iter 260 4811182827425 := by
  decide +kernel
/-- Cell 28 at j = 1770: u = 409824419 + 1770*452984832 = 802192977059, B = 462063154786066, arrivals 217/217. -/
theorem cell28_arrivals :
    iter 217 462063154786066 = 1 ∧ iter 217 4158568393074593 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 462063154786066 ↔ P 4158568393074593 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 89, value 6616212455. -/
theorem cell28_meet : iter 89 462063154786066 = iter 89 4158568393074593 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1770: [0, 1, 4, 7, 14, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2039122 ≠ iter k 18352097 ∧
    iter k 4078738 ≠ iter k 36708641 ∧
    iter k 32635666 ≠ iter k 293720993 ∧
    iter k 261017362 ≠ iter k 2349156257 ∧
    iter k 33414213394 ≠ iter k 300727920545 ∧
    iter k 133646544658 ≠ iter k 1202818901921 ∧
    iter k 267390316306 ≠ iter k 2406512846753 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell14_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1770
