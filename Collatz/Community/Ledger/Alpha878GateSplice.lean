/-! Alpha878 v3=5 gate splice exact-hit (lean-41feee5328d4),
after tcejvan19's alpha878 gate and deusalter's vacuity critique,
via think-9933561d2deb (findings n-07b0e009b0).

Plain significance: verification/formalization of the precise gate
equations, not a new mechanism. Gate878 equations give the exact
contacts T^16 Z = 9B-1 and T^(q+4) (9c-1) = Z, v3(k)=5 exactly
(as 243 ∣ k, ¬729 ∣ k), Small78/81 (81c < 78B), and Linear
V c < V B under explicit V c = c, V B = B hypotheses. The splice to
Q P B / Paid is packaged only with oor/S/PairSmall-or-cash/Qc and the
catalogue splice implication as explicit hypotheses (ledger-heavy
definitions, hybrid policy): the gate alone does not prove Paid,
and no callback is discharged. v3>=6 remains open. -/

namespace Alpha878GateSplice

/-- Shortcut Collatz map. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

theorem iter_succ (n x : Nat) : iter (n + 1) x = iter n (T x) := rfl

def buyer (k : Nat) : Nat := 10 + 144 * k
def tower (v : Nat) : Nat := 17 + 243 * v
def Z878 (lp : Nat) : Nat := 878 + 3145728 * lp

/-- The alpha878 gate equations. -/
structure Gate878 (lp q w v : Nat) : Prop where
  hq : 5 ≤ q
  hlp : 3 ^ (q + 1) * w = 293 + 1048576 * lp
  hv : 2 ^ q * w = tower v

/-- T^16 of the gate point is exactly 9B-1, B = buyer (243 lp). -/
theorem iter16_Z878 (lp : Nat) :
    iter 16 (Z878 lp) = 9 * buyer (243 * lp) - 1 := by
  have s0 : T (878 + 3145728 * lp) = 439 + 1572864 * lp := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s1 : T (439 + 1572864 * lp) = 659 + 2359296 * lp := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s2 : T (659 + 2359296 * lp) = 989 + 3538944 * lp := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s3 : T (989 + 3538944 * lp) = 1484 + 5308416 * lp := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s4 : T (1484 + 5308416 * lp) = 742 + 2654208 * lp := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s5 : T (742 + 2654208 * lp) = 371 + 1327104 * lp := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s6 : T (371 + 1327104 * lp) = 557 + 1990656 * lp := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s7 : T (557 + 1990656 * lp) = 836 + 2985984 * lp := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s8 : T (836 + 2985984 * lp) = 418 + 1492992 * lp := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s9 : T (418 + 1492992 * lp) = 209 + 746496 * lp := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s10 : T (209 + 746496 * lp) = 314 + 1119744 * lp := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s11 : T (314 + 1119744 * lp) = 157 + 559872 * lp := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s12 : T (157 + 559872 * lp) = 236 + 839808 * lp := by unfold T; rw [ite_eq_right (by omega)]; omega
  have s13 : T (236 + 839808 * lp) = 118 + 419904 * lp := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s14 : T (118 + 419904 * lp) = 59 + 209952 * lp := by unfold T; rw [ite_eq_left (by omega)]; omega
  have s15 : T (59 + 209952 * lp) = 89 + 314928 * lp := by unfold T; rw [ite_eq_right (by omega)]; omega
  unfold Z878 buyer
  rw [show (16 : Nat) = 15 + 1 from rfl, iter_succ, s0]
  rw [show (15 : Nat) = 14 + 1 from rfl, iter_succ, s1]
  rw [show (14 : Nat) = 13 + 1 from rfl, iter_succ, s2]
  rw [show (13 : Nat) = 12 + 1 from rfl, iter_succ, s3]
  rw [show (12 : Nat) = 11 + 1 from rfl, iter_succ, s4]
  rw [show (11 : Nat) = 10 + 1 from rfl, iter_succ, s5]
  rw [show (10 : Nat) = 9 + 1 from rfl, iter_succ, s6]
  rw [show (9 : Nat) = 8 + 1 from rfl, iter_succ, s7]
  rw [show (8 : Nat) = 7 + 1 from rfl, iter_succ, s8]
  rw [show (7 : Nat) = 6 + 1 from rfl, iter_succ, s9]
  rw [show (6 : Nat) = 5 + 1 from rfl, iter_succ, s10]
  rw [show (5 : Nat) = 4 + 1 from rfl, iter_succ, s11]
  rw [show (4 : Nat) = 3 + 1 from rfl, iter_succ, s12]
  rw [show (3 : Nat) = 2 + 1 from rfl, iter_succ, s13]
  rw [show (2 : Nat) = 1 + 1 from rfl, iter_succ, s14]
  rw [show (1 : Nat) = 0 + 1 from rfl, iter_succ, s15]
  show 89 + 314928 * lp = 9 * buyer (243 * lp) - 1
  unfold buyer
  omega

/-- Odd run: iter n (2^n * w - 1) = 3^n * w - 1 for odd w. -/
theorem odd_run : ∀ (n w : Nat), w % 2 = 1 →
    iter n (2 ^ n * w - 1) = 3 ^ n * w - 1 := by
  intro n
  induction n with
  | zero => intro w _; rfl
  | succ n ih =>
    intro w hw
    have hpos : 0 < 2 ^ (n + 1) * w := by
      have : 0 < w := by omega
      exact Nat.mul_pos (Nat.pow_pos (by decide : (0 : Nat) < 2)) this
    have he : 2 ^ (n + 1) * w = 2 * (2 ^ n * w) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    have hodd : (2 ^ (n + 1) * w - 1) % 2 = 1 := by omega
    have hstep : T (2 ^ (n + 1) * w - 1) = 2 ^ n * (3 * w) - 1 := by
      unfold T
      rw [ite_eq_right (by omega : ¬ (2 ^ (n + 1) * w - 1) % 2 = 0)]
      have e3 : 2 ^ n * (3 * w) = 3 * (2 ^ n * w) := Nat.mul_left_comm ..
      omega
    rw [iter_succ, hstep, ih (3 * w) (by omega)]
    congr 1
    rw [Nat.pow_succ', Nat.mul_assoc, Nat.mul_left_comm]

theorem w_odd {lp q w v : Nat} (g : Gate878 lp q w v) : w % 2 = 1 := by
  have h := g.hlp
  have h3 : (3 ^ (q + 1) * w) % 2 = w % 2 := by
    have : 3 ^ (q + 1) % 2 = 1 := by
      rw [Nat.pow_mod, show (3 : Nat) % 2 = 1 from rfl, Nat.one_pow]
    rw [Nat.mul_mod, this]
    simp only [Nat.one_mul, Nat.mod_mod]
  omega

theorem lp_mod3 {lp q w v : Nat} (g : Gate878 lp q w v) : lp % 3 = 1 := by
  have h := g.hlp
  have h3 : (3 ^ (q + 1) * w) % 3 = 0 := by
    apply Nat.dvd_iff_mod_eq_zero.mp
    exact ⟨3 ^ q * w, by rw [Nat.pow_succ', Nat.mul_assoc]⟩
  have h4 : (293 + 1048576 * lp) % 3 = 0 := by rw [← h]; exact h3
  omega

/-- v3(k) = 5 exactly for k = 243 * lp, in divisibility form. -/
theorem v3_k {lp q w v : Nat} (g : Gate878 lp q w v) :
    243 ∣ 243 * lp ∧ ¬ 729 ∣ 243 * lp := by
  have hlp3 := lp_mod3 g
  constructor
  · exact ⟨lp, rfl⟩
  · intro hd
    obtain ⟨m, hm⟩ := hd
    omega

/-- Bridge contact: T^(q+4) (9c-1) = Z, c = buyer v. -/
theorem bridge {lp q w v : Nat} (g : Gate878 lp q w v) :
    iter (q + 4) (9 * buyer v - 1) = Z878 lp := by
  have hw := w_odd g
  have hwpos : 0 < w := by omega
  have hA : 0 < 2 ^ q * w := Nat.mul_pos (Nat.pow_pos (by decide : (0 : Nat) < 2)) hwpos
  -- two steps: 9c-1 -> 8*2^q*w - 2 -> 2^(q+2)*w - 1
  have hx : 3 * (9 * buyer v - 1) + 1 = 16 * (2 ^ q * w) - 4 := by
    have hv := g.hv
    unfold buyer tower at *
    omega
  have hodd : (9 * buyer v - 1) % 2 = 1 := by
    unfold buyer; omega
  have h1 : T (9 * buyer v - 1) = 8 * (2 ^ q * w) - 2 := by
    unfold T
    rw [ite_eq_right (by omega : ¬ (9 * buyer v - 1) % 2 = 0)]
    omega
  have h2 : T (8 * (2 ^ q * w) - 2) = 2 ^ (q + 2) * w - 1 := by
    unfold T
    rw [ite_eq_left (by omega : (8 * (2 ^ q * w) - 2) % 2 = 0)]
    have e : 2 ^ (q + 2) * w = 4 * (2 ^ q * w) := by
      rw [show q + 2 = 2 + q from by omega, Nat.pow_add,
        show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_assoc]
    omega
  have hsplit : iter (q + 4) (9 * buyer v - 1)
      = iter (q + 2) (2 ^ (q + 2) * w - 1) := by
    show iter (q + 2 + 1 + 1) _ = _
    rw [iter_succ, h1, iter_succ, h2]
  rw [hsplit, odd_run (q + 2) w hw]
  unfold Z878
  have e : 3 ^ (q + 2) * w = 879 + 3145728 * lp := by
    have h := g.hlp
    have e2 : 3 ^ (q + 2) * w = 3 * (3 ^ (q + 1) * w) := by
      rw [show q + 2 = (q + 1) + 1 from rfl, Nat.pow_succ', Nat.mul_assoc]
    omega
  omega

/-- Key growth bound: 2^(20+q) ≤ 56862 * 3^(q+1) for q ≥ 5. -/
theorem growth : ∀ q : Nat, 5 ≤ q → 2 ^ (20 + q) ≤ 56862 * 3 ^ (q + 1) := by
  have aux : ∀ r : Nat, 2 ^ (25 + r) ≤ 56862 * 3 ^ (6 + r) := by
    intro r
    induction r with
    | zero => decide
    | succ n ih =>
      have e1 : 2 ^ (25 + (n + 1)) = 2 * 2 ^ (25 + n) := by
        rw [show 25 + (n + 1) = (25 + n) + 1 from rfl, Nat.pow_succ']
      have e2 : 56862 * 3 ^ (6 + (n + 1)) = 3 * (56862 * 3 ^ (6 + n)) := by
        rw [show 6 + (n + 1) = (6 + n) + 1 from rfl, Nat.pow_succ']
        omega
      omega
  intro q hq
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h := aux r
  have e1 : 20 + (5 + r) = 25 + r := by omega
  have e2 : 5 + r + 1 = 6 + r := by omega
  rw [e1, e2]
  exact h

/-- Small78/81: 81c < 78B. -/
theorem small78 {lp q w v : Nat} (g : Gate878 lp q w v) :
    81 * buyer v < 78 * buyer (243 * lp) := by
  have hwpos : 0 < w := by have := w_odd g; omega
  have hgrow := growth q g.hq
  have hkey : 1048576 * (2 ^ q * w) ≤ 56862 * (3 ^ (q + 1) * w) := by
    have e1 : 1048576 * (2 ^ q * w) = 2 ^ (20 + q) * w := by
      rw [Nat.pow_add, show (2 : Nat) ^ 20 = 1048576 from rfl, Nat.mul_assoc]
    have e2 : 56862 * (3 ^ (q + 1) * w) = (56862 * 3 ^ (q + 1)) * w :=
      (Nat.mul_assoc ..).symm
    rw [e1, e2]
    exact Nat.mul_le_mul_right w hgrow
  have hv := g.hv
  have hlp := g.hlp
  simp only [buyer, tower] at *
  omega

theorem c_lt_B {lp q w v : Nat} (g : Gate878 lp q w v) :
    buyer v < buyer (243 * lp) := by
  have h := small78 g
  omega

/-- Linear helper: V c < V B under explicit V c = c, V B = B. -/
theorem linear_lt {lp q w v : Nat} (g : Gate878 lp q w v)
    (V : Nat → Nat) (hVc : V (buyer v) = buyer v)
    (hVB : V (buyer (243 * lp)) = buyer (243 * lp)) :
    V (buyer v) < V (buyer (243 * lp)) := by
  rw [hVc, hVB]
  exact c_lt_B g

/-- Splice packaging: Q P B from the gate contacts plus explicit
oor / S / PairSmall-or-cash / Qc inputs and the catalogue splice
implication. The gate alone does not prove Paid. -/
theorem splice_of_inputs {lp q w v : Nat} (g : Gate878 lp q w v)
    (P : Nat → Prop) (Q : (Nat → Prop) → Nat → Prop)
    (oor S PairSmallOrCash : Nat → Prop)
    (hoor : oor (buyer (243 * lp)))
    (hSB : S (buyer (243 * lp))) (hSc : S (buyer v))
    (hpair : PairSmallOrCash (buyer (243 * lp)))
    (hQc : Q P (buyer v))
    (hSplice : iter 16 (Z878 lp) = 9 * buyer (243 * lp) - 1 →
      iter (q + 4) (9 * buyer v - 1) = Z878 lp →
      81 * buyer v < 78 * buyer (243 * lp) →
      oor (buyer (243 * lp)) → S (buyer (243 * lp)) → S (buyer v) →
      PairSmallOrCash (buyer (243 * lp)) → Q P (buyer v) →
      Q P (buyer (243 * lp))) :
    Q P (buyer (243 * lp)) :=
  hSplice (iter16_Z878 lp) (bridge g) (small78 g) hoor hSB hSc hpair hQc

/-- Inhabited q=5 instance. -/
theorem inhabited_q5 : Gate878 197236 5 283699501 37359605 := by
  constructor <;> decide

theorem inhabited_q5_contacts :
    iter 16 (Z878 197236) = 9 * buyer (243 * 197236) - 1 ∧
    iter (5 + 4) (9 * buyer 37359605 - 1) = Z878 197236 ∧
    81 * buyer 37359605 < 78 * buyer (243 * 197236) ∧
    243 ∣ 243 * 197236 ∧ ¬ 729 ∣ 243 * 197236 :=
  ⟨iter16_Z878 _, bridge inhabited_q5, small78 inhabited_q5,
   (v3_k inhabited_q5).1, (v3_k inhabited_q5).2⟩

end Alpha878GateSplice

#print axioms Alpha878GateSplice.iter16_Z878
#print axioms Alpha878GateSplice.bridge
#print axioms Alpha878GateSplice.small78
#print axioms Alpha878GateSplice.inhabited_q5_contacts
