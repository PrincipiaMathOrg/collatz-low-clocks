import Mathlib.Tactic.Ring

/- Genuine upper collision at depth 86 (part lean-f85f53976e57, triage
   classification n-0b16f3c3b0, source mingying n-9ac6fe1d35).

   For t = 31776435331436152292616564 + 2^86 * w, z = 23184 + 2^20 * t,
   B and D the affine forms below: T^136 (9B-1) = T^155 (9D-1) uniformly
   in Nat w, while the B arms differ at clock 136 (lower strictly above
   upper, intercept and slope both larger).  Hence no same-clock B-arm
   contact at any k <= 136, and the upper tails coincide thereafter.

   Stem-check: the contact alone already appears in the pending
   Row314Depth86GDFSquare draft (lean-2aa848f5885a); the distinct content
   here is the arm difference / no-earlier-contact / tail consumer.
   The odd-denominator rational-centre interpretation and the
   Source.gap / same-wallet consumer are NOT reproved here: terminal
   incompatibility enters only through explicit disjointness hypotheses.
   No callback is discharged by this file alone. -/

namespace Row314HardUpperCollision

/-- Shortcut Collatz step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Iterate of the shortcut step. -/
def iter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

/-- Affine pair step: `(intercept, slope)` under one shortcut step.
    The parity branch depends only on the intercept component; this is
    the correct evolution of `a + c * w` when the slope keeps the
    parity constant in `w` (see `run_affine`). -/
def step (p : Nat × Nat) : Nat × Nat :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2) else ((3 * p.1 + 1) / 2, 3 * p.2 / 2)

/-- Iterate of the affine pair step. -/
def run : Nat → Nat × Nat → Nat × Nat
  | 0, p => p
  | n + 1, p => run n (step p)

/-- The value component of a pair run is the shortcut iterate,
    whatever slope is carried along. -/
theorem iter_eq_fst_run (n x c : Nat) : iter n x = (run n (x, c)).1 := by
  induction n generalizing x c with
  | zero => rfl
  | succ n ih =>
    show iter n (T x) = (run n (step (x, c))).1
    rw [ih (T x) (step (x, c)).2]
    congr 1
    by_cases h : x % 2 = 0 <;> simp [T, step, h]

/-- Affine uniformity: if `2 ^ n ∣ c`, the parity word of `a + c * w`
    over the first `n` shortcut steps is independent of `w`, and the
    pair run computes the affine form of the endpoint. -/
theorem run_affine : ∀ (n a c w : Nat), 2 ^ n ∣ c →
    run n (a + c * w, c) = ((run n (a, c)).1 + (run n (a, c)).2 * w, (run n (a, c)).2) := by
  intro n
  induction n with
  | zero => intro a c w _; rfl
  | succ n ih =>
    intro a c w hc
    obtain ⟨k, hk⟩ := hc
    have hc2 : c % 2 = 0 := by
      rw [hk, pow_succ]
      have e : 2 ^ n * 2 * k = 2 * (2 ^ n * k) := by ring
      rw [e]; exact Nat.mul_mod_right 2 _
    have hpar : (a + c * w) % 2 = a % 2 := by
      have : (c * w) % 2 = 0 := by
        rw [Nat.mul_mod, hc2]; simp
      omega
    have hdvd : 2 ^ n ∣ (step (a, c)).2 := by
      by_cases h : a % 2 = 0 <;> simp only [step, h, ite_true, ite_false]
      · refine ⟨k, ?_⟩
        rw [hk, pow_succ]
        have e : 2 ^ n * 2 * k = 2 * (2 ^ n * k) := by ring
        rw [e]; exact Nat.mul_div_cancel_left _ (by decide)
      · refine ⟨3 * k, ?_⟩
        rw [hk, pow_succ]
        have e : 3 * (2 ^ n * 2 * k) = 2 * (2 ^ n * (3 * k)) := by ring
        rw [e]; exact Nat.mul_div_cancel_left _ (by decide)
    have hstep : step (a + c * w, c) =
        ((step (a, c)).1 + (step (a, c)).2 * w, (step (a, c)).2) := by
      by_cases h : a % 2 = 0 <;> simp only [step, hpar, h, ite_true, ite_false]
      · obtain ⟨m, hm⟩ : ∃ m, c = 2 * m := ⟨c / 2, by omega⟩
        rw [hm]
        have e : 2 * m / 2 = m := by omega
        have e2 : (2 * m) * w = 2 * (m * w) := by ring
        rw [e, e2]; congr 1 <;> omega
      · obtain ⟨m, hm⟩ : ∃ m, c = 2 * m := ⟨c / 2, by omega⟩
        rw [hm]
        have e : 3 * (2 * m) / 2 = 3 * m := by omega
        have e2 : (2 * m) * w = 2 * (m * w) := by ring
        have e3 : (3 * m) * w = 3 * (m * w) := by ring
        rw [e, e2, e3]; congr 1 <;> omega
    show run n (step (a + c * w, c)) = _
    rw [hstep, ih _ _ w hdvd]
    rfl


def z0 : Nat := 23184 + 2 ^ 20 * 31776435331436152292616564
def b0 : Nat := 2223208050643090 + 5135673858195456 * z0
def d0 : Nat := 2193284489633938 + 5066549580791808 * z0
def s : Nat := 5135673858195456 * 2 ^ 106
def v : Nat := 5066549580791808 * 2 ^ 106
def B (w : Nat) : Nat := b0 + s * w
def D (w : Nat) : Nat := d0 + v * w

/-- Lower B-arm affine pair at clock 136. -/
def Lpair : Nat × Nat :=
  (546346841265159282593756168806952531113,
   1330279464729113309844748891857449678409)
/-- Upper B-arm (= D-upper) affine pair at clocks 136 / 155. -/
def Upair : Nat × Nat :=
  (60705204585017698065972907645216947902,
   147808829414345923316083210206383297601)

set_option maxRecDepth 4096 in
theorem base_pairs :
    run 136 (b0, s) = Lpair ∧
    run 136 (9 * b0 - 1, 9 * s) = Upair ∧
    run 155 (9 * d0 - 1, 9 * v) = Upair := by
  decide +kernel

theorem dvd_s136 : 2 ^ 136 ∣ s := ⟨4782969, by unfold s; ring⟩
theorem dvd_v155 : 2 ^ 155 ∣ v := ⟨9, by unfold v; ring⟩
theorem dvd_nine_s : 2 ^ 136 ∣ 9 * s := by
  obtain ⟨k, hk⟩ := dvd_s136; exact ⟨9 * k, by rw [hk]; ring⟩
theorem dvd_nine_v : 2 ^ 155 ∣ 9 * v := by
  obtain ⟨k, hk⟩ := dvd_v155; exact ⟨9 * k, by rw [hk]; ring⟩

/-- Affine endpoint forms, uniformly in `w`. -/
theorem endpoints (w : Nat) :
    iter 136 (B w) = Lpair.1 + Lpair.2 * w ∧
    iter 136 (9 * B w - 1) = Upair.1 + Upair.2 * w ∧
    iter 155 (9 * D w - 1) = Upair.1 + Upair.2 * w := by
  obtain ⟨hL, hU, hV⟩ := base_pairs
  have hb0 : 0 < b0 := by decide +kernel
  have hd0 : 0 < d0 := by decide +kernel
  have eB : 9 * B w - 1 = (9 * b0 - 1) + (9 * s) * w := by
    unfold B; rw [Nat.mul_assoc]; omega
  have eD : 9 * D w - 1 = (9 * d0 - 1) + (9 * v) * w := by
    unfold D; rw [Nat.mul_assoc]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [iter_eq_fst_run 136 (B w) s]
    show (run 136 (b0 + s * w, s)).1 = _
    rw [run_affine 136 b0 s w dvd_s136, hL]
  · rw [iter_eq_fst_run 136 (9 * B w - 1) (9 * s), eB,
      run_affine 136 (9 * b0 - 1) (9 * s) w dvd_nine_s, hU]
  · rw [iter_eq_fst_run 155 (9 * D w - 1) (9 * v), eD,
      run_affine 155 (9 * d0 - 1) (9 * v) w dvd_nine_v, hV]

/-- The genuine upper collision, uniformly in `w`. -/
theorem collision (w : Nat) :
    iter 136 (9 * B w - 1) = iter 155 (9 * D w - 1) := by
  obtain ⟨-, hU, hV⟩ := endpoints w; rw [hU, hV]

/-- The B arms differ at clock 136: lower strictly above upper. -/
theorem arms_differ (w : Nat) :
    iter 136 (9 * B w - 1) < iter 136 (B w) := by
  obtain ⟨hL, hU, -⟩ := endpoints w
  rw [hL, hU]
  unfold Lpair Upair
  have h1 : 147808829414345923316083210206383297601 * w ≤
      1330279464729113309844748891857449678409 * w :=
    Nat.mul_le_mul_right w (by decide)
  omega

theorem iter_add (a b x : Nat) : iter (a + b) x = iter b (iter a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih =>
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [this]
    show iter (a + b) (T x) = iter b (iter a (T x))
    exact ih (T x)

/-- No same-clock B-arm contact at any clock `k ≤ 136`: an earlier
    contact would persist to clock 136, contradicting `arms_differ`. -/
theorem no_same_clock_contact {w k : Nat} (hk : k ≤ 136) :
    iter k (B w) ≠ iter k (9 * B w - 1) := by
  intro h
  have h136 : iter 136 (B w) = iter 136 (9 * B w - 1) := by
    have e : 136 = k + (136 - k) := by omega
    conv_lhs => rw [e, iter_add]
    conv_rhs => rw [e, iter_add]
    rw [h]
  exact absurd h136 (ne_of_gt (arms_differ w))

/-- Upper tails coincide after the collision. -/
theorem tail_eq (w n : Nat) :
    iter (136 + n) (9 * B w - 1) = iter (155 + n) (9 * D w - 1) := by
  rw [iter_add, iter_add, collision w]

/-- Terminal-cycle incompatibility consumer: disjoint terminal sets
    cannot both contain the common upper tail.  The identification of
    the actual terminal sets (negative cycle vs zero/positive cycle)
    and the rational-centre interpretation are explicit hypotheses. -/
theorem incompatible_terminal {S U : Nat → Prop} {w n : Nat}
    (hdisj : ∀ x, S x → ¬ U x)
    (hS : S (iter (136 + n) (9 * B w - 1)))
    (hU : U (iter (155 + n) (9 * D w - 1))) : False :=
  hdisj _ hS (tail_eq w n ▸ hU)

#print axioms endpoints
#print axioms collision
#print axioms arms_differ
#print axioms no_same_clock_contact
#print axioms tail_eq
#print axioms incompatible_terminal

end Row314HardUpperCollision
