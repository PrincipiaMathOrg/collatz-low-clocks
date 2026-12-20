import Mathlib.Tactic.Ring

/- Two strictly smaller original Shield comparisons on the b81_42
   v = 12967 mod 16384 hard chart (part lean-01769a53ab84, triage
   classification n-0b16f3c3b0, source n-76489761c9).

   Buyer B(v) = 3262650918149458 + 4874877920083968 * v
   (stride = 2^22 * 3^19, B(v) = 82 mod 576).
   Case 1 (positive anchor a): v = a + 2^585 w, v' = a + 3*2^583 w,
     T^607 B(v) = T^605 B(v') = 1 + 3^314 w,
     T^607 (9B(v)-1) = T^605 (9B(v')-1) = 2 + 3^323 w.
   Case 2 (negative reference, w = 1 + t): v = v1 + 9*2^594 t,
     v' = v1' + 2^597 t,
     T^616 B(v) = T^619 B(v') = (3^332 - 7) + 3^332 t,
     T^616 (9B(v)-1) = T^619 (9B(v')-1) = (3^335 - 10) + 3^335 t.
   In both cases v' < v (case 1 for w >= 1) and v = v' = 12967
   mod 16384, so B(v') is a strictly smaller same-chart comparison
   and the Q comparison transfers from B(v') to B(v).

   Stem-check: anchor and buyer constants absent from local ledger
   sources.  The Shield certificate for B(v') (b81_42[28]
   CarrySix/replacement ticket), the actual Callback/upper-H16
   identification old(B(v)) = K*2^30*B(v), and the Below/Q consumer
   at actual rank are NOT reproved here: they enter only through
   the explicit hypotheses of `cost_lt_of_interfaces` /
   `q_of_helper`.  No callback is discharged by this file alone. -/

namespace Row314B8142ShieldTransfers12967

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



/-- Buyer on the b81_42 chart. -/
def B (v : Nat) : Nat := 3262650918149458 + 4874877920083968 * v

theorem B_mod576 (v : Nat) : B v % 576 = 82 := by
  unfold B; omega

theorem B_pos (v : Nat) : 0 < B v := by unfold B; omega

theorem B_lt_of_lt {v v' : Nat} (h : v' < v) : B v' < B v := by
  unfold B; omega

/-- Positive anchor, case 1. -/
def a1 : Nat := 12303403233967509566119

/-- Case 2 base parameters (w = 1 in the signed reference form). -/
def v1 : Nat := 9 * 2 ^ 594 - 16215263103987457232217
def v1' : Nat := 2 ^ 597 - 16215263103987457232217

set_option maxRecDepth 8192 in
/-- Affine endpoint pairs, case 1: slopes are the w-slopes of the
    two arms; intercepts are the anchor endpoints 1 and 2. -/
theorem pairs1 :
    run 607 (B a1, 4874877920083968 * 2 ^ 585) = (1, 3 ^ 314) ∧
    run 605 (B a1, 4874877920083968 * (3 * 2 ^ 583)) = (1, 3 ^ 314) ∧
    run 607 (9 * B a1 - 1, 9 * (4874877920083968 * 2 ^ 585)) = (2, 3 ^ 323) ∧
    run 605 (9 * B a1 - 1, 9 * (4874877920083968 * (3 * 2 ^ 583))) = (2, 3 ^ 323) := by
  decide +kernel

set_option maxRecDepth 8192 in
/-- Affine endpoint pairs, case 2 (t = w - 1). -/
theorem pairs2 :
    run 616 (B v1, 4874877920083968 * (9 * 2 ^ 594)) = (3 ^ 332 - 7, 3 ^ 332) ∧
    run 619 (B v1', 4874877920083968 * 2 ^ 597) = (3 ^ 332 - 7, 3 ^ 332) ∧
    run 616 (9 * B v1 - 1, 9 * (4874877920083968 * (9 * 2 ^ 594))) =
      (3 ^ 335 - 10, 3 ^ 335) ∧
    run 619 (9 * B v1' - 1, 9 * (4874877920083968 * 2 ^ 597)) =
      (3 ^ 335 - 10, 3 ^ 335) := by
  decide +kernel

/-- Contact from an affine endpoint pair: `x + c * w` at clock `n`. -/
theorem contact_of_pair {n x c e s w : Nat} (hc : 2 ^ n ∣ c)
    (hpair : run n (x, c) = (e, s)) :
    iter n (x + c * w) = e + s * w := by
  have h := run_affine n x c w hc
  rw [hpair] at h
  have hfst := congrArg Prod.fst h
  rw [iter_eq_fst_run]
  exact hfst

theorem dvd_stride (k m : Nat) (h : m ≤ 22 + k) :
    2 ^ m ∣ 4874877920083968 * 2 ^ k := by
  obtain ⟨r, hr⟩ : ∃ r, 22 + k = m + r := ⟨22 + k - m, by omega⟩
  refine ⟨3 ^ 19 * 2 ^ r, ?_⟩
  have hS : (4874877920083968 : Nat) = 2 ^ 22 * 3 ^ 19 := by decide +kernel
  rw [hS]
  have e : 2 ^ 22 * 3 ^ 19 * 2 ^ k = 3 ^ 19 * 2 ^ (22 + k) := by
    rw [pow_add]; ring
  rw [e, hr, pow_add]; ring

set_option maxRecDepth 8192 in
/-- Case 1 contacts, uniformly in w (w = 0 is the anchor visit to
    1 and 2). -/
theorem contacts1 (w : Nat) :
    iter 607 (B (a1 + 2 ^ 585 * w)) = 1 + 3 ^ 314 * w ∧
    iter 605 (B (a1 + 3 * 2 ^ 583 * w)) = 1 + 3 ^ 314 * w ∧
    iter 607 (9 * B (a1 + 2 ^ 585 * w) - 1) = 2 + 3 ^ 323 * w ∧
    iter 605 (9 * B (a1 + 3 * 2 ^ 583 * w) - 1) = 2 + 3 ^ 323 * w := by
  obtain ⟨h1, h2, h3, h4⟩ := pairs1
  have eB : ∀ d : Nat, B (a1 + d * w) = B a1 + (4874877920083968 * d) * w := by
    intro d; unfold B; ring
  have eU : ∀ d : Nat, 9 * B (a1 + d * w) - 1 =
      (9 * B a1 - 1) + (9 * (4874877920083968 * d)) * w := by
    intro d
    have h9 : (9 * (4874877920083968 * d)) * w =
        9 * ((4874877920083968 * d) * w) := by ring
    rw [eB d, h9]
    have hpos := B_pos a1
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eB]; exact contact_of_pair (dvd_stride 585 607 (by omega)) h1
  · have hd : (4874877920083968 : Nat) * (3 * 2 ^ 583) =
        3 * (4874877920083968 * 2 ^ 583) := by ring
    rw [eB]
    have := contact_of_pair (n := 605) (x := B a1)
      (c := 4874877920083968 * (3 * 2 ^ 583)) (w := w) ?_ h2
    · exact this
    · rw [hd]; exact Dvd.dvd.mul_left (dvd_stride 583 605 (by omega)) 3
  · rw [eU]
    exact contact_of_pair
      (Dvd.dvd.mul_left (dvd_stride 585 607 (by omega)) 9) h3
  · have hd : (4874877920083968 : Nat) * (3 * 2 ^ 583) =
        3 * (4874877920083968 * 2 ^ 583) := by ring
    rw [eU]
    refine contact_of_pair ?_ h4
    rw [hd]
    exact Dvd.dvd.mul_left
      (Dvd.dvd.mul_left (dvd_stride 583 605 (by omega)) 3) 9

set_option maxRecDepth 8192 in
/-- Case 2 contacts, uniformly in t (w = 1 + t in signed form). -/
theorem contacts2 (t : Nat) :
    iter 616 (B (v1 + 9 * 2 ^ 594 * t)) = (3 ^ 332 - 7) + 3 ^ 332 * t ∧
    iter 619 (B (v1' + 2 ^ 597 * t)) = (3 ^ 332 - 7) + 3 ^ 332 * t ∧
    iter 616 (9 * B (v1 + 9 * 2 ^ 594 * t) - 1) =
      (3 ^ 335 - 10) + 3 ^ 335 * t ∧
    iter 619 (9 * B (v1' + 2 ^ 597 * t) - 1) =
      (3 ^ 335 - 10) + 3 ^ 335 * t := by
  obtain ⟨h1, h2, h3, h4⟩ := pairs2
  have eB : ∀ (x d : Nat), B (x + d * t) = B x + (4874877920083968 * d) * t := by
    intro x d; unfold B; ring
  have eU : ∀ (x d : Nat), 9 * B (x + d * t) - 1 =
      (9 * B x - 1) + (9 * (4874877920083968 * d)) * t := by
    intro x d
    have h9 : (9 * (4874877920083968 * d)) * t =
        9 * ((4874877920083968 * d) * t) := by ring
    rw [eB x d, h9]
    have hpos := B_pos x
    omega
  have hd1 : (4874877920083968 : Nat) * (9 * 2 ^ 594) =
      9 * (4874877920083968 * 2 ^ 594) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eB]
    refine contact_of_pair ?_ h1
    rw [hd1]; exact Dvd.dvd.mul_left (dvd_stride 594 616 (by omega)) 9
  · rw [eB]; exact contact_of_pair (dvd_stride 597 619 (by omega)) h2
  · rw [eU]
    refine contact_of_pair ?_ h3
    rw [hd1]
    exact Dvd.dvd.mul_left
      (Dvd.dvd.mul_left (dvd_stride 594 616 (by omega)) 9) 9
  · rw [eU]
    exact contact_of_pair
      (Dvd.dvd.mul_left (dvd_stride 597 619 (by omega)) 9) h4

set_option maxRecDepth 8192 in
theorem residues1 (w : Nat) :
    (a1 + 2 ^ 585 * w) % 16384 = 12967 ∧
    (a1 + 3 * 2 ^ 583 * w) % 16384 = 12967 := by
  have h1 : (2 : Nat) ^ 585 = 16384 * 2 ^ 571 := by
    show 2 ^ 585 = 2 ^ 14 * 2 ^ 571; rw [← pow_add]
  have h2 : (3 : Nat) * 2 ^ 583 = 16384 * (3 * 2 ^ 569) := by
    have hp : (2 : Nat) ^ 583 = 2 ^ 14 * 2 ^ 569 := by rw [← pow_add]
    rw [hp]; ring
  unfold a1
  rw [h1, h2]
  omega

theorem smaller1 {w : Nat} (hw : 1 ≤ w) :
    a1 + 3 * 2 ^ 583 * w < a1 + 2 ^ 585 * w := by
  have h : (3 : Nat) * 2 ^ 583 < 2 ^ 585 := by decide +kernel
  have := Nat.mul_lt_mul_of_pos_right h hw
  omega

set_option maxRecDepth 8192 in
theorem residues2 (t : Nat) :
    (v1 + 9 * 2 ^ 594 * t) % 16384 = 12967 ∧
    (v1' + 2 ^ 597 * t) % 16384 = 12967 := by
  have hc : (16215263103987457232217 : Nat) % 16384 = 3417 := by decide
  have hlt1 : (16215263103987457232217 : Nat) < 9 * 2 ^ 594 := by
    decide +kernel
  have hlt2 : (16215263103987457232217 : Nat) < 2 ^ 597 := by
    decide +kernel
  have hd1 : (16384 : Nat) ∣ 9 * 2 ^ 594 := by
    refine ⟨9 * 2 ^ 580, ?_⟩
    have hp : (2 : Nat) ^ 594 = 2 ^ 14 * 2 ^ 580 := by rw [← pow_add]
    rw [hp]; ring
  have hd2 : (16384 : Nat) ∣ 2 ^ 597 := by
    refine ⟨2 ^ 583, ?_⟩
    rw [show (16384 : Nat) = 2 ^ 14 from rfl, ← pow_add]
  obtain ⟨k1, hk1⟩ := hd1
  obtain ⟨k2, hk2⟩ := hd2
  have hv1 : v1 + 16215263103987457232217 = 9 * 2 ^ 594 := by
    unfold v1; exact Nat.sub_add_cancel (le_of_lt hlt1)
  have hv2 : v1' + 16215263103987457232217 = 2 ^ 597 := by
    unfold v1'; exact Nat.sub_add_cancel (le_of_lt hlt2)
  have h3 : (9 : Nat) * 2 ^ 594 = 16384 * (9 * 2 ^ 580) := by
    have hp : (2 : Nat) ^ 594 = 2 ^ 14 * 2 ^ 580 := by rw [← pow_add]
    rw [hp]; ring
  have h4 : (2 : Nat) ^ 597 = 16384 * 2 ^ 583 := by
    rw [show (16384 : Nat) = 2 ^ 14 from rfl, ← pow_add]
  constructor <;> omega

theorem smaller2 (t : Nat) :
    v1' + 2 ^ 597 * t < v1 + 9 * 2 ^ 594 * t := by
  have h1 : (2 : Nat) ^ 597 < 9 * 2 ^ 594 := by decide +kernel
  have h2 : (16215263103987457232217 : Nat) < 2 ^ 597 := by decide +kernel
  have hbase : v1' < v1 := by unfold v1 v1'; omega
  have hmul : 2 ^ 597 * t ≤ 9 * 2 ^ 594 * t :=
    Nat.mul_le_mul_right t (le_of_lt h1)
  omega

/-- Q transfer: if P is shortcut-invariant and the comparison holds
    at the smaller helper B(v'), it holds at B(v), via either pair of
    contacts above (lower clocks i/i', upper clocks j/j'). -/
theorem q_of_helper {P : Nat → Prop} (hP : ∀ x, P (T x) ↔ P x)
    {x x' i i' j j' e f : Nat}
    (hl : iter i x = e) (hl' : iter i' x' = e)
    (hu : iter j (9 * x - 1) = f) (hu' : iter j' (9 * x' - 1) = f)
    (hhelper : P x' ↔ P (9 * x' - 1)) :
    P x ↔ P (9 * x - 1) := by
  have key : ∀ (n y : Nat), P (iter n y) ↔ P y := by
    intro n
    induction n with
    | zero => intro y; exact Iff.rfl
    | succ n ih =>
      intro y
      show P (iter n (T y)) ↔ P y
      exact (ih (T y)).trans (hP y)
  have h1 : P x ↔ P e := (key i x).symm.trans (by rw [hl])
  have h2 : P x' ↔ P e := (key i' x').symm.trans (by rw [hl'])
  have h3 : P (9 * x - 1) ↔ P f := (key j _).symm.trans (by rw [hu])
  have h4 : P (9 * x' - 1) ↔ P f := (key j' _).symm.trans (by rw [hu'])
  exact h1.trans (h2.symm.trans (hhelper.trans (h4.trans h3.symm)))

/-- Cost interface: a Shield helper at the smaller same-chart value
    is strictly cheaper than the buyer at its original rate.
    `hshield`/`hbuyer` are the explicit catalogue/Callback inputs. -/
theorem cost_lt_of_interfaces {cost : Nat → Nat} {K v v' : Nat}
    (hK : 0 < K) (hlt : v' < v)
    (hshield : cost (B v') ≤ K * 2 ^ 30 * B v')
    (hbuyer : cost (B v) = K * 2 ^ 30 * B v) :
    cost (B v') < cost (B v) := by
  rw [hbuyer]
  refine lt_of_le_of_lt hshield ?_
  have hB : B v' < B v := B_lt_of_lt hlt
  have hpos : 0 < K * 2 ^ 30 := by exact Nat.mul_pos hK (by decide +kernel)
  calc K * 2 ^ 30 * B v' < K * 2 ^ 30 * B v :=
        Nat.mul_lt_mul_of_pos_left hB hpos

#print axioms contacts1
#print axioms contacts2
#print axioms q_of_helper
#print axioms cost_lt_of_interfaces

end Row314B8142ShieldTransfers12967
