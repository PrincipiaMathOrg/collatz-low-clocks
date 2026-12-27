import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq

/- Depth-86 G,D,F square contacts (part lean-2aa848f5885a, triage
   classification n-0b16f3c3b0, source mingying n-4a84386998).

   Explicit affine identity formalization only.  For the whole chart
   `t = 31776435331436152292616564 + 2^86 * w`, `z = 23184 + 2^20 * t`,
   with B, D, F the affine forms below and G = D - 576, the four
   shortcut-orbit contacts of the rational-orbit square hold uniformly
   in `w`, together with positivity, residues mod 9, strict
   D, F, G < B, and the exceptional ternary class characterization.

   The landed `Row314RationalOrbitSquare.Contacts` / `Source.square`
   consumer, markedness of B, D, F, G, third-sibling classification and
   actual old-price fees are NOT reproved here: they enter only through
   the explicit hypothesis of `not_mark_of_covered`.  No callback is
   discharged by this file alone. -/

namespace Row314Depth86GDFSquare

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

/-- Chart parameter at `w = 0`: `z = 23184 + 2^20 * t`. -/
def z0 : Nat := 23184 + 2 ^ 20 * 31776435331436152292616564

/-- Buyer intercept (at `w = 0`). -/
def b0 : Nat := 2223208050643090 + 5135673858195456 * z0

/-- D intercept (at `w = 0`). -/
def d0 : Nat := 2193284489633938 + 5066549580791808 * z0

/-- F intercept (at `w = 0`). -/
def f0 : Nat := 274160561204242 + 633318697598976 * z0

/-- Buyer slope in `w`. -/
def s : Nat := 5135673858195456 * 2 ^ 106

/-- D (and G) slope in `w`. -/
def v : Nat := 5066549580791808 * 2 ^ 106

/-- F slope in `w`. -/
def fs : Nat := 633318697598976 * 2 ^ 106

/-- Chart parameter `z(w) = z0 + 2^106 * w`. -/
def z (w : Nat) : Nat := z0 + 2 ^ 106 * w

/-- Buyer form `B(w)`. -/
def B (w : Nat) : Nat := b0 + s * w

/-- D form. -/
def D (w : Nat) : Nat := d0 + v * w

/-- F form. -/
def F (w : Nat) : Nat := f0 + fs * w

/-- G form: `G = D - 576`. -/
def G (w : Nat) : Nat := D w - 576

/-- The four square contacts, as affine pair equalities. -/
def Contacts (w : Nat) : Prop :=
  run 47 (B w, s) = run 66 (G w, v) ∧
  run 136 (9 * B w - 1, 9 * s) = run 155 (9 * D w - 1, 9 * v) ∧
  run 60 (9 * G w - 1, 9 * v) = run 57 (9 * F w - 1, 9 * fs) ∧
  run 155 (D w, v) = run 152 (F w, fs)

set_option maxRecDepth 4096 in
/-- Base (`w = 0`) pair contacts and the exceptional-class residue,
    by kernel computation (mingying n-4a84386998). -/
theorem base_contacts :
    run 47 (b0, s) = run 66 (d0 - 576, v) ∧
    run 136 (9 * b0 - 1, 9 * s) = run 155 (9 * d0 - 1, 9 * v) ∧
    run 60 (9 * (d0 - 576) - 1, 9 * v) = run 57 (9 * f0 - 1, 9 * fs) ∧
    run 155 (d0, v) = run 152 (f0, fs) ∧
    z0 % 129140163 = 91960188 ∧
    (z0 + 2 ^ 106 * 20778322) % 129140163 = 76024744 := by
  decide +kernel

theorem dvd_s (n : Nat) (hn : n ≤ 136) : 2 ^ n ∣ s := by
  obtain ⟨k, hk⟩ : ∃ k, 136 = n + k := ⟨136 - n, by omega⟩
  refine ⟨4782969 * 2 ^ k, ?_⟩
  have hs : s = 4782969 * 2 ^ 136 := by unfold s; ring
  rw [hs, hk, pow_add]; ring

theorem dvd_v (n : Nat) (hn : n ≤ 155) : 2 ^ n ∣ v := by
  obtain ⟨k, hk⟩ : ∃ k, 155 = n + k := ⟨155 - n, by omega⟩
  refine ⟨9 * 2 ^ k, ?_⟩
  have hv : v = 9 * 2 ^ 155 := by unfold v; ring
  rw [hv, hk, pow_add]; ring

theorem dvd_fs (n : Nat) (hn : n ≤ 152) : 2 ^ n ∣ fs := by
  obtain ⟨k, hk⟩ : ∃ k, 152 = n + k := ⟨152 - n, by omega⟩
  refine ⟨9 * 2 ^ k, ?_⟩
  have hfs : fs = 9 * 2 ^ 152 := by unfold fs; ring
  rw [hfs, hk, pow_add]; ring

theorem dvd_nine_mul {c : Nat} (n : Nat) (h : 2 ^ n ∣ c) : 2 ^ n ∣ 9 * c := by
  obtain ⟨k, hk⟩ := h
  exact ⟨9 * k, by rw [hk]; ring⟩

/-- `G w` in affine form. -/
theorem G_affine (w : Nat) : G w = (d0 - 576) + v * w := by
  have hd0 : 576 ≤ d0 := by decide +kernel
  unfold G D
  omega

/-- The four square contacts hold for every `w` on the chart. -/
theorem contacts (w : Nat) : Contacts w := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := base_contacts
  refine ⟨?_, ?_, ?_, ?_⟩
  · show run 47 (b0 + s * w, s) = run 66 (G w, v)
    rw [G_affine, run_affine 47 b0 s w (dvd_s 47 (by omega)),
      run_affine 66 (d0 - 576) v w (dvd_v 66 (by omega)), h1]
  · have hb0 : 0 < b0 := by decide +kernel
    have hd0 : 0 < d0 := by decide +kernel
    have eB : 9 * B w - 1 = (9 * b0 - 1) + (9 * s) * w := by
      unfold B; rw [Nat.mul_assoc]; omega
    have eD : 9 * D w - 1 = (9 * d0 - 1) + (9 * v) * w := by
      unfold D; rw [Nat.mul_assoc]; omega
    rw [eB, eD, run_affine 136 (9 * b0 - 1) (9 * s) w
        (dvd_nine_mul 136 (dvd_s 136 (by omega))),
      run_affine 155 (9 * d0 - 1) (9 * v) w
        (dvd_nine_mul 155 (dvd_v 155 (by omega))), h2]
  · have hd0 : 576 < d0 := by decide +kernel
    have hf0 : 0 < f0 := by decide +kernel
    have eG : 9 * G w - 1 = (9 * (d0 - 576) - 1) + (9 * v) * w := by
      rw [G_affine, Nat.mul_assoc]; omega
    have eF : 9 * F w - 1 = (9 * f0 - 1) + (9 * fs) * w := by
      unfold F; rw [Nat.mul_assoc]; omega
    rw [eG, eF, run_affine 60 (9 * (d0 - 576) - 1) (9 * v) w
        (dvd_nine_mul 60 (dvd_v 60 (by omega))),
      run_affine 57 (9 * f0 - 1) (9 * fs) w
        (dvd_nine_mul 57 (dvd_fs 57 (by omega))), h3]
  · show run 155 (d0 + v * w, v) = run 152 (f0 + fs * w, fs)
    rw [run_affine 155 d0 v w (dvd_v 155 (by omega)),
      run_affine 152 f0 fs w (dvd_fs 152 (by omega)), h4]

/-- The four contacts as plain shortcut-orbit equalities. -/
theorem contacts_value (w : Nat) :
    iter 47 (B w) = iter 66 (G w) ∧
    iter 136 (9 * B w - 1) = iter 155 (9 * D w - 1) ∧
    iter 60 (9 * G w - 1) = iter 57 (9 * F w - 1) ∧
    iter 155 (D w) = iter 152 (F w) := by
  obtain ⟨h1, h2, h3, h4⟩ := contacts w
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iter_eq_fst_run 47 (B w) s, iter_eq_fst_run 66 (G w) v, h1]
  · rw [iter_eq_fst_run 136 (9 * B w - 1) (9 * s),
      iter_eq_fst_run 155 (9 * D w - 1) (9 * v), h2]
  · rw [iter_eq_fst_run 60 (9 * G w - 1) (9 * v),
      iter_eq_fst_run 57 (9 * F w - 1) (9 * fs), h3]
  · rw [iter_eq_fst_run 155 (D w) v, iter_eq_fst_run 152 (F w) fs, h4]

/-- Positivity, residues mod 9, and strict size below the buyer,
    uniformly in `w`. -/
theorem basic (w : Nat) :
    0 < G w ∧ G w % 9 = 1 ∧ D w % 9 = 1 ∧ F w % 9 = 1 ∧ B w % 9 = 1 ∧
    G w < B w ∧ D w < B w ∧ F w < B w := by
  have hvs : v ≤ s := by
    have hv : v = 4718592 * 2 ^ 136 := by unfold v; ring
    have hs : s = 4782969 * 2 ^ 136 := by unfold s; ring
    rw [hv, hs]; exact Nat.mul_le_mul_right _ (by decide)
  have hfss : fs ≤ s := by
    have hfs : fs = 589824 * 2 ^ 136 := by unfold fs; ring
    have hs : s = 4782969 * 2 ^ 136 := by unfold s; ring
    rw [hfs, hs]; exact Nat.mul_le_mul_right _ (by decide)
  have hvw : v * w ≤ s * w := Nat.mul_le_mul_right w hvs
  have hfsw : fs * w ≤ s * w := Nat.mul_le_mul_right w hfss
  have hz0pos : 0 < z0 := by unfold z0; omega
  have hz09 : z0 % 9 = 6 := by
    unfold z0; rw [Nat.add_mod, Nat.mul_mod]; decide +kernel
  have hb0 : b0 % 9 = 1 := by
    unfold b0; rw [Nat.add_mod, Nat.mul_mod, hz09]
  have hd0 : d0 % 9 = 1 := by
    unfold d0; rw [Nat.add_mod, Nat.mul_mod, hz09]
  have hf0 : f0 % 9 = 1 := by
    unfold f0; rw [Nat.add_mod, Nat.mul_mod, hz09]
  have hs9 : s % 9 = 0 := by
    unfold s; rw [Nat.mul_mod]; decide +kernel
  have hv9 : v % 9 = 0 := by
    unfold v; rw [Nat.mul_mod]; decide +kernel
  have hfs9 : fs % 9 = 0 := by
    unfold fs; rw [Nat.mul_mod]; decide +kernel
  have hlt : f0 < d0 ∧ d0 < b0 := by
    have e1 : 633318697598976 * z0 < 5066549580791808 * z0 :=
      Nat.mul_lt_mul_of_pos_right (by decide) hz0pos
    have e2 : 5066549580791808 * z0 < 5135673858195456 * z0 :=
      Nat.mul_lt_mul_of_pos_right (by decide) hz0pos
    unfold f0 d0 b0; omega
  have hd0big : 576 < d0 := by unfold d0; omega
  have hsw9 : (s * w) % 9 = 0 := by rw [Nat.mul_mod, hs9]; simp
  have hvw9 : (v * w) % 9 = 0 := by rw [Nat.mul_mod, hv9]; simp
  have hfsw9 : (fs * w) % 9 = 0 := by rw [Nat.mul_mod, hfs9]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [G_affine]; omega
  · rw [G_affine]; omega
  · unfold D; omega
  · unfold F; omega
  · unfold B; omega
  · rw [G_affine]; unfold B; omega
  · unfold D B; omega
  · unfold F B; omega


/-- The exceptional ternary class: `z w ≡ 76024744 (mod 3^17)` exactly
    on `w ≡ 20778322 (mod 3^17)`.  Off this class the third-sibling
    classification (explicit input, not reproved here) marks G. -/
theorem exceptional_iff (w : Nat) :
    z w % 129140163 = 76024744 ↔ w % 129140163 = 20778322 := by
  have hz : z w % 129140163 = (91960188 + 27305890 * w) % 129140163 := by
    unfold z
    have hz0 : z0 % 129140163 = 91960188 := by decide +kernel
    rw [Nat.add_mod, Nat.mul_mod, hz0]
    have h2 : 2 ^ 106 % 129140163 = 27305890 := by decide +kernel
    rw [h2]; simp [Nat.add_mod, Nat.mul_mod]
  have hmul : 27305890 * 20778322 % 129140163 = 113204719 := by decide +kernel
  constructor
  · intro h
    rw [hz] at h
    have h1 : Nat.ModEq 129140163 (91960188 + 27305890 * w) (91960188 + 113204719) := by
      show (91960188 + 27305890 * w) % 129140163 =
        (91960188 + 113204719) % 129140163
      exact h.trans (by decide +kernel)
    have h2 : Nat.ModEq 129140163 (27305890 * w) (27305890 * 20778322) := by
      have := Nat.ModEq.add_left_cancel' 91960188 h1
      show 27305890 * w % 129140163 = (27305890 * 20778322) % 129140163
      rw [hmul]; exact this
    have h3 : Nat.ModEq 129140163 w 20778322 :=
      Nat.ModEq.cancel_left_of_coprime (by decide +kernel) h2
    have h4 : 20778322 % 129140163 = 20778322 := by decide +kernel
    have h5 : w % 129140163 = 20778322 % 129140163 := h3
    rwa [h4] at h5
  · intro h
    rw [hz]
    have h1 : 27305890 * w % 129140163 = 113204719 := by
      rw [Nat.mul_mod, h]
    rw [Nat.add_mod, h1]

/-- Interface to the landed square consumer: given the explicit
    hypothesis that contacts + size + residue imply `¬ Mark (G w)`
    (this is where `Source.square`, markedness, third-sibling
    classification and the D, F fees enter), conclude `¬ Mark (G w)`. -/
theorem not_mark_of_covered {Mark : Nat → Prop} {w : Nat}
    (hcovered : Contacts w → G w < B w → D w < B w → F w < B w →
      G w % 9 = 1 → ¬ Mark (G w)) :
    ¬ Mark (G w) := by
  obtain ⟨-, hg9, -, -, -, hgB, hdB, hfB⟩ := basic w
  exact hcovered (contacts w) hgB hdB hfB hg9

#print axioms contacts
#print axioms contacts_value
#print axioms basic
#print axioms exceptional_iff
#print axioms not_mark_of_covered

end Row314Depth86GDFSquare
