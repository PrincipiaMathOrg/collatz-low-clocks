import Mathlib
import Collatz.Community.Ledger.PhysicalBinaryRank
import Collatz.Community.Ledger.OneFamilyStepBridge
import Collatz.Community.Ledger.CrestResidual4Member

/-! # Variable-clock payments in the original sparse tower window

The original tower and price window are from PhysicalBinaryRank. The
canonical sparse membership of the concrete example is imported from
CrestResidual4Member. All new comparisons use the actual shortcut map and
the original one-family rank. -/

/-!
# Fixed-point replay for adjacent towers

At a crest of the form `1 + 4^h * a`, the lower arm takes two halvings per
lap, while the upper arm shadows the cycle `2 → 1 → 2`. The two clocks
are synchronized at `2*h` and do not depend on a fixed word catalogue.
-/

namespace CollatzConjecture.FixedPointTowerShadow

open Function

private theorem step_even (n : ℕ) : shortcutStep (2*n) = n := by
  rw [TowerJumpIsCollatz.ss_even _ (by omega)]
  omega

private theorem step_odd (n : ℕ) : shortcutStep (2*n+1) = 3*n+2 := by
  rw [TowerJumpIsCollatz.ss_odd _ (by omega)]
  omega

private theorem halve_laps (h a : ℕ) : shortcutStep^[2*h] (4^h*a) = a := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega, iterate_add_apply]
    have lap : shortcutStep^[2] (4^(h+1)*a) = 4^h*a := by
      change shortcutStep (shortcutStep (4^(h+1)*a)) = _
      rw [show 4^(h+1)*a = 2*(2*(4^h*a)) by rw [pow_succ]; ring, step_even, step_even]
    rw [lap, ih]

private theorem cycle_laps (h b : ℕ) : shortcutStep^[2*h] (2+4^h*b) = 2+3^h*b := by
  induction h generalizing b with
  | zero => simp
  | succ h ih =>
    rw [show 2*(h+1)=2*h+2 by omega, iterate_add_apply]
    have lap : shortcutStep^[2] (2+4^(h+1)*b) = 2+4^h*(3*b) := by
      change shortcutStep (shortcutStep (2+4^(h+1)*b)) = _
      rw [show 2+4^(h+1)*b = 2*(2*(4^h*b)+1) by rw [pow_succ]; ring, step_even, step_odd]
      ring
    rw [lap, ih, pow_succ]
    ring

/-- The lower halving arm and the upper fixed-cycle shadow have the same clock. -/
theorem iterate_pair (h a : ℕ) :
    shortcutStep^[2*h] ((1+4^h*a)-1)=a ∧
      shortcutStep^[2*h] (3*(1+4^h*a)-1)=2+3^(h+1)*a := by
  constructor
  · rw [show (1+4^h*a)-1=4^h*a by omega]
    exact halve_laps h a
  · rw [show 3*(1+4^h*a)-1=2+4^h*(3*a) by
          have e : 4^h*(3*a)=3*(4^h*a) := by ring
          omega, cycle_laps, pow_succ]
    ring

private theorem label_iterate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j n : ℕ) : P n ↔ P (shortcutStep^[j] n) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The two affine endpoints are an exact replacement for the original tower comparison. -/
theorem tower_iff {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {s w h a : ℕ} (crest : 3^(s+2)*w=1+4^h*a) :
    PhysicalBinaryRank.Tower P s w ↔ (P a ↔ P (2+3^(h+1)*a)) := by
  obtain ⟨lo, hi⟩ := iterate_pair h a
  unfold PhysicalBinaryRank.Tower
  rw [show 3^(s+3)*w=3*(3^(s+2)*w) by ring, crest]
  refine iff_congr ?_ ?_
  · simpa only [lo] using label_iterate hp (2*h) ((1+4^h*a)-1)
  · simpa only [hi] using label_iterate hp (2*h) (3*(1+4^h*a)-1)


private theorem scale_at_limit (s : ℕ) : 3^((2*s+12)+1)*3^(s+2) ≤ 4^(2*s+12)*2^s := by
  induction s with
  | zero => decide
  | succ s ih =>
    calc
      3^((2*(s+1)+12)+1)*3^((s+1)+2) = 27*(3^((2*s+12)+1)*3^(s+2)) := by
        rw [show (2*(s+1)+12)+1 = ((2*s+12)+1)+2 by omega,
          show (s+1)+2=(s+2)+1 by omega, pow_add, pow_succ]
        ring
      _ ≤ 27*(4^(2*s+12)*2^s) := Nat.mul_le_mul_left _ ih
      _ ≤ 32*(4^(2*s+12)*2^s) := Nat.mul_le_mul_right _ (by decide)
      _ = 4^(2*(s+1)+12)*2^(s+1) := by
        rw [show 2*(s+1)+12=(2*s+12)+2 by omega, pow_add, pow_succ]
        ring

private theorem scale_at_depth {s h : ℕ} (deep : 2*s+12 ≤ h) :
    3^(h+1)*3^(s+2) ≤ 4^h*2^s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le deep
  calc
    3^((2*s+12+j)+1)*3^(s+2) = (3^((2*s+12)+1)*3^(s+2))*3^j := by
      rw [show (2*s+12+j)+1=((2*s+12)+1)+j by omega, pow_add]
      ring
    _ ≤ (4^(2*s+12)*2^s)*3^j := Nat.mul_le_mul_right _ (scale_at_limit s)
    _ ≤ (4^(2*s+12)*2^s)*4^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) j)
    _ = 4^(2*s+12+j)*2^s := by rw [pow_add]; ring

/-- At deep shadow depth, both ends fit strictly below the first-edge budget.
The positive lower endpoint avoids applying the prefix lemma to zero. -/
theorem labels_fit {s w h a : ℕ} (deep : 2*s+12≤h)
    (crest : 3^(s+2)*w=1+4^h*a) :
    0<a ∧ 8*(a+1)<9*(2^s*w) ∧ 8*((2+3^(h+1)*a)+1)<9*(2^s*w) := by
  have ap : 0<a := by
    by_contra! bad
    simp [Nat.eq_zero_of_le_zero bad] at crest
  have exp_lt : 3^(h+1)*a < 2^s*w := by
    apply Nat.lt_of_mul_lt_mul_left (a := 4^h)
    calc
      4^h*(3^(h+1)*a) = 3^(h+1)*(4^h*a) := by ring
      _ < 3^(h+1)*(3^(s+2)*w) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = (3^(h+1)*3^(s+2))*w := by ring
      _ ≤ (4^h*2^s)*w := Nat.mul_le_mul_right _ (scale_at_depth deep)
      _ = 4^h*(2^s*w) := by ring
  have room : 24 ≤ 3^(h+1)*a := by
    have p : 27 ≤ 3^(h+1) := Nat.pow_le_pow_right (n:=3) (by decide) (by omega : 3≤h+1)
    have q : 3^(h+1) ≤ 3^(h+1)*a := Nat.le_mul_of_pos_right _ ap
    omega
  have le : a ≤ 3^(h+1)*a := Nat.le_mul_of_pos_left _ (by positivity)
  exact ⟨ap, by omega, by omega⟩

/-- A least failing binary edge cannot come from a crest divisible by this
many powers of four. The price comparison uses every smaller edge, not
a sparse or heuristic stopping-time test. -/
theorem first_edge_shadow_bound {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {s w h a : ℕ} (first : PhysicalBinaryRank.FirstEdge P (2^s*w))
    (crest : 3^(s+2)*w=1+4^h*a) : h<2*s+12 := by
  obtain ⟨pos, fail, smaller⟩ := first
  have wp : 0<w := by
    by_contra! bad
    simp [Nat.eq_zero_of_le_zero bad] at pos
  by_contra! deep
  obtain ⟨ap, lo, hi⟩ := labels_fit deep crest
  have label (n : ℕ) (np : 0<n) (fee : 8*(n+1)<9*(2^s*w)) : P n ↔ P 1 :=
    PhysicalBinaryWindow.labels_through hp n
      (fun z zp pay => smaller z zp (by omega)) n np le_rfl
  exact fail ((PhysicalBinaryRank.edge_iff_tower hp wp rfl).mpr
    ((tower_iff hp crest).mpr ((label a ap lo).trans ((label _ (by omega) hi).symm))))

/-- The first-edge bound expressed without choosing an exact valuation. -/
theorem first_edge_shadow_not_dvd {P : ℕ→Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {s w : ℕ} (first : PhysicalBinaryRank.FirstEdge P (2^s*w)) :
    ¬ 4^(2*s+12) ∣ (3^(s+2)*w-1) := by
  rintro ⟨a, ha⟩
  have wp : 0<w := by
    by_contra! bad
    have up := first.1
    simp [Nat.eq_zero_of_le_zero bad] at up
  have cp : 0<3^(s+2)*w := Nat.mul_pos (by positivity) wp
  have lt := first_edge_shadow_bound hp first (h:=2*s+12) (a:=a) (by omega)
  exact (Nat.lt_irrefl _) lt

#print axioms iterate_pair
#print axioms tower_iff
#print axioms labels_fit
#print axioms first_edge_shadow_bound
#print axioms first_edge_shadow_not_dvd

end CollatzConjecture.FixedPointTowerShadow

/-!
# Uncovered inputs to the original sparse unit window

The fixed-point tower equation is compatible with the original window
premises at every sufficiently large cap. The size bound applies to
arbitrary caps and can be specialized to a cap carrying the original sparse
and residual hypotheses.
-/

namespace CollatzConjecture.FixedPointTowerInstances

/-- A full cofactor period for the dyadic equation and the ternary unit
condition. -/
private theorem cofactor_residue (s h : ℕ) :
    ∃ r < 4^h * 3, (3^(s+2) * r ≡ 1 [MOD 4^h]) ∧ r % 3 = 1 := by
  let q := 3^(s+2)
  let m := 4^h
  have qp : 0 < q := by dsimp [q]; positivity
  have mp : 0 < m := by dsimp [m]; positivity
  have cop : (q * 3).Coprime m := by
    dsimp only [q, m]
    rw [← pow_succ]
    exact (by decide : Nat.Coprime 3 4).pow _ _
  let z := Nat.chineseRemainder cop q 1
  have hd : q ∣ z.val := Nat.modEq_zero_iff_dvd.mp
    ((z.prop.1.of_dvd (dvd_mul_right q 3)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)))
  obtain ⟨r, hr⟩ := hd
  have hq3 : q * r ≡ q * 1 [MOD q * 3] := by
    rw [← hr, mul_one]
    exact z.prop.1
  have hz : z.val < (q * 3) * m :=
    Nat.chineseRemainder_lt_mul cop q 1 (by positivity) mp.ne'
  have hlt : q * r < q * (m * 3) := by
    rw [← hr]
    calc
      z.val < (q * 3) * m := hz
      _ = q * (m * 3) := by ring
  exact ⟨r, Nat.lt_of_mul_lt_mul_left hlt, hr ▸ z.prop.2,
    Nat.ModEq.mul_left_cancel' qp.ne' hq3⟩

/-- A cap at least eight physical periods admits an input strictly above
`B/4` and at most `B/2`. The congruence already works at height one. -/
theorem cofactor_in_window {s h B : ℕ} (hh : 1 ≤ h)
    (large : 8 * (2^s * (4^h * 3)) ≤ B) :
    ∃ w a : ℕ, 0 < w ∧ 0 < a ∧ 3^(s+2) * w = 1 + 4^h * a ∧
      Odd w ∧ w % 3 = 1 ∧ (3^s * w) % 4 = 1 ∧
      B/4 < 2^s * w ∧ 2^s * w ≤ B/2 := by
  obtain ⟨r, hr, hrdy, hrter⟩ := cofactor_residue s h
  let m := 4^h
  let p := 2^s * (m * 3)
  let k := B / 4 / p
  let w := r + (k + 1) * (m * 3)
  have pp : 0 < p := by dsimp [p, m]; positivity
  have wp : 0 < w := by dsimp [w, m]; positivity
  have wu : 2^s * w = 2^s * r + (k+1) * p := by dsimp [w, p]; ring
  have step : w ≡ r [MOD m * 3] :=
    Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have dy : 3^(s+2) * w ≡ 1 [MOD m] :=
    ((step.of_dvd (dvd_mul_right m 3)).mul_left (3^(s+2))).trans hrdy
  have ternary : w % 3 = 1 := by
    change r ≡ 1 [MOD 3] at hrter
    exact (step.of_dvd (dvd_mul_left 3 m)).trans hrter
  have qlarge : 9 ≤ (3:ℕ)^(s+2) :=
    Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (by omega : 2 ≤ s+2)
  have qwp : 9 ≤ 3^(s+2) * w :=
    qlarge.trans (Nat.le_mul_of_pos_right _ wp)
  obtain ⟨a, ha⟩ := dy.symm.dvd'
  have ap : 0 < a := by
    by_contra! na
    have az : a = 0 := by omega
    simp [az] at ha
    omega
  have eq : 3^(s+2) * w = 1 + m * a := by omega
  have m4 : 4 ∣ m := dvd_pow_self (4:ℕ) (by omega : h ≠ 0)
  have c4 : 3^(s+2) * w ≡ 1 [MOD 4] := dy.of_dvd m4
  have qform : 3^(s+2) * w = (3^s * w) * 9 := by rw [pow_add]; ring
  have crest : (3^s * w) % 4 = 1 := by
    change 3^s * w ≡ 1 [MOD 4]
    rw [qform] at c4
    simpa only [mul_one] using
      (((show 9 ≡ 1 [MOD 4] by decide).mul_left (3^s * w)).symm.trans c4)
  have odd : Odd w := by
    have c2 : 3^(s+2) * w ≡ 1 [MOD 2] := c4.of_dvd (by decide : 2 ∣ 4)
    have qodd : (3:ℕ)^(s+2) ≡ 1 [MOD 2] := by
      simpa using (show (3:ℕ) ≡ 1 [MOD 2] by decide).pow (s+2)
    apply Nat.odd_iff.mpr
    change w ≡ 1 [MOD 2]
    simpa only [one_mul] using ((qodd.mul_right w).symm.trans c2)
  have numer : B / 4 % p + k * p = B/4 := by
    simpa only [k, Nat.mul_comm] using Nat.mod_add_div (B/4) p
  have rem := Nat.mod_lt (B/4) pp
  have rlt : 2^s * r < p := Nat.mul_lt_mul_of_pos_left hr (by positivity)
  have period : (k+1) * p = k * p + p := by rw [Nat.add_mul, one_mul]
  change 8*p ≤ B at large
  exact ⟨w, a, wp, ap, eq, odd, ternary, crest, by omega, by omega⟩

/-- The witness satisfies every arithmetic premise of the sparse
`PhysicalBinaryRank.UnitWindow` at denominator two. The original support
has the required index property by `TriplingSparsePivotWallet.sparse_index`.
The witness exceeds the direct price cap and its doubled index is outside
the sparse support. -/
theorem uncovered_in_sparse_window {S : ℕ → Prop}
    (sparse_index : ∀ {c}, S c → c = 10 + 144 * (c/144))
    {s h B : ℕ} (hs : 1 ≤ s) (hh : 2*s+54 ≤ h)
    (large : 8 * (2^s * (4^h * 3)) ≤ B) :
    ∃ w a : ℕ, let u := 2^s * w
      0 < w ∧ 0 < a ∧ 3^(s+2) * w = 1 + 4^h * a ∧
      Odd w ∧ w % 3 ≠ 0 ∧ (3^s * w) % 4 = 1 ∧
      B/4 < u ∧ u ≤ B/2 ∧ 2*u ≤ B ∧ 4 ∣ 2*u ∧
      ¬(196609*(8*u-1) ≤ B ∨ (S (2*u) ∧ 2*u < B)) := by
  obtain ⟨w, a, wp, ap, eq, odd, unit, crest, lower, upper⟩ :=
    cofactor_in_window (by omega : 1 ≤ h) large
  let u := 2^s * w
  have div4 : 4 ∣ 2*u := by
    have ps : (2:ℕ)^s = 2 * 2^(s-1) := by rw [← pow_succ', show s-1+1=s by omega]
    refine ⟨2^(s-1)*w, ?_⟩
    rw [show u = 2^s * w by rfl, ps]
    ring
  have parent : ¬ S (2*u) := by
    intro hit
    have form := sparse_index hit
    have zero := Nat.mod_eq_zero_of_dvd div4
    omega
  change B/4 < u at lower
  change u ≤ B/2 at upper
  refine ⟨w, a, wp, ap, eq, odd, by omega, crest, lower, upper, by omega, div4, ?_⟩
  exact fun claim => claim.elim (fun cash => by omega) (fun earlier => parent earlier.1)

#print axioms cofactor_in_window
#print axioms uncovered_in_sparse_window

end CollatzConjecture.FixedPointTowerInstances

/-! Uniform payment of adjacent canonical tower comparisons at the original
sparse wallet. The paired clocks in FixedPointTowerShadow send the lower
and upper labels to a and 2+3^(h+1)a. The physical price of both is small
enough for every h ≥ 2s+54, independently of the odd cofactor. The remaining
tower test uses the original S, Residual4, Below and covered predicates. -/
namespace CollatzConjecture.FixedPointTowerWallet

private theorem base_price (s : ℕ) :
    196609*45*3^(s+(2*s+54)) ≤ 2^(s+1)*4^(2*s+54) := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [show s+1+(2*(s+1)+54) = (s+(2*s+54))+3 by omega,
        show 2*(s+1)+54 = (2*s+54)+2 by omega,
        pow_add 3, pow_succ 2 (s+1), pow_add 4]
    norm_num only [Nat.reducePow]
    calc
      _ = (196609*45*3^(s+(2*s+54)))*27 := by ring
      _ ≤ (2^(s+1)*4^(2*s+54))*32 := Nat.mul_le_mul ih (by decide : 27 ≤ 32)
      _ = _ := by ring

private theorem price_growth (s h : ℕ) (enough : 2*s+54 ≤ h) :
    196609*45*3^(s+h) ≤ 2^(s+1)*4^h := by
  induction h, enough using Nat.le_induction with
  | base => exact base_price s
  | succ h _ ih =>
    rw [show s+(h+1) = (s+h)+1 by omega, pow_succ 3, pow_succ 4]
    calc
      _ = (196609*45*3^(s+h))*3 := by ring
      _ ≤ (2^(s+1)*4^h)*4 := Nat.mul_le_mul ih (by decide : 3 ≤ 4)
      _ = _ := by ring

/-- Both synchronized endpoints fit below the least physical cap 2·2^s·w
that can ask for this sparse tower query. -/
theorem endpoint_prices {s w h a : ℕ} (crest : 3^(s+2)*w = 1+4^h*a)
    (ap : 0 < a) (enough : 2*s+54 ≤ h) :
    196609*a ≤ 2*(2^s*w) ∧ 196609*(2+3^(h+1)*a) ≤ 2*(2^s*w) := by
  have p3 : 0 < (3:ℕ)^h := by positivity
  have ha : a ≤ 3^h*a := Nat.le_mul_of_pos_left a p3
  have hup : 2+3^(h+1)*a ≤ 5*3^h*a := by rw [pow_succ]; nlinarith
  have hhi : 196609*(2+3^(h+1)*a) ≤ 2*(2^s*w) := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (4:ℕ)^h by positivity)
    calc
      4^h*(196609*(2+3^(h+1)*a)) ≤ 4^h*(196609*(5*3^h*a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hup)
      _ = (196609*5*3^h)*(4^h*a) := by ring
      _ ≤ (196609*5*3^h)*(3^(s+2)*w) :=
        Nat.mul_le_mul_left _ (by omega)
      _ = (196609*45*3^(s+h))*w := by rw [pow_add 3 s 2, pow_add 3 s h]; ring
      _ ≤ (2^(s+1)*4^h)*w := Nat.mul_le_mul_right _ (price_growth s h enough)
      _ = 4^h*(2*(2^s*w)) := by rw [pow_succ 2]; ring
  exact ⟨(Nat.mul_le_mul_left 196609 (by rw [pow_succ]; nlinarith : a ≤ 2+3^(h+1)*a)).trans hhi,hhi⟩

/-- Payment at the original Below without the earlier-sparse or cash tests. -/
theorem paid {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B s w h a : ℕ} (sparse : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (price : 2*(2^s*w) ≤ B) (crest : 3^(s+2)*w = 1+4^h*a)
    (ap : 0 < a) (enough : 2*s+54 ≤ h) : PhysicalBinaryRank.Tower P s w := by
  obtain ⟨lo,hi⟩ := endpoint_prices crest ap enough
  apply (FixedPointTowerShadow.tower_iff inv crest).mpr
  exact (OneFamilyStepBridge.labels_of_sparse_below inv sparse below ap (lo.trans price)).trans
    (OneFamilyStepBridge.labels_of_sparse_below inv sparse below (by omega) (hi.trans price)).symm

/-- The original sparse unit test can drop the entire sufficiently aligned
family. The comparisons on its complement are still open. -/
theorem collatz_iff_remaining :
    (∀ n, 0 < n → ReachesOne n) ↔
    ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → ∀ B,
      0 < B → TriplingMersenneSupport.S B → TriplingFullHorizonResidual.Residual4 B →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B →
      ∀ s w : ℕ, Odd w → w%3≠0 → (3^s*w)%4=1 → 2*(2^s*w) ≤ B →
      ¬ (196609*(8*(2^s*w)-1) ≤ B ∨ PhysicalBinaryRank.EarlierSparse B (2^s*w)) →
      ¬ 4^(2*s+54) ∣ (3^(s+2)*w-1) → PhysicalBinaryRank.Tower P s w := by
  rw [PhysicalBinaryRank.collatz_iff_sparse_units]
  constructor
  · intro bank P inv B bp live resid below s w ow unit near price unpaid _
    exact bank P inv B bp live resid below s w ow unit near price unpaid
  · intro rest P inv B bp live resid below s w ow unit near price unpaid
    by_cases divides : 4^(2*s+54) ∣ (3^(s+2)*w-1)
    · obtain ⟨a,ha⟩ := divides
      have wp : 0<w := by obtain ⟨k,hk⟩ := ow; omega
      have g : 9 ≤ (3:ℕ)^(s+2) := by
        exact Nat.pow_le_pow_right (by decide : 0<3) (show 2 ≤ s+2 by omega)
      have big := Nat.le_mul_of_pos_right (3^(s+2)) wp
      have form : 3^(s+2)*w = 1+4^(2*s+54)*a := by omega
      have ap : 0 < a := by
        by_contra! bad
        have hz : a = 0 := by omega
        rw [hz, Nat.mul_zero] at form
        omega
      exact paid inv live below price form ap le_rfl
    · exact rest P inv B bp live resid below s w ow unit near price unpaid divides

#print axioms endpoint_prices
#print axioms paid
#print axioms collatz_iff_remaining
end CollatzConjecture.FixedPointTowerWallet

namespace CollatzConjecture.FixedPointTowerWallet

/-- At arbitrary alignment depth the literal endpoint prices suffice on their own. -/
theorem paid_of_endpoint_prices {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {B s w h a : ℕ} (sparse : TriplingMersenneSupport.S B)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B)
    (crest : 3^(s+2)*w = 1+4^h*a) (ap : 0 < a)
    (lo : 196609*a ≤ B) (hi : 196609*(2+3^(h+1)*a) ≤ B) :
    PhysicalBinaryRank.Tower P s w :=
  (FixedPointTowerShadow.tower_iff inv crest).mpr
    ((OneFamilyStepBridge.labels_of_sparse_below inv sparse below ap lo).trans
      (OneFamilyStepBridge.labels_of_sparse_below inv sparse below (by omega) hi).symm)

/-- At every sufficiently large genuine sparse parent and each prescribed
grade and clock depth, the original window contains an unmarked query on
which the two price checks succeed. No hypothesis about the abundance of
sparse parents in Residual4 is used. -/
theorem paid_in_original_window {B s h : ℕ} (live : TriplingMersenneSupport.S B)
    (grade : 1 ≤ s) (deep : 2*s+54 ≤ h) (large : 8*(2^s*(4^h*3)) ≤ B) :
    ∃ w a : ℕ, let u := 2^s*w
      0<a ∧ 3^(s+2)*w=1+4^h*a ∧ Odd w ∧ w%3≠0 ∧ (3^s*w)%4=1 ∧
      B/4<u ∧ 2*u≤B ∧ ¬(196609*(8*u-1)≤B ∨ PhysicalBinaryRank.EarlierSparse B u) ∧
      ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
        TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B → PhysicalBinaryRank.Tower P s w := by
  have idx : ∀ {c : ℕ}, TriplingMersenneSupport.S c → c=10+144*(c/144) := by
    intro c hc
    exact TriplingSparsePivotWallet.sparse_index hc
  obtain ⟨w,a,_,ap,form,ow,unit,near,low,_,cap,_,fresh⟩ :=
    FixedPointTowerInstances.uncovered_in_sparse_window idx grade deep large
  exact ⟨w,a,ap,form,ow,unit,near,low,cap,fresh,fun _ inv below => paid inv live below cap form ap deep⟩

/-- The independent positive parent of CrestResidual4Member contains a
previously unmarked binary query paid by the sixteen actual shortcuts. -/
theorem paid_at_known_residual :
    TriplingMersenneSupport.S 801985368826 ∧ TriplingFullHorizonResidual.Residual4 801985368826 ∧
    Odd 317971 ∧ (317971:ℕ)%3≠0 ∧ (3*317971:ℕ)%4=1 ∧ 2*(2*317971)≤801985368826 ∧
    ¬(196609*(8*635942-1)≤801985368826 ∨ PhysicalBinaryRank.EarlierSparse 801985368826 635942) ∧
    (∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P 801985368826 → PhysicalBinaryRank.Tower P 1 317971) := by
  have h := CrestResidual4Member.member
  rw [CrestResidual4Member.par_large.2] at h
  refine ⟨h.1,h.2.1,⟨158985,rfl⟩,by decide,by decide,by decide,?_,?_⟩
  · rintro (cash | earlier)
    · exact (by decide : ¬196609*(8*635942-1)≤801985368826) cash
    · have eqn := TriplingSparsePivotWallet.sparse_index earlier.1
      change 2*635942=10+144*((2*635942)/144) at eqn
      exact (by decide : ¬(2*635942=10+144*((2*635942)/144))) eqn
  · intro P inv below
    exact paid_of_endpoint_prices inv (h := 8) (a := 131) h.1 below
      (by decide) (by decide) (by decide) (by decide)

#print axioms paid_of_endpoint_prices
#print axioms paid_in_original_window
#print axioms paid_at_known_residual
end CollatzConjecture.FixedPointTowerWallet
