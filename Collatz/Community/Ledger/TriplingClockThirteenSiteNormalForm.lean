import Collatz.Community.Ledger.TriplingClockThirteenParentBudget

/-!
# Clock 13, depth at least six: every row is one reachability statement

B = 2^d u, 3^D u = 1 + 2^13 v, v odd, d ≥ 6. Under the original induction
hypothesis at B (any compatible weight) the lower arm is paid, so

* D = d+2: (P B ↔ P (9B−1)) ↔ (P (B/8−1) ↔ P 1) ↔ (P (B/2−4) ↔ P 1);
* D = d+3: (P B ↔ P (9B−1)) ↔ (P (B/4−1) ↔ P 1).

Rank free (no induction hypothesis): the comparison at B equals the comparison
at B/32 (phase two) or at B/16 (phase three), and the comparison at
x = 51 + 128m equals the comparison at y = 11 + 27m.

The site B/4−1 of phase three is a multiple of three whenever B ≡ 1 mod 9, so
it has no odd predecessor: every certificate for a phase-three row runs
forward from that site.
-/
namespace CollatzConjecture.TriplingClockThirteenSiteNormalForm
open TriplingClockThirteenParentBudget

private theorem strip {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (e u : ℕ) : P (2^e*u) ↔ P u := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

/-- The lower arm of every clock-independent parent of depth at least six. -/
theorem parent_reaches {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d u : ℕ} (depth : 6 ≤ d) (hu : 0 < u)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P 1 := by
  have rank := (extendedTriplingWeight_ge (2^d*u)).trans (hw.1 _)
  have big : 64 ≤ 2^d := by
    calc 64 = 2^6 := by norm_num
      _ ≤ 2^d := Nat.pow_le_pow_right (by decide) depth
  have q : 64*u ≤ 2^d*u := Nat.mul_le_mul_right u big
  have low : 38*u < W (2^d*u) := by omega
  exact (strip hp d u).trans (TriplingInitialInterval38.initial_interval hp hw below hu low)

/-- Phase two: the row is the statement that the site B/8 − 1 reaches one. -/
theorem phaseTwo_iff_site {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d u v : ℕ} (depth : 6 ≤ d) (hu : 0 < u) (hv : Odd v)
    (physical : 3^(d+2)*u = 1 + 2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P (2^d*u/8-1) ↔ P 1) := by
  have low := parent_reaches hp hw depth hu below
  have up := upper_iff_eighth hp (by omega : 3 ≤ d) hu hv physical
  exact ⟨fun h => up.symm.trans (h.symm.trans low), fun h => low.trans (h.symm.trans up.symm)⟩

/-- Phase three: the row is the statement that the site B/4 − 1 reaches one. -/
theorem phaseThree_iff_site {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d u v : ℕ} (depth : 6 ≤ d) (hu : 0 < u) (hv : Odd v)
    (physical : 3^(d+3)*u = 1 + 2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P (2^d*u/4-1) ↔ P 1) := by
  have low := parent_reaches hp hw depth hu below
  have up := upper_iff_quarter hp (by omega : 2 ≤ d) hu hv physical
  exact ⟨fun h => up.symm.trans (h.symm.trans low), fun h => low.trans (h.symm.trans up.symm)⟩

/-- The gate site C = B/2 − 4 is four times the site B/8 − 1. -/
theorem gateSite_iff_site {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d u : ℕ} (depth : 3 ≤ d) : P (2^d*u/2-4) ↔ P (2^d*u/8-1) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e+3 := ⟨d-3, by omega⟩
  have r : 2^(e+3)*u = 8*(2^e*u) := by ring
  have form : 2^(e+3)*u/2-4 = 2^2*(2^(e+3)*u/8-1) := by
    rw [r, show (2:ℕ)^2 = 4 by norm_num]
    omega
  rw [form]
  exact strip hp 2 _

/-- Phase two in gate form: the row is the statement that C = B/2 − 4 reaches one. -/
theorem phaseTwo_iff_gateSite {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d u v : ℕ} (depth : 6 ≤ d) (hu : 0 < u) (hv : Odd v)
    (physical : 3^(d+2)*u = 1 + 2^13*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P (2^d*u/2-4) ↔ P 1) := by
  have site := phaseTwo_iff_site hp hw depth hu hv physical below
  have gate := gateSite_iff_site (u := u) hp (by omega : 3 ≤ d)
  exact site.trans ⟨fun h => gate.trans h, fun h => gate.symm.trans h⟩

/-- For an admitted parent the gate site of phase two is itself admitted. -/
theorem gateSite_admitted {B : ℕ} (adm : B%9 = 1) (even : B%2 = 0) (big : 10 ≤ B) :
    (B/2-4)%9 = 1 := by omega

/-- For an admitted parent the phase-three site is a multiple of three. -/
theorem quarterSite_mod_three {B : ℕ} (adm : B%9 = 1) (four : B%4 = 0) (big : 4 ≤ B) :
    (B/4-1)%3 = 0 := by omega

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k x y : ℕ} (h : shortcutStep^[k] x = y) : P x ↔ P y := by
  subst y
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

/-- Two shortcut steps carry 4y − 1 to 9y − 1. -/
theorem two_step (y : ℕ) (hy : 0 < y) : shortcutStep^[2] (4*y-1) = 9*y-1 := by
  obtain ⟨t, rfl⟩ : ∃ t, y = t+1 := ⟨y-1, by omega⟩
  rw [show 4*(t+1)-1 = 3+2^2*t by rw [show (2:ℕ)^2 = 4 by norm_num]; omega,
    shortcutIterate_add_pow, show shortcutStep^[2] 3 = 8 by decide,
    show shortcutSlope 2 3 = 9 by decide]
  omega

/-- Phase two, rank free: the comparison at B is the comparison at B/32
(same odd cofactor, depth d − 5; B/32 ≡ 2 mod 9 when B ≡ 1 mod 9). -/
theorem phaseTwo_iff_thirtySecond {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d u v : ℕ} (depth : 5 ≤ d) (hu : 0 < u) (hv : Odd v)
    (physical : 3^(d+2)*u = 1 + 2^13*v) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P (2^d*u/32) ↔ P (9*(2^d*u/32)-1)) := by
  have up := upper_iff_eighth hp (by omega : 3 ≤ d) hu hv physical
  obtain ⟨e, rfl⟩ : ∃ e, d = e+5 := ⟨d-5, by omega⟩
  have r : 2^(e+5)*u = 32*(2^e*u) := by ring
  have ypos : 0 < 2^e*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have h32 : 2^(e+5)*u/32 = 2^e*u := by
    rw [r, Nat.mul_div_cancel_left _ (by decide : 0<32)]
  have h8 : 2^(e+5)*u/8-1 = 4*(2^e*u)-1 := by
    rw [r]
    omega
  have low : P (2^(e+5)*u) ↔ P (2^e*u) := by
    rw [r, show (32:ℕ) = 2^5 by norm_num]
    exact strip hp 5 _
  have site : P (4*(2^e*u)-1) ↔ P (9*(2^e*u)-1) := label hp (two_step _ ypos)
  rw [h8] at up
  rw [h32]
  exact ⟨fun h => low.symm.trans (h.trans (up.trans site)),
    fun h => low.trans (h.trans (site.symm.trans up.symm))⟩

/-- Phase three, rank free: the comparison at B is the comparison at B/16. -/
theorem phaseThree_iff_sixteenth {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d u v : ℕ} (depth : 4 ≤ d) (hu : 0 < u) (hv : Odd v)
    (physical : 3^(d+3)*u = 1 + 2^13*v) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P (2^d*u/16) ↔ P (9*(2^d*u/16)-1)) := by
  have up := upper_iff_quarter hp (by omega : 2 ≤ d) hu hv physical
  obtain ⟨e, rfl⟩ : ∃ e, d = e+4 := ⟨d-4, by omega⟩
  have r : 2^(e+4)*u = 16*(2^e*u) := by ring
  have ypos : 0 < 2^e*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have h16 : 2^(e+4)*u/16 = 2^e*u := by
    rw [r, Nat.mul_div_cancel_left _ (by decide : 0<16)]
  have h4 : 2^(e+4)*u/4-1 = 4*(2^e*u)-1 := by
    rw [r]
    omega
  have low : P (2^(e+4)*u) ↔ P (2^e*u) := by
    rw [r, show (16:ℕ) = 2^4 by norm_num]
    exact strip hp 4 _
  have site : P (4*(2^e*u)-1) ↔ P (9*(2^e*u)-1) := label hp (two_step _ ypos)
  rw [h4] at up
  rw [h16]
  exact ⟨fun h => low.symm.trans (h.trans (up.trans site)),
    fun h => low.trans (h.trans (site.symm.trans up.symm))⟩

/-- The five-step proxy: the comparison at x = 51 + 128m is the comparison at
y = 11 + 27m, where 27x + 31 = 128y. -/
theorem proxy_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (m : ℕ) :
    (P (51+128*m) ↔ P (9*(51+128*m)-1)) ↔ (P (11+27*m) ↔ P (9*(11+27*m)-1)) := by
  have a : shortcutStep^[5] (51+128*m) = 2^2*(11+27*m) := by
    rw [show 51+128*m = 51+2^5*(4*m) by rw [show (2:ℕ)^5 = 32 by norm_num]; omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 51 = 44 by decide,
      show shortcutSlope 5 51 = 27 by decide, show (2:ℕ)^2 = 4 by norm_num]
    omega
  have b : shortcutStep^[5] (9*(51+128*m)-1) = 4*(11+27*m)-1 := by
    rw [show 9*(51+128*m)-1 = 458+2^5*(36*m) by rw [show (2:ℕ)^5 = 32 by norm_num]; omega,
      shortcutIterate_add_pow, show shortcutStep^[5] 458 = 43 by decide,
      show shortcutSlope 5 458 = 3 by decide]
    omega
  have left : P (51+128*m) ↔ P (11+27*m) := (label hp a).trans (strip hp 2 _)
  have right : P (9*(51+128*m)-1) ↔ P (9*(11+27*m)-1) :=
    (label hp b).trans (label hp (two_step _ (by omega)))
  exact ⟨fun h => left.symm.trans (h.trans right), fun h => left.trans (h.trans right.symm)⟩

/-- Phase two on a ray B = 32(11 + 27m): the comparison at B is the comparison
at the proxy x = 51 + 128m = (4B − 31)/27. -/
theorem phaseTwo_iff_proxy {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {d u v m : ℕ} (depth : 5 ≤ d) (hu : 0 < u) (hv : Odd v)
    (physical : 3^(d+2)*u = 1 + 2^13*v) (ray : 2^d*u = 32*(11+27*m)) :
    (P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P (51+128*m) ↔ P (9*(51+128*m)-1)) := by
  have a := phaseTwo_iff_thirtySecond hp depth hu hv physical
  have q : 2^d*u/32 = 11+27*m := by
    rw [ray]
    exact Nat.mul_div_cancel_left _ (by decide)
  rw [q] at a
  exact a.trans (proxy_iff hp m).symm

#print axioms phaseTwo_iff_proxy
#print axioms phaseTwo_iff_thirtySecond
#print axioms phaseThree_iff_sixteenth
#print axioms proxy_iff
#print axioms phaseTwo_iff_site
#print axioms phaseThree_iff_site
#print axioms phaseTwo_iff_gateSite
end CollatzConjecture.TriplingClockThirteenSiteNormalForm
