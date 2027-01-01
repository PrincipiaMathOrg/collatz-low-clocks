import Collatz.Community.Ledger.TriplingClockThreeDepthSixReduction
import Collatz.Community.Ledger.TriplingClockTwo235Retained

/-! # The row (2;3,5) charged at the DepthSix rank

The DepthSix callback of `TriplingClockThreeDepthSixReduction` has 21 rows.  Adding the single
class `(576,568)` to `TriplingClockThreeDepthSixTree.banned` charges exactly the physical row
`(2;3,5)`: `B = 8 u = 568 + 576 k`, `u = 71 + 72 k`, `v = 4313 + 4374 k`
(`TriplingClockTwo235Retained.target_ray`).  At the rank of the enlarged list:

* `row`: for every cofactor, `P u ↔ P v` from the original `Below` at `2^3 u`, given the
  38-interval certificate `Certified` at the enlarged list;
* `collatz`: `ReachesOne n` for every positive `n` from `Certified` and the remaining 20 rows.

Independently of any certificate, both arms of the row meet `v` (`upper_label`,
`lower_label`), so `9 B - 1` and `2 B - 1` carry the same label and the 38-interval below
`76 B` already closes the row (`close_of_interval`, `parent_of_interval`), half of the
`152 B` used by `TriplingLowClockRank.charged`.

Measured on the landed cover (`TriplingClockThreeDepthSixTree.cover`, 14,792 leaves): 2,250
leaves buy a gate in `568 mod 576`; their repair is the remaining work for `Certified`.
Profile part m-557de6e6cffb. -/

namespace CollatzConjecture.TriplingClockTwo235DepthSix
open TriplingLowClockTree (NCover)
open private parameters coordinates from Collatz.Community.Ledger.TriplingClockThreeDepthSixReduction
open private finiteUpper_phase_cases finiteUpper_phase_mod from Collatz.Ledger.TriplingFiniteUpperComplement

/-! ## Exact identities on the whole row -/

private theorem odd_step {x y : ℕ} (hx : x % 2 = 1) (h : 3 * x + 1 = 2 * y) :
    shortcutStep x = y := by
  have odd : ¬Even x := by rw [Nat.not_even_iff_odd, Nat.odd_iff]; exact hx
  rw [shortcutStep, if_neg odd]; omega

private theorem even_step {x y : ℕ} (hx : x % 2 = 0) (h : x = 2 * y) :
    shortcutStep x = y := by
  have ev : Even x := by rw [Nat.even_iff]; exact hx
  rw [shortcutStep, if_pos ev]; omega

private theorem shape_lin {u v : ℕ} (shape : 3 ^ 5 * u = 1 + 2 ^ 2 * v) : 243 * u = 1 + 4 * v := by
  have h := shape
  norm_num at h
  omega

/-- `9 B - 1 = 72 u - 1` reaches `v` in five shortcut steps. -/
theorem upper_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (ou : u % 2 = 1) (shape : 3 ^ 5 * u = 1 + 2 ^ 2 * v) : P (72 * u - 1) ↔ P v := by
  have e := shape_lin shape
  have s1 : shortcutStep (72 * u - 1) = 108 * u - 1 := odd_step (by omega) (by omega)
  have s2 : shortcutStep (108 * u - 1) = 162 * u - 1 := odd_step (by omega) (by omega)
  have s3 : shortcutStep (162 * u - 1) = 243 * u - 1 := odd_step (by omega) (by omega)
  have s4 : shortcutStep (243 * u - 1) = 2 * v := even_step (by omega) (by omega)
  have s5 : shortcutStep (2 * v) = v := even_step (by omega) (by omega)
  have h1 := hp (72 * u - 1)
  have h2 := hp (108 * u - 1)
  have h3 := hp (162 * u - 1)
  have h4 := hp (243 * u - 1)
  have h5 := hp (2 * v)
  rw [s1] at h1
  rw [s2] at h2
  rw [s3] at h3
  rw [s4] at h4
  rw [s5] at h5
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- `2 B - 1 = 16 u - 1` reaches `v` in six shortcut steps. -/
theorem lower_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (ou : u % 2 = 1) (shape : 3 ^ 5 * u = 1 + 2 ^ 2 * v) : P (16 * u - 1) ↔ P v := by
  have e := shape_lin shape
  have m4 : u % 4 = 3 := by omega
  have t1 : shortcutStep (16 * u - 1) = 24 * u - 1 := odd_step (by omega) (by omega)
  have t2 : shortcutStep (24 * u - 1) = 36 * u - 1 := odd_step (by omega) (by omega)
  have t3 : shortcutStep (36 * u - 1) = 54 * u - 1 := odd_step (by omega) (by omega)
  have t4 : shortcutStep (54 * u - 1) = 81 * u - 1 := odd_step (by omega) (by omega)
  have t5 : shortcutStep (81 * u - 1) = (81 * u - 1) / 2 := even_step (by omega) (by omega)
  have t6 : shortcutStep ((81 * u - 1) / 2) = v := odd_step (by omega) (by omega)
  have h1 := hp (16 * u - 1)
  have h2 := hp (24 * u - 1)
  have h3 := hp (36 * u - 1)
  have h4 := hp (54 * u - 1)
  have h5 := hp (81 * u - 1)
  have h6 := hp ((81 * u - 1) / 2)
  rw [t1] at h1
  rw [t2] at h2
  rw [t3] at h3
  rw [t4] at h4
  rw [t5] at h5
  rw [t6] at h6
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- `9 B - 1` and `2 B - 1` carry the same label on the whole row. -/
theorem upper_lower {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (ou : u % 2 = 1) (shape : 3 ^ 5 * u = 1 + 2 ^ 2 * v) :
    P (9 * (8 * u) - 1) ↔ P (2 * (8 * u) - 1) := by
  have a : 9 * (8 * u) - 1 = 72 * u - 1 := by omega
  have b : 2 * (8 * u) - 1 = 16 * u - 1 := by omega
  rw [a, b]
  exact (upper_label hp ou shape).trans (lower_label hp ou shape).symm

/-- The 38-interval below `R ≥ 76 B = 608 u` gives the comparison of the row. -/
theorem close_of_interval {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v R : ℕ}
    (ou : u % 2 = 1) (shape : 3 ^ 5 * u = 1 + 2 ^ 2 * v) (fund : 608 * u ≤ R)
    (interval : ∀ n, 0 < n → 38 * n < R → (P n ↔ P 1)) : P u ↔ P v := by
  have low := interval u (by omega) (by omega)
  have high := interval (16 * u - 1) (by omega) (by omega)
  exact low.trans (high.symm.trans (lower_label hp ou shape))

/-- The parent form of `close_of_interval`. -/
theorem parent_of_interval {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v R : ℕ}
    (ou : u % 2 = 1) (shape : 3 ^ 5 * u = 1 + 2 ^ 2 * v) (fund : 76 * (8 * u) ≤ R)
    (interval : ∀ n, 0 < n → 38 * n < R → (P n ↔ P 1)) :
    P (8 * u) ↔ P (9 * (8 * u) - 1) := by
  have low := interval (8 * u) (by omega) (by omega)
  have high := interval (2 * (8 * u) - 1) (by omega) (by omega)
  exact low.trans (high.symm.trans (upper_lower hp ou shape).symm)

/-! ## The enlarged rank -/

abbrev banned : List (ℕ × ℕ) := (576,568) :: TriplingClockThreeDepthSixTree.banned
abbrev Free := TriplingChargedClassRank.Free banned
abbrev rank := TriplingChargedClassRank.rank banned

/-- The 38-interval certificate at the enlarged list (the open obligation). -/
def Certified : Prop := ∃ t : NCover, TriplingChargedClassRank.gSafe banned 38 38 t 2 1 = true

theorem free_old {n : ℕ} (h : Free n) :
    TriplingClockThreeDepthSixTree.Free n ∧ n % 576 ≠ 568 := by
  refine ⟨fun c hc => h c (by simp [hc]), h (576,568) (by simp)⟩

theorem row_rank (k : ℕ) : rank (568+576*k) = 152*(568+576*k) :=
  TriplingChargedClassRank.rank_charged (fun h =>
    h (576,568) (by simp) (show (568+576*k)%576=568 by omega))

/-- Every parent of the row compares at its own charged rank. -/
theorem parent {P : ℕ → Prop} (cert : Certified) (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith rank P (568+576*k)) :
    P (568+576*k) ↔ P (9*(568+576*k)-1) := by
  obtain ⟨t,ht⟩ := cert
  exact TriplingLowClockRank.charged hp (by omega) (row_rank k).ge
    (fun _ hn fee => TriplingChargedClassRank.interval_of ht hp
      (TriplingChargedClassRank.prices banned) below hn fee)

theorem physical {P : ℕ → Prop} (cert : Certified) (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (below : TriplingAgreementBelowWith rank P (568+576*k)) :
    P (71+72*k) ↔ P (4313+4374*k) := by
  have phase : triplingFiniteUpperPhase 3 (71+72*k)=5 := by
    unfold triplingFiniteUpperPhase
    split <;> omega
  have p : TriplingFiniteUpperParameters (568+576*k) 3 (71+72*k) 2 (4313+4374*k) := by
    refine ⟨by decide,by omega,⟨35+36*k,by omega⟩,by decide,⟨2156+2187*k,by omega⟩,?_⟩
    rw [phase]
    omega
  exact (triplingFiniteUpper_comparison hp p).mp (parent cert hp k below)

/-- The whole row `(2;3,5)`: every cofactor, original `Below` at its own parent. -/
theorem row {P : ℕ → Prop} (cert : Certified) (hp : ∀ n, P n ↔ P (shortcutStep n))
    {u v : ℕ} (ou : Odd u) (ov : Odd v) (adm : (2^3*u)%9=1) (shape : 3^5*u=1+2^2*v)
    (below : TriplingAgreementBelowWith rank P (2^3*u)) : P u ↔ P v := by
  have base : 2^3*u = 8*u := by norm_num
  obtain ⟨k,hB,hu,hv⟩ := TriplingClockTwo235Retained.target_ray.mp ⟨base,adm,ou,ov,shape⟩
  rw [hB] at below
  rw [hu,hv]
  exact physical cert hp k below

/-! ## The callback with twenty rows -/

def Profile (g d D : ℕ) : Prop :=
  TriplingClockThreeDepthSixReduction.Profile g d D ∧ ¬(g=2 ∧ d=3 ∧ D=5)

def Remaining (P : ℕ → Prop) : Prop :=
  ∀ d D g u v : ℕ, Profile g d D → Free (2^d*u) → (2^d*u)%9=1 →
    Odd u → Odd v → 3^D*u=1+2^g*v →
    TriplingAgreementBelowWith rank P (2^d*u) → (P u↔P v)

private theorem not_row {d D g u v : ℕ} (free : Free (2^d*u)) (adm : (2^d*u)%9=1)
    (ou : Odd u) (ov : Odd v) (shape : 3^D*u=1+2^g*v) : ¬(g=2 ∧ d=3 ∧ D=5) := by
  rintro ⟨rfl,rfl,rfl⟩
  have base : 2^3*u = 8*u := by norm_num
  obtain ⟨k,hB,_,_⟩ := TriplingClockTwo235Retained.target_ray.mp ⟨base,adm,ou,ov,shape⟩
  exact (free_old free).2 (by rw [hB]; omega)

theorem collatz (cert : Certified) (low : Remaining ReachesOne) (n : ℕ) (pos : 0<n) :
    ReachesOne n := by
  obtain ⟨t,ht⟩ := cert
  apply TriplingChargedClassRank.collatz_of ht _ n pos
  intro b pb adm free below
  obtain ⟨d,u,g,v,pr⟩ := parameters pb (free_old free).1
  have hp (x : ℕ) : ReachesOne x↔ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x,reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply (triplingFiniteUpper_comparison hp pr).mpr
  rw [pr.base] at adm free below
  have which := coordinates (free_old free).1 adm pr.odd_u pr.odd_v pr.halving_ge
    (finiteUpper_phase_cases d u) pr.upper
  exact low d _ g u v ⟨which, not_row free adm pr.odd_u pr.odd_v pr.upper⟩
    free adm pr.odd_u pr.odd_v pr.upper below

#print axioms upper_label
#print axioms lower_label
#print axioms close_of_interval
#print axioms parent_of_interval
#print axioms row
#print axioms collatz
end CollatzConjecture.TriplingClockTwo235DepthSix
