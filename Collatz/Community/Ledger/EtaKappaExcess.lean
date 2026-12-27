/- Eta/kappa identity and excess-mass contraction (part
   lean-5166c97f3cf3, triage classification n-0b16f3c3b0).

   Abstract small-template form.  For a distinguished mass `kappaP`
   inside a positive total mass `total` (the sum of the kappa_d in
   the part goal), eta is the complementary share
   `(total - kappaP) / total`, and the identity
   `eta = 1 - kappaP / total` is proved, together with
   `0 <= eta <= 1` when `0 <= kappaP <= total`.

   The excess lemma is the contraction step
   `e i <= (1 - eta * theta) * e (i + G)` derived from the explicit
   mass-split hypothesis `e i + eta * theta * e (i + G) <= e (i + G)`,
   plus the iterated form over `n` steps of size `G` when the
   contraction factor is nonnegative.

   Instantiating kappa/eta/theta/e at the actual SW / UF-mix
   definitions, and proving the mass-split hypothesis there, remain
   explicit separate links.  This file alone pays no buyer,
   discharges neither callback, and does not prove Collatz. -/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace EtaKappaExcess

/-- Complementary share of a distinguished mass inside a total. -/
def etaOf (kappaP total : Rat) : Rat := (total - kappaP) / total

/-- The eta/kappa identity: eta_p = 1 - kappa_p / sum kappa_d. -/
theorem eta_eq (kappaP total : Rat) (htotal : total ≠ 0) :
    etaOf kappaP total = 1 - kappaP / total := by
  unfold etaOf
  rw [sub_div, div_self htotal]

/-- If the total splits as distinguished mass plus rest, eta is the
    rest share. -/
theorem eta_eq_rest_share (kappaP rest : Rat) (_h : kappaP + rest ≠ 0) :
    etaOf kappaP (kappaP + rest) = rest / (kappaP + rest) := by
  unfold etaOf
  congr 1
  ring

theorem eta_nonneg (kappaP total : Rat)
    (hk : kappaP ≤ total) (ht : 0 < total) :
    0 ≤ etaOf kappaP total := by
  unfold etaOf
  apply div_nonneg _ ht.le
  linarith

theorem eta_le_one (kappaP total : Rat)
    (hk : 0 ≤ kappaP) (ht : 0 < total) :
    etaOf kappaP total ≤ 1 := by
  rw [eta_eq kappaP total ht.ne']
  have : 0 ≤ kappaP / total := div_nonneg hk ht.le
  linarith

/-- Contraction factor bounds from eta, theta in [0, 1]. -/
theorem factor_mem (eta theta : Rat)
    (heta0 : 0 ≤ eta) (heta1 : eta ≤ 1)
    (htheta0 : 0 ≤ theta) (htheta1 : theta ≤ 1) :
    0 ≤ 1 - eta * theta ∧ 1 - eta * theta ≤ 1 := by
  constructor
  · have h : eta * theta ≤ 1 * 1 :=
      mul_le_mul heta1 htheta1 htheta0 (by norm_num)
    linarith
  · have h : 0 ≤ eta * theta := mul_nonneg heta0 htheta0
    linarith

/-- Excess-mass step: the mass-split hypothesis
    `e i + eta * theta * e (i + G) <= e (i + G)` rearranges to the
    contraction `e i <= (1 - eta * theta) * e (i + G)`. -/
theorem excess_step (e : Nat → Rat) (eta theta : Rat) (i G : Nat)
    (hsplit : e i + eta * theta * e (i + G) ≤ e (i + G)) :
    e i ≤ (1 - eta * theta) * e (i + G) := by
  have h : (1 - eta * theta) * e (i + G)
      = e (i + G) - eta * theta * e (i + G) := by ring
  rw [h]
  linarith

/-- Iterated excess contraction over `n` steps of size `G`, given the
    step inequality at every index and a nonnegative factor. -/
theorem excess_iter (e : Nat → Rat) (eta theta : Rat) (G : Nat)
    (hfactor : 0 ≤ 1 - eta * theta)
    (hstep : ∀ i, e i ≤ (1 - eta * theta) * e (i + G)) :
    ∀ n i, e i ≤ (1 - eta * theta) ^ n * e (i + n * G) := by
  intro n
  induction n with
  | zero =>
      intro i
      simp
  | succ n ih =>
      intro i
      have h1 : e i ≤ (1 - eta * theta) * e (i + G) := hstep i
      have h2 : e (i + G) ≤ (1 - eta * theta) ^ n * e (i + G + n * G) :=
        ih (i + G)
      have h3 : (1 - eta * theta) * e (i + G)
          ≤ (1 - eta * theta) * ((1 - eta * theta) ^ n
              * e (i + G + n * G)) :=
        mul_le_mul_of_nonneg_left h2 hfactor
      have hidx : i + G + n * G = i + (n + 1) * G := by ring
      rw [hidx] at h3
      have hpow : (1 - eta * theta) ^ (n + 1) * e (i + (n + 1) * G)
          = (1 - eta * theta) * ((1 - eta * theta) ^ n
              * e (i + (n + 1) * G)) := by
        rw [pow_succ]
        ring
      rw [hpow]
      exact le_trans h1 h3

#print axioms eta_eq
#print axioms eta_eq_rest_share
#print axioms eta_nonneg
#print axioms eta_le_one
#print axioms factor_mem
#print axioms excess_step
#print axioms excess_iter

end EtaKappaExcess
