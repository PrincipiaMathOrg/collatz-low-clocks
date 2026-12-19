import Collatz.Community.Ledger.GuardFreeSmallSplice
import Collatz.Community.Ledger.SparseMixedPhase

/-!
# Generic receiver certificate reflection

A receiver certificate `(kg, vg, o, G, t, i)` packages one receiver
template class: guard progression `k s = kg + 3^o * 2^G * s`,
receiver `v s = vg + 2^(t+G-1) * s`, `c s = buyer (v s)`, bridge
clock `t`, Small clock `i`.  `Cert.check` is the Bool conjunction of
the finite checks at the representative (guard, bridge base and
slope, Small base and slope, prefix safety, `C(1,11)` residue).
Reflection: `check = true` implies
`oorWitness (buyer (k s)) → Paid (buyer (k s))` for every `s`.
`MarginZeroReceiverPaid` is the worked instance; the 171-hit table
instantiates this generic theorem row by row.
-/

namespace CollatzConjecture.ReceiverCertSplice

open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingMersenneSupport (S paperRequests)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open Row314ReverseTernary

set_option maxHeartbeats 1500000
set_option maxRecDepth 75000

structure Cert where
  kg : ℕ
  vg : ℕ
  o : ℕ
  G : ℕ
  t : ℕ
  i : ℕ

namespace Cert

def k (cert : Cert) (s : ℕ) : ℕ := cert.kg + 3 ^ cert.o * 2 ^ cert.G * s
def v (cert : Cert) (s : ℕ) : ℕ := cert.vg + 2 ^ (cert.t + cert.G - 1) * s
def c (cert : Cert) (s : ℕ) : ℕ := buyer (cert.v s)
def c0 (cert : Cert) : ℕ := buyer cert.vg
def B0 (cert : Cert) : ℕ := buyer cert.kg

private def maintain (cert : Cert) (j : ℕ) : Bool := decide
  (4 * cert.c0 - 1 ≤ shortcutStep^[j] (4 * cert.c0 - 1)
    ∧ 2 ^ j ∣ 36 * 2 ^ (cert.t + cert.G + 3)
    ∧ 36 * 2 ^ (cert.t + cert.G + 3)
        ≤ shortcutSlope j (4 * cert.c0 - 1)
          * ((36 * 2 ^ (cert.t + cert.G + 3)) / 2 ^ j))

/-- The finite certificate checks at the representative. -/
def check (cert : Cert) : Bool := decide
  (11 ≤ cert.o ∧ 77 ≤ cert.G ∧ 1 ≤ cert.t ∧ cert.i ≤ cert.t + cert.G + 3
    ∧ cert.kg % 177147 = 1
    ∧ 2 ^ cert.G ∣ tower cert.kg
    ∧ cert.c0 < cert.B0
    ∧ 2 ^ (cert.t - 1) < 3 ^ cert.o
    ∧ shortcutStep^[cert.t] (9 * cert.c0 - 1)
        = shortcutStep (9 * cert.B0 - 1)
    ∧ shortcutSlope cert.t (9 * cert.c0 - 1) = 3 ^ (cert.o + 1)
    ∧ 0 < shortcutStep^[cert.i] cert.c0
    ∧ 196609 * shortcutStep^[cert.i] cert.c0 ≤ cert.c0
    ∧ 196609 * shortcutSlope cert.i cert.c0 ≤ 2 ^ cert.i
    ∧ 1 ≤ cert.vg)
  && (List.range (cert.t + 2)).all cert.maintain

private theorem props {cert : Cert} (h : cert.check = true) :
    11 ≤ cert.o ∧ 77 ≤ cert.G ∧ 1 ≤ cert.t ∧ cert.i ≤ cert.t + cert.G + 3
    ∧ cert.kg % 177147 = 1
    ∧ 2 ^ cert.G ∣ tower cert.kg
    ∧ cert.c0 < cert.B0
    ∧ 2 ^ (cert.t - 1) < 3 ^ cert.o
    ∧ shortcutStep^[cert.t] (9 * cert.c0 - 1)
        = shortcutStep (9 * cert.B0 - 1)
    ∧ shortcutSlope cert.t (9 * cert.c0 - 1) = 3 ^ (cert.o + 1)
    ∧ 0 < shortcutStep^[cert.i] cert.c0
    ∧ 196609 * shortcutStep^[cert.i] cert.c0 ≤ cert.c0
    ∧ 196609 * shortcutSlope cert.i cert.c0 ≤ 2 ^ cert.i
    ∧ 1 ≤ cert.vg :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp h).1

theorem k_mod {cert : Cert} (h : cert.check = true) (s : ℕ) :
    cert.k s % 177147 = 1 := by
  obtain ⟨ho, -, -, -, hkg, -⟩ := cert.props h
  have hform : cert.k s
      = cert.kg + 177147 * (3 ^ (cert.o - 11) * 2 ^ cert.G * s) := by
    unfold k
    have hpow : 3 ^ cert.o = 177147 * 3 ^ (cert.o - 11) := by
      have : (177147 : ℕ) = 3 ^ 11 := by norm_num
      rw [this, ← pow_add]
      congr 1
      omega
    rw [hpow]
    ring
  rw [hform, Nat.add_mul_mod_self_left, hkg]

theorem guard {cert : Cert} (h : cert.check = true) (s : ℕ) :
    2 ^ 77 ∣ tower (cert.k s) := by
  obtain ⟨-, hG, -, -, -, hg, -⟩ := cert.props h
  obtain ⟨u, hu⟩ := hg
  refine ⟨u * 2 ^ (cert.G - 77)
    + 243 * 3 ^ cert.o * 2 ^ (cert.G - 77) * s, ?_⟩
  have hG' : 2 ^ cert.G = 2 ^ 77 * 2 ^ (cert.G - 77) := by
    rw [← pow_add]
    congr 1
    omega
  unfold tower at hu
  unfold tower k
  rw [hG'] at hu ⊢
  linear_combination hu

theorem c_form {cert : Cert} (ht : 1 ≤ cert.t) (s : ℕ) :
    cert.c s = cert.c0 + 9 * 2 ^ (cert.t + cert.G + 3) * s := by
  have hpow : 144 * 2 ^ (cert.t + cert.G - 1)
      = 9 * 2 ^ (cert.t + cert.G + 3) := by
    rw [show cert.t + cert.G + 3 = (cert.t + cert.G - 1) + 4 by omega,
      pow_add]
    ring
  unfold c c0 v buyer
  linear_combination s * hpow

theorem c_lt {cert : Cert} (h : cert.check = true) (s : ℕ) :
    cert.c s < buyer (cert.k s) := by
  obtain ⟨-, -, ht, -, -, -, hlt, hslope, -⟩ := cert.props h
  rw [cert.c_form ht]
  have hB : buyer (cert.k s)
      = cert.B0 + 144 * (3 ^ cert.o * 2 ^ cert.G) * s := by
    unfold k B0 buyer
    ring
  rw [hB]
  have hstep : 9 * 2 ^ (cert.t + cert.G + 3)
      ≤ 144 * (3 ^ cert.o * 2 ^ cert.G) := by
    have e1 : 9 * 2 ^ (cert.t + cert.G + 3)
        = 144 * 2 ^ cert.G * 2 ^ (cert.t - 1) := by
      rw [show cert.t + cert.G + 3 = cert.G + (cert.t - 1) + 4 by omega,
        pow_add, pow_add]
      ring
    rw [e1]
    have := Nat.mul_le_mul (Nat.le_refl (144 * 2 ^ cert.G)) hslope.le
    calc 144 * 2 ^ cert.G * 2 ^ (cert.t - 1)
        ≤ 144 * 2 ^ cert.G * 3 ^ cert.o := this
      _ = 144 * (3 ^ cert.o * 2 ^ cert.G) := by ring
  exact Nat.add_lt_add_of_lt_of_le hlt
    (Nat.mul_le_mul hstep (Nat.le_refl s))

theorem small_buyer {cert : Cert} (h : cert.check = true) (s : ℕ) :
    Small (buyer (cert.k s)) :=
  SparseMixedPhase.deep (cert.guard h s)

theorem small_c {cert : Cert} (h : cert.check = true) (s : ℕ) :
    Small (cert.c s) := by
  obtain ⟨-, -, ht, hi, -, -, -, -, -, -, hpos, hbase, hslope, -⟩ :=
    cert.props h
  refine ⟨cert.i, ?_, ?_⟩
  · have hform : cert.c s
        = cert.c0 + 2 ^ cert.i * (9 * 2 ^ (cert.t + cert.G + 3 - cert.i) * s) := by
      rw [cert.c_form ht]
      have hpow : 2 ^ (cert.t + cert.G + 3)
          = 2 ^ cert.i * 2 ^ (cert.t + cert.G + 3 - cert.i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    rw [hform, shortcutIterate_add_pow]
    positivity
  · have hform : cert.c s
        = cert.c0 + 2 ^ cert.i * (9 * 2 ^ (cert.t + cert.G + 3 - cert.i) * s) := by
      rw [cert.c_form ht]
      have hpow : 2 ^ (cert.t + cert.G + 3)
          = 2 ^ cert.i * 2 ^ (cert.t + cert.G + 3 - cert.i) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      ring
    have hT : shortcutStep^[cert.i] (cert.c s)
        = shortcutStep^[cert.i] cert.c0
          + shortcutSlope cert.i cert.c0
            * (9 * 2 ^ (cert.t + cert.G + 3 - cert.i) * s) := by
      rw [hform, shortcutIterate_add_pow]
    rw [hT, cert.c_form ht]
    have hmul := Nat.mul_le_mul hslope
      (Nat.le_refl (9 * 2 ^ (cert.t + cert.G + 3 - cert.i) * s))
    have e1 : 196609 * (shortcutStep^[cert.i] cert.c0
          + shortcutSlope cert.i cert.c0
            * (9 * 2 ^ (cert.t + cert.G + 3 - cert.i) * s))
        = 196609 * shortcutStep^[cert.i] cert.c0
          + (196609 * shortcutSlope cert.i cert.c0)
            * (9 * 2 ^ (cert.t + cert.G + 3 - cert.i) * s) := by ring
    rw [e1]
    refine Nat.add_le_add hbase ?_
    refine hmul.trans_eq ?_
    have hpow : 2 ^ (cert.t + cert.G + 3)
        = 2 ^ cert.i * 2 ^ (cert.t + cert.G + 3 - cert.i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    ring

theorem bridge {cert : Cert} (h : cert.check = true) (s : ℕ) :
    shortcutStep^[cert.t] (9 * cert.c s - 1)
      = shortcutStep (9 * buyer (cert.k s) - 1) := by
  obtain ⟨-, -, ht, -, -, -, -, -, hbase, hslope, -⟩ := cert.props h
  have hform : 9 * cert.c s - 1
      = (9 * cert.c0 - 1) + 2 ^ cert.t * (81 * 2 ^ (cert.G + 3) * s) := by
    have hc0 : 1 ≤ cert.c0 := by unfold c0 buyer; omega
    have hpow : 2 ^ (cert.t + cert.G + 3)
        = 2 ^ cert.t * 2 ^ (cert.G + 3) := by
      rw [← pow_add]
      congr 1
    rw [cert.c_form ht, hpow]
    ring_nf
    omega
  have hL : shortcutStep^[cert.t] (9 * cert.c s - 1)
      = shortcutStep^[cert.t] (9 * cert.c0 - 1)
        + 3 ^ (cert.o + 1) * (81 * 2 ^ (cert.G + 3) * s) := by
    rw [hform, shortcutIterate_add_pow, hslope]
  have hR : shortcutStep (9 * buyer (cert.k s) - 1)
      = shortcutStep (9 * cert.B0 - 1)
        + 3 ^ (cert.o + 1) * (81 * 2 ^ (cert.G + 3) * s) := by
    have hodd : ¬ Even (9 * buyer (cert.k s) - 1) := by
      have hmod : (9 * buyer (cert.k s) - 1) % 2 = 1 := by
        unfold k buyer; omega
      rintro ⟨r, hr⟩
      omega
    have hodd0 : ¬ Even (9 * cert.B0 - 1) := by
      have hmod : (9 * cert.B0 - 1) % 2 = 1 := by
        unfold B0 buyer; omega
      rintro ⟨r, hr⟩
      omega
    have hstep : shortcutStep (9 * buyer (cert.k s) - 1)
        = (3 * (9 * buyer (cert.k s) - 1) + 1) / 2 := by
      unfold shortcutStep
      rw [if_neg hodd]
    have hstep0 : shortcutStep (9 * cert.B0 - 1)
        = (3 * (9 * cert.B0 - 1) + 1) / 2 := by
      unfold shortcutStep
      rw [if_neg hodd0]
    rw [hstep, hstep0]
    have heq : 3 * (9 * buyer (cert.k s) - 1) + 1
        = (3 * (9 * cert.B0 - 1) + 1)
          + 2 * (3 ^ (cert.o + 1) * (81 * 2 ^ (cert.G + 3) * s)) := by
      have hB : buyer (cert.k s)
          = cert.B0 + 144 * (3 ^ cert.o * 2 ^ cert.G) * s := by
        unfold k B0 buyer
        ring
      rw [hB, pow_succ, show cert.G + 3 = cert.G + 3 from rfl, pow_add]
      have hB0 : 1 ≤ cert.B0 := by unfold B0 buyer; omega
      ring_nf
      omega
    rw [heq, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  rw [hL, hR, hbase]

theorem prefix_safe {cert : Cert} (h : cert.check = true) (s : ℕ)
    {j : ℕ} (hj : j < cert.t + 2) :
    4 * cert.c s - 1 ≤ shortcutStep^[j] (4 * cert.c s - 1) := by
  obtain ⟨-, -, ht, -⟩ := cert.props h
  have hchk : (List.range (cert.t + 2)).all cert.maintain = true :=
    (Bool.and_eq_true_iff.mp h).2
  have hmem := List.all_eq_true.mp hchk j (List.mem_range.mpr hj)
  obtain ⟨a, hdvd, b⟩ := of_decide_eq_true hmem
  have hform : 4 * cert.c s - 1
      = (4 * cert.c0 - 1)
        + 2 ^ j * (((36 * 2 ^ (cert.t + cert.G + 3)) / 2 ^ j) * s) := by
    have hc0 : 1 ≤ cert.c0 := by unfold c0 buyer; omega
    have hstep : 2 ^ j * ((36 * 2 ^ (cert.t + cert.G + 3) / 2 ^ j) * s)
        = 36 * 2 ^ (cert.t + cert.G + 3) * s := by
      rw [← mul_assoc, Nat.mul_div_cancel' hdvd]
    rw [cert.c_form ht, hstep]
    have hcoeff : 36 * 2 ^ (cert.t + cert.G + 3) * s
        = 4 * ((9 * 2 ^ (cert.t + cert.G + 3)) * s) := by ring
    rw [hcoeff]
    omega
  rw [hform, shortcutIterate_add_pow, ← mul_assoc,
    Nat.mul_div_cancel' hdvd]
  have hb := Nat.mul_le_mul b (Nat.le_refl s)
  rw [mul_assoc (shortcutSlope j (4 * cert.c0 - 1))
    ((36 * 2 ^ (cert.t + cert.G + 3)) / 2 ^ j) s] at hb
  exact Nat.add_le_add a hb

theorem source_c (cert : Cert) (s : ℕ) :
    shortcutStep^[2] (4 * cert.c s - 1) = 9 * cert.c s - 1 := by
  have hform : 4 * cert.c s - 1 = 39 + 2 ^ 2 * (144 * cert.v s) := by
    unfold c buyer; omega
  rw [hform, shortcutIterate_add_pow,
    show shortcutStep^[2] 39 = 89 by decide +kernel,
    show shortcutSlope 2 39 = 9 by decide +kernel]
  unfold c buyer; omega

theorem keep {cert : Cert} (h : cert.check = true) (s : ℕ)
    (mem : oorWitness (buyer (cert.k s))) : oorWitness (cert.c s) := by
  obtain ⟨-, -, ht, -, -, -, -, -, -, -, -, -, -, hvg⟩ := cert.props h
  obtain ⟨j, form, hit, safe⟩ := mem
  have hvs : 1 ≤ cert.v s := by
    unfold v
    omega
  have sh : 4 * cert.c s - 1 = 615 + 576 * (cert.v s - 1) := by
    unfold c buyer; omega
  have rel : 4 * cert.c s - 1 ≤ 615 + 576 * j := by
    have lt := cert.c_lt h s
    rw [form] at lt
    unfold c at lt ⊢; omega
  refine ⟨cert.v s - 1, by unfold c buyer; omega,
    by rw [← sh]; exact cert.source_c s, ?_⟩
  rw [← sh]
  intro i hi
  by_cases hpre : i < cert.t + 2
  · exact cert.prefix_safe h s hpre
  · have sl : (4 * cert.c s - 1).size ≤ (615 + 576 * j).size :=
      Nat.size_le.mpr (lt_of_le_of_lt rel
        (Nat.size_le.mp (le_refl (615 + 576 * j).size)))
    have orig := rel.trans (safe (i - (cert.t - 1)) (by omega))
    have hhit : shortcutStep^[cert.t + 2] (4 * cert.c s - 1)
        = shortcutStep^[3] (615 + 576 * j) := by
      have e1 : cert.t + 2 = cert.t + 2 := rfl
      rw [show cert.t + 2 = cert.t + 2 from rfl, iterate_add_apply,
        cert.source_c s, cert.bridge h s]
      have e3 : (3 : ℕ) = 1 + 2 := by decide
      rw [e3, iterate_add_apply, hit]
      rfl
    have e1 : shortcutStep^[i - (cert.t - 1)] (615 + 576 * j)
        = shortcutStep^[i] (4 * cert.c s - 1) := by
      have h1 : i - (cert.t - 1) = (i - (cert.t + 2)) + 3 := by omega
      have h2 : i = (i - (cert.t + 2)) + (cert.t + 2) := by omega
      rw [h1]
      nth_rewrite 2 [h2]
      rw [iterate_add_apply, iterate_add_apply, hhit]
    rw [e1] at orig
    exact orig

private theorem cash_at {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (sb : S b) (below : TriplingAgreementBelowWith V P b) :
    ∀ x, 0 < x → 196609 * x ≤ b → (P x ↔ P 1) := fun x xp cc => by
  have y : V b = b :=
    rank_at_sparse (fuel := Nat.size) (rays := paperRequests) sb
  exact TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp
    (cc.trans_eq y.symm)

/-- Certificate reflection: a passing certificate pays its whole
guard progression, conditional on `oorWitness`. -/
theorem paid {cert : Cert} (h : cert.check = true) (s : ℕ)
    (mem : oorWitness (buyer (cert.k s))) : Paid (buyer (cert.k s)) := by
  intro P inv below
  have memc : oorWitness (cert.c s) := cert.keep h s mem
  have sb : S (buyer (cert.k s)) := SparseGate881.support mem
  have sc : S (cert.c s) := SparseGate881.support memc
  have cash := cash_at inv sb below
  have less : cert.c s < buyer (cert.k s) := cert.c_lt h s
  have gate : Q P (cert.c s) := by
    have hVc : V (cert.c s) = cert.c s :=
      rank_at_sparse (fuel := Nat.size) (rays := paperRequests) sc
    have hVb : V (buyer (cert.k s)) = buyer (cert.k s) :=
      rank_at_sparse (fuel := Nat.size) (rays := paperRequests) sb
    exact below _ (by unfold c buyer v; omega)
      (by unfold c buyer; omega)
      (by rw [hVc, hVb]; exact less)
  obtain ⟨i, ip, ic⟩ := cert.small_buyer h s
  obtain ⟨j, jp, jc⟩ := cert.small_c h s
  have left := (label_iterate inv i (buyer (cert.k s))).trans (cash _ ip ic)
  have right := (label_iterate inv j (cert.c s)).trans
    (cash _ jp (jc.trans less.le))
  have arm := label_iterate inv cert.t (9 * cert.c s - 1)
  rw [cert.bridge h s] at arm
  exact left.trans (right.symm.trans (gate.trans (arm.trans (inv _).symm)))

end Cert

#print axioms Cert.paid
#print axioms Cert.keep
#print axioms Cert.bridge

end CollatzConjecture.ReceiverCertSplice
