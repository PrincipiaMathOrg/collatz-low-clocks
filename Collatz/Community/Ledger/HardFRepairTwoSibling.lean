import Mathlib.Tactic.Ring

/-!
Exact original F repair and deeper two-sibling redundancy: arithmetic core
(part `lean-c419a2ceeeab`, triage classification `n-0b16f3c3b0`,
findings `n-f1ece32e70` and `n-ebaaef35a9`, kelvinleung).

Plain version: on the hard depth-86 prefix, the upper arm of `B` meets the
lower arm of the marked sibling `F` (clocks 136/152), and at the signed
centre the three arms exit to `0`, `-1`, `1` (clocks 145/143/158).  On the
deeper depth-91 refinement, both arms of both marked siblings `D` and `F`
land exactly on the `B` upper arm (clocks 141/160/157), while the `B` lower
slope differs, so no earlier uniform `B`-arm contact is forced there.

This file proves those contacts uniformly in the refinement parameter,
the signed-centre exits, `0 < F < B`, `F % 9 = 1`, and the comparison
consumers under an explicit shortcut-invariant predicate.  Marked status,
the literal old fee of `F`, the signed physical lift, Source exclusion and
any rank/Paid consumer remain explicit hypotheses, not proved here.
No callback is discharged and Collatz is not proved.
-/

namespace CollatzConjecture.HardFRepairTwoSibling

set_option maxRecDepth 10000

/-- Shortcut Collatz step. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Affine pair step: `(constant, slope)` under `T`. -/
def stepPair (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2) else ((3 * p.1 + 1) / 2, 3 * p.2 / 2)

/-- Dyadic transport: if `2^n ∣ s`, the parity word of `a + s * v` is
constant in `v` for `n` steps and the endpoint is the affine pair endpoint. -/
theorem iter_affine (n a s v : ℕ) (h : 2 ^ n ∣ s) :
    T^[n] (a + s * v) = (stepPair^[n] (a, s)).1 + (stepPair^[n] (a, s)).2 * v := by
  induction n generalizing a s with
  | zero => simp
  | succ n ih =>
    obtain ⟨w, hw⟩ := h
    obtain ⟨s', hs2, hdiv⟩ : ∃ s', s = 2 * s' ∧ 2 ^ n ∣ s' :=
      ⟨2 ^ n * w, by rw [hw]; ring, ⟨w, rfl⟩⟩
    have hstep : T^[n + 1] (a + s * v) = T^[n] (T (a + s * v)) := by
      rw [Function.iterate_succ_apply]
    rw [hstep]
    by_cases ha : a % 2 = 0
    · obtain ⟨a', ha'⟩ : ∃ a', a = 2 * a' := ⟨a / 2, by omega⟩
      subst ha'; subst hs2
      have hT : T (2 * a' + 2 * s' * v) = a' + s' * v := by
        have hfact : 2 * a' + 2 * s' * v = 2 * (a' + s' * v) := by ring
        unfold T
        rw [hfact, if_pos (by omega : (2 * (a' + s' * v)) % 2 = 0)]
        omega
      have hpair : stepPair (2 * a', 2 * s') = (a', s') := by
        unfold stepPair
        rw [if_pos (by omega : (2 * a') % 2 = 0)]
        simp
      have hpair' : stepPair^[n + 1] (2 * a', 2 * s') = stepPair^[n] (a', s') := by
        rw [Function.iterate_succ_apply, hpair]
      rw [hT, ih a' s' hdiv, hpair']
    · obtain ⟨a', ha'⟩ : ∃ a', a = 2 * a' + 1 := ⟨a / 2, by omega⟩
      subst ha'; subst hs2
      have hT : T (2 * a' + 1 + 2 * s' * v) = (3 * a' + 2) + (3 * s') * v := by
        have hfact : 2 * a' + 1 + 2 * s' * v = 2 * (a' + s' * v) + 1 := by ring
        have hfact2 : 3 * (2 * a' + 1 + 2 * s' * v) + 1 =
            2 * ((3 * a' + 2) + (3 * s') * v) := by ring
        unfold T
        rw [hfact, if_neg (by omega : (2 * (a' + s' * v) + 1) % 2 ≠ 0), ← hfact,
          hfact2]
        omega
      have hpair : stepPair (2 * a' + 1, 2 * s') = (3 * a' + 2, 3 * s') := by
        unfold stepPair
        rw [if_neg (by omega : (2 * a' + 1) % 2 ≠ 0)]
        simp only [Prod.mk.injEq]
        constructor <;> omega
      have hpair' : stepPair^[n + 1] (2 * a' + 1, 2 * s') =
          stepPair^[n] (3 * a' + 2, 3 * s') := by
        rw [Function.iterate_succ_apply, hpair]
      have hdiv' : 2 ^ n ∣ 3 * s' := by
        obtain ⟨w, hw⟩ := hdiv
        exact ⟨3 * w, by rw [hw]; ring⟩
      rw [hT, ih (3 * a' + 2) (3 * s') hdiv', hpair']

/-- The hard owner and its two marked siblings, as affine forms in `t`. -/
def B (t : ℕ) : ℕ := 2223208050643090 + 5135673858195456 * (23184 + 2 ^ 20 * t)
def D (t : ℕ) : ℕ := 2193284489633938 + 5066549580791808 * (23184 + 2 ^ 20 * t)
def F (t : ℕ) : ℕ := 274160561204242 + 633318697598976 * (23184 + 2 ^ 20 * t)

def r86 : ℕ := 31776435331436152292616564
def r91 : ℕ := 2198171504080851633366083956

theorem F_lt_B (t : ℕ) : F t < B t := by unfold F B; omega
theorem F_pos (t : ℕ) : 0 < F t := by unfold F; omega
theorem F_mod_nine (t : ℕ) : F t % 9 = 1 := by unfold F; omega

/-! ## Depth 86: `B` upper meets `F` lower, uniformly in the refinement. -/

theorem pair_contact86 :
    stepPair^[136] (9 * B r86 - 1, 9 * (5135673858195456 * 2 ^ 106)) =
      stepPair^[152] (F r86, 633318697598976 * 2 ^ 106) := by
  decide +kernel

theorem contact86 (v : ℕ) :
    T^[136] (9 * B (r86 + 2 ^ 86 * v) - 1) = T^[152] (F (r86 + 2 ^ 86 * v)) := by
  have hB : 9 * B (r86 + 2 ^ 86 * v) - 1 =
      (9 * B r86 - 1) + (9 * (5135673858195456 * 2 ^ 106)) * v := by
    unfold B; omega
  have hF : F (r86 + 2 ^ 86 * v) = F r86 + (633318697598976 * 2 ^ 106) * v := by
    unfold F; ring
  have hdvdB : 2 ^ 136 ∣ 9 * (5135673858195456 * 2 ^ 106) :=
    ⟨9 * 4782969, by ring⟩
  have hdvdF : 2 ^ 152 ∣ 633318697598976 * 2 ^ 106 :=
    ⟨9, by ring⟩
  rw [hB, hF, iter_affine 136 _ _ v hdvdB, iter_affine 152 _ _ v hdvdF, pair_contact86]

/-! ## Signed centre exits at depth 86 (kelvinleung `n-f1ece32e70`). -/

def signedStep (d n : ℤ) : ℤ := if n % 2 = 0 then n / 2 else (3 * n + d) / 2

def b₀ : ℤ := 119067685936454094994
def bₛ : ℤ := 5385144351531158470656
def f₀ : ℤ := 14683134845695863826
def fₛ : ℤ := 664082786653543858176
def pCentre : ℤ :=
  (-20718202384151383944137975023) - 89603608130323343 * 2954312706550833698643
def qCentre : ℤ := 3 ^ 39 * 2954312706550833698643

theorem centre_address :
    qCentre % 2 = 1 ∧ (pCentre - qCentre * (r86 : ℤ)) % 2 ^ 86 = 0 ∧
      0 < qCentre ∧ qCentre < 2 ^ 256 ∧ -(2 ^ 256) * qCentre < pCentre ∧
      pCentre < 0 := by
  decide +kernel

theorem centre_exits :
    (signedStep qCentre)^[145] (b₀ * qCentre + bₛ * pCentre) = 0 ∧
      (signedStep qCentre)^[143] ((9 * b₀ - 1) * qCentre + 9 * bₛ * pCentre) =
        -qCentre ∧
      (signedStep qCentre)^[158] ((9 * f₀ - 1) * qCentre + 9 * fₛ * pCentre) =
        qCentre := by
  decide +kernel

theorem centre_donor_facts :
    0 < f₀ ∧ f₀ < b₀ ∧ 0 < fₛ ∧ fₛ < bₛ ∧ f₀ % 9 = 1 ∧ fₛ % 9 = 0 := by
  decide +kernel

/-! ## Depth 91: both `D` and `F` arms land on the `B` upper arm. -/

theorem pair_contacts91 :
    stepPair^[160] (D r91, 5066549580791808 * 2 ^ 111) =
        stepPair^[141] (9 * B r91 - 1, 9 * (5135673858195456 * 2 ^ 111)) ∧
      stepPair^[160] (9 * D r91 - 1, 9 * (5066549580791808 * 2 ^ 111)) =
        stepPair^[141] (9 * B r91 - 1, 9 * (5135673858195456 * 2 ^ 111)) ∧
      stepPair^[157] (F r91, 633318697598976 * 2 ^ 111) =
        stepPair^[141] (9 * B r91 - 1, 9 * (5135673858195456 * 2 ^ 111)) ∧
      stepPair^[157] (9 * F r91 - 1, 9 * (633318697598976 * 2 ^ 111)) =
        stepPair^[141] (9 * B r91 - 1, 9 * (5135673858195456 * 2 ^ 111)) ∧
      (stepPair^[141] (B r91, 5135673858195456 * 2 ^ 111)).2 ≠
        (stepPair^[141] (9 * B r91 - 1, 9 * (5135673858195456 * 2 ^ 111))).2 := by
  decide +kernel

theorem contacts91 (v : ℕ) :
    T^[160] (D (r91 + 2 ^ 91 * v)) = T^[141] (9 * B (r91 + 2 ^ 91 * v) - 1) ∧
      T^[160] (9 * D (r91 + 2 ^ 91 * v) - 1) =
        T^[141] (9 * B (r91 + 2 ^ 91 * v) - 1) ∧
      T^[157] (F (r91 + 2 ^ 91 * v)) = T^[141] (9 * B (r91 + 2 ^ 91 * v) - 1) ∧
      T^[157] (9 * F (r91 + 2 ^ 91 * v) - 1) =
        T^[141] (9 * B (r91 + 2 ^ 91 * v) - 1) := by
  have hB : 9 * B (r91 + 2 ^ 91 * v) - 1 =
      (9 * B r91 - 1) + (9 * (5135673858195456 * 2 ^ 111)) * v := by
    unfold B; omega
  have hD : D (r91 + 2 ^ 91 * v) = D r91 + (5066549580791808 * 2 ^ 111) * v := by
    unfold D; ring
  have hD9 : 9 * D (r91 + 2 ^ 91 * v) - 1 =
      (9 * D r91 - 1) + (9 * (5066549580791808 * 2 ^ 111)) * v := by
    unfold D; omega
  have hF : F (r91 + 2 ^ 91 * v) = F r91 + (633318697598976 * 2 ^ 111) * v := by
    unfold F; ring
  have hF9 : 9 * F (r91 + 2 ^ 91 * v) - 1 =
      (9 * F r91 - 1) + (9 * (633318697598976 * 2 ^ 111)) * v := by
    unfold F; omega
  have hdvdB : 2 ^ 141 ∣ 9 * (5135673858195456 * 2 ^ 111) :=
    ⟨9 * 4782969, by ring⟩
  have hdvdD : 2 ^ 160 ∣ 5066549580791808 * 2 ^ 111 := ⟨9, by ring⟩
  have hdvdD9 : 2 ^ 160 ∣ 9 * (5066549580791808 * 2 ^ 111) := ⟨81, by ring⟩
  have hdvdF : 2 ^ 157 ∣ 633318697598976 * 2 ^ 111 := ⟨9, by ring⟩
  have hdvdF9 : 2 ^ 157 ∣ 9 * (633318697598976 * 2 ^ 111) := ⟨81, by ring⟩
  obtain ⟨h1, h2, h3, h4, _⟩ := pair_contacts91
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [hB, iter_affine 141 _ _ v hdvdB]
  · rw [hD, iter_affine 160 _ _ v hdvdD, h1]
  · rw [hD9, iter_affine 160 _ _ v hdvdD9, h2]
  · rw [hF, iter_affine 157 _ _ v hdvdF, h3]
  · rw [hF9, iter_affine 157 _ _ v hdvdF9, h4]

/-! ## Comparison consumers under explicit shortcut invariance. -/

/-- The comparison statement at `x`. -/
def Q (P : ℕ → Prop) (x : ℕ) : Prop := P x ↔ P (9 * x - 1)

theorem P_iter (P : ℕ → Prop) (hP : ∀ x, P (T x) ↔ P x) (n x : ℕ) :
    P (T^[n] x) ↔ P x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (T x), hP x]

/-- Depth 91: the `D` and `F` comparisons already hold, and each is the
`B` upper-arm statement; adding those two edges cannot connect the
`B` lower arm.  This is the ordinary-component redundancy, stated
without any price, markedness or Source hypothesis. -/
theorem redundancy91 (P : ℕ → Prop) (hP : ∀ x, P (T x) ↔ P x) (v : ℕ) :
    Q P (D (r91 + 2 ^ 91 * v)) ∧ Q P (F (r91 + 2 ^ 91 * v)) ∧
      (P (D (r91 + 2 ^ 91 * v)) ↔ P (9 * B (r91 + 2 ^ 91 * v) - 1)) ∧
      (P (F (r91 + 2 ^ 91 * v)) ↔ P (9 * B (r91 + 2 ^ 91 * v) - 1)) := by
  obtain ⟨h1, h2, h3, h4⟩ := contacts91 v
  have hD : P (D (r91 + 2 ^ 91 * v)) ↔ P (9 * B (r91 + 2 ^ 91 * v) - 1) := by
    rw [← P_iter P hP 160 (D (r91 + 2 ^ 91 * v)), h1,
      P_iter P hP 141 (9 * B (r91 + 2 ^ 91 * v) - 1)]
  have hD9 : P (9 * D (r91 + 2 ^ 91 * v) - 1) ↔
      P (9 * B (r91 + 2 ^ 91 * v) - 1) := by
    rw [← P_iter P hP 160 (9 * D (r91 + 2 ^ 91 * v) - 1), h2,
      P_iter P hP 141 (9 * B (r91 + 2 ^ 91 * v) - 1)]
  have hF : P (F (r91 + 2 ^ 91 * v)) ↔ P (9 * B (r91 + 2 ^ 91 * v) - 1) := by
    rw [← P_iter P hP 157 (F (r91 + 2 ^ 91 * v)), h3,
      P_iter P hP 141 (9 * B (r91 + 2 ^ 91 * v) - 1)]
  have hF9 : P (9 * F (r91 + 2 ^ 91 * v) - 1) ↔
      P (9 * B (r91 + 2 ^ 91 * v) - 1) := by
    rw [← P_iter P hP 157 (9 * F (r91 + 2 ^ 91 * v) - 1), h4,
      P_iter P hP 141 (9 * B (r91 + 2 ^ 91 * v) - 1)]
  exact ⟨hD.trans hD9.symm, hF.trans hF9.symm, hD, hF⟩

/-- Depth 86: the `F` lower arm is the `B` upper arm, so a comparison at
`F` (explicit hypothesis `hQF`, e.g. from markedness/fee adapters not
proved here) transfers the `B` upper statement to `F`. -/
theorem upper_iff_F86 (P : ℕ → Prop) (hP : ∀ x, P (T x) ↔ P x) (v : ℕ) :
    P (9 * B (r86 + 2 ^ 86 * v) - 1) ↔ P (F (r86 + 2 ^ 86 * v)) := by
  rw [← P_iter P hP 136 (9 * B (r86 + 2 ^ 86 * v) - 1), contact86 v,
    P_iter P hP 152 (F (r86 + 2 ^ 86 * v))]

#print axioms iter_affine
#print axioms contact86
#print axioms centre_exits
#print axioms contacts91
#print axioms redundancy91
#print axioms upper_iff_F86

end CollatzConjecture.HardFRepairTwoSibling
