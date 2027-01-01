import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-! Row 18717 on the 64-stride source extension cylinder of findings n-b4c816e01e.
The signed numerator uses the fixed odd denominator 19683. The same clocks
are checked on the natural representative, then lifted by the affine cutoff
for full-horizon source liveness. -/

namespace CollatzConjecture.OriginalSparseRow18717Clocks

open Function FullHorizonOccupancy
open TriplingOneFamilySparseRequests

def cofactorBase : ℕ := 104925760117628847300762
def cofactorPeriod : ℕ := 6561 * 2^64
def sourceBase : ℕ := 11279039072366802815226780707611
def sourceStride : ℕ := 13010073116661817400509253812224

def cofactor (u : ℕ) : ℕ := cofactorBase + cofactorPeriod*u
def src (u : ℕ) : ℕ := sourceBase + sourceStride*u
def physical (u : ℕ) : ℕ := 196608*src u + 212362

theorem src_eq (u : ℕ) : src u = 113994523 + 107495424*cofactor u := by
  unfold src cofactor sourceBase sourceStride cofactorBase cofactorPeriod
  ring

theorem cofactor_iff (t : ℕ) :
    t % 6561 = 960 ∧ t % 2^64 = 679826368917708954 ↔
    ∃ u, t = cofactor u := by
  have h₁ : cofactorBase ≡ 960 [MOD 6561] := by decide
  have h₂ : cofactorBase ≡ 679826368917708954 [MOD 2^64] := by decide
  have hcrt := Nat.modEq_and_modEq_iff_modEq_mul
    (a := t) (b := cofactorBase) (m := 6561) (n := 2^64) (by decide)
  constructor
  · rintro ⟨h₃, h₄⟩
    have e : t ≡ cofactorBase [MOD cofactorPeriod] := hcrt.mp
      ⟨(show t ≡ 960 [MOD 6561] from h₃.trans (by decide)).trans h₁.symm,
       (show t ≡ 679826368917708954 [MOD 2^64] from h₄.trans (by decide)).trans h₂.symm⟩
    have hr : t % cofactorPeriod = cofactorBase :=
      Eq.trans (show t % cofactorPeriod = cofactorBase % cofactorPeriod from e)
        (by decide)
    refine ⟨t / cofactorPeriod, ?_⟩
    unfold cofactor
    calc
      t = t % cofactorPeriod + cofactorPeriod * (t / cofactorPeriod) :=
        (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hr]
  · rintro ⟨u, rfl⟩
    have eq : cofactor u ≡ cofactorBase [MOD cofactorPeriod] :=
      Nat.add_modulus_mul_modEq_iff.mpr .rfl
    -- Read off the two remainders directly from the CRT modulus.
    have e₁ := Nat.ModEq.of_dvd (show 6561 ∣ cofactorPeriod by decide) eq
    have e₂ := Nat.ModEq.of_dvd (show 2^64 ∣ cofactorPeriod by decide) eq
    exact ⟨Eq.trans (show (cofactor u) % 6561 = cofactorBase % 6561 from e₁) h₁,
      Eq.trans (show (cofactor u) % 2^64 = cofactorBase % 2^64 from e₂) h₂⟩

def delta (i : ℕ) : ℕ :=
  if i < 63 then 107495424*(i+1) else 902937600+1289945088*(i-63)

private def clock (i : ℕ) : ℕ :=
  ([16, 21, 18, 20, 16, 18, 48, 27, 16, 21, 20, 24, 16, 46, 20, 26, 16, 23, 18, 21, 16, 18, 24, 24, 16, 24, 21, 32, 16, 20, 27, 35, 16, 20, 18, 23, 16, 18, 23, 78, 16, 31, 24, 35, 16, 24, 21, 34, 16, 21, 18, 24, 16, 18, 21, 27, 16, 72, 37, 73, 16, 21, 24, 65, 34, 65, 32, 67] : List ℕ)[i]!

def signedStep (n : ℤ) : ℤ :=
  if n % 2 = 0 then n/2 else (3*n+19683)/2

def signedSlope : ℕ → ℤ → ℕ
  | 0, _ => 1
  | i+1, x => (if x % 2 = 0 then 1 else 3) * signedSlope i (signedStep x)

private def probeOK (i : ℕ) : Prop :=
  let j := clock i
  let signed : ℤ := 19683 * (delta i : ℤ) - 33551
  let base := sourceBase + delta i
  j ≤ 78 ∧ 0 < signedStep^[j] signed ∧ signedStep^[j] signed < signed ∧
  signedSlope j signed < 2^j ∧
  shortcutSlope j base = signedSlope j signed ∧
  max (2^(j-1)-1) (offset j base / (2^j - shortcutSlope j base)) < base

private instance (i : ℕ) : Decidable (probeOK i) := by
  unfold probeOK
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem probes_checked : ∀ i : Fin 68, probeOK i.val := by
  decide +kernel

theorem signed_probes (i : Fin 68) :
    ∃ j ≤ 78, let signed : ℤ := 19683 * (delta i.val : ℤ) - 33551
      0 < signedStep^[j] signed ∧ signedStep^[j] signed < signed ∧
        signedSlope j signed < 2^j := by
  have h := probes_checked i
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at h
  exact ⟨clock i.val, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem neighbor_not_live (u : ℕ) (i : Fin 68) : ¬ Live (src u + delta i.val) := by
  have cert := probes_checked i
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at cert
  let j := clock i.val
  let a := sourceBase + delta i.val
  have hj : j ≤ 78 := cert.1
  have hSlope : shortcutSlope j a < 2^j := lt_of_eq_of_lt cert.2.2.2.2.1 cert.2.2.2.1
  have dv : 2^j ∣ sourceStride :=
    (Nat.pow_dvd_pow 2 hj).trans (by decide)
  obtain ⟨q, hq⟩ := dv
  have hm : src u + delta i.val ≡ a [MOD 2^j] := by
    have he : src u + delta i.val = a + 2^j*(q*u) := by
      unfold src a
      rw [hq]
      ring
    rw [he]
    exact Nat.add_modulus_mul_modEq_iff.mpr .rfl
  intro live
  have ub := contracting_bound hm hSlope live
  have lb : a ≤ src u + delta i.val := by
    unfold a src
    omega
  exact (not_lt_of_ge ub) (cert.2.2.2.2.2.trans_le lb)

private theorem stride_factorization : sourceStride.factorization 2 = 78 := by
  rw [show sourceStride = 2^78 * 3^16 by decide,
    Nat.factorization_mul (by decide) (by decide),
    Nat.Prime.factorization_pow Nat.prime_two,
    Nat.Prime.factorization_pow (show Nat.Prime 3 by decide)]
  simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
private theorem source_prefixes : ∀ i : Fin 79, 2^i.val ≤ shortcutSlope i.val sourceBase := by
  decide +kernel

theorem cofinal_live (K : ℕ) : ∃ u, K < src u ∧ Live (src u) := by
  have hpre : ∀ i ≤ sourceStride.factorization 2, 2^i ≤ shortcutSlope i sourceBase := by
    rw [stride_factorization]
    exact fun i hi => source_prefixes ⟨i, by omega⟩
  obtain ⟨x, hx, hm, hl⟩ :=
    (progression_iff sourceBase sourceStride (by decide)).2 hpre (max K sourceBase)
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add (show sourceBase ≤ x by omega)).1 hm.symm
  have he : x = src u := hu
  exact ⟨u, he ▸ (lt_of_le_of_lt (le_max_left _ _) hx), he ▸ hl⟩

#print axioms cofactor_iff
#print axioms signed_probes
#print axioms neighbor_not_live
#print axioms cofinal_live

end CollatzConjecture.OriginalSparseRow18717Clocks
