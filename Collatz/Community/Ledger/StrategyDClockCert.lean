import Collatz.Ledger.TriplingClockFiftyNineReturn
import Collatz.Ledger.TriplingFiniteUpperComplement

/-!
# Strategy D: one certificate engine for the tripling clocks

A `SplitCert` is a residue-split tree over the parameter `j` of three affine progressions
(budget `b`, target `t`, start `s`).  Each leaf carries a chain in the grammar of
`earlySignedCheck` (exact mergers and priced helper comparisons).  `splitCheck_sound` turns a
checked tree into `P (s.value j) ↔ P (t.value j)` for every `j`.

Two front ends:
* `ProfileCert.sound`: one profile `(d, D, g)` of the tripling split, i.e. every admissible base
  `b = 2^d u` with `3^D u = 1 + 2^g v`, `v` odd.  The base progression is `b mod 9*2^(d+g+1)`.
* `DeepCert.sound`: the uniform deep return of one clock (all `d ≥ 24` and the direct phase-26
  replay), from the scaled rational landing `(A + 3^E v)/3^k` to the cofactor `v`.

Certificates are produced by a search program (generator) and checked here by `decide`; the generated
per-clock files import this module.
-/

namespace CollatzConjecture
namespace StrategyD

open Function

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Restriction of an affine progression to the parameters `r + q * i`. -/
def affRestrict (a : EarlySignedAffine) (r q : ℕ) : EarlySignedAffine :=
  ⟨a.seed + a.stride * r, a.stride * q⟩

theorem affRestrict_value (a : EarlySignedAffine) (r q i : ℕ) :
    (affRestrict a r q).value i = a.value (r + q * i) := by
  simp only [affRestrict, EarlySignedAffine.value]
  ring

theorem affRestrict_mod (a : EarlySignedAffine) (q j : ℕ) :
    a.value j = (affRestrict a (j % q) q).value (j / q) := by
  rw [affRestrict_value, Nat.mod_add_div]

/-- A residue-split tree whose leaves carry `earlySignedCheck` chains. -/
inductive SplitCert where
  | leaf (path : List EarlySignedStep) (finish : ℕ × ℕ)
  | two (c0 c1 : SplitCert)
  | three (c0 c1 c2 : SplitCert)

/-- The checker: a leaf runs `earlySignedCheck`; a split restricts all three progressions. -/
def splitCheck : EarlySignedAffine → EarlySignedAffine → EarlySignedAffine → SplitCert → Bool
  | b, t, s, .leaf path fin => earlySignedCheck b t 0 fin s path
  | b, t, s, .two c0 c1 =>
      splitCheck (affRestrict b 0 2) (affRestrict t 0 2) (affRestrict s 0 2) c0 &&
        splitCheck (affRestrict b 1 2) (affRestrict t 1 2) (affRestrict s 1 2) c1
  | b, t, s, .three c0 c1 c2 =>
      splitCheck (affRestrict b 0 3) (affRestrict t 0 3) (affRestrict s 0 3) c0 &&
        (splitCheck (affRestrict b 1 3) (affRestrict t 1 3) (affRestrict s 1 3) c1 &&
          splitCheck (affRestrict b 2 3) (affRestrict t 2 3) (affRestrict s 2 3) c2)

theorem splitCheck_leaf_of {b t s : EarlySignedAffine} {path : List EarlySignedStep} {fin : ℕ × ℕ}
    (h : earlySignedCheck b t 0 fin s path = true) : splitCheck b t s (.leaf path fin) = true := by
  simp only [splitCheck]
  exact h

theorem splitCheck_two_of {b t s : EarlySignedAffine} {c0 c1 : SplitCert}
    (h0 : splitCheck (affRestrict b 0 2) (affRestrict t 0 2) (affRestrict s 0 2) c0 = true)
    (h1 : splitCheck (affRestrict b 1 2) (affRestrict t 1 2) (affRestrict s 1 2) c1 = true) :
    splitCheck b t s (.two c0 c1) = true := by
  simp only [splitCheck, h0, h1, Bool.and_self]

theorem splitCheck_three_of {b t s : EarlySignedAffine} {c0 c1 c2 : SplitCert}
    (h0 : splitCheck (affRestrict b 0 3) (affRestrict t 0 3) (affRestrict s 0 3) c0 = true)
    (h1 : splitCheck (affRestrict b 1 3) (affRestrict t 1 3) (affRestrict s 1 3) c1 = true)
    (h2 : splitCheck (affRestrict b 2 3) (affRestrict t 2 3) (affRestrict s 2 3) c2 = true) :
    splitCheck b t s (.three c0 c1 c2) = true := by
  simp only [splitCheck, h0, h1, h2, Bool.and_self]

/-- **The certificate engine.** A checked split tree compares start and target on the whole
progression, at any rank bound that funds the budget progression. -/
theorem splitCheck_sound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W) :
    ∀ (c : SplitCert) {b t s : EarlySignedAffine}, splitCheck b t s c = true →
      ∀ (j : ℕ) {bound : ℕ}, b.value j ≤ bound → TriplingAgreementBelowWith W P bound →
        (P (s.value j) ↔ P (t.value j)) := by
  intro c
  induction c with
  | leaf path fin =>
      intro b t s h j bound hb hbelow
      simp only [splitCheck] at h
      exact earlySignedCheck_sound hp hW h j hb hbelow
  | two c0 c1 ih0 ih1 =>
      intro b t s h j bound hb hbelow
      simp only [splitCheck, Bool.and_eq_true] at h
      obtain ⟨h0, h1⟩ := h
      rw [affRestrict_mod s 2 j, affRestrict_mod t 2 j]
      rw [affRestrict_mod b 2 j] at hb
      rcases Nat.mod_two_eq_zero_or_one j with hr | hr <;> rw [hr] at hb ⊢
      · exact ih0 h0 _ hb hbelow
      · exact ih1 h1 _ hb hbelow
  | three c0 c1 c2 ih0 ih1 ih2 =>
      intro b t s h j bound hb hbelow
      simp only [splitCheck, Bool.and_eq_true] at h
      obtain ⟨h0, h1, h2⟩ := h
      rw [affRestrict_mod s 3 j, affRestrict_mod t 3 j]
      rw [affRestrict_mod b 3 j] at hb
      rcases (by omega : j % 3 = 0 ∨ j % 3 = 1 ∨ j % 3 = 2) with hr | hr | hr <;> rw [hr] at hb ⊢
      · exact ih0 h0 _ hb hbelow
      · exact ih1 h1 _ hb hbelow
      · exact ih2 h2 _ hb hbelow

/-! ## Profile front end -/

/-- One profile `(d, D, g)`: the cofactor residue `r`, the normalized lower seed `u0`
(`3^D u0 = 1 + 2^g r`), the admissible class `i0` of the quotient modulo nine, and a tree. -/
structure ProfileCert where
  d : ℕ
  D : ℕ
  g : ℕ
  r : ℕ
  u0 : ℕ
  i0 : ℕ
  cert : SplitCert

def ProfileCert.seed (p : ProfileCert) : ℕ := 2 ^ p.d * (p.u0 + 2 ^ (p.g + 1) * p.i0)

def ProfileCert.stride (p : ProfileCert) : ℕ := 9 * 2 ^ (p.d + p.g + 1)

def ProfileCert.base (p : ProfileCert) : EarlySignedAffine := ⟨p.seed, p.stride⟩

def ProfileCert.upper (p : ProfileCert) : EarlySignedAffine := ⟨9 * p.seed - 1, 9 * p.stride⟩

/-- The arithmetic data of a profile (decidable, checked separately from the tree). -/
def ProfileCert.Shape (p : ProfileCert) : Prop :=
  p.r % 2 = 1 ∧ p.r < 2 * 3 ^ p.D ∧ 3 ^ p.D * p.u0 = 1 + 2 ^ p.g * p.r ∧
    (∀ i, i < 9 → (2 ^ p.d * (p.u0 + 2 ^ (p.g + 1) * i)) % 9 = 1 → i = p.i0) ∧ 0 < p.seed

instance (p : ProfileCert) : Decidable p.Shape := by
  unfold ProfileCert.Shape
  infer_instance

/-- Every admissible base of the profile lies on the certified progression. -/
theorem ProfileCert.base_value (p : ProfileCert) (hs : p.Shape) {b u v : ℕ}
    (hb : b = 2 ^ p.d * u) (hshape : 3 ^ p.D * u = 1 + 2 ^ p.g * v) (hv : Odd v) (h9 : b % 9 = 1) :
    ∃ j, p.base.value j = b := by
  obtain ⟨hr2, hrlt, hu0, hi0, -⟩ := hs
  have hseed : (1 + 2 ^ p.g * p.r) % 3 ^ p.D = 0 := by
    rw [← hu0]
    exact Nat.mul_mod_right _ _
  have hres : v % (2 * 3 ^ p.D) = p.r % (2 * 3 ^ p.D) :=
    triplingUpperCofactorResidue (m := p.D) le_rfl hseed hshape hv (Nat.odd_iff.mpr hr2)
  rw [Nat.mod_eq_of_lt hrlt] at hres
  have hvq : v = p.r + 2 * 3 ^ p.D * (v / (2 * 3 ^ p.D)) := by
    have := Nat.mod_add_div v (2 * 3 ^ p.D)
    rw [hres] at this
    exact this.symm
  generalize v / (2 * 3 ^ p.D) = q at hvq
  have hu : u = p.u0 + 2 ^ (p.g + 1) * q := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 ^ p.D by positivity)
    calc 3 ^ p.D * u = 1 + 2 ^ p.g * v := hshape
      _ = (1 + 2 ^ p.g * p.r) + 2 ^ p.g * (2 * 3 ^ p.D * q) := by rw [hvq]; ring
      _ = 3 ^ p.D * p.u0 + 2 ^ p.g * (2 * 3 ^ p.D * q) := by rw [hu0]
      _ = 3 ^ p.D * (p.u0 + 2 ^ (p.g + 1) * q) := by ring
  have hbq : b = 2 ^ p.d * (p.u0 + 2 ^ (p.g + 1) * (q % 9)) +
      9 * (2 ^ p.d * 2 ^ (p.g + 1) * (q / 9)) := by
    have h := Nat.mod_add_div q 9
    rw [hb, hu]
    conv_lhs => rw [← h]
    ring
  have hmod := h9
  rw [hbq, Nat.add_mul_mod_self_left] at hmod
  have hqi : q % 9 = p.i0 := hi0 _ (Nat.mod_lt _ (by decide)) hmod
  refine ⟨q / 9, ?_⟩
  simp only [ProfileCert.base, EarlySignedAffine.value, ProfileCert.seed, ProfileCert.stride]
  rw [hbq, hqi, show p.d + p.g + 1 = p.d + (p.g + 1) by omega, pow_add]
  ring

/-- **Profile soundness.** A checked profile certificate proves the tripling agreement for every
admissible base of the profile. -/
theorem ProfileCert.sound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (p : ProfileCert) (hs : p.Shape) (hc : splitCheck p.base p.upper p.base p.cert = true)
    {b u v : ℕ} (hb : b = 2 ^ p.d * u) (hshape : 3 ^ p.D * u = 1 + 2 ^ p.g * v) (hv : Odd v)
    (h9 : b % 9 = 1) (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨j, hj⟩ := p.base_value hs hb hshape hv h9
  have hpos : 0 < p.seed := hs.2.2.2.2
  have h := splitCheck_sound hp hW p.cert hc j (le_of_eq hj) hbelow
  have hup : p.upper.value j = 9 * b - 1 := by
    rw [← hj]
    simp only [ProfileCert.upper, ProfileCert.base, EarlySignedAffine.value]
    rw [mul_assoc, mul_add]
    omega
  rw [hj, hup] at h
  exact h

/-- **Clock soundness.** A list of checked profile certificates covers every base whose profile
appears in the list. -/
theorem clockCertificate_sound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (certs : List ProfileCert)
    (hvalid : ∀ p ∈ certs, p.Shape ∧ splitCheck p.base p.upper p.base p.cert = true)
    {b d D g u v : ℕ} (hcov : ∃ p ∈ certs, p.d = d ∧ p.D = D ∧ p.g = g)
    (hb : b = 2 ^ d * u) (hshape : 3 ^ D * u = 1 + 2 ^ g * v) (hv : Odd v) (h9 : b % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P b) : P b ↔ P (9 * b - 1) := by
  obtain ⟨p, hmem, rfl, rfl, rfl⟩ := hcov
  obtain ⟨hs, hc⟩ := hvalid p hmem
  exact p.sound hp hW hs hc hb hshape hv h9 hbelow

/-! ## Deep front end -/

/-- The deep return of one clock: the scaled landing `(A + 3^E v)/3^k` (checked by the three
rational replays), the cofactor class `v ≡ r mod 2*3^m`, a budget progression dominated by
`2^cu v / 2^cd`, and a split tree from the landing to `v`. -/
structure DeepCert where
  g : ℕ
  k : ℕ
  E : ℕ
  A : ℕ
  m : ℕ
  r : ℕ
  cu : ℕ
  cd : ℕ
  budget : EarlySignedAffine
  cert : SplitCert

def DeepCert.landing (c : DeepCert) : EarlySignedAffine :=
  ⟨(c.A + 3 ^ c.E * c.r) / 3 ^ c.k, 3 ^ c.E * (2 * 3 ^ c.m) / 3 ^ c.k⟩

def DeepCert.target (c : DeepCert) : EarlySignedAffine := ⟨c.r, 2 * 3 ^ c.m⟩

def DeepCert.Shape (c : DeepCert) : Prop :=
  c.k ≤ 24 ∧ 2 ≤ c.g ∧ c.r % 2 = 1 ∧ c.r < 2 * 3 ^ c.m ∧ (1 + 2 ^ c.g * c.r) % 3 ^ c.m = 0 ∧
    (c.A + 3 ^ c.E * c.r) % 3 ^ c.k = 0 ∧ (3 ^ c.E * (2 * 3 ^ c.m)) % 3 ^ c.k = 0 ∧
    2 ^ c.cd * c.budget.seed ≤ 2 ^ c.cu * c.r ∧ 2 ^ c.cd * c.budget.stride ≤ 2 ^ c.cu * (2 * 3 ^ c.m)

instance (c : DeepCert) : Decidable c.Shape := by
  unfold DeepCert.Shape
  infer_instance

/-- **Deep soundness.** A checked deep certificate proves the clock's deep return in the
statement shape of the per-clock `Return` modules. -/
theorem DeepCert.sound {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hW : TriplingRaisedWeightCompatible W)
    (c : DeepCert) (hs : c.Shape)
    (htwo : TriplingScaledClockReplay 24 c.g c.k c.E c.A (1 - 3 ^ 24))
    (hthree : TriplingScaledClockReplay 25 c.g c.k c.E c.A (1 - 3 ^ 25))
    (hshallow : TriplingScaledClockReplay 26 c.g c.k c.E c.A 1)
    (hc : splitCheck c.budget c.target c.landing c.cert = true)
    {d D u v : ℕ} (hguard : 24 ≤ d ∨ (d = 23 ∧ D = 26)) (hmD : c.m ≤ D)
    (hphase : D = d + 2 ∨ D = d + 3) (hshape : 3 ^ D * u = 1 + 2 ^ c.g * v) (hv : Odd v)
    (hraw : 2 ^ c.cu * v ≤ 2 ^ c.cd * (2 ^ d * u)) (hadm : (2 ^ d * u) % 9 = 1)
    (hbelow : TriplingAgreementBelowWith W P (2 ^ d * u)) :
    P (2 ^ d * u) ↔ P (9 * (2 ^ d * u) - 1) := by
  obtain ⟨hk, hg, hr2, hrlt, hseed, hA, hS, hb0, hb1⟩ := hs
  have hres : v % (2 * 3 ^ c.m) = c.r % (2 * 3 ^ c.m) :=
    triplingUpperCofactorResidue (m := c.m) hmD hseed hshape hv (Nat.odd_iff.mpr hr2)
  rw [Nat.mod_eq_of_lt hrlt] at hres
  have hvq : v = c.r + 2 * 3 ^ c.m * (v / (2 * 3 ^ c.m)) := by
    have := Nat.mod_add_div v (2 * 3 ^ c.m)
    rw [hres] at this
    exact this.symm
  generalize v / (2 * 3 ^ c.m) = q at hvq
  have htarget : c.target.value q = v := by
    simp only [DeepCert.target, EarlySignedAffine.value]
    exact hvq.symm
  have hland : c.landing.value q = (c.A + 3 ^ c.E * v) / 3 ^ c.k := by
    simp only [DeepCert.landing, EarlySignedAffine.value]
    obtain ⟨x, hx⟩ := Nat.dvd_of_mod_eq_zero hA
    obtain ⟨y, hy⟩ := Nat.dvd_of_mod_eq_zero hS
    have hkpos : 0 < 3 ^ c.k := by positivity
    have hsum : c.A + 3 ^ c.E * v = 3 ^ c.k * (x + y * q) := by
      have e : c.A + 3 ^ c.E * (c.r + 2 * 3 ^ c.m * q) =
          (c.A + 3 ^ c.E * c.r) + 3 ^ c.E * (2 * 3 ^ c.m) * q := by ring
      rw [hvq, e, hx, hy]
      ring
    rw [hsum, hx, hy]
    simp only [Nat.mul_div_cancel_left _ hkpos]
  have hbud : c.budget.value q ≤ 2 ^ d * u := by
    have h1 : 2 ^ c.cd * c.budget.value q ≤ 2 ^ c.cu * v := by
      simp only [EarlySignedAffine.value]
      have e1 : 2 ^ c.cd * (c.budget.seed + c.budget.stride * q) =
          2 ^ c.cd * c.budget.seed + 2 ^ c.cd * c.budget.stride * q := by ring
      have e2 : 2 ^ c.cu * (c.r + 2 * 3 ^ c.m * q) =
          2 ^ c.cu * c.r + 2 ^ c.cu * (2 * 3 ^ c.m) * q := by ring
      rw [hvq, e1, e2]
      exact Nat.add_le_add hb0 (Nat.mul_le_mul_right q hb1)
    exact Nat.le_of_mul_le_mul_left (h1.trans hraw) (by positivity)
  have hconnect := splitCheck_sound hp hW c.cert hc q hbud hbelow
  rw [hland, htarget] at hconnect
  exact triplingAgreement_of_scaledClockReturn hp hW hguard hphase hg hk hshape htwo hthree hshallow
    hconnect hadm hbelow

#print axioms splitCheck_sound
#print axioms ProfileCert.sound
#print axioms clockCertificate_sound
#print axioms DeepCert.sound

end StrategyD
end CollatzConjecture
