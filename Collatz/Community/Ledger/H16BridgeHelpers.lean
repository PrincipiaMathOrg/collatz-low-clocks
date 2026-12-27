namespace CollatzConjecture.H16BridgeHelpers

/-- One label step for bit `b`: halve if `a + b * 3 ^ k` is even, else
triple-plus-one over two and raise the clock. -/
def step (b a k : Nat) : Nat × Nat :=
  if (a + b * 3 ^ k) % 2 = 0 then ((a + b * 3 ^ k) / 2, k)
  else ((3 * (a + b * 3 ^ k) + 1) / 2, k + 1)

/-- Distinct labels meet after one step iff they are in predecessor
relation `(x, k)`, `(3 * x + 1, k + 1)` with `x + b * 3 ^ k` odd. -/
theorem step_eq_iff_predecessor (b : Nat) (p q : Nat × Nat) (h : p ≠ q) :
    step b p.1 p.2 = step b q.1 q.2 ↔
      (q = (3 * p.1 + 1, p.2 + 1) ∧ (p.1 + b * 3 ^ p.2) % 2 = 1) ∨
      (p = (3 * q.1 + 1, q.2 + 1) ∧ (q.1 + b * 3 ^ q.2) % 2 = 1) := by
  obtain ⟨x, k⟩ := p
  obtain ⟨y, l⟩ := q
  dsimp only
  have hne : x ≠ y ∨ k ≠ l :=
    Decidable.byContradiction fun hc =>
      h (Prod.ext
        (Decidable.byContradiction fun hxy => hc (Or.inl hxy))
        (Decidable.byContradiction fun hkl => hc (Or.inr hkl)))
  have hx2 : (x + b * 3 ^ k) % 2 = 0 ∨ (x + b * 3 ^ k) % 2 = 1 := by omega
  have hy2 : (y + b * 3 ^ l) % 2 = 0 ∨ (y + b * 3 ^ l) % 2 = 1 := by omega
  constructor
  · intro heq
    rcases hx2 with hx | hx <;> rcases hy2 with hy | hy
    · have e1 : step b x k = ((x + b * 3 ^ k) / 2, k) := by
        unfold step
        rw [if_pos hx]
      have e2 : step b y l = ((y + b * 3 ^ l) / 2, l) := by
        unfold step
        rw [if_pos hy]
      rw [e1, e2, Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      subst h2
      exfalso
      have hxy : x = y := by omega
      rcases hne with hxy' | hkl
      · exact hxy' hxy
      · exact hkl rfl
    · have e1 : step b x k = ((x + b * 3 ^ k) / 2, k) := by
        unfold step
        rw [if_pos hx]
      have e2 : step b y l = ((3 * (y + b * 3 ^ l) + 1) / 2, l + 1) := by
        unfold step
        rw [if_neg (by omega : ¬ (y + b * 3 ^ l) % 2 = 0)]
      rw [e1, e2, Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have hl : k = l + 1 := by omega
      subst hl
      have hpow : b * 3 ^ (l + 1) = 3 * (b * 3 ^ l) := by
        show b * (3 ^ l * 3) = 3 * (b * 3 ^ l)
        rw [← Nat.mul_assoc, Nat.mul_comm (b * 3 ^ l) 3]
      rw [hpow] at h1
      right
      refine ⟨?_, hy⟩
      rw [Prod.mk.injEq]
      exact ⟨by omega, rfl⟩
    · have e1 : step b x k = ((3 * (x + b * 3 ^ k) + 1) / 2, k + 1) := by
        unfold step
        rw [if_neg (by omega : ¬ (x + b * 3 ^ k) % 2 = 0)]
      have e2 : step b y l = ((y + b * 3 ^ l) / 2, l) := by
        unfold step
        rw [if_pos hy]
      rw [e1, e2, Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have hl : l = k + 1 := by omega
      subst hl
      have hpow : b * 3 ^ (k + 1) = 3 * (b * 3 ^ k) := by
        show b * (3 ^ k * 3) = 3 * (b * 3 ^ k)
        rw [← Nat.mul_assoc, Nat.mul_comm (b * 3 ^ k) 3]
      rw [hpow] at h1
      left
      refine ⟨?_, hx⟩
      rw [Prod.mk.injEq]
      exact ⟨by omega, rfl⟩
    · have e1 : step b x k = ((3 * (x + b * 3 ^ k) + 1) / 2, k + 1) := by
        unfold step
        rw [if_neg (by omega : ¬ (x + b * 3 ^ k) % 2 = 0)]
      have e2 : step b y l = ((3 * (y + b * 3 ^ l) + 1) / 2, l + 1) := by
        unfold step
        rw [if_neg (by omega : ¬ (y + b * 3 ^ l) % 2 = 0)]
      rw [e1, e2, Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have hkl : k = l := by omega
      subst hkl
      exfalso
      have hxy : x = y := by omega
      rcases hne with hxy' | hkl'
      · exact hxy' hxy
      · exact hkl' rfl
  · intro hdis
    rcases hdis with ⟨hq, hodd⟩ | ⟨hp, hodd⟩
    · rw [Prod.mk.injEq] at hq
      obtain ⟨hy, hl⟩ := hq
      subst hy
      subst hl
      have hpow : b * 3 ^ (k + 1) = 3 * (b * 3 ^ k) := by
        show b * (3 ^ k * 3) = 3 * (b * 3 ^ k)
        rw [← Nat.mul_assoc, Nat.mul_comm (b * 3 ^ k) 3]
      have hev : ((3 * x + 1) + b * 3 ^ (k + 1)) % 2 = 0 := by omega
      have hyeq : (3 * x + 1) + b * 3 ^ (k + 1) = 3 * (x + b * 3 ^ k) + 1 := by
        rw [hpow]
        omega
      have e1 : step b x k = ((3 * (x + b * 3 ^ k) + 1) / 2, k + 1) := by
        unfold step
        rw [if_neg (by omega : ¬ (x + b * 3 ^ k) % 2 = 0)]
      have e2 : step b (3 * x + 1) (k + 1) =
          (((3 * x + 1) + b * 3 ^ (k + 1)) / 2, k + 1) := by
        unfold step
        rw [if_pos hev]
      rw [e1, e2, hyeq]
    · rw [Prod.mk.injEq] at hp
      obtain ⟨hx', hl⟩ := hp
      subst hx'
      subst hl
      have hpow : b * 3 ^ (l + 1) = 3 * (b * 3 ^ l) := by
        show b * (3 ^ l * 3) = 3 * (b * 3 ^ l)
        rw [← Nat.mul_assoc, Nat.mul_comm (b * 3 ^ l) 3]
      have hev : ((3 * y + 1) + b * 3 ^ (l + 1)) % 2 = 0 := by omega
      have hyeq : (3 * y + 1) + b * 3 ^ (l + 1) = 3 * (y + b * 3 ^ l) + 1 := by
        rw [hpow]
        omega
      have e1 : step b (3 * y + 1) (l + 1) =
          (((3 * y + 1) + b * 3 ^ (l + 1)) / 2, l + 1) := by
        unfold step
        rw [if_pos hev]
      have e2 : step b y l = ((3 * (y + b * 3 ^ l) + 1) / 2, l + 1) := by
        unfold step
        rw [if_neg (by omega : ¬ (y + b * 3 ^ l) % 2 = 0)]
      rw [e1, e2, hyeq]

/-- Buyer intercept at H16 `r = 1`. -/
def B0 : Nat := 8137528838233426

/-- Buyer slope at H16 `r = 1`. -/
def B1 : Nat := 77998046721343488

/-- A bridge-helper certificate at the buyer `(B0, B1)`: receipt
congruence, `2098` residue, Raised avoidance for every translate, and
ordinary price. -/
structure HelperCert (a s c sg : Nat) : Prop where
  receipt : a % sg = c % sg
  slope_dvd : s % sg = 0
  residue : a % 2304 = 2098
  raised : ∀ t : Nat, (a + s * t) % 2304 ≠ 1522 ∧ (a + s * t) % 4608 ≠ 370 ∧
    (a + s * t) % 9216 ≠ 2674 ∧ (a + s * t) % 9437184 ≠ 6010930
  price_intercept : a < 2 ^ 30 * B0
  price_slope : s ≤ 2 ^ 30 * B1

theorem raised_of (a s : Nat)
    (h2304 : s % 2304 = 0) (h4608 : s % 4608 = 0) (h9216 : s % 9216 = 0)
    (h9437184 : s % 9437184 = 0)
    (ha2304 : a % 2304 ≠ 1522) (ha4608 : a % 4608 ≠ 370)
    (ha9216 : a % 9216 ≠ 2674) (ha9437184 : a % 9437184 ≠ 6010930) :
    ∀ t : Nat, (a + s * t) % 2304 ≠ 1522 ∧ (a + s * t) % 4608 ≠ 370 ∧
      (a + s * t) % 9216 ≠ 2674 ∧ (a + s * t) % 9437184 ≠ 6010930 := by
  intro t
  have e1 : (s * t) % 2304 = 0 := by
    rw [Nat.mul_mod, h2304]
    simp
  have e2 : (s * t) % 4608 = 0 := by
    rw [Nat.mul_mod, h4608]
    simp
  have e3 : (s * t) % 9216 = 0 := by
    rw [Nat.mul_mod, h9216]
    simp
  have e4 : (s * t) % 9437184 = 0 := by
    rw [Nat.mul_mod, h9437184]
    simp
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem cert196008 : HelperCert 6305290803519991699622194 (2 ^ 27 * 3 ^ 37)
    1360415026 603979776 where
  receipt := by decide
  slope_dvd := by decide
  residue := by decide
  raised := raised_of _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  price_intercept := by decide
  price_slope := by decide

theorem cert326334 : HelperCert 4981958165744191060461874 (2 ^ 33 * 3 ^ 33)
    1662404914 603979776 where
  receipt := by decide
  slope_dvd := by decide
  residue := by decide
  raised := raised_of _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  price_intercept := by decide
  price_slope := by decide

theorem cert243424 : HelperCert 3232500042653905058154802 (2 ^ 72 * 3 ^ 8)
    831932722 339738624 where
  receipt := by decide
  slope_dvd := by decide
  residue := by decide
  raised := raised_of _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  price_intercept := by decide
  price_slope := by decide

theorem cert288139 : HelperCert 8407054404693322475595058 (2 ^ 29 * 3 ^ 36)
    1620665650 603979776 where
  receipt := by decide
  slope_dvd := by decide
  residue := by decide
  raised := raised_of _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  price_intercept := by decide
  price_slope := by decide

theorem cert112905 : HelperCert 1555105978272230367109426 (2 ^ 44 * 3 ^ 25)
    208378077490 82556485632 where
  receipt := by decide
  slope_dvd := by decide
  residue := by decide
  raised := raised_of _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  price_intercept := by decide
  price_slope := by decide

theorem cert114253 : HelperCert 2912535019205786732364082 (2 ^ 56 * 3 ^ 18)
    390268223794 154618822656 where
  receipt := by decide
  slope_dvd := by decide
  residue := by decide
  raised := raised_of _ _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  price_intercept := by decide
  price_slope := by decide

/-- Run a list of bits through the label step, first bit first. -/
def runBits : List Nat → Nat × Nat → Nat × Nat
  | [], p => p
  | b :: bs, p => runBits bs (step b p.1 p.2)

/-- First 43 bits of the depth-98 tail prefix. -/
def tail43 : List Nat :=
  [1, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 1, 1, 1, 0,
   1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1]

set_option maxRecDepth 8192 in
theorem depth43_arm0 :
    runBits tail43 (8322025462770133984186, 48) =
      (7491469320138460987770307327205266, 71) := by
  decide

set_option maxRecDepth 8192 in
theorem depth43_arm1 :
    runBits tail43 (6066756562359427674471275, 54) =
      (832385480015384554196700814133918, 69) := by
  decide

/-- Catalogue link, kept explicit: from a helper certificate to the
catalogue `Supported` predicate. This link is an hypothesis, not proved
here. -/
structure CatalogueLink (Supported : Nat → Nat → Prop) : Prop where
  supported_of_cert : ∀ a s c sg : Nat, HelperCert a s c sg → Supported a s

theorem supported_of_cert {Supported : Nat → Nat → Prop}
    (link : CatalogueLink Supported) {a s c sg : Nat}
    (h : HelperCert a s c sg) : Supported a s :=
  link.supported_of_cert a s c sg h

end CollatzConjecture.H16BridgeHelpers
