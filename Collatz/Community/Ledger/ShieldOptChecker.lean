import Collatz.Community.Ledger.EPeakDcThresholdsExt316

/- Abstract Shield opt witness checker (legacy/wide/direct routes).
Catalogue tables and Shield constructors are explicit parameters/hypotheses;
no landed Shield definition is invented or claimed. Soundness: check = true
implies the explicit hypothesis package (catalogue membership, congruences,
thresholds, affordability 0 < D < 2^35, contact identity), and, given
route constructors as hypotheses, the packaged conclusion.
Serves Row314 ray15.0 L6 cert layer toward noDivergentOrbit; the cert
assembly, catalogue instantiation and Remaining callback are NOT established.
Collatz not proved. -/

namespace CollatzConjecture.ShieldOptChecker

/-- Witness seed route. -/
inductive Route
  | legacy
  | wide
  | direct
deriving DecidableEq, Repr

/-- Edge source kind. -/
inductive EdgeSrc
  | ticket
  | sixImages
  | edgeCheapSix
  | directAlone
deriving DecidableEq, Repr

/-- A catalogue entry: (helper index, opt residue r, exponent e with m = 3^e). -/
abbrev Entry := ℕ × ℕ × ℕ

/-- Opt witness data. Helper subclass D(k) = D0 + Ds * k; opt (r, m = 3^e);
seed is the witness seed; contactL/contactR are the two sides of the
contact identity, supplied as parameters. -/
structure Witness where
  D0 : ℕ
  Ds : ℕ
  k : ℕ
  r : ℕ
  e : ℕ
  seed : ℕ
  route : Route
  edge : EdgeSrc
  contactL : ℕ
  contactR : ℕ
deriving DecidableEq, Repr

/-- The helper value D(k) = D0 + Ds * k. -/
def Dval (w : Witness) : ℕ := w.D0 + w.Ds * w.k

/-- The opt modulus m = 3^e. -/
def mval (w : Witness) : ℕ := 3 ^ w.e

/-- Route/edge compatibility: direct route needs direct-alone edge;
legacy/wide routes need a genuine edge source. -/
def routeEdgeOk (w : Witness) : Bool :=
  match w.route, w.edge with
  | .direct, .directAlone => true
  | .direct, _ => false
  | _, .directAlone => false
  | _, _ => true

/-- The checker. Catalogue is an explicit parameter table. -/
def check (catalogue : List Entry) (w : Witness) : Bool :=
  decide ((w.k, w.r, w.e) ∈ catalogue) &&
  decide (0 < Dval w) &&
  decide (Dval w < 2 ^ 35) &&
  decide (w.r % mval w = w.seed % mval w) &&
  decide (w.r < mval w) &&
  decide (w.contactL = w.contactR) &&
  routeEdgeOk w

/-- The explicit Shield-hypothesis package the checker certifies. -/
structure Package (catalogue : List Entry) (w : Witness) : Prop where
  mem : (w.k, w.r, w.e) ∈ catalogue
  pos : 0 < Dval w
  afford : Dval w < 2 ^ 35
  congr : w.r % mval w = w.seed % mval w
  rlt : w.r < mval w
  contact : w.contactL = w.contactR
  routeEdge : routeEdgeOk w = true

/-- Soundness: a passing check yields the full hypothesis package. -/
theorem package_of_check {catalogue : List Entry} {w : Witness}
    (h : check catalogue w = true) : Package catalogue w := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hmem, hpos⟩, haff⟩, hcong⟩, hrlt⟩, hcontact⟩, hroute⟩ := h
  exact ⟨hmem, hpos, haff, hcong, hrlt, hcontact, hroute⟩

/-- Route case analysis from the compatibility check. -/
theorem route_cases {w : Witness} (h : routeEdgeOk w = true) :
    (w.route = .direct ∧ w.edge = .directAlone) ∨
    (w.route = .legacy ∧ w.edge ≠ .directAlone) ∨
    (w.route = .wide ∧ w.edge ≠ .directAlone) := by
  match hr : w.route, he : w.edge with
  | .direct, .directAlone => exact Or.inl ⟨rfl, rfl⟩
  | .legacy, .ticket => exact Or.inr (Or.inl ⟨rfl, by simp⟩)
  | .legacy, .sixImages => exact Or.inr (Or.inl ⟨rfl, by simp⟩)
  | .legacy, .edgeCheapSix => exact Or.inr (Or.inl ⟨rfl, by simp⟩)
  | .wide, .ticket => exact Or.inr (Or.inr ⟨rfl, by simp⟩)
  | .wide, .sixImages => exact Or.inr (Or.inr ⟨rfl, by simp⟩)
  | .wide, .edgeCheapSix => exact Or.inr (Or.inr ⟨rfl, by simp⟩)
  | .direct, .ticket => simp [routeEdgeOk, hr, he] at h
  | .direct, .sixImages => simp [routeEdgeOk, hr, he] at h
  | .direct, .edgeCheapSix => simp [routeEdgeOk, hr, he] at h
  | .legacy, .directAlone => simp [routeEdgeOk, hr, he] at h
  | .wide, .directAlone => simp [routeEdgeOk, hr, he] at h

/-- Packaged conclusion given route constructors as explicit hypotheses:
each constructor turns the certified package for its route into the
conclusion `ShieldHyp` (the caller's Shield hypothesis type, parameterised). -/
theorem shieldHyp_of_check {catalogue : List Entry} {w : Witness}
    {ShieldHyp : Witness → Prop}
    (hLegacy : ∀ w, w.route = .legacy → Package catalogue w → ShieldHyp w)
    (hWide : ∀ w, w.route = .wide → Package catalogue w → ShieldHyp w)
    (hDirect : ∀ w, w.route = .direct → Package catalogue w → ShieldHyp w)
    (h : check catalogue w = true) : ShieldHyp w := by
  have hp := package_of_check h
  match hr : w.route with
  | .legacy => exact hLegacy w hr hp
  | .wide => exact hWide w hr hp
  | .direct => exact hDirect w hr hp

/-- Affordability corollary in coefficient form: D0 + Ds * k < 2^35. -/
theorem afford_coeff {catalogue : List Entry} {w : Witness}
    (h : check catalogue w = true) : w.D0 + w.Ds * w.k < 2 ^ 35 :=
  (package_of_check h).afford

/-- Congruence corollary: seed and opt residue agree mod 3^e. -/
theorem congr_mod {catalogue : List Entry} {w : Witness}
    (h : check catalogue w = true) : w.seed % 3 ^ w.e = w.r % 3 ^ w.e :=
  (package_of_check h).congr.symm

end CollatzConjecture.ShieldOptChecker
