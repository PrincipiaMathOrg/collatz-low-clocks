import Mathlib

/-!
# Wide-seed / edge-cheapsix route constructors: abstract core

Part `lean-0f8e20c590ff`.  Abstract version of the route
constructor lemmas for the Row314 ray15.0 L6 cert assembly:
a wide seed together with a ticket source, and a legacy seed
together with an edge-cheapsix source, each package opt witness
data (catalogue membership, form equalities, congruences, price
bound) into a single `ShieldHypotheses` bundle of the shape the
cert assembly consumes, parametrised by a subclass predicate.

The landed names (`Row314WideSix.Needed`, `Row314CarrySix.Edge`,
CheapSix images, ...) are not imported here; per the part goal's
fallback, the constructor inputs are explicit hypotheses.  The
cert assembly itself, the catalogue instantiation for the
wide/ticket3176 and edge-cheapsix7 opts, and the Remaining
callback toward `noDivergentOrbit` remain open.  Collatz is not
proved.
-/

namespace RouteConstructorsCore

/-- Opt witness data carried by a route source: catalogue index,
form parameters, modulus/residue, and price. -/
structure OptWitness where
  idx : ℕ
  formA : ℕ
  formB : ℕ
  modulus : ℕ
  residue : ℕ
  price : ℕ
deriving DecidableEq

/-- The hypothesis bundle the cert assembly consumes for one opt:
catalogue membership, the form equality, the congruence, and the
price bound. -/
structure ShieldHypotheses (catalogue : List OptWitness)
    (budget : ℕ) (w : OptWitness) : Prop where
  mem_catalogue : w ∈ catalogue
  form_eq : w.formA = w.formB + w.residue * w.modulus
  cong : w.formA % w.modulus = w.formB % w.modulus
  price_le : w.price ≤ budget

/-- A wide seed: a subclass tag plus the seed's own congruence. -/
structure WideSeed (subclass : ℕ → Prop) where
  tag : ℕ
  hsub : subclass tag

/-- A legacy seed, same shape. -/
structure LegacySeed (subclass : ℕ → Prop) where
  tag : ℕ
  hsub : subclass tag

/-- Ticket source data for the wide route. -/
structure TicketSource (catalogue : List OptWitness) (budget : ℕ) where
  w : OptWitness
  mem_catalogue : w ∈ catalogue
  form_eq : w.formA = w.formB + w.residue * w.modulus
  price_le : w.price ≤ budget

/-- Edge-cheapsix source data for the legacy route. -/
structure EdgeCheapSixSource (catalogue : List OptWitness)
    (budget : ℕ) where
  w : OptWitness
  mem_catalogue : w ∈ catalogue
  form_eq : w.formA = w.formB + w.residue * w.modulus
  price_le : w.price ≤ budget

/-- Congruence transport from a form equality: adding a multiple
of the modulus does not change the residue. -/
theorem cong_of_form_eq {a b r m : ℕ} (h : a = b + r * m) :
    a % m = b % m := by
  rw [h, Nat.mul_comm r m, Nat.add_mul_mod_self_left]

/-- Wide route constructor: wide seed + ticket source package into
`ShieldHypotheses`, for any subclass containing the seed tag. -/
theorem wide_route {subclass : ℕ → Prop}
    {catalogue : List OptWitness} {budget : ℕ}
    (seed : WideSeed subclass) (src : TicketSource catalogue budget) :
    subclass seed.tag ∧ ShieldHypotheses catalogue budget src.w :=
  ⟨seed.hsub, src.mem_catalogue, src.form_eq,
    cong_of_form_eq src.form_eq, src.price_le⟩

/-- Legacy route constructor: legacy seed + edge-cheapsix source
package into `ShieldHypotheses`. -/
theorem legacy_route {subclass : ℕ → Prop}
    {catalogue : List OptWitness} {budget : ℕ}
    (seed : LegacySeed subclass)
    (src : EdgeCheapSixSource catalogue budget) :
    subclass seed.tag ∧ ShieldHypotheses catalogue budget src.w :=
  ⟨seed.hsub, src.mem_catalogue, src.form_eq,
    cong_of_form_eq src.form_eq, src.price_le⟩

/-- Both routes land in the same bundle shape, so a mixed catalogue
of wide and legacy opts can be consumed uniformly: any opt coming
from either constructor satisfies the bundle. -/
theorem route_uniform {subclass : ℕ → Prop}
    {catalogue : List OptWitness} {budget : ℕ}
    (h : (∃ seed : WideSeed subclass,
            ∃ src : TicketSource catalogue budget, True) ∨
         (∃ seed : LegacySeed subclass,
            ∃ src : EdgeCheapSixSource catalogue budget, True)) :
    ∃ w : OptWitness, ShieldHypotheses catalogue budget w := by
  rcases h with ⟨seed, src, _⟩ | ⟨seed, src, _⟩
  · exact ⟨src.w, (wide_route seed src).2⟩
  · exact ⟨src.w, (legacy_route seed src).2⟩

/-- Subclass restriction of the catalogue: filtering the catalogue
by a decidable subclass predicate on the index keeps exactly the
opts whose index lies in the subclass, and bundle membership for a
kept opt transports to the filtered catalogue. -/
theorem mem_filter_catalogue {catalogue : List OptWitness}
    {p : ℕ → Prop} [DecidablePred p] {w : OptWitness} :
    w ∈ catalogue.filter (fun v => p v.idx) ↔
      w ∈ catalogue ∧ p w.idx := by
  simp [List.mem_filter]

theorem shield_filter {catalogue : List OptWitness} {budget : ℕ}
    {p : ℕ → Prop} [DecidablePred p] {w : OptWitness}
    (h : ShieldHypotheses catalogue budget w) (hp : p w.idx) :
    ShieldHypotheses (catalogue.filter (fun v => p v.idx)) budget w :=
  ⟨mem_filter_catalogue.mpr ⟨h.mem_catalogue, hp⟩,
    h.form_eq, h.cong, h.price_le⟩

/-- Budget monotonicity: a bundle at one budget is a bundle at any
larger budget (price bounds only weaken). -/
theorem shield_budget_mono {catalogue : List OptWitness}
    {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂) {w : OptWitness}
    (h : ShieldHypotheses catalogue b₁ w) :
    ShieldHypotheses catalogue b₂ w :=
  ⟨h.mem_catalogue, h.form_eq, h.cong, le_trans h.price_le hb⟩

/-- Catalogue extension: enlarging the catalogue preserves bundles
(already-certified opts stay certified when new opts are added). -/
theorem shield_catalogue_mono {c₁ c₂ : List OptWitness}
    (hc : ∀ w ∈ c₁, w ∈ c₂) {budget : ℕ} {w : OptWitness}
    (h : ShieldHypotheses c₁ budget w) :
    ShieldHypotheses c₂ budget w :=
  ⟨hc w h.mem_catalogue, h.form_eq, h.cong, h.price_le⟩

end RouteConstructorsCore
