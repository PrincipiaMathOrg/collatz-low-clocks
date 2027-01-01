import Mathlib

/-!
# B donor coverage / graph finite certificate interface (abstract core)

Part `lean-3630bb17b132`. Normalized contact graph interface at `v64`:
vertices are residues modulo `64`, donors are a set of vertices, and
coverage means every vertex is reachable from a donor along contact
edges. The finite certificate interface is exact:

* a vertex is donor-covered iff there is no disconnection certificate:
  a forward-closed set containing all donors but not the vertex;
* equivalently, iff there is no Bool labeling that is `true` on all
  donors, `false` at the vertex, and propagates `true` forward along
  contact edges;
* normalization `n ↦ n % 64` lands in the `64` residue classes, and
  coverage of normalized vertices is coverage in the residue graph.

No B-side donor forest, contact definition, or Collatz instantiation
is claimed; those are separate inputs.
-/

namespace BDonorCoverageCertificate

variable {α : Type*} {E : α → α → Prop} {donors : Set α}

/-- Donor coverage of a vertex: reachable from some donor. -/
def Covered (E : α → α → Prop) (donors : Set α) (v : α) : Prop :=
  ∃ d ∈ donors, Relation.ReflTransGen E d v

/-- Full donor coverage of the graph. -/
def FullyCovered (E : α → α → Prop) (donors : Set α) : Prop :=
  ∀ v, Covered E donors v

/-- Disconnection certificate for `v`: a forward-closed set containing
all donors but not `v`. Checking such a certificate on a finite graph
is a finite verification. -/
def DisconnectionCert (E : α → α → Prop) (donors : Set α)
    (v : α) (S : Set α) : Prop :=
  donors ⊆ S ∧ v ∉ S ∧ ∀ a ∈ S, ∀ b, E a b → b ∈ S

/-- A disconnection certificate blocks donor coverage. -/
theorem not_covered_of_cert {v : α} {S : Set α}
    (hS : DisconnectionCert E donors v S) : ¬ Covered E donors v := by
  obtain ⟨hdonors, hv, hclosed⟩ := hS
  rintro ⟨d, hd, hreach⟩
  have hmem : ∀ x, Relation.ReflTransGen E d x → x ∈ S := by
    intro x hx
    induction hx with
    | refl => exact hdonors hd
    | tail _ hbc ih => exact hclosed _ ih _ hbc
  exact hv (hmem v hreach)

/-- If `v` is not donor-covered, the donor-reachable set itself is a
disconnection certificate. Exactness: certificates lose nothing. -/
theorem exists_cert_of_not_covered {v : α}
    (h : ¬ Covered E donors v) :
    ∃ S : Set α, DisconnectionCert E donors v S := by
  refine ⟨{x | Covered E donors x}, ?_, h, ?_⟩
  · intro d hd
    exact ⟨d, hd, Relation.ReflTransGen.refl⟩
  · rintro a ⟨d, hd, hreach⟩ b hab
    exact ⟨d, hd, Relation.ReflTransGen.tail hreach hab⟩

/-- Coverage iff no disconnection certificate. -/
theorem covered_iff_no_cert {v : α} :
    Covered E donors v ↔ ¬ ∃ S : Set α, DisconnectionCert E donors v S := by
  constructor
  · rintro hcov ⟨S, hS⟩
    exact not_covered_of_cert hS hcov
  · intro h
    by_contra hcov
    exact h (exists_cert_of_not_covered hcov)

/-- Bool-label certificate: `true` on donors, `false` at `v`, and
`true` propagates forward along contact edges. -/
def LabelCert (E : α → α → Prop) (donors : Set α)
    (v : α) (label : α → Bool) : Prop :=
  (∀ d ∈ donors, label d = true) ∧ label v = false ∧
    ∀ a b, E a b → label a = true → label b = true

/-- No coverage iff a Bool-label certificate exists: the finite
certificate can be checked vertex by vertex on a finite graph. -/
theorem not_covered_iff_labelCert {v : α} :
    ¬ Covered E donors v ↔ ∃ label : α → Bool, LabelCert E donors v label := by
  constructor
  · intro h
    classical
    refine ⟨fun x => if Covered E donors x then true else false,
      fun d hd => by
        show (if Covered E donors d then true else false) = true
        rw [if_pos ⟨d, hd, Relation.ReflTransGen.refl⟩],
      by simp [h], ?_⟩
    intro a b hab ha
    by_cases hcov : Covered E donors a
    · obtain ⟨d, hd, hreach⟩ := hcov
      show (if Covered E donors b then true else false) = true
      rw [if_pos ⟨d, hd, Relation.ReflTransGen.tail hreach hab⟩]
    · simp [hcov] at ha
  · rintro ⟨label, hdonors, hv, hmono⟩ ⟨d, hd, hreach⟩
    have hmem : ∀ x, Relation.ReflTransGen E d x → label x = true := by
      intro x hx
      induction hx with
      | refl => exact hdonors d hd
      | tail _ hbc ih => exact hmono _ _ hbc ih
    rw [hmem v hreach] at hv
    simp at hv

/-- Full coverage iff every vertex has no disconnection certificate. -/
theorem fullyCovered_iff_no_certs :
    FullyCovered E donors ↔
      ∀ v, ¬ ∃ S : Set α, DisconnectionCert E donors v S :=
  forall_congr' fun _ => covered_iff_no_cert

/-- Normalization to `v64` residues: every natural normalizes to a
residue below `64`, and equal residues have equal normalizations. -/
theorem normalize_lt (n : ℕ) : n % 64 < 64 := Nat.mod_lt n (by norm_num)

theorem normalize_eq_of_modEq {m n : ℕ} (h : m ≡ n [MOD 64]) :
    m % 64 = n % 64 := h

/-- Coverage in the normalized residue graph: if every residue class
modulo `64` is donor-covered in the contact graph on `ZMod 64`, then
every natural's normalization is covered. -/
theorem covered_normalize_of_fullyCovered
    {E64 : ZMod 64 → ZMod 64 → Prop} {donors64 : Set (ZMod 64)}
    (h : FullyCovered E64 donors64) (n : ℕ) :
    Covered E64 donors64 (n : ZMod 64) :=
  h _

end BDonorCoverageCertificate
