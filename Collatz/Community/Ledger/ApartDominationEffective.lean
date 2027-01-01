import Collatz.Community.Ledger.PrefixLandingLaw

/-
Effective bookkeeping for fabianfranz's `PrefixLandingLaw.apart_domination`.
All mathematics is fabianfranz's (PrefixLandingLaw, ApartLandingSquare,
ProgressionErasure; note n-f9ba7eb966). This file only re-threads his
proof so that the onset k₀(ε) is an explicit function of a rate for
`facet_event`. No sorry, no native_decide, standard axioms only.
-/

/-!
# apart_domination with an explicit onset

In `apart_domination` the onset k₀(ε) is obtained from `prefix_law`, whose
only non-quantitative input is `facet_event`: a uniform rate L(ε) in
`|positiveStartsFraction F N - d| < ε` for N ≥ L(ε)(H+1), proved by
contradiction from the limit theorem `MovingLanding.late_event`.

* `FacetRate Λ`: Λ is such a rate. `facetRate_exists`: one exists
  (fabianfranz's `facet_event`, by choice).
* `apart_domination_rate`: for every rate Λ, apart_domination holds as soon as
  k ≥ k₁, 2(C+20)/ε ≤ ⌊k/4⌋ and 2·(Λ(ε/6)+2) ≤ 2^⌊k/4⌋, with k₁, C absolute
  (C from fabianfranz's `facet_transfer`). So k₀(ε) is about
  max(k₁, 8(C+20)/ε, 4·log₂Λ(ε/6)): the rate enters only through its logarithm
  (`room_log`; fabianfranz's `facet_room` uses t ≥ 2L, i.e. linearly).
-/

namespace CollatzConjecture.Ceiling.ApartDominationEffective
open Finset Filter Topology InvariantDensity TaoDensity MovingLanding ProgressionErasure
open ApartLandingSquare PrefixLandingLaw
open scoped Classical

variable {F : ℕ → Prop} {d ε : ℝ}

/-- `Λ` is a uniform rate for first-entry-stable events (the content of `facet_event`). -/
def FacetRate (Λ : ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ H N : ℕ, Λ ε * (H+1) ≤ N →
    ∀ (F : ℕ → Prop) (d : ℝ), facetStable H F → facetMean F d →
      |positiveStartsFraction F N - d| < ε

/-- A rate exists: fabianfranz's `facet_event` (non-constructive). -/
theorem facetRate_exists : ∃ Λ : ℝ → ℕ, FacetRate Λ := by
  refine ⟨fun ε => if h : 0 < ε then Classical.choose (facet_event h) else 0, ?_⟩
  intro ε he H N hN F d hf hd
  simp only [he, ↓reduceDIte] at hN
  exact Classical.choose_spec (facet_event he) H N hN F d hf hd

/-- `facet_oct` with the explicit onset `Λ(ε/3)+2`. -/
theorem oct_rate {Λ : ℝ → ℕ} (hΛ : FacetRate Λ) (he : 0 < ε) :
    ∀ H N : ℕ, (Λ (ε/3) + 2)*(H+1) ≤ N →
      ∀ F d, facetStable H F → facetMean F d →
        |facetOct N F - (N:ℝ)*d| < (N:ℝ)*ε := by
  have h := hΛ (ε/3) (by positivity)
  intro H N hN F d hf hd
  rw [add_mul] at hN
  have hn : 1 < N := by nlinarith
  have ha := facet_total (by omega : 0 < N-1) (h H _ (by omega) F d hf hd)
  have hb := facet_total (by omega : 0 < 2*N-1) (h H _ (by omega) F d hf hd)
  rw [Nat.cast_sub (by omega),Nat.cast_one,abs_lt] at ha
  rw [Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,abs_lt] at hb
  rw [facet_cut (by omega),abs_lt]
  constructor <;> linarith

/-- Room with a logarithmic clock: `2L ≤ 2^t` suffices (instead of `2L ≤ t`). -/
lemma room_log {L H U t : ℕ} (ht : 2*L ≤ 2^t) (hU : 0 < U) (hu : H ≤ U) (p : ℕ) :
    L*(H+1) ≤ 3^p*(2^t*U) := by
  calc
    _ ≤ L*(2*U) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*L*U := by ring
    _ ≤ 2^t*U := Nat.mul_le_mul_right _ ht
    _ ≤ _ := Nat.le_mul_of_pos_left _ (by positivity)

/-- `facet_error` with the explicit threshold `(C+20)/ε ≤ t`. -/
lemma error_rate {C : ℝ} (he : 0 < ε) {t U : ℕ} (ht : 0 < t)
    (hq : (C+20)/ε ≤ t) (htu : t ≤ U) : ferryError C 1 t U ≤ ε := by
  have hh : (0:ℝ) < t := by exact_mod_cast ht
  have ht' : (t:ℝ) ≤ U := by exact_mod_cast htu
  rw [div_le_iff₀ he] at hq
  rw [ferryError,pow_one]
  refine (add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 20)
    hh ht')).trans ?_
  rw [← add_div,div_le_iff₀ hh,mul_comm ε]
  exact hq

/-- `prefix_uniform` with explicit dependence on ε and on the rate Λ. -/
theorem prefix_uniform_rate :
    ∃ (B : ℕ) (C : ℝ), 0 < B ∧ 0 < C ∧ ∀ Λ : ℝ → ℕ, FacetRate Λ → ∀ ε : ℝ, 0 < ε →
    ∀ t U s p c u H : ℕ, 0 < t → (C+20)/(ε/2) ≤ t → 2*(Λ (ε/2/3) + 2) ≤ 2^t →
      t ≤ U → B*(s+p) ≤ t → c < 3^p → u < 2^s → H ≤ U →
      ∀ F d, facetStable H F → facetMean F d →
        |facetWord (2^t*U) s p c u F - (↑(2^t*U:ℕ):ℝ)*d| < (↑(2^t*U:ℕ):ℝ)*ε := by
  obtain ⟨B,C,hB,hC,h⟩ := facet_transfer 1
  refine ⟨B,C,hB,hC,?_⟩
  intro Λ hΛ ε he t U s p c u H ht hq hl hU hsp hc hu hh F d hf hd
  have hu' := ht.trans_le hU
  have h1 := (h t U s p c u H ht hu' hsp hc hu hh F hf).trans
    (mul_le_mul_of_nonneg_left (error_rate (half_pos he) ht hq hU) (by positivity))
  have h2 := facet_project (oct_rate hΛ (half_pos he) H _
    (room_log hl hu' hh (ferryDepth s p c u)) F d hf hd)
  refine (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt h1 h2).trans_le ?_)
  exact le_of_eq (by ring)

lemma clock_rate {B s p k : ℕ} (hB : 0 < B) (hp : 4*B*(s+p) ≤ k) :
    s+(k/4+(k-(s+k/4))) = k ∧ k/4 ≤ 2^(k-(s+k/4)) ∧ B*(s+p) ≤ k/4 ∧ k/2 ≤ k-(s+k/4) := by
  have ht : B*(s+p) ≤ k/4 := by rw [mul_assoc] at hp; omega
  have hs : s+p ≤ k/4 := (Nat.le_mul_of_pos_left _ hB).trans ht
  refine ⟨by omega,?_,ht,by omega⟩
  exact (show k/4 ≤ k-(s+k/4) by omega).trans Nat.lt_two_pow_self.le

/-- `prefix_law` with explicit onset in terms of Λ. -/
theorem prefix_law_rate :
    ∃ (L : ℕ) (C : ℝ), 0 < L ∧ 0 < C ∧ ∀ Λ : ℝ → ℕ, FacetRate Λ → ∀ ε : ℝ, 0 < ε →
    ∀ k s p c H : ℕ, (C+20)/(ε/2) ≤ (k/4:ℕ) → 2*(Λ (ε/2/3) + 2) ≤ 2^(k/4) →
    L*(s+p) ≤ k → c < 3^p → H ≤ 2^(k/2) →
    ∀ G, G ⊆ range (2^s) → ∀ F d, facetStable H F → facetMean F d →
      |facetCount (facetRows (2^k) s G) p c F - (facetRows (2^k) s G).card*d| ≤
        ((facetRows (2^k) s G).card:ℝ)*ε := by
  obtain ⟨B,C,hB,hC,h⟩ := prefix_uniform_rate
  refine ⟨4*B,C,by positivity,hC,?_⟩
  intro Λ hΛ ε he k s p c H hq hl hp hc hh G hG F d hf hd
  obtain ⟨hk',hv,hsp,hr⟩ := clock_rate hB hp
  have ht : 0 < k/4 := by
    have : (0:ℝ) < (C+20)/(ε/2) := by positivity
    exact_mod_cast this.trans_le hq
  rw [← hk',pow_add,pow_add]
  exact facet_combine _ _ _ hG (fun u hu =>
    h Λ hΛ ε he (k/4) _ s p c u H ht hq hl hv hsp hc hu
      (hh.trans (Nat.pow_le_pow_right (by decide) hr)) F d hf hd)

/-- **apart_domination with an explicit onset** (fabianfranz's theorem, re-threaded).
For any rate Λ for `facet_event`, the bound holds once
`k ≥ k₁`, `(C+20)/(ε/2) ≤ k/4` and `2(Λ(ε/6)+2) ≤ 2^(k/4)`;
`C₁, k₁, C` are absolute. -/
theorem apart_domination_rate :
    ∃ (C₁ : ℝ) (k₁ : ℕ) (C : ℝ), 0 < C₁ ∧ 0 < C ∧
    ∀ Λ : ℝ → ℕ, FacetRate Λ → ∀ ε : ℝ, 0 < ε →
    ∀ k H K p c : ℕ, k₁ ≤ k → (C+20)/(ε/2) ≤ (k/4:ℕ) → 2*(Λ (ε/2/3) + 2) ≤ 2^(k/4) →
    H ≤ 2^(k/2) → K ≤ 2^(k/2) → p ≤ 1 → c < 3^p →
    ∀ S, S ⊆ Ico (2^k) (2*2^k) → (∀ x ∈ S, ferryApart K x) →
    ∀ F d, facetStable H F → facetMean F d →
      Real.sqrt k * facetCount S p c F ≤ C₁*2^k*(d+ε) := by
  obtain ⟨L,C,hL,hC,h⟩ := prefix_law_rate
  obtain ⟨C₁,hC₁,g⟩ := facet_gate_bound hL
  refine ⟨C₁,1024+8*L,C,hC₁,hC,?_⟩
  intro Λ hΛ ε he k H K p c h2 hq hl hH hK hp hc S hs ha F d hf hd
  obtain ⟨s,hsk,hb,hg⟩ := g k h2
  have ha' := hg K hK S hs ha
  have hu := h Λ hΛ ε he k s p c H hq hl
    ((Nat.mul_le_mul_left L (Nat.add_le_add_left hp s)).trans hsk)
    hc hH _ (ferry_gate_sub s) F d hf hd
  have hx := (facet_monotone ha' p c F).trans (sub_le_iff_le_add.mp (abs_le.mp hu).2)
  rw [← mul_add,add_comm ε d] at hx
  refine (mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg k)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (add_nonneg hd.nn he.le)

end CollatzConjecture.Ceiling.ApartDominationEffective
