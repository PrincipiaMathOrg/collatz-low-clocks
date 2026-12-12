import Collatz.Community.Ledger.PhysicalBinaryRank

/-!
# Halving an original tripling comparison at its actual rank

The labels at a half-parent, its upper arm, and its doubled upper arm form
a triangle. Grounding the half-parent comparison identifies the original
comparison with the binary edge at the half-parent. This happens on the
entire 314 row, as well as on the previously checked sparse profile.
The first failed 314 edge yields a genuine native gate with its own Below.
The sparse rank of the doubled edge can instead increase strictly.
-/

namespace CollatzConjecture.OriginalRankHalfTriangle

open TriplingOneFamilySparseRequests (Q)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)
open OneFamilyComponentMinimum (joined_label)
open PhysicalBinaryWindow (Edge)
open PhysicalBinaryRank (FirstEdge FirstThreeGate NativeBottom NativeRank BinaryMeeting)
open SparseBinaryDiagonal (Earlier)
open private upper_label from Collatz.Community.Ledger.PhysicalBinaryWindow
open private easy native_first_price sparse_paid from Collatz.Community.Ledger.PhysicalBinaryRank
open private meeting_iff_all_labels from Collatz.Community.Ledger.OriginalSparseFirstFailure

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

local notation "Meets" => OneFamilyComponentMinimum.Joined

/-- Three invariant label comparisons, with no smaller-edge hypothesis. -/
theorem half_triangle {u : ℕ} (pos : 0 < u) :
    Q P u ↔ (Q P (2*u) ↔ Edge P u) := by
  have lower := hp (2*u)
  rw [shortcutStep, ite_eq_left (show Even (2*u) from ⟨u, by omega⟩)] at lower
  have lower' : P (2*u) ↔ P u := by simpa using lower
  have l := upper_label hp u pos
  have h := upper_label hp (2*u) (by omega)
  rw [show 4*(2*u)=8*u by omega] at h
  unfold Q Edge
  tauto

omit hp in
/-- A half-parent comparison and its binary edge suffice for a meeting
of the original pair even for asynchronous ordinary clocks. -/
theorem meet_double {u : ℕ} (pos : 0 < u) (half : Meets u (9*u-1))
    (edge : BinaryMeeting u) : Meets (2*u) (9*(2*u)-1) := by
  apply (meeting_iff_all_labels _ _).mpr
  intro P inv
  exact ((half_triangle inv pos).mp (joined_label inv half)).mpr (joined_label inv edge)

/-- When the half-parent upper arm has at least four halvings, its comparison
is already grounded by strictly smaller binary edges. -/
theorem diagonal_of_sixteen {u : ℕ} (large : 9 ≤ u)
    (divides : 16 ∣ 9*u-1) (older : Earlier P u) :
    Q P (2*u) ↔ Edge P u := by
  obtain ⟨a, ea⟩ := divides
  have paid (x : ℕ) (xp : 0<x) (fee : 8*(x+1)<9*u) : P x ↔ P 1 :=
    PhysicalBinaryWindow.labels_through hp x (fun z zp zfee => older z zp (by omega)) x xp le_rfl
  have top : P (9*u-1) ↔ P a := by
    have walk := OneFamilyChainEndToEnd.label_iterate hp 4 (2^4*a)
    rw [shortcutFork_halvings] at walk
    simpa only [ea, show (2:ℕ)^4=16 by decide] using walk
  apply (half_triangle hp (by omega)).mp
  exact (paid u (by omega) (by omega)).trans ((top.trans (paid a (by omega) (by omega))).symm)

/-- The two classes of half-indices whose doubled original comparison has
the exact certified diagonal. -/
def Named (u : ℕ) : Prop := u%72=5 ∨ u%144=41

theorem diagonal {u : ℕ} (named : Named u) (older : Earlier P u) :
    Q P (2*u) ↔ Edge P u := by
  rcases named with a|a
  · exact PhysicalBinaryRank.physical_substitution hp a older
  · exact diagonal_of_sixteen hp (u:=u) (by omega) ⟨23+81*(u/144), by omega⟩ older

omit hp in
/-- Both comparisons in the diagonal are ordinary meetings when all strictly
smaller binary endpoints meet. -/
theorem meeting_diagonal {u : ℕ} (named : Named u)
    (older : ∀ z, 0<z → z<u → BinaryMeeting z) :
    Meets (2*u) (9*(2*u)-1) ↔ BinaryMeeting u := by
  have law (P : ℕ→Prop) (inv : ∀ n, P n ↔ P (shortcutStep n)) :
      Q P (2*u) ↔ Edge P u :=
    diagonal inv named (fun z zp lt => joined_label inv (older z zp lt))
  constructor
  · intro h
    apply (meeting_iff_all_labels _ _).mpr
    exact fun P inv => (law P inv).mp (joined_label inv h)
  · intro h
    apply (meeting_iff_all_labels _ _).mpr
    exact fun P inv => (law P inv).mpr (joined_label inv h)

/-- On row 224 the intermediate binary edge is free, so the physical
comparison really is the comparison on the half-parent. -/
theorem quarter_one {a : ℕ} (phase : a%4=1) : Q P (4*a) ↔ Q P (2*a) := by
  have edge : Edge P (2*a) :=
    (PhysicalBinaryRank.edge_iff_tower hp (s:=1) (w:=a) (by omega) (by simp)).mpr
      (easy hp (by change (3*a)%4=3; omega))
  have law := half_triangle hp (u:=2*a) (by omega)
  rw [show 2*(2*a)=4*a by omega] at law
  tauto

/-- Only a strictly smaller original rank transports both Q and the full Below.
On either named class the literal half-index itself is ineligible (5 mod 9). -/
theorem inherited {R : ℕ→ℕ} {B u : ℕ} (named : Named u) (older : Earlier P u)
    (below : TriplingAgreementBelowWith R P B) (fee : R (2*u)<R B) :
    u%9=5 ∧ Edge P u ∧ TriplingAgreementBelowWith R P (2*u) := by
  have phase : u%9=5 := by rcases named with h|h <;> omega
  exact ⟨phase, (diagonal hp named older).mp (below _ (by omega) (by omega) fee),
    fun c pc res cost => below c pc res (cost.trans fee)⟩

/-- A first failed edge at a row-314 half-index gives an actual failed native
gate: its own double, or a strictly earlier row-303 gate with its literal Below. -/
theorem native_first {u : ℕ} (first : FirstEdge P u) (phase : u%144=41) :
    ∃ C, FirstThreeGate P C ∧ TriplingAgreementBelowWith NativeRank P C ∧
      (C=2*u ∨ C<2*u ∧ C%144=91) := by
  have failed : ¬Q P (2*u) := fun q => first.2.1 ((diagonal hp (Or.inr phase) first.2.2).mp q)
  have bottom : NativeBottom (2*u) := Or.inr (Or.inr (by omega))
  obtain ⟨C, gate, below, le⟩ :=
    PhysicalBinaryRank.first_three_of_query hp (c:=2*u) (by omega) (by omega) failed
  rw [show NativeRank (2*u)=2*u from ThreeOriginalPrices.rank_bottom _ bottom] at le
  refine ⟨C,gate,below,?_⟩
  by_cases eq : C=2*u
  · exact Or.inl eq
  · refine Or.inr ⟨by omega,?_⟩
    by_contra notRow
    have fee := native_first_price hp first gate.2.1 gate.2.2.1
    by_cases q : C%288=244 <;>
      simp [PhysicalBinaryRank.threeDen, PhysicalBinaryRank.threeCap, notRow, q] at fee <;> omega

/-- When a native failure already carries its own Below, the preceding
localization describes that very parent, with no change of label. -/
theorem native_gate_location {B u : ℕ} (bottom : NativeBottom B)
    (below : TriplingAgreementBelowWith NativeRank P B) (miss : ¬Q P B)
    (first : FirstEdge P u) (phase : u%144=41) :
    B=2*u ∨ B<2*u ∧ B%144=91 := by
  obtain ⟨C,gate,_,whereC⟩ := native_first hp first phase
  have cp := gate.1
  have bottomC := gate.2.1
  have bres (x : ℕ) (hx : NativeBottom x) : 0<x ∧ x%9=1 := by
    rcases hx with q|q|q <;> omega
  have eq : B=C := by
    apply le_antisymm
    · by_contra! lt
      exact gate.2.2.1 (below C cp (bres C bottomC).2 (by
        rw [show NativeRank C=C from ThreeOriginalPrices.rank_bottom _ bottomC,
          show NativeRank B=B from ThreeOriginalPrices.rank_bottom _ bottom]
        exact lt))
    · by_contra! lt
      exact miss (gate.2.2.2 B (bres B bottom).1 bottom lt)
  rwa [eq]

/-- If a named, failed binary edge lies at or below half an actual sparse
parent, then either its double is the parent itself or its double is
numerically smaller but strictly *more* expensive at the very same sparse rank. -/
theorem sparse_rank_dichotomy {B u : ℕ} (hit : S B)
    (below : TriplingAgreementBelowWith V P B) (named : Named u) (cap : 2*u≤B)
    (first : FirstEdge P u) :
    ¬Q P (2*u) ∧
      ((2*u=B ∧ S (2*u)) ∨ (2*u<B ∧ ¬S (2*u) ∧ V B<V (2*u))) := by
  have failed : ¬Q P (2*u) := fun q => first.2.1 ((diagonal hp named first.2.2).mp q)
  refine ⟨failed,?_⟩
  by_cases eq : 2*u=B
  · exact Or.inl ⟨eq, eq.symm ▸ hit⟩
  · have lt : 2*u<B := by omega
    have pos := first.1
    have res : (2*u)%9=1 := by rcases named with h|h <;> omega
    have rb : V B=B := TriplingOneFamilySparseRequests.rank_at_sparse hit
    have off : ¬S (2*u) := by
      intro live
      exact failed (below _ (by omega) res (by
        rw [rb, show V (2*u)=2*u from TriplingOneFamilySparseRequests.rank_at_sparse live]; exact lt))
    have ro : V (2*u)=9*196609*(2*u) := by
      unfold V TriplingOneFamilySparseRequests.rank
      exact ite_eq_right off
    have price : B<196609*(8*u-1) := by
      by_contra! cash
      exact first.2.1 (sparse_paid hp hit below pos (Or.inl cash))
    exact Or.inr ⟨lt,off,by rw [rb,ro]; omega⟩

/-- Starting with the literal failed original sparse comparison, take the
least failed binary edge under its certified physical cap. A 314 half-index
then gives a strictly smaller failed original native comparison with its own
Below, while its double has strictly larger rank in the original sparse induction. -/
theorem from_sparse_failure {B : ℕ} (hit : S B)
    (below : TriplingAgreementBelowWith V P B) (miss : ¬Q P B) :
    ∃ u, FirstEdge P u ∧ 2*u≤B ∧
      (u%144=41 → 2*u<B ∧ V B<V (2*u) ∧
        ∃ C, C≤2*u ∧ FirstThreeGate P C ∧ TriplingAgreementBelowWith NativeRank P C) := by
  classical
  have form := TriplingOneFamilySparseRequests.sparse_profile hit
  have ex : ∃ z, 0<z ∧ 2*z≤B ∧ ¬Edge P z := by
    by_contra! settled
    apply miss
    have bank : PhysicalBinaryWindow.Window P 2 B := settled
    have e : B=10+144*(B/144) := by omega
    have row := PhysicalBinaryWindow.row214 hp (B/144)
    rw [←e] at row
    exact row bank
  let u := Nat.find ex
  have info : 0<u ∧ 2*u≤B ∧ ¬Edge P u := Nat.find_spec ex
  have first : FirstEdge P u := ⟨info.1,info.2.2,fun z pz lt => by
    by_contra bad
    exact Nat.find_min ex lt ⟨pz,by omega,bad⟩⟩
  refine ⟨u,first,info.2.1,?_⟩
  intro phase
  obtain ⟨_, h|h⟩ := sparse_rank_dichotomy hp hit below (Or.inr phase) info.2.1 first
  · omega
  · obtain ⟨C,gate,bc,whereC⟩ := native_first hp first phase
    exact ⟨h.1,h.2.2,C,by rcases whereC with a|a <;> omega,gate,bc⟩

end CollatzConjecture.OriginalRankHalfTriangle
