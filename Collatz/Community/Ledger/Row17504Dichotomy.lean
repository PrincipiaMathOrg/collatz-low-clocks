import Collatz.Community.Ledger.AlternateSupportRow17504
import Collatz.Community.Ledger.AlternateSupportScreenA

/-! The graph step of n-c711d0690c on the row-17504 subray q = qR r.

Delete one true pivot p and label every number by whether it lies in the
component of C (= 8X+2) of the remaining graph (ordinary steps plus every
other true pivot). This bit is shortcut-invariant and crosses no pivot
except p.

* `charge` (the charging lemma of n-4d00021c04): every positive z with
  196609 z ≤ B p has the label of 1. Otherwise the least positive z with
  the other label is a component minimum above 1, and `usable_path`
  there yields a usable price c whose forced expansion uses p, so
  B p ≤ c < 196609 z.
* `no_large_pivot`: if p is forced at C but not at A, X is a component
  minimum and K is sparse, then B p ≤ K. Otherwise K, B, 9K-1, X, 9B-1,
  A, 9A-1 and M all get the label of 1, while X and M are separated.
* `sparse_or_return`: either K is sparse, or Y drops at a clock
  j ≤ size Y; by `Y_le` j ≥ 117 and by `meet_after` X returns into [X,Y)
  at clock j-21 ≥ 96.
* `dichotomy`, `exception_dichotomy`, `selection_dichotomy`: the
  statement for any exception at price C in the selections of
  `GroundedPivotSelection.exclusive_selection`. -/

namespace CollatzConjecture.Row17504Dichotomy

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyComponentMinimum ActualSparseIncidence ForcedSparsePivotPath
open TriplingRankedPivotCore (U)
open TriplingSparseRankedPivots (SparsePivot)
open BoundedPivotWitnesses RedirectedPivotSelection Relation
open BoundaryFirst (X M)
open BoundaryIncidence (C A)
open AlternateSupportRow17504 (qR Y K)

/-! ### The deletion bit -/

/-- The graph of ordinary steps and every true pivot except p. -/
def Del (p : ℕ) := Move TriplingRankedPivotCore.B (fun j => SparsePivot j ∧ j ≠ p)

/-- The bit of membership in the component of c after deleting p. -/
noncomputable def lab (p c z : ℕ) : ZMod 2 := by
  classical
  exact if EqvGen (Del p) c z then 1 else 0

theorem lab_edge {p c x y : ℕ} (e : Del p x y) : lab p c x = lab p c y := by
  classical
  have ev := EqvGen.is_equivalence (Del p)
  have h : EqvGen (Del p) c x ↔ EqvGen (Del p) c y :=
    ⟨fun a => ev.trans a (.rel _ _ e), fun a => ev.trans a (ev.symm (.rel _ _ e))⟩
  unfold lab
  exact if_congr h rfl rfl

theorem lab_step (p c x : ℕ) : lab p c x = lab p c (shortcutStep x) :=
  lab_edge (Or.inl rfl)

theorem lab_iter (p c : ℕ) : ∀ k x, lab p c x = lab p c (shortcutStep^[k] x)
  | 0, _ => rfl
  | k+1, x => (lab_step p c x).trans (lab_iter p c k (shortcutStep x))

theorem lab_joined {p c x y : ℕ} (h : OneFamilyComponentMinimum.Joined x y) : lab p c x = lab p c y := by
  obtain ⟨i, j, e⟩ := h
  rw [lab_iter p c i x, lab_iter p c j y, e]

private theorem z2 {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h2 := congrArg (· + b) h
  simpa [add_assoc, CharTwo.add_self_eq_zero] using h2

/-- A sparse price at which p is not forced does not cross the bit. -/
theorem lab_price {p c d : ℕ} (sp : S d) (avoid : ¬ OnPath d p) :
    lab p c d = lab p c (9*d-1) := by
  obtain ⟨s, hs, bd⟩ := forced_expansion sp
  have h := bd (lab p c) (lab_step p c)
  have zero : ∑ j ∈ s, (lab p c (TriplingRankedPivotCore.B j) +
      lab p c (9 * TriplingRankedPivotCore.B j - 1)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have ne : j ≠ p := fun e => avoid (e ▸ hs j hj)
    rw [lab_edge (Or.inr ⟨j, ⟨(hs j hj).1, ne⟩, rfl, rfl⟩), CharTwo.add_self_eq_zero]
  rw [zero] at h
  exact z2 h

/-! ### The charging lemma -/

/-- Every positive z with 196609 z ≤ B p has the label of 1. -/
theorem charge {p c z : ℕ} (pz : 0 < z) (big : 196609 * z ≤ TriplingRankedPivotCore.B p) :
    lab p c z = lab p c 1 := by
  classical
  by_contra hne
  have ex : ∃ t, 0 < t ∧ lab p c t ≠ lab p c 1 := ⟨z, pz, hne⟩
  let t := Nat.find ex
  have ht : 0 < t ∧ lab p c t ≠ lab p c 1 := Nat.find_spec ex
  have below : ∀ y, y < t → 0 < y → lab p c y = lab p c 1 := fun y hy py =>
    not_not.mp (fun h => Nat.find_min ex hy ⟨py, h⟩)
  have tz : t ≤ z := Nat.find_min' ex ⟨pz, hne⟩
  clear_value t
  have t1 : 1 < t := by
    have : t ≠ 1 := fun e => ht.2 (by rw [e])
    omega
  have tmin : ComponentMin t := by
    intro y py hj
    by_contra lt
    exact ht.2 ((lab_joined hj).trans (below y (by omega) py))
  obtain ⟨y, py, lt, s, hs, bd⟩ := usable_path t1
  have h := bd (lab p c) (lab_step p c)
  rw [below y lt py] at h
  have cross : ∃ d ∈ s, lab p c d ≠ lab p c (9*d-1) := by
    by_contra no
    push_neg at no
    have zero : ∑ d ∈ s, (lab p c (id d) + lab p c (9 * id d - 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      show lab p c d + lab p c (9*d-1) = 0
      rw [no d hd, CharTwo.add_self_eq_zero]
    rw [zero] at h
    exact ht.2 (z2 h)
  obtain ⟨d, hd, ne⟩ := cross
  obtain ⟨sp, hi⟩ := request_bounds tmin (hs d hd).1
  by_cases hon : OnPath d p
  · have := hon.2.1
    have : 196609 * t ≤ 196609 * z := Nat.mul_le_mul_left _ tz
    omega
  · exact ne (lab_price sp hon)

/-! ### The contradiction for a pivot above K -/

/-- If p is forced at C but not at A, X is a component minimum and K is
sparse, then the pivot costs at most K. -/
theorem no_large_pivot (r : ℕ) {p : ℕ} (hC : OnPath (C (qR r)) p)
    (hA : ¬ OnPath (A (qR r)) p) (hX : ComponentMin (X (qR r))) (hK : S (K r))
    (big : K r < TriplingRankedPivotCore.B p) : False := by
  -- the two sides of C
  have c1 : lab p (C (qR r)) (C (qR r)) = 1 := by
    classical
    unfold lab; exact if_pos (EqvGen.refl _)
  have c0 : lab p (C (qR r)) (9 * C (qR r) - 1) = 0 := by
    classical
    unfold lab; exact if_neg hC.2.2
  have lX : lab p (C (qR r)) (X (qR r)) = 1 := (lab_joined (BoundaryIncidence.lower_join (qR r))).symm.trans c1
  have lM : lab p (C (qR r)) (M (qR r)) = 0 := (lab_joined (BoundaryIncidence.upper_join (qR r))).symm.trans c0
  -- K and B fall below K/196609
  obtain ⟨k37, kd⟩ := AlternateSupportRow17504.K_drop r
  obtain ⟨b91, bd⟩ := AlternateSupportRow17504.B_drop r
  have one_K : lab p (C (qR r)) (K r) = lab p (C (qR r)) 1 := by
    rw [lab_iter p (C (qR r)) 37 (K r), k37]
    exact charge (by omega) (by omega)
  have one_B : lab p (C (qR r)) (BoundaryIncidence.B (qR r)) = lab p (C (qR r)) 1 := by
    rw [lab_iter p (C (qR r)) 91 (BoundaryIncidence.B (qR r)), b91]
    exact charge (by omega) (by omega)
  -- the comparisons K, B, A do not use p
  have Keq := AlternateSupportRow17504.K_eq r
  have BK : BoundaryIncidence.B (qR r) < K r := by
    simp only [BoundaryIncidence.B, BoundaryFirst.X] at Keq ⊢; omega
  have nK : ¬ OnPath (K r) p := fun h => by have := h.2.1; omega
  have nB : ¬ OnPath (BoundaryIncidence.B (qR r)) p := fun h => by have := h.2.1; omega
  have iss := BoundaryIncidence.issues (qR r)
  have sB := (request_bounds hX iss.2.2.1).1
  have sA := (request_bounds hX iss.2.1).1
  have l9K := lab_price (c := C (qR r)) hK nK
  have l9B := lab_price (c := C (qR r)) sB nB
  have l9A := lab_price (c := C (qR r)) sA hA
  -- X has the label of 1 through 9K-1
  have up := AlternateSupportRow17504.upper_meet r
  have xK : lab p (C (qR r)) (X (qR r)) = lab p (C (qR r)) 1 := by
    rw [lab_step p (C (qR r)) (X (qR r)), ← up, ← lab_iter p (C (qR r)) 14, ← l9K, one_K]
  -- M has the label of 1 through 9B-1, A and 9A-1
  have mA : lab p (C (qR r)) (M (qR r)) = lab p (C (qR r)) 1 := by
    rw [← lab_joined (BoundaryIncidence.first_join (qR r)), ← l9A,
      lab_joined (BoundaryIncidence.second_join (qR r)), ← l9B, one_B]
  rw [lX] at xK
  rw [lM, ← xK] at mA
  exact absurd mA (by decide)

/-! ### Sparse K or a return of X -/

theorem drops_clock {n : ℕ} : ∀ f x, drops n f x = true →
    ∃ k ≤ f, 0 < shortcutStep^[k] x ∧ shortcutStep^[k] x < n
  | 0, x, h => ⟨0, le_rfl, by simpa [drops] using h⟩
  | f+1, x, h => by
    simp only [drops, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, by omega, h⟩
    · obtain ⟨k, hk, hh⟩ := drops_clock f _ h
      exact ⟨k+1, by omega, by rwa [Function.iterate_succ_apply]⟩

/-- Either the row-17504 parent K is sparse, or X returns into [X, Y)
at a clock i ≥ 96 with i + 21 ≤ size Y. -/
theorem sparse_or_return (r : ℕ) (hX : ComponentMin (X (qR r))) :
    S (K r) ∨ ∃ i, 96 ≤ i ∧ i + 21 ≤ Nat.size (Y r) ∧
      X (qR r) ≤ shortcutStep^[i] (X (qR r)) ∧ shortcutStep^[i] (X (qR r)) < Y r := by
  cases hd : drops (Y r) (Nat.size (Y r)) (Y r) with
  | false =>
    left
    obtain ⟨stride, hb⟩ := OneFamilyPaperRequestBounds.paper_ray_bounds _
      AlternateSupportRow17504.row17504_mem
    obtain ⟨_, prof, _⟩ := hb (AlternateSupportRow17504.tR r)
    exact sparse_of_request (fuel := Nat.size) AlternateSupportRow17504.row17504_mem
      stride prof hd
  | true =>
    right
    obtain ⟨k, hk, pos, lt⟩ := drops_clock _ _ hd
    have k117 : 117 ≤ k := by
      by_contra h
      have := AlternateSupportRow17504.Y_le r (j := k) (by omega)
      omega
    have e := AlternateSupportRow17504.meet_after r k117
    rw [e] at pos lt
    refine ⟨k - 21, by omega, by omega, ?_, lt⟩
    exact hX _ pos ⟨k - 21, 0, rfl⟩

/-- The row-17504 dichotomy for a pivot forced at C and not at A. -/
theorem dichotomy (r : ℕ) {p : ℕ} (hC : OnPath (C (qR r)) p)
    (hA : ¬ OnPath (A (qR r)) p) (hX : ComponentMin (X (qR r))) :
    TriplingRankedPivotCore.B p ≤ K r ∨ ∃ i, 96 ≤ i ∧ i + 21 ≤ Nat.size (Y r) ∧
      X (qR r) ≤ shortcutStep^[i] (X (qR r)) ∧ shortcutStep^[i] (X (qR r)) < Y r := by
  rcases sparse_or_return r hX with hK | ret
  · left
    by_contra h
    exact no_large_pivot r hC hA hX hK (by omega)
  · exact Or.inr ret

/-! ### From the selection -/

/-- On this subray a pivot forced at C whose upper end meets a
non-escaping X, and which costs less than C, is not forced at A. -/
theorem not_at_A (r : ℕ) {p : ℕ} (hX : ComponentMin (X (qR r)))
    (hM : ComponentMin (M (qR r)))
    (blocked : ¬ GroundedPivotSelection.Escape (X (qR r)))
    (tip : OneFamilyComponentMinimum.Joined (X (qR r)) (U p))
    (small : TriplingRankedPivotCore.B p < 8 * X (qR r) + 2) :
    ¬ OnPath (A (qR r)) p := by
  have iss := BoundaryIncidence.issues (qR r)
  have notLow : ¬ Low (X (qR r)) (9 * A (qR r) - 1) := by
    rintro ⟨y, py, lt, hy⟩
    have yM : OneFamilyComponentMinimum.Joined y (M (qR r)) :=
      (joined_label (joined_step y) (BoundaryIncidence.first_join (qR r))).mp hy
    obtain ⟨i, j, e⟩ := yM
    have := hM y py ⟨j, i, e.symm⟩
    simp only [BoundaryFirst.X, BoundaryFirst.M] at lt this
    omega
  have usable : Usable (X (qR r)) (A (qR r)) := by
    refine ⟨iss.2.1, ?_, fun h => notLow h.2,
      Or.inr ⟨C (qR r), BoundaryIncidence.B (qR r), iss.1, iss.2.2.1, ?_, ?_, ?_⟩⟩ <;>
    · simp only [BoundaryFirst.X, BoundaryIncidence.A, BoundaryIncidence.B,
        BoundaryIncidence.C]
      omega
  have ix : Issuer (X (qR r)) (A (qR r)) := ⟨by simp only [BoundaryFirst.X]; omega, hX, usable⟩
  exact GroundedPivotSelection.not_own_tip blocked
    (AlternateSupportScreenA.exclusive_X (AlternateSupportRow17504.qR_residues r).2.1 ix)
    tip small

/-- On this subray the only issuers of C are X and M. -/
theorem issuers_C (r : ℕ) {x : ℕ} (h : Issuer x (C (qR r))) :
    x = X (qR r) ∨ x = M (qR r) := by
  rcases BoundaryIncidence.sources (AlternateSupportRow17504.qR_residues r).1 h.2.2.1
    with e | e | e
  · exact Or.inl e
  · exact Or.inr e
  · exact absurd (e ▸ h.2.1) (BoundaryIncidence.exclude_zero _)

/-- **Row-17504 dichotomy at an exception.** In any witnesses with an
exception at price C (the data `exclusive_selection` supplies), the
assigned pivot costs at most K, or X returns into [X, Y) at a clock
i ≥ 96 with i + 21 ≤ size Y. -/
theorem exception_dichotomy (r : ℕ) {n : ℕ} {p m c : Fin n → ℕ}
    {σ : Equiv.Perm (Fin n)} (w : Witnesses p m c σ) (j : Fin n)
    (hc : c j = C (qR r))
    (bad : 4 * TriplingRankedPivotCore.B (p (σ j)) ≤ m j)
    (strong : TightPivotSelection.Strong (p (σ j)) (m j) (c j))
    (low : ∃ u, Issuer u (c j) ∧ u < 4 * TriplingRankedPivotCore.B (p (σ j)) ∧
      ¬ GroundedPivotSelection.Escape u) :
    TriplingRankedPivotCore.B (p (σ j)) ≤ K r ∨ ∃ i, 96 ≤ i ∧ i + 21 ≤ Nat.size (Y r) ∧
      X (qR r) ≤ shortcutStep^[i] (X (qR r)) ∧ shortcutStep^[i] (X (qR r)) < Y r := by
  rw [hc] at strong low
  have im : Issuer (m j) (C (qR r)) :=
    ⟨(w.heights j).1, (w.heights j).2.1, hc ▸ w.usable j⟩
  obtain ⟨t, it, _, _, tm, _, _, tip⟩ := strong
  have XM : X (qR r) < M (qR r) := by
    simp only [BoundaryFirst.X, BoundaryFirst.M]; omega
  have MX : M (qR r) = 27 * X (qR r) + 6 := by
    simp only [BoundaryFirst.X, BoundaryFirst.M]; omega
  have CX : C (qR r) = 8 * X (qR r) + 2 := by
    simp only [BoundaryFirst.X, BoundaryIncidence.C]; omega
  have mM : m j = M (qR r) := by
    rcases issuers_C r im with hm | hm
    · rcases issuers_C r it with ht | ht <;> omega
    · exact hm
  have tX : t = X (qR r) := by
    rcases issuers_C r it with ht | ht
    · exact ht
    · omega
  subst tX
  obtain ⟨u, iu, ub, ue⟩ := low
  have uX : u = X (qR r) := by
    rcases issuers_C r iu with hu | hu
    · exact hu
    · omega
  subst uX
  have hM : ComponentMin (M (qR r)) := mM ▸ (w.heights j).2.1
  have hC : OnPath (C (qR r)) (p (σ j)) := hc ▸ w.forced j
  exact dichotomy r hC
    (not_at_A r it.2.1 hM ue (tip CX).1 (by omega)) it.2.1

/-- The dichotomy for the selections of `GroundedPivotSelection.exclusive_selection`. -/
theorem selection_dichotomy (r : ℕ) {n : ℕ} (p : Fin n → ℕ) (ord : StrictMono p)
    (hp : ∀ j, SparsePivot (p j)) :
    ∃ m c : Fin n → ℕ, ∃ σ : Equiv.Perm (Fin n), Witnesses p m c σ ∧
      ∀ j, 4 * TriplingRankedPivotCore.B (p (σ j)) ≤ m j → c j = C (qR r) →
        TriplingRankedPivotCore.B (p (σ j)) ≤ K r ∨ ∃ i, 96 ≤ i ∧
          i + 21 ≤ Nat.size (Y r) ∧ X (qR r) ≤ shortcutStep^[i] (X (qR r)) ∧
          shortcutStep^[i] (X (qR r)) < Y r := by
  obtain ⟨m, c, σ, w, _, _, exc⟩ := GroundedPivotSelection.exclusive_selection p ord hp
  refine ⟨m, c, σ, w, fun j bad hc => ?_⟩
  obtain ⟨st, _, u⟩ := exc j bad
  exact exception_dichotomy r w j hc bad st u

#print axioms charge
#print axioms no_large_pivot
#print axioms dichotomy
#print axioms exception_dichotomy
#print axioms selection_dichotomy

end CollatzConjecture.Row17504Dichotomy
