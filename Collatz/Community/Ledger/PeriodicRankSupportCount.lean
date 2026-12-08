import Collatz.Community.Ledger.PeriodicRankBoundary

namespace CollatzConjecture.PeriodicRank

open RankLift RankSign

/-- One label for each of the initial d sites and each interval's two d-site strips. -/
def boundaryRank {q : ℕ} (lo hi : Fin q → ℕ) (d : ℕ) :
    (Fin d ⊕ (Fin q × Bool × Fin d)) → ℕ
  | Sum.inl t => t.val
  | Sum.inr (j, false, t) => lo j + t.val
  | Sum.inr (j, true, t) => hi j + 1 + t.val

theorem boundaryRank_covers {k d q : ℕ} (lo hi : Fin q → ℕ) {r : Fin (k + 1)}
    (hr : BoundaryStrips lo hi d r) :
    ∃ label, boundaryRank lo hi d label = r.val := by
  rcases hr with hzero | ⟨j, hj⟩
  · exact ⟨Sum.inl ⟨r.val, hzero⟩, rfl⟩
  · rcases hj with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
    · refine ⟨Sum.inr (j, false, ⟨r.val - lo j, by omega⟩), ?_⟩
      simp only [boundaryRank]
      omega
    · refine ⟨Sum.inr (j, true, ⟨r.val - (hi j + 1), by omega⟩), ?_⟩
      simp only [boundaryRank]
      omega

theorem boundaryStrips_card_le {k d q : ℕ} (lo hi : Fin q → ℕ) :
    Nat.card {r : Fin (k + 1) // BoundaryStrips lo hi d r} ≤ (2 * q + 1) * d := by
  classical
  have hc : ∀ x : {r : Fin (k + 1) // BoundaryStrips lo hi d r},
      ∃ label, boundaryRank lo hi d label = x.val.val :=
    fun x => boundaryRank_covers lo hi x.property
  choose code hcode using hc
  have hinj : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    apply Fin.ext
    calc
      x.val.val = boundaryRank lo hi d (code x) := (hcode x).symm
      _ = boundaryRank lo hi d (code y) := congrArg _ he
      _ = y.val.val := hcode y
  have hcard := Fintype.card_le_of_injective code hinj
  calc
    Nat.card {r : Fin (k + 1) // BoundaryStrips lo hi d r} ≤ d + q * (2 * d) := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool] using hcard
    _ = (2 * q + 1) * d := by ring

/-- The first periodic difference has at most (2q+1)d nonzero sites. -/
theorem first_difference_support_card_le {k d q : ℕ} (hd : d < k + 1)
    (lo hi : Fin q → ℕ) (R : Fin (k + 1) → ℤ)
    (hsupport : ∀ r, R r ≠ 0 → ∃ j, lo j ≤ r.val ∧ r.val ≤ hi j)
    (hperiod : ∀ j (a b : Fin (k + 1)),
      lo j ≤ a.val → b.val ≤ hi j → a.val + d = b.val → R a = R b) :
    Nat.card {r : Fin (k + 1) // shiftDifference k d (fun z => 1 + R z) r ≠ 0} ≤
      (2 * q + 1) * d := by
  classical
  let f : {r : Fin (k + 1) // shiftDifference k d (fun z => 1 + R z) r ≠ 0} →
      {r : Fin (k + 1) // BoundaryStrips lo hi d r} :=
    fun r => ⟨r.val, first_difference_boundary_support hd lo hi R hsupport hperiod r.val r.property⟩
  have hinj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    exact congrArg (fun x : {r : Fin (k + 1) // BoundaryStrips lo hi d r} => x.val) he
  have hc := Fintype.card_le_of_injective f hinj
  have hle : Nat.card {r : Fin (k + 1) // shiftDifference k d (fun z => 1 + R z) r ≠ 0} ≤
      Nat.card {r : Fin (k + 1) // BoundaryStrips lo hi d r} := by
    simpa only [Nat.card_eq_fintype_card] using hc
  exact hle.trans (boundaryStrips_card_le lo hi)

#print axioms first_difference_support_card_le

end CollatzConjecture.PeriodicRank
