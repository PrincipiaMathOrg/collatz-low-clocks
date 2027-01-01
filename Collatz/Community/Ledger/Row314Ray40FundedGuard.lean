import Collatz.Community.Ledger.Row314PathResidual

/-! # Pointwise ray-40 helper guard at the residual buyer rank (n-f68a00c451, D1-D3)

At a `Live` buyer `b` and a helper `c` with `0<c`, `c%9=1`:

* `guard_iff` (D1): `rank c<rank b` iff `c` and `9c-1` are joined in the previous-budget graph
  `Path previous (previous b)` and (`c` is not `Live` or `previous c<previous b`).
* `live_iff`, `path_fails_iff` (D2): a `Live` helper (always on height one, `c%576=82`) is bought
  exactly when it is already cheaper; given the path, this is the only way the guard fails.
* `funded_iff_guard` (D3): `Row314Ray40ThreeGates.Funded t` at a `Live` caller is the guard at each of
  the three hops; `funded_of_covered` / `funded_of_inside` give it from covered off-residual hops.

No `Funded t` is proved for any `t` here. -/

namespace CollatzConjecture.Row314Ray40FundedGuard
open Row314ResidualBuyerRank (Live rank)
open Row314ExternalBudget (previous)
open Row314FundedBasin (Path Covered)
open Row314CertifiedBudgetRank (Supports)
open ThreeHeightSixGateCertificates (value)
open Row314Ray40Expanded (caller)
open Row314Ray40ThreeGates (chain Funded)
open private entries from Collatz.Community.Ledger.Row314Ray40ThreeGates
open private mod_val from Collatz.Community.Ledger.ThreeHeightSixGateCertificates

/-- D1: the exact pointwise guard at a live buyer. -/
theorem guard_iff {b c : ℕ} (live : Live b) (cp : 0<c) (cu : c%9=1) :
    rank c<rank b ↔
      Path previous (previous b) c (9*c-1) ∧ (¬Live c ∨ previous c<previous b) := by
  refine (Row314BudgetRankFusion.edge (W:=previous) (M:=fun c => ¬Live c) (c:=c)
    (not_not_intro live)).trans ?_
  rw [← Row314FundedBasin.supports_iff_path]
  constructor
  · rintro (lt | ⟨off,sup⟩)
    · exact ⟨fun _ _ below => below c cp cu lt,.inr lt⟩
    · exact ⟨sup,.inl off⟩
  · rintro ⟨sup,off | lt⟩
    · by_cases lt : previous c<previous b
      · exact .inl lt
      · exact .inr ⟨off,sup⟩
    · exact .inl lt

/-- Off the residual the path alone is the guard. -/
theorem off_live_iff {b c : ℕ} (live : Live b) (off : ¬Live c) (cp : 0<c) (cu : c%9=1) :
    rank c<rank b ↔ Path previous (previous b) c (9*c-1) :=
  (guard_iff live cp cu).trans ⟨fun h => h.1,fun h => ⟨h,.inl off⟩⟩

/-- D2: a live helper is bought exactly when it is already cheaper. -/
theorem live_iff {b c : ℕ} (live : Live b) (lc : Live c) :
    rank c<rank b ↔ previous c<previous b :=
  (Row314BudgetRankFusion.edge (W:=previous) (M:=fun c => ¬Live c) (c:=c)
    (not_not_intro live)).trans ⟨fun h => h.resolve_right (fun h => h.1 lc),.inl⟩

/-- D2: given the path, the guard fails exactly at live helpers priced at or
    above the buyer's budget; such helpers lie on height one. -/
theorem path_fails_iff {b c : ℕ} (live : Live b) (cp : 0<c) (cu : c%9=1)
    (path : Path previous (previous b) c (9*c-1)) :
    ¬rank c<rank b ↔ Live c ∧ previous b≤previous c := by
  rw [guard_iff live cp cu]
  constructor
  · intro h
    by_cases lc : Live c
    · exact ⟨lc,Nat.le_of_not_lt fun lt => h ⟨path,.inr lt⟩⟩
    · exact (h ⟨path,.inl lc⟩).elim
  · rintro ⟨lc,le⟩ ⟨_,off | lt⟩
    · exact off lc
    · omega

theorem live_height_one {c : ℕ} (lc : Live c) : c%576=82 :=
  (Row314ResidualBuyerRank.live_facts lc).1

private theorem hop {t : ℕ} {h} (mem : h ∈ chain.hops) :
    0<value h.form t ∧ value h.form t%9=1 := by
  obtain ⟨pos,unit,flat,_⟩ := of_decide_eq_true (List.all_eq_true.mp entries h mem)
  exact ⟨Nat.add_pos_left pos _,mod_val h.form t 9 1 unit flat⟩

/-- D3: funding of the three-gate chain at a live caller is the pointwise guard. -/
theorem funded_iff_guard {t : ℕ} (live : Live (value caller t)) :
    Funded t ↔ ∀ h ∈ chain.hops,
      Path previous (previous (value caller t)) (value h.form t) (9*value h.form t-1) ∧
        (¬Live (value h.form t) ∨ previous (value h.form t)<previous (value caller t)) :=
  forall₂_congr fun _ mem => guard_iff live (hop mem).1 (hop mem).2

/-- D3: covered off-residual hops fund the chain. -/
theorem funded_of_covered {t : ℕ} (live : Live (value caller t))
    (hops : ∀ h ∈ chain.hops, ¬Live (value h.form t) ∧
      Covered previous (value h.form t) (previous (value caller t))) : Funded t :=
  fun h mem => Row314ResidualBuyerRank.off_source live (hops h mem).1
    (Row314FundedBasin.support Row314GlobalLinearPrice.rank_price (hops h mem).2)

/-- D3: the sufficient `Inside` guard at every hop funds the chain. -/
theorem funded_of_inside {t : ℕ} (live : Live (value caller t))
    (hops : ∀ h ∈ chain.hops, ¬Live (value h.form t) ∧
      Row314BudgetBasin.Inside (value h.form t) (previous (value caller t))) : Funded t :=
  funded_of_covered live fun h mem => ⟨(hops h mem).1,Row314FundedBasin.of_inside (hops h mem).2⟩

#print axioms guard_iff
#print axioms off_live_iff
#print axioms live_iff
#print axioms path_fails_iff
#print axioms live_height_one
#print axioms funded_iff_guard
#print axioms funded_of_covered
#print axioms funded_of_inside

end CollatzConjecture.Row314Ray40FundedGuard
