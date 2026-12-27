import Collatz.Community.Ledger.TriplingJoint224225Seven
import Collatz.Community.Ledger.TriplingSelectiveScaledRank

/-! # The (3;1,3) endpoint gate: `P R ↔ P (27*R+8)` at the seven-mask rank

One backward shortcut step replaces the row `(3;1,3)` endpoint obligation `P R ↔ P 1` by
`P (27*R+8) ↔ P 1` at the same parent and the same rank.  This is one slice of the callback row
`(3;1,3)`; it does not close the row. -/

namespace CollatzConjecture

namespace TriplingThreeOneThreeOffOrbitGate

open TriplingChargedClassRank (rank_free)

/-! ## One backward shortcut step turns the (3;1,3) endpoint into its 27R+8 twin

For `R = 4*C-1` with `C % 9 = 1`, `4 ∣ C` and `0 < C`, the odd shortcut step sends `R` to
`6*C-1`, and the even number `c = 12*C-2` is sent to the same place.  That `c` is an admitted
parent (`c % 9 = 1`), it avoids every class of `TriplingJoint224225Seven.marks` because
`c % 144 = 46`, and it is smaller than any `B` with `12*C < B`.  So one application of the
original `Below` hypothesis at `B`, at the seven-mask rank and at no extra cost, gives
`P R ↔ P (9*c-1) = P (27*R+8)`.

This is one slice of the callback row `(3;1,3)`; it does not close the row. -/

private theorem step_eq (n : ℕ) : shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem evenStep {n m : ℕ} (h : n = 2 * m) : shortcutStep n = m := by
  rw [step_eq, if_pos (show Even n from ⟨m, by omega⟩)]
  omega

private theorem oddStep {n k m : ℕ} (h : n = 2 * k + 1) (hm : m = 3 * k + 2) :
    shortcutStep n = m := by
  rw [step_eq, if_neg (show ¬ Even n by rintro ⟨r, hr⟩; omega)]
  omega

private theorem free_eq {n : ℕ} :
    TriplingJoint224225Seven.Free n ↔
      ∀ c ∈ TriplingJoint224225Seven.marks, n % c.1 ≠ c.2 := Iff.rfl

private theorem mark_moduli :
    TriplingJoint224225Seven.marks.all (fun c => decide (c.1 ∣ 576)) = true := by decide

private theorem free_table :
    ∀ r : Fin 576, r.val % 144 = 46 →
      ∀ c ∈ TriplingJoint224225Seven.marks, r.val % c.1 ≠ c.2 := by decide +kernel

/-- Every number congruent to 46 mod 144 misses all twelve classes of the seven-mask list. -/
theorem free_of_mod {n : ℕ} (h : n % 144 = 46) : TriplingJoint224225Seven.Free n := by
  rw [free_eq]
  intro c hc
  have hdvd : c.1 ∣ 576 := of_decide_eq_true (List.all_eq_true.mp mark_moduli c hc)
  have hr : (n % 576) % 144 = 46 := by
    rw [Nat.mod_mod_of_dvd _ (show (144 : ℕ) ∣ 576 by norm_num)]
    exact h
  have ht := free_table ⟨n % 576, Nat.mod_lt _ (by norm_num)⟩ hr c hc
  rwa [Nat.mod_mod_of_dvd _ hdvd] at ht

/-- The arithmetic of the backward step: `c = 12*C-2` is positive, admitted, and 46 mod 144. -/
theorem shape {C : ℕ} (h9 : C % 9 = 1) (h4 : 4 ∣ C) (hpos : 0 < C) :
    (12 * C - 2) % 144 = 46 ∧ (12 * C - 2) % 9 = 1 ∧ 0 < 12 * C - 2 := by
  obtain ⟨q, rfl⟩ := h4
  refine ⟨?_, ?_, by omega⟩ <;> omega

/-- Off-orbit gate at the seven-mask rank: the endpoint `P R` of the row `(3;1,3)` may be
replaced by `P (27*R+8)` for every `R = 4*C-1` with `C % 9 = 1`, `4 ∣ C`, `0 < C`, using only
the original `Below` hypothesis at a free parent `B` with `12*C < B`. -/
theorem gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {C B : ℕ}
    (h9 : C % 9 = 1) (h4 : 4 ∣ C) (hpos : 0 < C) (hlt : 12 * C < B)
    (hB : TriplingJoint224225Seven.Free B)
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank P B) :
    P (4 * C - 1) ↔ P (27 * (4 * C - 1) + 8) := by
  obtain ⟨hmod, h9c, hcpos⟩ := shape h9 h4 hpos
  have hfree : TriplingJoint224225Seven.Free (12 * C - 2) := free_of_mod hmod
  have e1 : TriplingJoint224225Seven.rank (12 * C - 2) = 12 * C - 2 := rank_free hfree
  have e2 : TriplingJoint224225Seven.rank B = B := rank_free hB
  have hfee : TriplingJoint224225Seven.rank (12 * C - 2) < TriplingJoint224225Seven.rank B := by
    rw [e1, e2]
    omega
  have hstep := below (12 * C - 2) hcpos h9c hfee
  have ha : P (4 * C - 1) ↔ P (6 * C - 1) := by
    rw [← oddStep (n := 4 * C - 1) (k := 2 * C - 1) (m := 6 * C - 1) (by omega) (by omega)]
    exact hp _
  have hb : P (12 * C - 2) ↔ P (6 * C - 1) := by
    rw [← evenStep (n := 12 * C - 2) (m := 6 * C - 1) (by omega)]
    exact hp _
  have htarget : 27 * (4 * C - 1) + 8 = 9 * (12 * C - 2) - 1 := by omega
  rw [htarget]
  exact (ha.trans hb.symm).trans hstep

/-- The same gate at the scaled selective weight of `TriplingSelectiveScaledRank`, whose
discount class `568 mod 576` is avoided by `c = 12*C-2` and assumed avoided by `B`. -/
theorem gate_weight {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {C B : ℕ}
    (h9 : C % 9 = 1) (h4 : 4 ∣ C) (hpos : 0 < C) (hlt : 12 * C < B)
    (hB : TriplingJoint224225Seven.Free B) (hB568 : B % 576 ≠ 568)
    (below : TriplingAgreementBelowWith
      (TriplingSelectiveScaledRank.weight TriplingJoint224225Seven.marks) P B) :
    P (4 * C - 1) ↔ P (27 * (4 * C - 1) + 8) := by
  obtain ⟨hmod, h9c, hcpos⟩ := shape h9 h4 hpos
  have hfree : TriplingJoint224225Seven.Free (12 * C - 2) := free_of_mod hmod
  have hc568 : (12 * C - 2) % 576 ≠ 568 := by omega
  have hsb := TriplingSelectiveScaledRank.below_shadow below
  have e1 : TriplingChargedClassRank.rank TriplingJoint224225Seven.marks (12 * C - 2)
      = 12 * C - 2 := rank_free hfree
  have e2 : TriplingChargedClassRank.rank TriplingJoint224225Seven.marks B = B := rank_free hB
  have hfee : TriplingSelectiveScaledRank.shadow TriplingJoint224225Seven.marks (12 * C - 2)
      < TriplingSelectiveScaledRank.shadow TriplingJoint224225Seven.marks B := by
    rw [TriplingSelectiveScaledRank.shadow_outside hc568,
      TriplingSelectiveScaledRank.shadow_outside hB568, e1, e2]
    omega
  have hstep := hsb (12 * C - 2) hcpos h9c hfee
  have ha : P (4 * C - 1) ↔ P (6 * C - 1) := by
    rw [← oddStep (n := 4 * C - 1) (k := 2 * C - 1) (m := 6 * C - 1) (by omega) (by omega)]
    exact hp _
  have hb : P (12 * C - 2) ↔ P (6 * C - 1) := by
    rw [← evenStep (n := 12 * C - 2) (m := 6 * C - 1) (by omega)]
    exact hp _
  have htarget : 27 * (4 * C - 1) + 8 = 9 * (12 * C - 2) - 1 := by omega
  rw [htarget]
  exact (ha.trans hb.symm).trans hstep

/-- The `ReachesOne` form of the gate. -/
theorem reachesOne_gate {C B : ℕ} (h9 : C % 9 = 1) (h4 : 4 ∣ C) (hpos : 0 < C)
    (hlt : 12 * C < B) (hB : TriplingJoint224225Seven.Free B)
    (below : TriplingAgreementBelowWith TriplingJoint224225Seven.rank ReachesOne B) :
    ReachesOne (4 * C - 1) ↔ ReachesOne (27 * (4 * C - 1) + 8) :=
  gate (fun x => by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm) h9 h4 hpos hlt hB below

#print axioms free_of_mod
#print axioms shape
#print axioms gate
#print axioms gate_weight
#print axioms reachesOne_gate

end TriplingThreeOneThreeOffOrbitGate
end CollatzConjecture
