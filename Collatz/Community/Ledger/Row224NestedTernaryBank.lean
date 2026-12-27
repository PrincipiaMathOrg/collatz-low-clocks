import Collatz.Community.Ledger.Row224Phase22Bank

/-! # Ternary-split donors on the nested height-ten branch of row 224

On `B = 1691668 + 1990656 q` (row 224, exact height ten, phase `t = 22 + 27 q`) the branch
`q ≡ 122 (mod 256)` is the all-odd branch of `Row224InfiniteBranchCensus`: there
`451622 + 531441 q = 2^a m` with `a ≥ 8`, `m` odd, the lower arm is
`T^13 B = (2^a m + 7)/27` and the upper arm is `T^13 (9B-1) = 2^a m - 1`.
By n-dc0222cba5 (paper proof) no finite list of pure-dyadic fixed-clock relays covers it.

Each row below is one row-303 donor `C = (2^(E+e)(451622+531441 q) + n)/3^e` (`e = rho+10`)
that pays every caller of the progression `q ≡ residue (mod 256·3^rho)`. Each progression
lies in the branch and contains callers of every height `a ≥ 8` (CRT). In fourteen rows the
donor's own arm meets the upper arm and `9C-1` meets the lower arm; in the first row
(`rho = 9`) the donor's arm meets the lower arm and `9C-1` the upper arm.
Every donor is `91 mod 144` with `W 1 C = 81000 C < 81000 B`.
The split by `3^rho` is what evades the dyadic obstruction: the donor slope `2^(E+e) 3^(12-e)`
is integral only on a ternary subclass. Found by exhaustive search over inverse words from
`-1` (bounded: at most 23 odd letters for the donor arm, 22 for the `9C-1` arm). -/

namespace CollatzConjecture.Row224NestedTernaryBank

open TriplingNineStackedThree
open EvenCoverActualParent (W)
open Row224AffineRelay (Gate Ray checked parentRay pay_checked)

structure Row where
  residue : ℕ
  rho : ℕ
  donor : Gate

def Row.modulus (row : Row) : ℕ := 256*3^row.rho

def Row.valid (row : Row) : Bool :=
  decide (row.residue % 256 = 122) &&
    checked Row224AffineTariff.bound (22+27*row.residue) 8 (3^(row.rho+3)) [row.donor]

def Row.matches (row : Row) (b : ℕ) : Bool :=
  (b % 1990656 == 1691668) && ((b/1990656) % row.modulus == row.residue)

def rows : List Row := [
  ⟨1325690,9,⟨2603474551675,40,2⟩⟩,
  ⟨11009402,13,⟨17083222476571,46,2⟩⟩,
  ⟨23853434,12,⟨27759920764699,44,2⟩⟩,
  ⟨29550970,13,⟨45854059144987,46,2⟩⟩,
  ⟨32284538,11,⟨56357684713243,43,2⟩⟩,
  ⟨47652218,13,⟨73941653986075,46,2⟩⟩,
  ⟨83232890,12,⟨96863972402971,44,2⟩⟩,
  ⟨164941178,13,⟨255938209572331,46,2⟩⟩,
  ⟨168300410,13,⟨130575354570523,45,2⟩⟩,
  ⟨194663802,13,⟨302058621851419,46,2⟩⟩,
  ⟨224320634,13,⟨348076945090027,46,2⟩⟩,
  ⟨229886330,13,⟨356713201234171,46,2⟩⟩,
  ⟨254043258,13,⟨394197357369115,46,2⟩⟩,
  ⟨289265786,13,⟨448851936751867,46,2⟩⟩,
  ⟨341235066,13,⟨529492347889435,46,2⟩⟩]

theorem rows_valid : rows.all Row.valid = true := by
  decide +kernel

theorem rows_length : rows.length = 15 := by
  decide

def Hit (b : ℕ) : Prop := rows.any (fun row => row.matches b) = true

instance (b : ℕ) : Decidable (Hit b) := inferInstanceAs (Decidable (_ = true))

theorem parent_value (q0 rho s : ℕ) :
    (parentRay (22+27*q0) 8 (3^(rho+3))).eval s =
      1691668 + 1990656*(q0 + 256*3^rho*s) := by
  simp only [parentRay, Ray.eval, pow_add]
  ring

theorem pay {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {b : ℕ} (hit : Hit b)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  obtain ⟨row, mem, mt⟩ := List.any_eq_true.mp hit
  have ok := List.all_eq_true.mp rows_valid row mem
  simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [Row.matches, Bool.and_eq_true, beq_iff_eq] at mt
  obtain ⟨hb, hq⟩ := mt
  obtain ⟨s, hs⟩ : ∃ s, b/1990656 = row.residue + 256*3^row.rho*s :=
    ⟨(b/1990656)/(256*3^row.rho), by
      have h := Nat.mod_add_div (b/1990656) row.modulus
      rw [hq] at h
      exact h.symm⟩
  have bform : 1691668 + 1990656*(b/1990656) = b := by
    have h := Nat.mod_add_div b 1990656
    rw [hb] at h
    exact h
  have e : (parentRay (22+27*row.residue) 8 (3^(row.rho+3))).eval s = b := by
    rw [parent_value, ← hs]
    exact bform
  rw [← e] at below ⊢
  exact pay_checked hp Row224AffineTariff.bound
    (fun h j => Row224AffineTariff.bound_spec h j) _ 8 _ [row.donor] ok.2 s below

theorem hit_branch {b : ℕ} (hit : Hit b) :
    b % 1990656 = 1691668 ∧ (b/1990656) % 256 = 122 := by
  obtain ⟨row, mem, mt⟩ := List.any_eq_true.mp hit
  have ok := List.all_eq_true.mp rows_valid row mem
  simp only [Row.valid, Bool.and_eq_true, decide_eq_true_eq] at ok
  simp only [Row.matches, Bool.and_eq_true, beq_iff_eq] at mt
  refine ⟨mt.1, ?_⟩
  have h := Nat.mod_mod_of_dvd (b/1990656) (dvd_mul_right 256 (3^row.rho))
  change (b/1990656) % row.modulus % 256 = _ at h
  rw [mt.2, ok.1] at h
  exact h.symm

private theorem step_inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
  rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
  exact (shortcutReachesOne_step_iff x).symm

def HitAll (b : ℕ) : Prop := Row224Phase22Bank.HitWithSigned b ∨ Hit b

instance (b : ℕ) : Decidable (HitAll b) := by unfold HitAll; infer_instance

/-- The landed phase-22 residual, with the fifteen ternary progressions also removed. -/
theorem collatz_iff_remaining_with_nested (depth cutoff : ℕ) :
    (∀ n, 0<n → ReachesOne n) ↔
      Row224LearnedIndependentCriterion.Remaining depth cutoff HitAll ReachesOne :=
  Row224LearnedIndependentCriterion.collatz_iff_remaining depth cutoff HitAll
    (fun k hit below => hit.elim
      (fun h => h.elim
        (fun h1 => Row224Phase22Bank.callback_index step_inv k
          ((Row224Phase22Bank.hit_iff_index k).mp h1) below)
        (fun h2 => Row224SignedCycleDonor.pay step_inv h2 below))
      (fun h => pay step_inv h below))

end CollatzConjecture.Row224NestedTernaryBank

#print axioms CollatzConjecture.Row224NestedTernaryBank.rows_valid
#print axioms CollatzConjecture.Row224NestedTernaryBank.pay
#print axioms CollatzConjecture.Row224NestedTernaryBank.hit_branch
#print axioms CollatzConjecture.Row224NestedTernaryBank.collatz_iff_remaining_with_nested
