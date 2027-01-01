import Collatz.Community.Ledger.OriginalSignedWallInverseBalance

/-! # Unique maximal words for the four inverse returns

The ternary order of the parent determines the elastic height once the
branch is known. Multiplying the ternary unit by two to that order
removes the dependence of its residue on the height. The resulting three
classes distinguish the elastic branches. The fourth family occupies the
other source sector and has its own exact height.
-/
namespace CollatzConjecture.OriginalSignedWallInverseNormalForm

open OriginalElasticInversePair (Branch Address headMass)
open OriginalSignedWallInverseWords (Rule Route letter)
open OriginalSignedWallInversePrice (coeff)
open private select_index from Collatz.Community.Ledger.OriginalElasticInversePair

def headOrder : Branch → ℕ
  | .one => 6
  | .two => 7
  | .three => 10

def headUnit : Branch → ℕ
  | .one => 2075
  | .two => 592
  | .three => 26

def unitModulus : Branch → ℕ
  | .one => 2187
  | .two => 729
  | .three => 27

def elasticOrder (Y : ℕ) := (32*Y-5).factorization 3
def scaledUnit (Y : ℕ) := 2^elasticOrder Y*((32*Y-5)/3^elasticOrder Y)

/-- Both tests use the parent alone, at every elastic height. -/
theorem elastic_signature {b : Branch} {n Y : ℕ} (address : Address b n Y) :
    elasticOrder Y = n+headOrder b ∧
    scaledUnit Y ≡ 2^headOrder b*headUnit b [MOD unitModulus b] := by
  obtain ⟨t, index⟩ := select_index address
  have head : headMass b = 3^headOrder b*headUnit b := by cases b <;> decide
  have period : 3^13 = 3^headOrder b*unitModulus b := by cases b <;> decide
  have split : 2^n*(32*Y-5) = 3^(n+headOrder b)*(headUnit b+unitModulus b*t) := by
    rw [index, head, period, pow_add]
    ring
  have cp : Nat.Coprime (3^(n+headOrder b)) (2^n) := (by decide : Nat.Coprime 3 2).pow _ _
  obtain ⟨w, hw⟩ := cp.dvd_of_dvd_mul_left (show 3^(n+headOrder b) ∣ 2^n*(32*Y-5) from
    ⟨_, split⟩)
  have unitEq : 2^n*w = headUnit b+unitModulus b*t := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3^(n+headOrder b))
    calc
      _ = 2^n*(32*Y-5) := by rw [hw]; ring
      _ = _ := split
  have ternaryUnit : ¬ 3 ∣ w := by
    intro h
    have div : 3 ∣ headUnit b+unitModulus b*t := unitEq ▸ (h.trans (dvd_mul_left w (2^n)))
    cases b <;> simp only [headUnit, unitModulus] at div <;> omega
  have wpos : w ≠ 0 := fun zero => ternaryUnit (zero ▸ dvd_zero 3)
  have order : elasticOrder Y = n+headOrder b := by
    unfold elasticOrder
    rw [hw, Nat.factorization_mul (by positivity) wpos, Finsupp.add_apply,
      Nat.factorization_pow_self (by decide : Nat.Prime 3),
      Nat.factorization_eq_zero_of_not_dvd ternaryUnit, Nat.add_zero]
  refine ⟨order, ?_⟩
  have residue : 2^n*w ≡ headUnit b [MOD unitModulus b] := by
    rw [unitEq]
    exact Nat.add_mul_mod_self_left _ _ _
  unfold scaledUnit
  rw [order, hw, Nat.mul_div_cancel_left w (by positivity), pow_add]
  simpa only [Nat.mul_assoc, Nat.mul_comm (2^n) (2^headOrder b)] using residue.mul_left (2^headOrder b)

/-- Decode the elastic branch from its normalized unit residue. -/
def elasticBranch? (Y : ℕ) : Option Branch :=
  if scaledUnit Y % 2187 = 1580 then some .one
  else if scaledUnit Y % 729 = 689 then some .two
  else if scaledUnit Y % 27 = 2 then some .three
  else none

theorem elastic_read {b : Branch} {n Y : ℕ} (address : Address b n Y) :
    elasticBranch? Y = some b ∧ elasticOrder Y - headOrder b = n := by
  obtain ⟨height, tag⟩ := elastic_signature address
  refine ⟨?_, by omega⟩
  cases b <;> simp +decide [headOrder, headUnit, unitModulus, Nat.ModEq] at tag <;>
    unfold elasticBranch? <;> split_ifs <;> first | rfl | omega

private def candidate? (Y : ℕ) : Option Rule :=
  if Y%27 = 1 then
    (elasticBranch? Y).map (fun b => .elastic b (elasticOrder Y-headOrder b))
  else if Y%27 = 19 then
    if deep : 13 ≤ (512*Y-89).factorization 3 then some (.nineteen _ deep) else none
  else none

private theorem candidate_of_edge {i : Rule} {Y C : ℕ} (edge : (letter i).edge Y C) :
    candidate? Y = some i := by
  cases i with
  | elastic b n =>
    have sector : Y%27 = 1 := edge.address.mod27
    obtain ⟨tag, height⟩ := elastic_read edge.address
    simp [candidate?, sector, tag, height]
  | nineteen h deep =>
    have sector := OriginalGradeTwoNineteenLetter.source deep edge
    simp [candidate?, sector, edge.valuations.1, deep]

private def quotient (i : Rule) (Y : ℕ) := ((coeff i).A*Y-(coeff i).K)/(coeff i).Q

/-- Compute the next rule and child using only the parent. The final
arithmetic check tests whether the quotient is integral and admitted. -/
def next? (Y : ℕ) : Option (Rule × ℕ) :=
  match candidate? Y with
  | none => none
  | some i =>
    let C := quotient i Y
    if C%9 = 1 ∧ (coeff i).Q*C+(coeff i).K = (coeff i).A*Y then some (i, C) else none

theorem next_eq_some_iff (Y : ℕ) (i : Rule) (C : ℕ) :
    next? Y = some (i, C) ↔ (letter i).edge Y C := by
  constructor
  · intro decoded
    unfold next? at decoded
    cases guess : candidate? Y with
    | none => simp [guess] at decoded
    | some j =>
      rw [guess] at decoded
      dsimp only at decoded
      split at decoded
      next valid =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj decoded)
        exact (OriginalSignedWallInverseBalance.edge_iff _ _ _).mpr valid
      next => contradiction
  · intro edge
    have valid := (OriginalSignedWallInverseBalance.edge_iff i Y C).mp edge
    have bal : (coeff i).Q*C+(coeff i).K = (coeff i).A*Y := valid.2
    have child : quotient i Y = C := by
      unfold quotient
      rw [← bal, Nat.add_sub_cancel, Nat.mul_div_cancel_left C (coeff i).posQ]
    simp only [next?, candidate_of_edge edge, child]
    exact ite_eq_left ⟨valid.1, bal⟩

/-- At each parent at most one inverse rule fires, with exactly one child. -/
theorem edge_unique {i j : Rule} {Y C D : ℕ}
    (first : (letter i).edge Y C) (second : (letter j).edge Y D) : i = j ∧ C = D := by
  have left := (next_eq_some_iff Y i C).mpr first
  have right := (next_eq_some_iff Y j D).mpr second
  exact Prod.mk.inj (Option.some.inj (left.symm.trans right))

def Terminal (Y : ℕ) : Prop := ¬ ∃ (i : Rule) (C : ℕ), (letter i).edge Y C

theorem next_eq_none_iff (Y : ℕ) : next? Y = none ↔ Terminal Y := by
  constructor
  · rintro stop ⟨i, C, edge⟩
    have hit := (next_eq_some_iff Y i C).mpr edge
    rw [stop] at hit
    contradiction
  · intro stop
    cases result : next? Y with
    | none => rfl
    | some pair =>
      obtain ⟨i, C⟩ := pair
      exact (stop ⟨i, C, (next_eq_some_iff Y i C).mp result⟩).elim

/-- A maximal route records both the entire word and the final parent. -/
def Maximal (Y : ℕ) (result : List Rule × ℕ) : Prop :=
  Route result.1 Y result.2 ∧ Terminal result.2

private theorem child_facts {i : Rule} {Y C : ℕ} (edge : (letter i).edge Y C) :
    0 < C ∧ C%9 = 1 ∧ C < Y := by
  cases i with
  | elastic b n => exact ⟨edge.result.positive, edge.result.admitted, edge.result.smaller⟩
  | nineteen h deep =>
    have profile := edge.profile
    exact ⟨by omega, by omega, edge.smaller⟩

/-- Compute the entire word and terminal parent by strict numerical descent. -/
def normalForm (Y : ℕ) : List Rule × ℕ :=
  match _h : next? Y with
  | none => ([], Y)
  | some (i, C) =>
    let rest := normalForm C
    (i::rest.1, rest.2)
termination_by Y
decreasing_by exact (child_facts ((next_eq_some_iff ..).mp _h)).2.2

theorem normalForm_maximal (Y : ℕ) : Maximal Y (normalForm Y) := by
  induction Y using Nat.strong_induction_on with
  | ind Y ih =>
    rw [normalForm]
    split
    next stop => exact ⟨.nil Y, (next_eq_none_iff Y).mp stop⟩
    next i C hit =>
      have edge := (next_eq_some_iff Y i C).mp hit
      obtain ⟨pos, admit, small⟩ := child_facts edge
      obtain ⟨rest, stop⟩ := ih C small
      exact ⟨.cons pos admit small edge rest, stop⟩

theorem maximal_iff {Y : ℕ} {result : List Rule × ℕ} :
    Maximal Y result ↔ result = normalForm Y := by
  constructor
  · obtain ⟨word, W⟩ := result
    rintro ⟨path, stop⟩
    induction word generalizing Y with
    | nil => cases path; rw [normalForm, (next_eq_none_iff _).mpr stop]
    | cons i tail ih =>
      cases path with
      | cons _ _ _ hit rest =>
        rw [normalForm, (next_eq_some_iff _ i _).mpr hit]
        exact congrArg (fun r : List Rule × ℕ => (i::r.1, r.2)) (ih rest stop)
  · rintro rfl
    exact normalForm_maximal Y

/-- Every natural parent has a unique maximal physical route, including
its labels, all elastic or complementary heights, and its terminal value. -/
theorem unique_normal_form (Y : ℕ) : ∃! result : List Rule × ℕ, Maximal Y result :=
  ⟨normalForm Y, normalForm_maximal Y, fun _ path => maximal_iff.mp path⟩

theorem terminal_of_mod27 {Y : ℕ} (phase : Y%27 = 10) : Terminal Y := by
  rintro ⟨i, C, edge⟩
  cases i with
  | elastic b n =>
    have pos : Y%27 = 1 := edge.address.mod27
    omega
  | nineteen h deep =>
    have pos := OriginalGradeTwoNineteenLetter.source deep edge
    omega

open OriginalSignedWallInverseWords (Paid)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallExitIteration (TerminalRun)
open OriginalSignedWallFixedGradeDelay (Apart)
open OriginalSinglePairReduction (Coupled)

/-- Every prescribed nonempty word occurs as the entire maximal route
on arbitrarily large original sparse examples. The final residue can be
prescribed at any ternary precision in the terminal class 10 modulo 27. -/
theorem cofinal_maximal (i : Rule) (tail : List Rule) (d k r p c N L : ℕ)
    (deep : 244 ≤ d) (digits : 3 ≤ p) (phase : c%27 = 10) :
    ∃ w>L, Odd w ∧ ∃ B C Z Y W, L<B ∧ ExactChain d k w B C Z ∧ Apart B N ∧
      TerminalRun r Z Y ∧ L<W ∧ W ≡ c [MOD 3^p] ∧
      Maximal Y (i::tail, W) ∧ Paid (i::tail) Y W ∧ Coupled B W := by
  obtain ⟨w, big, odd, B, C, Z, Y, W, grow, first, apart, second, large, res, path, paid, pair⟩ :=
    OriginalSignedWallInverseWords.cofinal i tail d k r p c N L deep (by omega) (by omega)
  have last : W%27 = 10 := (show W%27 = c%27 from res.of_dvd (pow_dvd_pow 3 digits)).trans phase
  exact ⟨w, big, odd, B, C, Z, Y, W, grow, first, apart, second, large, res,
    ⟨path, terminal_of_mod27 last⟩, paid, pair⟩

#print axioms next_eq_some_iff
#print axioms edge_unique
#print axioms unique_normal_form
#print axioms cofinal_maximal
end CollatzConjecture.OriginalSignedWallInverseNormalForm
