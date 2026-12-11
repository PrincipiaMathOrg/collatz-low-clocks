import Collatz.Community.Ledger.OriginalSignedWallExitIterationRealization

/-! # Ternary overlap and termination of the two affine rules

The fixed-center masses have the same divisibility conditions through
the tenth power of three. Their next roots lie in different lifts.
Consequently each parent has at most one integral successor across both
rules. The finite paths here record affine equations. An ordinary
componentwise comparison at a change of rule also needs its clock proof.
-/
namespace CollatzConjecture.OriginalSignedWallTernaryOverlap

open OriginalSignedWallIteration renaming centered → massF, grade → gradeF, Edge → edgeF
open OriginalSignedWallExitIteration renaming centered → massG, grade → gradeG, Edge → edgeG

abbrev determinant : ℕ := 144492746041772734311
private abbrev D : ℕ := 7551629537
private abbrev J : ℕ := 88519643

theorem balance (x : ℕ) : J*massF x=D*massG x+determinant := by
  unfold massF massG OriginalSignedWallExitIteration.G
  ring

private theorem costF (x h : ℕ) : 3^h∣massF x ↔ h≤gradeF x :=
  (by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by unfold massF;omega)

private theorem costG (x h : ℕ) : 3^h∣massG x ↔ h≤gradeG x :=
  (by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by unfold massG OriginalSignedWallExitIteration.G;omega)

theorem determinant_grade : determinant.factorization 3=10 := by
  have test (h : ℕ) : 3^h∣determinant ↔ h≤determinant.factorization 3 :=
    (by decide : Nat.Prime 3).pow_dvd_iff_le_factorization (by decide)
  have lo:=(test 10).mp (by decide +kernel)
  have hi : ¬11≤determinant.factorization 3 := fun h=>(by decide +kernel : ¬3^11∣determinant) ((test 11).mpr h)
  omega

/-- The two divisibility tests agree up through 3^10. -/
theorem digits (x : ℕ) {h : ℕ} (small : h≤10) : 3^h∣massF x ↔ 3^h∣massG x := by
  have shift : 3^h∣determinant := (Nat.pow_dvd_pow 3 small).trans (by decide +kernel : 3^10∣determinant)
  have f : (3^h).Coprime J := (by decide : Nat.Coprime 3 J).pow_left h
  have g : (3^h).Coprime D := (by decide : Nat.Coprime 3 D).pow_left h
  calc 3^h∣massF x ↔ 3^h∣J*massF x := f.dvd_mul_left.symm
       _ ↔ 3^h∣D*massG x+determinant := by rw [balance]
       _ ↔ 3^h∣D*massG x := (Nat.dvd_add_iff_left shift).symm
       _ ↔ 3^h∣massG x := g.dvd_mul_left

theorem truncated (x : ℕ) : min (gradeF x) 10=min (gradeG x) 10 := by
  have live {h : ℕ} (small : h≤10) : h≤gradeF x ↔ h≤gradeG x :=
    (costF x h).symm.trans ((digits x small).trans (costG x h))
  apply le_antisymm
  · exact le_min ((live (min_le_right ..)).mp (min_le_left ..)) (min_le_right ..)
  · exact le_min ((live (min_le_right ..)).mpr (min_le_left ..)) (min_le_right ..)

theorem exclusive (x : ℕ) : gradeF x≤10 ∨ gradeG x≤10 := by
  by_contra! both
  have f : 3^11∣J*massF x := dvd_mul_of_dvd_right ((costF x 11).mpr (by omega)) _
  have g : 3^11∣D*massG x := dvd_mul_of_dvd_right ((costG x 11).mpr (by omega)) _
  rw [balance] at f
  exact (by decide +kernel : ¬3^11∣determinant) ((Nat.dvd_add_iff_right g).mpr f)

theorem deep_F {x : ℕ} (deep : 10<gradeF x) : gradeG x=10 := by
  have common:=truncated x
  have disjoint:=exclusive x
  omega

theorem deep_G {x : ℕ} (deep : 10<gradeG x) : gradeF x=10 := by
  have common:=truncated x
  have disjoint:=exclusive x
  omega

private theorem residue {n a b r x : ℕ} (unit : n.Coprime a)
    (root : a*r+b ≡ 0 [MOD n]) : n∣a*x+b ↔ x ≡ r [MOD n] := by
  rw [←Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    exact Nat.ModEq.cancel_left_of_coprime unit (Nat.ModEq.add_right_cancel' b (h.trans root.symm))
  · intro h
    exact ((h.mul_left a).add_right b).trans root

/-- The common tenth digit, and both different lifts at the eleventh. -/
theorem addresses (x : ℕ) :
    (10≤gradeF x ↔ x ≡ 19504 [MOD 59049]) ∧
    (10<gradeF x ↔ x ≡ 19504 [MOD 177147]) ∧
    (10<gradeG x ↔ x ≡ 137602 [MOD 177147]) := by
  refine ⟨(costF x 10).symm.trans ?_,(costF x 11).symm.trans ?_,(costG x 11).symm.trans ?_⟩
  · exact residue (by decide : Nat.Coprime 59049 D) (by decide +kernel)
  · exact residue (by decide : Nat.Coprime 177147 D) (by decide +kernel)
  · exact residue (by decide : Nat.Coprime 177147 J) (by decide +kernel)

/-- The third lift stops both valuations at ten. -/
theorem double_ten (x : ℕ) : gradeF x=10 ∧ gradeG x=10 ↔ x ≡ 78553 [MOD 177147] := by
  obtain ⟨base,f,g⟩:=addresses x
  have common:=truncated x
  change (10≤gradeF x ↔ x%59049=19504) at base
  change (10<gradeF x ↔ x%177147=19504) at f
  change (10<gradeG x ↔ x%177147=137602) at g
  change _ ↔ x%177147=78553
  have small:=Nat.mod_lt x (by decide : 0<177147)
  have repr:=Nat.mod_add_div (x%177147) 59049
  rw [Nat.mod_mod_of_dvd x (by decide : 59049∣177147)] at repr
  omega

private theorem available_F (x : ℕ) : (∃ y, edgeF x y) ↔ 24≤gradeF x :=
  OriginalSignedWallIteration.edge_exists.trans (costF x 24)

private theorem available_G (x : ℕ) : (∃ y, edgeG x y) ↔ 19≤gradeG x :=
  OriginalSignedWallExitIteration.edge_exists.trans (costG x 19)

/-- There cannot be an integral child of each kind from the same source. -/
theorem disjoint {x y z : ℕ} (f : edgeF x y) (g : edgeG x z) : False := by
  have live:=(available_F x).mp ⟨_,f⟩
  have other:=(available_G x).mp ⟨_,g⟩
  have also:=deep_F (by omega : 10<gradeF x)
  omega

/-- If an integral F step follows r G steps, the original G grade
has exactly ten ternary digits left after paying for that run. -/
theorem return_to_F {r x y z : ℕ} (run : OriginalSignedWallExitIteration.Run r x y) (last : edgeF y z) :
    gradeG x=19*r+10 := by
  have f:=(available_F y).mp ⟨_,last⟩
  have residual:=deep_F (by omega : 10<gradeF y)
  simpa only [residual] using run.grade_balance.symm

/-- The union of the two affine integrality relations. -/
def Step (x y : ℕ) : Prop := edgeF x y ∨ edgeG x y

theorem Step.unique {x y z : ℕ} (a : Step x y) (b : Step x z) : y=z := by
  rcases a with f|g <;> rcases b with h|j
  · exact f.unique h
  · exact (disjoint f j).elim
  · exact (disjoint h g).elim
  · exact g.unique j

theorem Step.bounds {x y : ℕ} (e : Step x y) : 0<y ∧ y<x := by
  rcases e with f|g
  · exact ⟨f.bounds.1,f.bounds.2.1⟩
  · exact ⟨g.bounds.1,g.bounds.2.1⟩

def Stopped (x : ℕ) : Prop := ¬∃ y, Step x y

theorem stopped_iff (x : ℕ) : Stopped x ↔ gradeF x<24 ∧ gradeG x<19 := by
  have available : (∃ y, Step x y) ↔ 24≤gradeF x ∨ 19≤gradeG x := by
    constructor
    · rintro ⟨y,f|g⟩
      · exact .inl ((available_F x).mp ⟨y,f⟩)
      · exact .inr ((available_G x).mp ⟨y,g⟩)
    · rintro (f|g)
      · obtain ⟨y,e⟩:=(available_F x).mpr f;exact ⟨y,.inl e⟩
      · obtain ⟨y,e⟩:=(available_G x).mpr g;exact ⟨y,.inr e⟩
  unfold Stopped
  rw [available]
  omega

/-- At the genuine cofinal grade-two endpoint both affine rules stop. -/
theorem terminal_run {r z y : ℕ} (p : OriginalSignedWallExitIteration.TerminalRun r z y) :
    gradeF y=2 ∧ gradeG y=2 ∧ Stopped y := by
  have common:=truncated y
  have term:=p.lastGrade
  have f : gradeF y=2 := by omega
  exact ⟨f,term,(stopped_iff y).mpr (by omega)⟩

/-- Compute the unique outgoing child from divisibility and integer division. -/
def next? (x : ℕ) : Option ℕ :=
  if 3^24∣massF x then some (5306122234+2^38*(x/3^24))
  else if 3^19∣massG x then some (328092159+2^30*(x/3^19))
  else none

theorem next_spec (x y : ℕ) : next? x=some y ↔ Step x y := by
  have known {u : ℕ} (e : Step x u) (value : next? x=some u) : next? x=some y ↔ Step x y := by
    rw [value,Option.some.injEq]
    exact ⟨fun eqn=>eqn ▸ e,fun h=>e.unique h⟩
  by_cases f : 3^24∣massF x
  · obtain ⟨u,e⟩:=OriginalSignedWallIteration.edge_exists.mpr f
    exact known (.inl e) (by rw [next?,ite_eq_left f,Option.some.injEq];exact e.shape.2.symm)
  by_cases g : 3^19∣massG x
  · obtain ⟨u,e⟩:=OriginalSignedWallExitIteration.edge_exists.mpr g
    exact known (.inr e) (by rw [next?,ite_eq_right f,ite_eq_left g,Option.some.injEq];exact e.shape.2.symm)
  rw [next?,ite_eq_right f,ite_eq_right g]
  constructor
  · intro h;cases h
  · rintro (a|b)
    · exact (f (OriginalSignedWallIteration.edge_exists.mp ⟨y,a⟩)).elim
    · exact (g (OriginalSignedWallExitIteration.edge_exists.mp ⟨y,b⟩)).elim

inductive Path : ℕ → ℕ → ℕ → Prop where
  | nil (x : ℕ) : Path 0 x x
  | cons {n x u y : ℕ} (head : Step x u) (tail : Path n u y) : Path (n+1) x y

theorem Path.length_bound {n x y : ℕ} (p : Path n x y) : n+y≤x := by
  induction p with
  | nil => omega
  | cons e _ ih => have h:=e.bounds.2;omega

theorem Path.positive {n x y : ℕ} (p : Path n x y) (start : 0<x) : 0<y := by
  induction p with
  | nil => exact start
  | cons e _ ih => exact ih e.bounds.1

private def follow (step : ℕ → Option ℕ) : ℕ → ℕ → ℕ×ℕ
  | 0,x => (0,x)
  | n+1,x =>
    match step x with
    | none => (0,x)
    | some u => let p:=follow step n u; (p.1+1,p.2)

/-- Compute the stopping length and parent. A missing successor ends
the computation immediately. Strict decrease bounds the step budget. -/
def finish (x : ℕ) : ℕ×ℕ := follow next? x x

private theorem follow_spec (step : ℕ → Option ℕ) (spec : ∀ a b, step a=some b ↔ Step a b)
    (n x : ℕ) (room : x≤n) :
    Path (follow step n x).1 x (follow step n x).2 ∧ Stopped (follow step n x).2 := by
  induction n generalizing x with
  | zero =>
    obtain rfl : x=0 := by omega
    refine ⟨.nil _,?_⟩
    rintro ⟨y,e⟩
    have impossible : y<0 := e.bounds.2
    omega
  | succ n ih =>
    cases h : step x with
    | none =>
      simp only [follow,h]
      refine ⟨.nil _,?_⟩
      rintro ⟨y,e⟩
      have value:=(spec x y).mpr e
      rw [h] at value
      contradiction
    | some u =>
      have e:=(spec x u).mp h
      have smaller:=e.bounds.2
      have rest:=ih u (by omega)
      simpa only [follow,h] using And.intro (Path.cons e rest.1) rest.2

theorem finish_spec (x : ℕ) : Path (finish x).1 x (finish x).2 ∧ Stopped (finish x).2 :=
  follow_spec next? next_spec x x le_rfl

private theorem Path.finished {n x y : ℕ} (p : Path n x y) :
    ∀ {m z}, Path m x z → Stopped y → Stopped z → n=m ∧ y=z := by
  induction p with
  | nil =>
    intro m z other here there
    cases other with
    | nil => exact ⟨rfl,rfl⟩
    | cons e _ => exact (here ⟨_,e⟩).elim
  | cons e _ ih =>
    intro m z other here there
    cases other with
    | nil => exact (there ⟨_,e⟩).elim
    | cons f rest =>
      obtain rfl:=e.unique f
      obtain ⟨len,last⟩:=ih rest here there
      exact ⟨congrArg (·+1) len,last⟩

/-- Every input has exactly one stopping length and endpoint. For a
positive source each step preserves positivity and spends at least one
unit of its starting value. -/
theorem terminal (x : ℕ) : ∃! p : ℕ×ℕ, Path p.1 x p.2 ∧ Stopped p.2 := by
  obtain ⟨path,last⟩:=finish_spec x
  refine ⟨finish x,⟨path,last⟩,?_⟩
  rintro ⟨m,z⟩ ⟨other,stop⟩
  obtain ⟨e,h⟩:=other.finished path stop last
  exact Prod.ext e h

#print axioms double_ten
#print axioms return_to_F
#print axioms terminal_run
#print axioms next_spec
#print axioms terminal
end CollatzConjecture.OriginalSignedWallTernaryOverlap
