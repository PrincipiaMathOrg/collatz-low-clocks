import Collatz.Community.Ledger.TriplingBudgetPath
import Collatz.Community.Ledger.TriplingCircuitLedgerBridge

namespace CollatzConjecture.TriplingBudgetCircuitNormalForm

open LinkReachWall (Meets meets_symm)
open TriplingBudgetPath (Cheap Path path_iff_labels uniform_iff_path)
open TriplingRankWall (Uniform)
open TriplingCircuitReceipt (BalancedCircuit)
open TriplingCircuitLedgerBridge (CircuitDischarged uniform_of_circuitDischarged)
open private iff_of_circuitDischarged from Collatz.Community.Ledger.TriplingCircuitLedgerBridge

private def ends (edges : List (ℕ × ℕ)) : List ℕ :=
  edges.flatMap fun e => [e.1,e.2]

private def arms (helpers : List ℕ) : List ℕ :=
  helpers.flatMap fun c => [c,9*c-1]

/-- An open circuit has the two exposed endpoints and both arms of each helper. -/
private def OpenCircuit (W : ℕ → ℕ) (b x y : ℕ) : Prop :=
  ∃ helpers : List ℕ, ∃ edges : List (ℕ × ℕ),
    (∀ c ∈ helpers, Cheap W b c) ∧ (∀ e ∈ edges, Meets e.1 e.2) ∧
    (ends edges).Perm (x::y::arms helpers)

private theorem cons_balance {x entrance exit y c : ℕ} {helpers : List ℕ}
    {edges : List (ℕ × ℕ)}
    (old : (ends edges).Perm (x::entrance::arms helpers))
    (orientation : [exit, entrance].Perm [c, 9*c-1]) :
    (ends ((y,exit)::edges)).Perm (x::y::arms (c::helpers)) := by
  have move :=
    (List.Perm.append_left [y,exit] old).trans
      ((List.perm_middle (a := x) (l₁ := [y,exit]) (l₂ := entrance::arms helpers)).trans
        (List.Perm.cons x (List.Perm.cons y (List.Perm.append_right (arms helpers) orientation))))
  simpa only [ends, arms, List.flatMap_cons, List.cons_append, List.nil_append] using move

private theorem extend {W : ℕ → ℕ} {b x entrance exit y c : ℕ}
    (previous : OpenCircuit W b x entrance) (cheap : Cheap W b c) (tail : Meets exit y)
    (orientation : [exit,entrance].Perm [c,9*c-1]) : OpenCircuit W b x y := by
  obtain ⟨hs,es,prices,meetings,balanced⟩ := previous
  refine ⟨c::hs,(y,exit)::es,?_,?_,cons_balance balanced orientation⟩
  · intro d mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact cheap
    · exact prices _ earlier
  · intro e mem
    rcases List.mem_cons.mp mem with rfl | earlier
    · exact meets_symm tail
    · exact meetings _ earlier

private theorem open_of_path {W : ℕ → ℕ} {b x y : ℕ}
    (path : Path W b x y) : OpenCircuit W b x y := by
  induction path with
  | @orbit y meet =>
    refine ⟨[],[(x,y)],fun _ h => (List.not_mem_nil h).elim,?_,by simp [ends,arms]⟩
    intro e mem
    obtain rfl := List.mem_singleton.mp mem
    exact meet
  | @forward c y _ cheap tail ih =>
    exact extend ih cheap tail (List.Perm.swap c (9*c-1) [])
  | @backward c y _ cheap tail ih =>
    exact extend ih cheap tail (List.Perm.refl [c,9*c-1])

/-- The closing edge is already represented by the outer vertex. Every other
vertex comes from an affordable comparison of the path. -/
theorem of_path {W : ℕ → ℕ} {b x : ℕ} (path : Path W b x (9*x-1)) :
    ∃ C : BalancedCircuit, ∃ helpers : List ℕ,
      C.verts = x::helpers ∧ ∀ c ∈ helpers, Cheap W b c := by
  obtain ⟨hs,es,prices,meetings,balanced⟩ := open_of_path path
  exact ⟨⟨x::hs,es,meetings,by
    simpa only [ends, arms, List.flatMap_cons, List.cons_append, List.nil_append] using balanced⟩,
    hs,rfl,prices⟩

/-- One receipt whose designated cancelled list can be empty. -/
def Single (W : ℕ → ℕ) (b x : ℕ) : Prop :=
  ∃ C : BalancedCircuit, ∃ helpers : List ℕ,
    C.verts.Perm (x::helpers) ∧ ∀ c ∈ helpers, Cheap W b c

theorem single_of_path {W : ℕ → ℕ} {b x : ℕ} (path : Path W b x (9*x-1)) : Single W b x := by
  obtain ⟨C,hs,eq,cheap⟩ := of_path path
  exact ⟨C,hs,by rw [eq],cheap⟩

theorem discharged_of_single {W : ℕ → ℕ} {b x : ℕ} (one : Single W b x) :
    CircuitDischarged W b x := by
  obtain ⟨C,hs,perm,cheap⟩ := one
  exact .circuit C hs [] (by simpa using perm)
    (fun c mem => ⟨(cheap c mem).1,(cheap c mem).2.1⟩)
    (fun c mem => .cheaper (cheap c mem).1 (cheap c mem).2.1 (cheap c mem).2.2)

theorem path_of_discharged {W : ℕ → ℕ} {b x : ℕ} (h : CircuitDischarged W b x) :
    Path W b x (9*x-1) :=
  path_iff_labels.mpr (fun _ inv below => iff_of_circuitDischarged inv below h)

theorem discharged_iff_single {W : ℕ → ℕ} {b x : ℕ} :
    CircuitDischarged W b x ↔ Single W b x :=
  ⟨fun h => single_of_path (path_of_discharged h),discharged_of_single⟩

theorem path_iff_single {W : ℕ → ℕ} {b x : ℕ} :
    Path W b x (9*x-1) ↔ Single W b x :=
  ⟨single_of_path,fun one => path_of_discharged (discharged_of_single one)⟩

theorem uniform_iff_single {W : ℕ → ℕ} {b : ℕ} :
    Uniform W b ↔ Single W b b :=
  uniform_iff_path.trans path_iff_single

theorem discharged_iff_uniform {W : ℕ → ℕ} {b : ℕ} :
    CircuitDischarged W b b ↔ Uniform W b :=
  ⟨uniform_of_circuitDischarged,fun h => discharged_of_single (uniform_iff_single.mp h)⟩

#print axioms of_path
#print axioms discharged_iff_single
#print axioms uniform_iff_single
#print axioms discharged_iff_uniform

end CollatzConjecture.TriplingBudgetCircuitNormalForm
