import Collatz.Community.Ledger.Row314CompFiveGraph

/-!
Exact reflection of the literal companion-five `Used` relation onto a computable
list of affine rays (part lean-a11ebeea7d96, note n-70479d7353).

`raysAt fuel i` lists, for node `i` of `Row314CompFiveGraph.book`, every primitive
edge form and, through every dependency slot, the child's rays rebased by the
edge's exact `offset`/`stride`. For every `fuel > i`,
`Used i u c ↔ ∃ f ∈ raysAt fuel i, c = value f u`.

This file imports only Community modules. The canonical
`Collatz.Ledger.Row314RecursiveTerminalRays` imports `Collatz.Ledger.Row314BatchSiblingCircuits`,
whose declarations clash with the Community copy in `lake build Collatz.Community`
(check c488a5ec), so a Community file cannot import it.
-/

namespace CollatzConjecture.Row314UsedRayList

open ThreeHeightSixGateCertificates (Form value)
open Row314EnvelopePaths (Claim Edge)
open Row314EnvelopeFootprintBatch (Node)
open Row314CompFiveGraph (book Used)
open Row314CompFiveData (header)
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

/-- The form `f` precomposed with the affine parameter map `u ↦ a + s*u`. -/
def embed (f : Form) (a s : ℕ) : Form := ⟨f.constant+f.slope*a,f.slope*s⟩

theorem value_embed (f : Form) (a s u : ℕ) : value (embed f a s) u = value f (a+s*u) := by
  simp only [value,embed,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

/-- Boolean test that a header entry is the given claim. -/
def sameClaim : Option Claim → Claim → Bool
  | some d', d => decide (d'.form = d.form ∧ d'.fee = d.fee)
  | none, _ => false

theorem sameClaim_iff {o : Option Claim} {d : Claim} : sameClaim o d = true ↔ o = some d := by
  cases o with
  | none => simp [sameClaim]
  | some d' =>
    obtain ⟨f',e'⟩ := d'
    obtain ⟨f,e⟩ := d
    simp [sameClaim]

/-- Rays contributed by one edge of node `n`, given the child ray lists. -/
def edgeRays (rays : ℕ → List Form) (n : Node) (e : Edge) : List Form :=
  match e.prior with
  | none => [e.gate.form]
  | some k =>
    match (n.claims header)[k]? with
    | none => []
    | some d => (n.deps.filter fun j => sameClaim (header j) d).flatMap fun j =>
        (rays j).map fun f => embed f (offset d.form e.gate.form) (stride d.form e.gate.form)

/-- All affine rays of node `i`, unfolding at most `fuel` dependency levels. -/
def raysAt : ℕ → ℕ → List Form
  | 0, _ => []
  | fuel+1, i =>
    match book.get i with
    | none => []
    | some n => n.edges.flatMap (edgeRays (raysAt fuel) n)

/-- Every listed ray is an actual terminal family. -/
theorem used_of_mem : ∀ (fuel i : ℕ) (f : Form), f ∈ raysAt fuel i → ∀ u, Used i u (value f u) := by
  intro fuel
  induction fuel with
  | zero => intro i f h; simp [raysAt] at h
  | succ fuel ih =>
    intro i f h u
    cases found : book.get i with
    | none => simp [raysAt,found] at h
    | some n =>
      simp only [raysAt,found] at h
      obtain ⟨e,mem,hf⟩ := List.mem_flatMap.mp h
      cases prior : e.prior with
      | none =>
        simp only [edgeRays,prior,List.mem_singleton] at hf
        subst hf
        exact Row314AffineTerminals.Terminal.primitive found mem prior
      | some k =>
        cases dep : (n.claims header)[k]? with
        | none => simp [edgeRays,prior,dep] at hf
        | some d =>
          simp only [edgeRays,prior,dep] at hf
          obtain ⟨j,hj,hf'⟩ := List.mem_flatMap.mp hf
          obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf'
          obtain ⟨member,same⟩ := List.mem_filter.mp hj
          have hdr : header j = some d := sameClaim_iff.mp same
          rw [value_embed]
          exact Row314AffineTerminals.Terminal.via found mem prior dep member hdr (ih j g hg _)

/-- Dependencies of a node of the checked book have smaller index. -/
theorem dep_lt {i j : ℕ} {n : Node} (found : book.get i = some n) (member : j ∈ n.deps) : j < i := by
  have deps := (book.valid i n found).2.1
  have hj := List.all_eq_true.mp deps j member
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hj
  omega

/-- Every actual terminal lies on a listed ray, at every sufficient fuel. -/
theorem mem_of_used {i u c : ℕ} (hit : Used i u c) :
    ∀ fuel, i < fuel → ∃ f ∈ raysAt fuel i, c = value f u := by
  induction hit with
  | @primitive i u n e found mem bare =>
    intro fuel lt
    obtain ⟨fuel,rfl⟩ : ∃ m, fuel = m+1 := ⟨fuel-1,by omega⟩
    refine ⟨e.gate.form,?_,rfl⟩
    simp only [raysAt,found]
    exact List.mem_flatMap.mpr ⟨e,mem,by simp [edgeRays,bare]⟩
  | @via i u n e k d j c found mem prior dep member hdr _ ih =>
    intro fuel lt
    obtain ⟨fuel,rfl⟩ : ∃ m, fuel = m+1 := ⟨fuel-1,by omega⟩
    have jlt := dep_lt found member
    obtain ⟨g,hg,hc⟩ := ih fuel (by omega)
    refine ⟨embed g (offset d.form e.gate.form) (stride d.form e.gate.form),?_,?_⟩
    · simp only [raysAt,found]
      refine List.mem_flatMap.mpr ⟨e,mem,?_⟩
      simp only [edgeRays,prior,dep]
      exact List.mem_flatMap.mpr ⟨j,List.mem_filter.mpr ⟨member,sameClaim_iff.mpr hdr⟩,
        List.mem_map.mpr ⟨g,hg,rfl⟩⟩
    · rw [value_embed]
      exact hc

/-- Exact reflection: actual `Used` is evaluation of a listed ray, at any fuel above `i`. -/
theorem used_iff_fuel {i u c fuel : ℕ} (lt : i < fuel) :
    Used i u c ↔ ∃ f ∈ raysAt fuel i, c = value f u := by
  constructor
  · intro hit
    exact mem_of_used hit fuel lt
  · rintro ⟨f,mem,rfl⟩
    exact used_of_mem fuel i f mem u

theorem used_iff {i u c : ℕ} : Used i u c ↔ ∃ f ∈ raysAt (i+1) i, c = value f u :=
  used_iff_fuel (Nat.lt_succ_self i)

/-- Whole terminal sets of two leaves agree when their rebased ray lists agree as sets.
This is the comparison used for equal-`Used` classes in n-377fad264a. -/
theorem used_eq_of_rays {i j a s b t : ℕ}
    (same : ∀ f, f ∈ (raysAt (i+1) i).map (fun g => embed g a s) ↔
      f ∈ (raysAt (j+1) j).map (fun g => embed g b t)) (u c : ℕ) :
    Used i (a+s*u) c ↔ Used j (b+t*u) c := by
  rw [used_iff,used_iff]
  constructor
  · rintro ⟨f,mem,rfl⟩
    obtain ⟨g,hg,eq⟩ := List.mem_map.mp ((same (embed f a s)).mp (List.mem_map.mpr ⟨f,mem,rfl⟩))
    refine ⟨g,hg,?_⟩
    rw [← value_embed,← value_embed g,eq]
  · rintro ⟨g,mem,rfl⟩
    obtain ⟨f,hf,eq⟩ := List.mem_map.mp ((same (embed g b t)).mpr (List.mem_map.mpr ⟨g,mem,rfl⟩))
    refine ⟨f,hf,?_⟩
    rw [← value_embed,← value_embed f,eq]

-- smoke test against the Python replay: node 9 has exactly two distinct rays
theorem rays_nine : (raysAt 10 9).dedup.length = 2 := by decide +kernel

#print axioms used_of_mem
#print axioms mem_of_used
#print axioms used_iff_fuel
#print axioms used_iff
#print axioms used_eq_of_rays
#print axioms rays_nine

end CollatzConjecture.Row314UsedRayList
