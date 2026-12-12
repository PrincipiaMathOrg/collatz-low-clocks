import Mathlib.Data.Nat.ModEq
import Collatz.Community.Ledger.Row314EnvelopeLocate

/-! Exact rays and symbolic execution of the binary and ternary selectors of
@uimspeedrun. Inputs and outputs include their initial points. -/

namespace CollatzConjecture.Row314Selected
abbrev Ray := ℕ × ℕ
def atN (r : Ray) (u : ℕ) : ℕ := r.1 + r.2*u
def push (a s : ℕ) (r : Ray) : Ray := (a+s*r.1,s*r.2)
theorem at_push (a s : ℕ) (r : Ray) (u : ℕ) : atN (push a s r) u = a+s*atN r u := by
  simp [atN,push,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
abbrev Site := ℕ × Ray
abbrev Walk := Ray → List Site
abbrev Plans := Array Walk
def Has (xs : List Site) (i v : ℕ) : Prop := ∃ r : Ray, (i,r) ∈ xs ∧ ∃ u, atN r u = v
def Covers (xs : List Ray) (c : ℕ) : Prop := ∃ r ∈ xs, ∃ u, atN r u = c
end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

/-- Refine a ray to the requested remainder and return its quotient rays. -/
def splitR (r : Ray) (m b : ℕ) : List Ray :=
  if r.2 % m = 0 then
    if r.1 % m = b then [(r.1 / m, r.2 / m)] else []
  else
    (List.range m).filterMap fun c =>
      if atN r c % m = b then some (atN r c / m, r.2) else none

private theorem split_flat_at (r : Ray) {m : ℕ} (hm : 0 < m)
    (flat : r.2 % m = 0) (u : ℕ) :
    atN r u % m = r.1 % m ∧ atN r u / m = atN (r.1 / m, r.2 / m) u := by
  obtain ⟨k, h⟩ := Nat.dvd_of_mod_eq_zero flat
  change (r.1 + r.2 * u) % m = r.1 % m ∧
    (r.1 + r.2 * u) / m = r.1 / m + (r.2 / m) * u
  rw [h, Nat.mul_assoc, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hm]
  have quot : m * k / m = k := by rw [Nat.mul_comm, Nat.mul_div_cancel _ hm]
  rw [quot]
  exact ⟨rfl, rfl⟩

private theorem split_period_at (r : Ray) {m : ℕ} (hm : 0 < m) (c u : ℕ) :
    atN r (c + m * u) % m = atN r c % m ∧
      atN r (c + m * u) / m = atN (atN r c / m, r.2) u := by
  have step : atN r (c + m * u) = atN r c + m * (r.2 * u) := by
    unfold atN
    rw [Nat.mul_add, Nat.mul_left_comm r.2 m u, Nat.add_assoc]
  rw [step, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hm]
  exact ⟨rfl, rfl⟩

theorem split_spec (r : Ray) {m : ℕ} (hm : 0 < m) (b v : ℕ) :
    Covers (splitR r m b) v ↔ ∃ u, atN r u % m = b ∧ atN r u / m = v := by
  by_cases flat : r.2 % m = 0
  · rw [splitR, ite_eq_left flat]
    by_cases rem : r.1 % m = b
    · rw [ite_eq_left rem]
      constructor
      · rintro ⟨q, mem, u, eq⟩
        obtain rfl := List.mem_singleton.mp mem
        obtain ⟨hrem, hquot⟩ := split_flat_at r hm flat u
        exact ⟨u, hrem.trans rem, hquot.trans eq⟩
      · rintro ⟨u, _, eq⟩
        exact ⟨_, List.mem_singleton.mpr rfl, u,
          (split_flat_at r hm flat u).2.symm.trans eq⟩
    · rw [ite_eq_right rem]
      constructor
      · rintro ⟨q, mem, _⟩
        exact (List.not_mem_nil mem).elim
      · rintro ⟨u, hrem, _⟩
        exact (rem ((split_flat_at r hm flat u).1.symm.trans hrem)).elim
  rw [splitR, ite_eq_right flat]
  constructor
  · rintro ⟨q, mem, u, eq⟩
    obtain ⟨c, _, found⟩ := List.mem_filterMap.mp mem
    split at found
    next rem =>
      obtain rfl := Option.some.inj found.symm
      obtain ⟨hrem, hquot⟩ := split_period_at r hm c u
      exact ⟨c + m*u, hrem.trans rem, hquot.trans eq⟩
    next => simp at found
  · rintro ⟨u, hrem, hquot⟩
    let c := u % m
    let w := u / m
    have hu : c + m*w = u := Nat.mod_add_div u m
    obtain ⟨rem, quot⟩ := split_period_at r hm c w
    rw [hu] at rem quot
    exact ⟨_, List.mem_filterMap.mpr ⟨c, List.mem_range.mpr (Nat.mod_lt u hm),
      ite_eq_left (rem.symm.trans hrem)⟩, w, quot.symm.trans hquot⟩

end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

/-- Test actual membership in a ray, including its first value.
For stride zero, the remainder test requires equality with the first value. -/
def occurs (r : Ray) (c : ℕ) : Bool :=
  decide (r.1 ≤ c ∧ (c - r.1) % r.2 = 0)

theorem occurs_iff (r : Ray) (c : ℕ) :
    occurs r c = true ↔ ∃ u, atN r u = c := by
  simp only [occurs, decide_eq_true_eq]
  constructor
  · rintro ⟨lower, residue⟩
    obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero residue
    exact ⟨u, by rw [atN, ←hu, Nat.add_sub_of_le lower]⟩
  · rintro ⟨u, rfl⟩
    exact ⟨Nat.le_add_right _ _, by simp [atN]⟩

def possible (xs : List Ray) (c : ℕ) : Bool :=
  xs.any (fun r => occurs r c)

theorem possible_iff (xs : List Ray) (c : ℕ) :
    possible xs c = true ↔ Covers xs c := by
  simp only [possible, Covers, List.any_eq_true, occurs_iff]

end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

def H1Ray (r : Ray) : Prop := r.1 % 576 = 82 ∧ r.2 % 576 = 0

def normalize (r : Ray) : Ray := (r.1 / 576, r.2 / 576)

theorem at_eq_h1 {r : Ray} (phase : H1Ray r) (u : ℕ) :
    atN r u = 82 + 576 * atN (normalize r) u := by
  obtain ⟨base, step⟩ := phase
  have a : r.1 = 82 + 576 * (r.1 / 576) := by omega
  have s : r.2 = 576 * (r.2 / 576) := by omega
  conv =>
    lhs
    unfold atN
    rw [a, s]
  simp only [atN, normalize, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem covers_normalize_iff (xs : List Ray) (phase : ∀ r ∈ xs, H1Ray r) (q : ℕ) :
    Covers (xs.map normalize) q ↔ Covers xs (82 + 576 * q) := by
  constructor
  · rintro ⟨r', hr', u, hu⟩
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    refine ⟨r, hr, u, ?_⟩
    rw [at_eq_h1 (phase r hr) u, hu]
  · rintro ⟨r, hr, u, hu⟩
    refine ⟨normalize r, List.mem_map.mpr ⟨r, hr, rfl⟩, u, ?_⟩
    rw [at_eq_h1 (phase r hr) u] at hu
    omega

theorem disjoint_normalize_iff (xs : List Ray) (phase : ∀ r ∈ xs, H1Ray r)
    (s : Ray) (hs : H1Ray s) :
    (∀ v, ¬ Covers (xs.map normalize) (atN (normalize s) v)) ↔
      ∀ v, ¬ Covers xs (atN s v) := by
  refine forall_congr' (fun v => not_congr ?_)
  rw [at_eq_h1 hs v]
  exact covers_normalize_iff xs phase _

end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

open Row314EnvelopeLocate (Contact Directory)

def Correct (f : ℕ → Option Contact) (p : Walk) : Prop :=
  ∀ r i v, Has (p r) i v ↔
    ∃ u z, f (atN r u) = some z ∧ z.index = i ∧ z.parameter = v

def Aligned (early : Directory) (plans : Plans) : Prop :=
  early.size = plans.size ∧ ∀ j : ℕ,
    match early[j]?, plans[j]? with
    | some f, some p => Correct f p
    | none, none => True
    | _, _ => False

theorem nil_aligned : Aligned #[] #[] := by
  simp [Aligned]

theorem push_aligned {early : Directory} {plans : Plans} {f : ℕ → Option Contact} {p : Walk}
    (ok : Aligned early plans) (new : Correct f p) : Aligned (early.push f) (plans.push p) := by
  refine ⟨by simpa only [Array.size_push] using congrArg (fun n : ℕ => n + 1) ok.1, ?_⟩
  intro j
  rw [Array.getElem?_push, Array.getElem?_push, ← ok.1]
  by_cases last : j = early.size
  · simpa only [ite_eq_left last] using new
  · simpa only [ite_eq_right last] using ok.2 j

end CollatzConjecture.Row314Selected

namespace CollatzConjecture.Row314Selected

open Row314EnvelopePaths (Claim)
open Row314EnvelopeSelector (Header Tree)
open Row314EnvelopeFootprintCover (sub)
open Row314EnvelopeLocate (Contact Directory locate)
open private parameter from Collatz.Community.Ledger.Row314EnvelopeLocate
open private offset stride from Collatz.Community.Ledger.Row224HeightThreeDAG

def rebased (d n : Claim) : Ray → Ray :=
  push (offset d.form n.form) (stride d.form n.form)

theorem at_rebased (d n : Claim) (r : Ray) (u : ℕ) :
    atN (rebased d n r) u = parameter d n (atN r u) :=
  at_push _ _ r u

def branch (p : Walk) (r : Ray) (m b : ℕ) : List Site :=
  (splitR r m b).flatMap p

/-- Execute an original choice tree on an entire incoming parameter ray.
At a reference, compose with the referenced selector at its actual input. -/
def traceTree (header : Header) (prior : Array Claim) (plans : Plans) :
    Tree → Claim → Walk
  | .leaf j, n, r => match header j with
      | some d => [(j, rebased d n r)]
      | none => []
  | .prior j, n, r => match prior[j]?, plans[j]? with
      | some d, some p => p (rebased d n r)
      | _, _ => []
  | .two lo hi, n, r =>
      branch (traceTree header prior plans lo (sub n 0 2)) r 2 0 ++
      branch (traceTree header prior plans hi (sub n 1 2)) r 2 1
  | .three lo mid hi, n, r =>
      branch (traceTree header prior plans lo (sub n 0 3)) r 3 0 ++
      branch (traceTree header prior plans mid (sub n 1 3)) r 3 1 ++
      branch (traceTree header prior plans hi (sub n 2 3)) r 3 2

theorem has_append (xs ys : List Site) (i v : ℕ) :
    Has (xs ++ ys) i v ↔ Has xs i v ∨ Has ys i v := by
  simp only [Has, List.mem_append, or_and_right, exists_or]

private def Output (f : ℕ → Option Contact) (x i v : ℕ) : Prop :=
  ∃ z, f x = some z ∧ z.index = i ∧ z.parameter = v

private theorem has_branch {p : Walk} {f : ℕ → Option Contact} (ok : Correct f p)
    (r : Ray) {m : ℕ} (hm : 0 < m) (b i v : ℕ) :
    Has (branch p r m b) i v ↔
      ∃ u, atN r u % m = b ∧ Output f (atN r u / m) i v := by
  constructor
  · rintro ⟨q,mem,w,hw⟩
    obtain ⟨s,hs,hq⟩ := List.mem_flatMap.mp mem
    obtain ⟨t,z,hz⟩ := (ok s i v).mp ⟨q,hq,w,hw⟩
    obtain ⟨u,hb,he⟩ := (split_spec r hm b (atN s t)).mp ⟨s,hs,t,rfl⟩
    exact ⟨u,hb,by rw [he]; exact ⟨z,hz⟩⟩
  · rintro ⟨u,hb,z,hz⟩
    obtain ⟨s,hs,t,he⟩ := (split_spec r hm b (atN r u / m)).mpr ⟨u,hb,rfl⟩
    obtain ⟨q,hq,hit⟩ := (ok s i v).mpr ⟨t,z,by rw [he]; exact hz⟩
    exact ⟨q,List.mem_flatMap.mpr ⟨s,hs,hq⟩,hit⟩

/-- Exact in both directions, including selectors entered at a nontrivial subray. -/
theorem trace_correct (header : Header) (prior : Array Claim) {early : Directory}
    {plans : Plans} (ok : Aligned early plans) (tree : Tree) (n : Claim) :
    Correct (locate header prior early tree n) (traceTree header prior plans tree n) := by
  induction tree generalizing n with
  | leaf j =>
    intro r i v
    cases hj : header j with
    | none => simp [traceTree, locate, hj, Has]
    | some d =>
      simp only [traceTree, locate, hj, Has, List.mem_singleton, Prod.mk.injEq,
        Option.map_some, Option.some.injEq]
      constructor
      · rintro ⟨_,⟨rfl,rfl⟩,u,hu⟩
        exact ⟨u,_,rfl,rfl,(at_rebased _ _ _ _).symm.trans hu⟩
      · rintro ⟨u,_,rfl,rfl,rfl⟩
        exact ⟨_,⟨rfl,rfl⟩,u,at_rebased _ _ _ _⟩
  | prior j =>
    intro r i v
    have compat := ok.2 j
    cases hd : prior[j]? with
    | none => simp [traceTree, locate, hd, Has]
    | some d =>
      cases hf : early[j]? <;> cases hp : plans[j]? <;>
        simp only [hf,hp] at compat
      · simp [traceTree, locate, hd, hf, hp, Has]
      · simpa only [traceTree, locate, hd, hf, hp, at_rebased] using
          compat (rebased d n r) i v
  | two lo hi low high =>
    intro r i v
    rw [traceTree, has_append, has_branch (low _) r (by decide),
      has_branch (high _) r (by decide)]
    constructor
    · rintro (⟨u,h,z,hz⟩ | ⟨u,h,z,hz⟩)
      · exact ⟨u,z,by simpa only [locate,ite_eq_left h] using hz⟩
      · have no : atN r u % 2 ≠ 0 := by omega
        exact ⟨u,z,by simpa only [locate,ite_eq_right no] using hz⟩
    · rintro ⟨u,z,hz⟩
      by_cases h : atN r u % 2 = 0
      · exact Or.inl ⟨u,h,z,by simpa only [locate,ite_eq_left h] using hz⟩
      · exact Or.inr ⟨u,by omega,z,by simpa only [locate,ite_eq_right h] using hz⟩
  | three lo mid hi low middle high =>
    intro r i v
    rw [traceTree, has_append, has_append, has_branch (low _) r (by decide),
      has_branch (middle _) r (by decide), has_branch (high _) r (by decide)]
    constructor
    · rintro ((⟨u,h,z,hz⟩ | ⟨u,h,z,hz⟩) | ⟨u,h,z,hz⟩)
      · exact ⟨u,z,by simpa only [locate,ite_eq_left h] using hz⟩
      · have no : atN r u % 3 ≠ 0 := by omega
        exact ⟨u,z,by simpa only [locate,ite_eq_right no,ite_eq_left h] using hz⟩
      · have no : atN r u % 3 ≠ 0 := by omega
        have no' : atN r u % 3 ≠ 1 := by omega
        exact ⟨u,z,by simpa only [locate,ite_eq_right no,ite_eq_right no'] using hz⟩
    · rintro ⟨u,z,hz⟩
      by_cases h : atN r u % 3 = 0
      · exact Or.inl (Or.inl ⟨u,h,z,by simpa only [locate,ite_eq_left h] using hz⟩)
      by_cases h' : atN r u % 3 = 1
      · exact Or.inl (Or.inr ⟨u,h',z,by simpa only [locate,ite_eq_right h,ite_eq_left h'] using hz⟩)
      · exact Or.inr ⟨u,by omega,z,by simpa only [locate,ite_eq_right h,ite_eq_right h'] using hz⟩

#print axioms trace_correct
end CollatzConjecture.Row314Selected
