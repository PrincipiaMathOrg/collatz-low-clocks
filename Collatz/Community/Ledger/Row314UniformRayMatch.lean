import Collatz.Community.Ledger.Row314UsedRayList
import Mathlib.Tactic.Linarith

/-!
Exact whole-ray test for literal `Used` (part lean-982648da0853, note n-5d4106f7d2),
built on the landed computable ray list `Row314UsedRayList.raysAt`.

For node `i`, parameter progression `v + s*k` and target form `target`:
* more distinct sample points `k` with `Used i (v+s*k) (value target k)` than there are
  distinct rays of `i` force one ray `f` with `embed f v s = target`;
* hence `(∀ k, Used i (v+s*k) (value target k))` iff some listed ray rebases to `target`,
  and this is a Boolean test the kernel can evaluate (`uniform_used_iff_any`).
Kelvin's version quantifies over `Row314RecursiveTerminalRays.Ray`, whose import closure
cannot enter `Collatz.Community` (n-6c4e56f7a9); here the catalogue is `raysAt (i+1) i`
itself, so no completeness hypothesis is needed.
-/

namespace CollatzConjecture.Row314UniformRayMatch

open ThreeHeightSixGateCertificates (Form value)
open Row314CompFiveGraph (Used)
open Row314UsedRayList (raysAt embed value_embed used_iff used_of_mem)

/-- Two affine forms agreeing at two distinct points are equal. -/
theorem form_eq_of_two {f g : Form} {m n : ℕ} (different : m ≠ n)
    (atM : value f m = value g m) (atN : value f n = value g n) : f = g := by
  rcases f with ⟨a,b⟩
  rcases g with ⟨c,d⟩
  simp only [value] at atM atN
  have mm : (a : ℤ)+b*(m : ℤ) = c+d*(m : ℤ) := by exact_mod_cast atM
  have nn : (a : ℤ)+b*(n : ℤ) = c+d*(n : ℤ) := by exact_mod_cast atN
  have product : ((b : ℤ)-d)*((m : ℤ)-n) = 0 := by
    nlinarith only [mm,nn]
  have factor : (m : ℤ)-n ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast different)
  have coeff : b = d := by
    exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp product).resolve_right factor))
  subst d
  have constant : a = c := Nat.add_right_cancel atM
  subst c
  rfl

/-- More distinct sample points than distinct rays of `i` force one listed ray to
agree with `target` on the whole parameter progression. -/
theorem exists_ray_of_finite_samples {i v s : ℕ} {target : Form} {sample : Finset ℕ}
    (many : (raysAt (i+1) i).toFinset.card < sample.card)
    (hits : ∀ k ∈ sample, Used i (v+s*k) (value target k)) :
    ∃ f ∈ raysAt (i+1) i, embed f v s = target := by
  classical
  by_contra missing
  have pick (k : ℕ) (inside : k ∈ sample) :
      ∃ f ∈ raysAt (i+1) i, value (embed f v s) k = value target k := by
    obtain ⟨f,mem,equal⟩ := used_iff.mp (hits k inside)
    exact ⟨f,mem,by rw [value_embed,← equal]⟩
  let choose (k : ℕ) : Form :=
    if inside : k ∈ sample then Classical.choose (pick k inside) else target
  have chosen {k : ℕ} (inside : k ∈ sample) :
      choose k ∈ raysAt (i+1) i ∧ value (embed (choose k) v s) k = value target k := by
    simpa only [choose,dite_eq_left inside] using Classical.choose_spec (pick k inside)
  have cardinal := Finset.card_le_card_of_injOn (s := sample)
      (t := (raysAt (i+1) i).toFinset) choose
      (fun _ hk => List.mem_toFinset.mpr (chosen hk).1)
      (by
        intro x hx y hy same
        by_contra different
        apply missing
        refine ⟨choose x,(chosen hx).1,?_⟩
        apply form_eq_of_two different (chosen hx).2
        simpa only [same] using (chosen hy).2)
  exact (Nat.not_le_of_lt many) cardinal

/-- Uniform `Used` along a parameter progression is exactly a listed ray that
rebases to the target form. -/
theorem uniform_used_iff_ray {i v s : ℕ} {target : Form} :
    (∀ k, Used i (v+s*k) (value target k)) ↔ ∃ f ∈ raysAt (i+1) i, embed f v s = target := by
  constructor
  · intro found
    refine exists_ray_of_finite_samples (sample := Finset.range ((raysAt (i+1) i).length+1))
      ?_ (fun k _ => found k)
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (List.toFinset_card_le _)
  · rintro ⟨f,mem,rfl⟩ k
    rw [value_embed]
    exact used_of_mem _ _ f mem _

/-- The same test as a Boolean the kernel can evaluate for a given node. -/
theorem uniform_used_iff_any {i v s : ℕ} {target : Form} :
    (∀ k, Used i (v+s*k) (value target k)) ↔
      ((raysAt (i+1) i).any fun f => decide (embed f v s = target)) = true := by
  rw [uniform_used_iff_ray,List.any_eq_true]
  simp only [decide_eq_true_eq]

/-- Finite exclusion: if no listed ray rebases to `target`, then `Used` fails at
some point of every sample set larger than the number of distinct rays. -/
theorem not_uniform_of_any {i v s : ℕ} {target : Form}
    (absent : ((raysAt (i+1) i).any fun f => decide (embed f v s = target)) = false)
    {sample : Finset ℕ} (many : (raysAt (i+1) i).toFinset.card < sample.card) :
    ∃ k ∈ sample, ¬Used i (v+s*k) (value target k) := by
  by_contra all
  push_neg at all
  obtain ⟨f,mem,eq⟩ := exists_ray_of_finite_samples many all
  have : ((raysAt (i+1) i).any fun f => decide (embed f v s = target)) = true :=
    List.any_eq_true.mpr ⟨f,mem,decide_eq_true eq⟩
  rw [absent] at this
  exact Bool.false_ne_true this

#print axioms form_eq_of_two
#print axioms exists_ray_of_finite_samples
#print axioms uniform_used_iff_ray
#print axioms uniform_used_iff_any
#print axioms not_uniform_of_any

end CollatzConjecture.Row314UniformRayMatch
