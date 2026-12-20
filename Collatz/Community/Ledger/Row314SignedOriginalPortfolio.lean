import Collatz.Community.Ledger.Row314ExactRunCatalogue

namespace CollatzConjecture.Row314SignedOriginalPortfolio
open Row314ExactRunAddresses (SignedRow d h)
abbrev Buyer (u : ℕ) := 82 + 576*u
/-- An original-price theorem on every natural lift of one buyer progression. -/
structure PaidRay (F : ℕ → Prop) where
  first : ℕ
  modulus : ℕ
  original : ∀ k, F (Buyer (first + modulus*k))

def accepts {F : ℕ → Prop} (p : PaidRay F) (r : SignedRow) : Bool :=
  decide (r.start % p.modulus = p.first ∧ r.step % p.modulus = 0)

/-- The union counts each catalogue row once, even when original proofs overlap. -/
def covered {F : ℕ → Prop} (proofs : List (PaidRay F)) : List SignedRow :=
  Row314ExactRunCatalogue.rows.filter (fun r => proofs.any (fun p => accepts p r))

theorem original {F : ℕ → Prop} (proofs : List (PaidRay F)) (r : SignedRow) (listed : r ∈ covered proofs) (n : ℕ) :
    F (Buyer (r.start+r.step*n)) := by
  obtain ⟨ray,_,fits⟩ := List.any_eq_true.mp (List.mem_filter.mp listed).2
  obtain ⟨base,step⟩ := of_decide_eq_true fits
  let u := r.start+r.step*n
  have stride : (r.step*n)%ray.modulus=0 := by rw [Nat.mul_mod,step]; simp
  have residue : u%ray.modulus=ray.first := by
    dsimp [u]; rw [Nat.add_mod,stride,Nat.add_zero,Nat.mod_mod,base]
  have write : ray.first+ray.modulus*(u/ray.modulus)=u := by
    rw [←residue]; exact Nat.mod_add_div _ _
  have paid := ray.original (u/ray.modulus)
  rw [write] at paid
  exact paid

theorem fromFactors {F : ℕ → Prop} (proofs : List (PaidRay F)) (r : SignedRow) (listed : r ∈ covered proofs)
    {u a b : ℕ} (first : 107+729*u=d r*a) (odd : a%2=1) (second : 1+a=h r*(2*b+1)) :
    F (Buyer u) := Row314ExactRunCatalogue.apply_paid (C:=F)
    (List.mem_filter.mp listed).1 (fun n => original proofs r listed n) first odd second

#print axioms original
#print axioms fromFactors
end CollatzConjecture.Row314SignedOriginalPortfolio
