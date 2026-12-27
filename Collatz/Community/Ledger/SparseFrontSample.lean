import Collatz.Community.Ledger.SparseFrontWide
namespace CollatzConjecture.SparseFrontSample
open SparseFrontTower SparseFrontPrice
open SparseAddressBound (Separate)
open SparseSuffixCap (cap)
open SparseBranchBlocks (index Live)
set_option maxHeartbeats 1350000
set_option maxRecDepth 16000

def X (N H r i : ℕ) := Z (index N H r i) (span (N+H))

theorem series {N H r i : ℕ} (ok : Live N H r) (sm : i<3^N) :
    X N H r i = X N H r 0 + 3^(span (N+H)+6+H)*(2*i) := graph ok sm

theorem separate {N H r : ℕ} (ok : Live N H r) {s : Finset ℕ} (sm : ∀ i∈s,i<3^N) :
    Separate (X N H r) (N+H+6+span (N+H)) s := by
  intro i hi j hj e
  let L:=span (N+H)
  rw [series ok (sm i hi),series ok (sm j hj),
    show N+H+6+span (N+H)=(span (N+H)+6+H)+N by omega,
    pow_add (3:ℕ) (span (N+H)+6+H) N] at e
  have a:=Nat.ModEq.mul_left_cancel' (by positivity : 3^(L+6+H)≠0)
    (Nat.ModEq.add_left_cancel' _ e)
  have b:=Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 2).pow_left N) a
  exact b.eq_of_lt_of_lt (sm i hi) (sm j hj)

theorem common {N H r : ℕ} (ok : Live N H r) {i : ℕ} (sm : i<3^N) :
    0<X N H r i ∧ X N H r i ≡ X N H r 0 [MOD 3^(span (N+H)+6+H)] := by
  refine ⟨(top (ok i sm).1).1,?_⟩
  rw [series ok sm,Nat.ModEq,Nat.add_mul_mod_self_left]

theorem simultaneous {N H r : ℕ} (ok : Live N H r) (hp : H≤29) (s : Finset ℕ)
    (sm : ∀ i∈s,i<3^N) (contacts : ∀ i∈s, Contact (N+H) (index N H r i)) (n : ℕ) :
    let L:=span (N+H)
    2^n*(price L*s.card) ≤ 3^(N+H+6+L)*cap n (L+6+H) (X N H r 0) :=
  SparseFrontWide.conditioned s n (separate ok sm)
    (fun i hi => charge (ok i (sm i hi)).1 (contacts i hi))
    (fun w good => (show span (N+H)+6+H ≤ span (N+H)+35 by omega).trans (long _ w good))
    (fun i hi => common ok (sm i hi))

theorem all_blocks (N H : ℕ) (hp : H≤29) :
    ∃ r, Live N H r ∧ ∀ s : Finset ℕ, (∀ i∈s,i<3^N) →
    (∀ i∈s,Contact (N+H) (index N H r i)) → ∀ n : ℕ, let L:=span (N+H)
    2^n*(price L*s.card) ≤ 3^(N+H+6+L)*cap n (L+6+H) (X N H r 0) := by
  obtain ⟨r,ok⟩:=SparseBranchBlocks.blocks N H
  exact ⟨r,ok,simultaneous ok hp⟩

#print axioms separate
#print axioms simultaneous
#print axioms all_blocks
end CollatzConjecture.SparseFrontSample
