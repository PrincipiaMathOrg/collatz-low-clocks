import Collatz.Ledger.PowerPigeonWindow

/-!
# Varying the coefficients inside a pigeonhole argument

A test can use unboundedly many edges. Count a residue just once for
each test using it, irrespective of how many edges take that residue.
The same successful test works for all shortcut-invariant labels.
-/
namespace CollatzConjecture.PowerPigeon
open PowerPairTransfer (Inv)
open PowerRayDirected (A)
open scoped Classical
noncomputable section
set_option maxRecDepth 44000
set_option maxHeartbeats 20000000

variable {P : ℕ → Prop} {n s i d K : ℕ}

def EqAt (P : ℕ → Prop) (t : ℕ) := P (1+t) ↔ P (1+3*t)

def tests (d : ℕ) (C : ℕ → ℕ → Prop) (r : ℕ) :=
  (Finset.range (2^d)).filter (fun i => ∃ t, C i t ∧ t%2^(d+4)=r)

theorem moving (C : ℕ → ℕ → Prop)
    (t : K*(miss (d+4)).card < 2^d)
    (w : ∀ r ∈ miss (d+4), (tests d C r).card ≤ K) :
    ∃ i<2^d, ∀ n, C i n → ∀ P, PowerPairTransfer.Inv P → EqAt P n := by
  let E:=(miss (d+4)).biUnion (tests d C)
  have h : E.card < (Finset.range (2^d)).card := by
    rw [Finset.card_range]
    calc
      E.card ≤ ∑ r ∈ miss (d+4), (tests d C r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ miss (d+4), K := Finset.sum_le_sum w
      _ = K*(miss (d+4)).card := by simp [Nat.mul_comm]
      _ < 2^d := t
  have y : ¬ Finset.range (2^d) ⊆ E := fun e=>not_le.mpr h (Finset.card_le_card e)
  obtain ⟨i,m,l⟩:=Finset.not_subset.mp y
  refine ⟨i,Finset.mem_range.mp m,fun n a P inv=>?_⟩
  by_contra z
  have b : n%2^(d+4) ∈ miss (d+4) := by
    simpa using absent inv (s:=0) (n:=n) (by simpa [A,EqAt] using z) (d+4)
  exact l (Finset.mem_biUnion.mpr ⟨_,b,Finset.mem_filter.mpr ⟨m,n,a,rfl⟩⟩)

def menu (s d : ℕ) (F : Finset ℕ) (i t : ℕ) :=
  ∃ r ∈ F, t%2^(d+4)=3^(s+i)*r%2^(d+4)

theorem menu_size (F : Finset ℕ) (o : ∀ r ∈ F, r%4≠0) (s d z : ℕ) :
    (tests d (menu s d F) z).card ≤ F.card := by
  have a : ∀ i ∈ tests d (menu s d F) z, ∃ r ∈ F, 3^(s+i)*r%2^(d+4)=z := by
    intro i e
    obtain ⟨t,⟨r,h,l⟩,v⟩:=(Finset.mem_filter.mp e).2
    exact ⟨r,h,l.symm.trans v⟩
  choose! f g b using a
  apply Finset.card_le_card_of_injOn f
  · exact fun i e=>g i e
  · intro i e j m eq
    exact samples s (o _ (g i e)) (Finset.mem_range.mp (Finset.mem_filter.mp e).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp m).1) ((b i e).trans (by rw [eq,b j m]))

theorem cones (K : ℕ) :
    ∃ d : ℕ, ∀ s (F : Finset ℕ), F.card ≤ K → (∀ r ∈ F, r%4≠0) →
    ∃ i<2^d, ∀ P, PowerPairTransfer.Inv P → ∀ k m, 3^k*m%2^(d+4) ∈ F →
    (A P (s+i) (4^k*m) ↔ A P (s+i+1) (4^k*m)) := by
  obtain ⟨d,t⟩:=rare K
  refine ⟨d,fun s F l o=>?_⟩
  obtain ⟨i,p,h⟩:=moving (menu s d F) t (fun z _=>(menu_size F o s d z).trans l)
  refine ⟨i,p,fun P inv k m a=>?_⟩
  have tr (j : ℕ) : A P j (4^k*m) ↔ A P j (3^k*m) := by
    unfold A
    rw [mul_left_comm (3^j) (4^k),PowerRayUniversal.transport inv,mul_left_comm]
  apply (tr _).trans
  refine Iff.trans ?_ (tr _).symm
  have u:=h (3^(s+i)*(3^k*m)) ⟨_,a,by rw [Nat.mul_mod_mod]⟩ P inv
  unfold A
  rw [pow_succ' (3:ℕ) (s+i),mul_assoc]
  exact u

#print axioms moving
#print axioms menu_size
#print axioms cones
end
end CollatzConjecture.PowerPigeon
