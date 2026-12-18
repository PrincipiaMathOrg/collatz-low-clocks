import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace CollatzConjecture.KernelSectionTransport

variable {α : Type*}

/-- All subsequences obtained by repeatedly taking the even or odd section. -/
def binarySections (f : ℕ → α) : Set (ℕ → α) :=
  {g | ∃ e r : ℕ, r < 2^e ∧ g = fun n => f (2^e*n+r)}

def BinFinite (f : ℕ → α) : Prop := (binarySections f).Finite

theorem BinFinite.section {f : ℕ → α} (hf : BinFinite f)
    (e r : ℕ) (hr : r < 2^e) : BinFinite (fun n => f (2^e*n+r)) := by
  refine Set.Finite.subset hf ?_
  rintro _ ⟨k,s,hs,rfl⟩
  refine ⟨e+k,2^e*s+r, ?_, ?_⟩
  · rw [pow_add]
    have h := Nat.mul_le_mul_left (2^e) (show s+1≤2^k by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  · funext n
    rw [pow_add]
    exact congrArg f (show 2^e*(2^k*n+s)+r = 2^e*2^k*n+(2^e*s+r) by ring)

/-- Select one of finitely many affine input maps by a fixed residue of the index. -/
theorem BinFinite.piecewiseAffine {f : ℕ → α} (hf : BinFinite f)
    {M : ℕ} (hM : 0<M) (a b : Fin M → ℕ) :
    BinFinite (fun n => f (a ⟨n%M,Nat.mod_lt _ hM⟩ * n + b ⟨n%M,Nat.mod_lt _ hM⟩)) := by
  classical
  let _ : Fintype (binarySections f) := Set.Finite.fintype hf
  let State := (Fin M × Fin M) × (∀ i : Fin M, Fin (a i+b i+1) × binarySections f)
  let _ : Fintype State := by
    dsimp [State]
    infer_instance
  let run (state : State) (n : ℕ) : α :=
    let i : Fin M := ⟨(state.1.1.val*n+state.1.2.val)%M, Nat.mod_lt _ hM⟩
    (state.2 i).2.val (a i*n+(state.2 i).1.val)
  refine (Set.finite_range run).subset ?_
  rintro _ ⟨e,r,hr,rfl⟩
  let offset (i : Fin M) := a i * r + b i
  have power : 0 < (2:ℕ)^e := Nat.two_pow_pos _
  have quotient_lt (i : Fin M) : offset i / 2^e < a i+b i+1 := by
    apply (Nat.div_lt_iff_lt_mul power).2
    have hm := Nat.mul_le_mul_left (a i) (Nat.le_of_lt hr)
    have hb := Nat.le_mul_of_pos_right (b i) power
    dsimp [offset]
    nlinarith
  let state : State :=
    ((⟨2^e%M,Nat.mod_lt _ hM⟩, ⟨r%M,Nat.mod_lt _ hM⟩),
      fun i => (⟨offset i/2^e,quotient_lt i⟩,
        ⟨fun n => f (2^e*n+offset i%2^e),⟨e,_,Nat.mod_lt _ power,rfl⟩⟩))
  refine ⟨state, ?_⟩
  funext n
  let i : Fin M := ⟨(2^e*n+r)%M,Nat.mod_lt _ hM⟩
  have res : (⟨((2^e%M)*n+r%M)%M,Nat.mod_lt _ hM⟩ : Fin M) = i := by
    apply Fin.ext
    dsimp [i]
    simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  change f (2^e*(a _*n+offset _/2^e)+offset _%2^e) =
    f (a i*(2^e*n+r)+b i)
  rw [res]
  congr 1
  have h := Nat.mod_add_div (offset i) (2^e)
  dsimp [offset] at h ⊢
  nlinarith

/-- A digit rule with a self-loop at even and an automatic odd section is automatic. -/
theorem BinFinite.of_even_odd {f g : ℕ → α} (hg : BinFinite g)
    (he : ∀ n, f (2*n)=f n) (ho : ∀ n, f (2*n+1)=g n) : BinFinite f := by
  refine ((Set.finite_singleton f).union hg).subset ?_
  rintro _ ⟨e,r,hr,rfl⟩
  induction e generalizing r with
  | zero =>
    have h : r=0 := by simpa using hr
    subst r
    exact Or.inl (by simp)
  | succ e ih =>
    rw [pow_succ] at hr
    have hq : r/2 < 2^e := by omega
    have index (n : ℕ) : 2^(e+1)*n+r = 2*(2^e*n+r/2)+r%2 := by
      rw [pow_succ]
      have h := Nat.mod_add_div r 2
      nlinarith
    by_cases parity : r%2=0
    · have h : (fun n => f (2^(e+1)*n+r)) = fun n => f (2^e*n+r/2) := by
        funext n
        rw [index, parity, Nat.add_zero, he]
      rw [h]
      exact ih _ hq
    · have odd : r%2=1 := by omega
      exact Or.inr ⟨e,r/2,hq,by
        funext n
        rw [index,odd,ho]⟩

end CollatzConjecture.KernelSectionTransport

#print axioms CollatzConjecture.KernelSectionTransport.BinFinite.section
#print axioms CollatzConjecture.KernelSectionTransport.BinFinite.piecewiseAffine
#print axioms CollatzConjecture.KernelSectionTransport.BinFinite.of_even_odd
