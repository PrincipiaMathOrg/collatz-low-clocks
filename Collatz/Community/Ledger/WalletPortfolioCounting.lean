import Mathlib

namespace CollatzConjecture.WalletPortfolioCounting

variable {α : Type*}

def Free (back : α → α) (height : α → ℕ) (x : α) : Prop :=
  ∀ j : ℕ, 0 < j → height (back^[j] x) ≠ height x+j

theorem representative (back : α → α) (height : α → ℕ) (r : ℕ)
    (cap : ∀ x, height x ≤ r) (x : α) :
    ∃ d : ℕ, height (back^[d] x)=height x+d ∧ Free back height (back^[d] x) := by
  classical
  let S := (Finset.range (r+1)).filter (fun j => height (back^[j] x)=height x+j)
  have zero : 0∈S := by simp [S]
  let d := S.max' ⟨0,zero⟩
  have member : d∈S := S.max'_mem _
  have eq := (Finset.mem_filter.mp member).2
  refine ⟨d,eq,?_⟩
  intro j pos collide
  have joined : height (back^[j+d] x)=height x+(j+d) := by
    rw [Function.iterate_add_apply,collide,eq]
    omega
  have size := cap (back^[j+d] x)
  have big : j+d∈S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),joined⟩
  have small : j+d≤d := Finset.le_max' S _ big
  omega

theorem count [Fintype α] (back : α → α) (inject : Function.Injective back)
    (height : α → ℕ) (r : ℕ) (cap : ∀ x, height x ≤ r) (k : ℕ) :
    @Fintype.card {x // height x=k} (Fintype.ofFinite _) ≤
      @Fintype.card {x // Free back height x} (Fintype.ofFinite _) := by
  classical
  letI : Fintype {x // height x=k} := Fintype.ofFinite _
  letI : Fintype {x // Free back height x} := Fintype.ofFinite _
  choose D eq free using representative back height r cap
  let embed (x : {x // height x=k}) : {y // Free back height y} :=
    ⟨back^[D x.1] x.1,free x.1⟩
  apply Fintype.card_le_of_injective embed
  intro x y h
  have same := congrArg Subtype.val h
  change back^[D x.1] x.1=back^[D y.1] y.1 at same
  have ex:=eq x.1
  have ey:=eq y.1
  rw [x.property] at ex
  rw [y.property] at ey
  rw [same] at ex
  have ed : D x.1=D y.1 := by omega
  rw [ed] at same
  exact Subtype.ext ((inject.iterate _) same)

#print axioms representative
#print axioms count
end CollatzConjecture.WalletPortfolioCounting
