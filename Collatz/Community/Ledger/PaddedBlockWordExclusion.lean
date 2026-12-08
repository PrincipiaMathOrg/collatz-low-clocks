import Collatz.Community.Ledger.PaddedThreeBlockCycles
import Collatz.Ledger.CycleRealization

/-! Direct cycle-root consumer of the accepted arbitrary-prefix three-block
family theorem. This closes its finite-list/periodic-boundary assembly only;
no new family, general cycle exclusion, or literature novelty is claimed.
Original spacing and three-block data: Joshua Alsalihi. GPT-6.1-Sol. -/
namespace CollatzConjecture.PaddedBlockWordExclusion
open PaddedThreeBlockCycles
set_option autoImplicit false

def word (P : List ℕ) (cs : List (Fin 3)) : List ℕ :=
  cs.flatMap (fun c => P++tail c)

private def boundary (P : List ℕ) (cs : List (Fin 3)) (i : ℕ) : ℕ :=
  cycleValue (word P (cs.drop i)++word P (cs.take i))

private theorem split_word (P : List ℕ) (cs : List (Fin 3)) (i : ℕ) :
    word P cs=word P (cs.take i)++word P (cs.drop i) := by
  unfold word
  rw [←List.flatMap_append,List.take_append_drop]

private theorem split_affine {u v : List ℕ} {x z : ℕ}
    (h : AffineWord (u++v) x z) :
    ∃ y, AffineWord u x y ∧ AffineWord v y z := by
  induction u generalizing x with
  | nil => exact ⟨x,AffineWord.nil x,h⟩
  | cons a u ih =>
      cases h with
      | cons hstep hrest =>
          obtain ⟨y,hy,hv⟩ := ih hrest
          exact ⟨y,AffineWord.cons hstep hy,hv⟩

private theorem endpoint_unique {u : List ℕ} {x y z : ℕ}
    (h : AffineWord u x y) (h' : AffineWord u x z) : y=z := by
  exact Nat.mul_left_cancel (by positivity : 0<(2:ℕ)^u.sum)
    ((affineWord_formula h).trans (affineWord_formula h').symm)

private theorem prefix_path (P : List ℕ) (cs : List (Fin 3))
    (hd : 0<cycleDenominator (word P cs))
    (hi : (cycleRoot (word P cs)).den=1) (i : ℕ) :
    AffineWord (word P (cs.take i)) (cycleValue (word P cs)) (boundary P cs i) := by
  have hs := split_word P cs i
  have hd' : 0<cycleDenominator (word P (cs.take i)++word P (cs.drop i)) := by
    rw [←hs]
    exact hd
  have hi' : (cycleRoot (word P (cs.take i)++word P (cs.drop i))).den=1 := by
    rw [←hs]
    exact hi
  dsimp only [boundary]
  simpa only [←hs] using
    affineWord_prefix_of_integral_root (word P (cs.take i)) (word P (cs.drop i)) hd' hi'

private theorem boundary_step (P : List ℕ) (cs : List (Fin 3))
    (hd : 0<cycleDenominator (word P cs))
    (hi : (cycleRoot (word P cs)).den=1) (i : ℕ) (hr : i<cs.length) :
    AffineWord (P++tail cs[i]) (boundary P cs i) (boundary P cs (i+1)) := by
  have htake : word P (cs.take (i+1))=word P (cs.take i)++(P++tail cs[i]) := by
    unfold word
    rw [List.take_succ_eq_append_getElem hr,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hh := prefix_path P cs hd hi (i+1)
  rw [htake] at hh
  obtain ⟨y,hy,hstep⟩ := split_affine hh
  have he : y=boundary P cs i := endpoint_unique hy (prefix_path P cs hd hi i)
  simpa only [he] using hstep

private theorem boundary_next_mod (P : List ℕ) (cs : List (Fin 3))
    (r : ℕ) (hr : r<cs.length) :
    boundary P cs ((r+1)%cs.length)=boundary P cs (r+1) := by
  by_cases h : r+1=cs.length
  · rw [h,Nat.mod_self]
    simp [boundary,word]
  · rw [Nat.mod_eq_of_lt (by omega : r+1<cs.length)]

/-- Direct all-word integrality exclusion. The caller supplies only the actual
word family, positive cycle denominator, and two differing block positions. -/
theorem denominator_ne_one (P : List ℕ) (cs : List (Fin 3))
    (i j : Fin cs.length) (hmix : cs.get i≠cs.get j)
    (hd : 0<cycleDenominator (word P cs)) :
    (cycleRoot (word P cs)).den≠1 := by
  intro hi
  have hn : 0<cs.length := Nat.zero_lt_of_lt i.isLt
  let x := fun m => boundary P cs (m%cs.length)
  let choice := fun m => cs.get ⟨m%cs.length,Nat.mod_lt m hn⟩
  have hperiod : ∀ m, x (m+cs.length)=x m := by
    intro m
    dsimp only [x]
    rw [Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
  have hword : ∀ m, AffineWord (P++tail (choice m)) (x m) (x (m+1)) := by
    intro m
    dsimp only [x,choice]
    have hnext : (m+1)%cs.length=(m%cs.length+1)%cs.length := by
      simp only [Nat.add_mod,Nat.mod_mod]
    rw [hnext,boundary_next_mod P cs (m%cs.length) (Nat.mod_lt m hn)]
    exact boundary_step P cs hd hi (m%cs.length) (Nat.mod_lt m hn)
  have hc := (PaddedThreeBlockCycles.choices_constant P cs.length hn x choice hperiod hword).2
  have hci : choice i.val=cs.get i := by
    dsimp only [choice]
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt
  have hcj : choice j.val=cs.get j := by
    dsimp only [choice]
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt j.isLt
  exact hmix (hci.symm.trans ((hc i.val j.val).trans hcj))

#print axioms denominator_ne_one
end CollatzConjecture.PaddedBlockWordExclusion
