import Collatz.Community.Ledger.CollatzShortcutSixWeights
import Collatz.Community.Ledger.CollatzCompletionExponent
import Collatz.Ledger.MixedResiduesMore
import Mathlib.Data.Nat.Factorial.Basic

namespace CollatzConjecture.CollatzCompletionDoubleFactorial

open CoefficientForms (shortcut)
open CollatzSequentialRay (state ray29 event)
open CollatzCompletionExponent (Model ones)

private def front (i : Nat) := 1426592066453+3^25*i

private theorem at24 (i : Nat) : shortcut^[24] (ray29 i) = front i := by
  have same : shortcut = shortcutStep := by
    funext n
    change (if n%2=0 then n/2 else (3*n+1)/2) = (if Even n then n/2 else (3*n+1)/2)
    simp only [Nat.even_iff]
  have addr : ray29 i=5004055690642+2^24*(177147*i) := by unfold ray29; omega
  have a : shortcutStep^[24] 5004055690642 = 1426592066453 := by decide +kernel
  have b : shortcutSlope 24 5004055690642*177147=3^25 := by decide +kernel
  rw [same,addr,shortcutIterate_add_pow,a,←Nat.mul_assoc,b]
  rfl

private theorem size (k x : Nat) : x ≤ 2^k*shortcut^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step (y : Nat) : y ≤ 2*shortcut y := by
      change y ≤ 2*(if y%2=0 then y/2 else (3*y+1)/2)
      split <;> omega
    exact ih.trans (by simpa only [pow_succ,Function.iterate_succ_apply',Nat.mul_assoc]
      using Nat.mul_le_mul_left (2^k) (step (shortcut^[k] x)))

private theorem split_clock (i k : Nat) (hit : shortcut^[k] (ray29 i) = 1) :
    24 ≤ k ∧ shortcut^[k-24] (front i) = 1 := by
  have big := size k (ray29 i)
  rw [hit,Nat.mul_one] at big
  have enough : 24 ≤ k := by
    by_contra! small
    have bound := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (show k ≤ 23 by omega)
    unfold ray29 at big
    norm_num at bound
    omega
  exact ⟨enough, by rw [←at24,←Function.iterate_add_apply,Nat.sub_add_cancel enough,hit]⟩

/-- Finite time accounting in the actual sequential buyer state, including
the elapsed time on the currently unfinished buyer. -/
private def timed (B : Nat → Nat) (h i x : Nat) : Prop :=
  ∃ (f : Nat → Nat) (k : Nat), (∑ j ∈ Finset.range i, f j)+k=h ∧
    (∀ j < i, shortcut^[f j] (B j)=1) ∧ shortcut^[k] (B i)=x

private theorem timing (B : Nat → Nat) (h : Nat) :
    timed B h (state B h).1 (state B h).2 := by
  induction h with
  | zero => exact ⟨fun _ => 0,0,by simp [state],by simp [state],rfl⟩
  | succ h ih =>
    let i := (state B h).1
    let x := (state B h).2
    obtain ⟨f,k,budget,hits,last⟩ := ih
    change (∑ j ∈ Finset.range i, f j)+k=h at budget
    change ∀ j < i, shortcut^[f j] (B j)=1 at hits
    change shortcut^[k] (B i)=x at last
    have next : shortcut^[k+1] (B i) = shortcut x := by rw [Function.iterate_succ_apply',last]
    by_cases one : shortcut x = 1
    · have st : state B (h+1)=(i+1,B (i+1)) := ite_eq_left one
      rw [st]
      let g := Function.update f i (k+1)
      have old {j} (a : j < i) : g j = f j := Function.update_of_ne (by omega) _ _
      have atI : g i=k+1 := Function.update_self _ _ _
      have same : (∑ j ∈ Finset.range i, g j) = ∑ j ∈ Finset.range i, f j :=
        Finset.sum_congr rfl (fun j hj => old (Finset.mem_range.mp hj))
      refine ⟨g,0,?_,?_,rfl⟩
      · change (∑ j ∈ Finset.range (i+1),g j)+0=h+1
        rw [Finset.sum_range_succ,same,atI]
        omega
      · intro j hj
        change j < i+1 at hj
        by_cases eq : j=i
        · subst j; rw [atI]; exact next.trans one
        · rw [old (by omega)]; exact hits _ (by omega)
    · have st : state B (h+1)=(i,shortcut x) := ite_eq_right one
      rw [st]
      exact ⟨f,k+1,by change (∑ j ∈ Finset.range i, f j) + (k+1) = h+1; omega,hits,next⟩

private theorem product_bound (m : Nat) (S : Finset Nat) (card : S.card=m)
    (f : Nat → Nat) (ready : ∀ i ∈ S, shortcut^[f i] (front i)=1) :
    m.factorial^2 ≤ 25^m*2^(∑ i ∈ S, f i) := by
  induction m generalizing S with
  | zero => simp; exact Nat.two_pow_pos _
  | succ m ih =>
    obtain ⟨a, ha, largest⟩ := S.exists_max_image f (Finset.card_pos.mp (by omega))
    have sq := CollatzShortcutSixWeights.square_count (S.image front) (f a) (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨by unfold front; omega, f i, largest i hi, ready i hi⟩)
    have inj : Function.Injective front := by intro i j h; unfold front at h; omega
    rw [Finset.card_image_of_injective _ inj,card] at sq
    have smaller := ih (S.erase a) (by rw [Finset.card_erase_of_mem ha,card]; omega)
      (fun i hi => ready _ (Finset.mem_of_mem_erase hi))
    calc
      (m+1).factorial^2 = m.factorial^2*(m+1)^2 := by rw [Nat.factorial_succ]; ring
      _ ≤ _ := Nat.mul_le_mul smaller sq
      _ = 25^(m+1)*2^((∑ i ∈ S.erase a,f i)+f a) := by rw [pow_succ,pow_add]; ring
      _ = _ := by rw [Finset.sum_erase_add S f ha]

/-- The completed predecessors contribute a squared factorial at every
physical clock, including clocks inside an unfinished orbit. -/
theorem prefix_bound (h : Nat) :
    2^(24*(state ray29 h).1)*((state ray29 h).1).factorial^2 ≤
      25^(state ray29 h).1*2^h := by
  let m := (state ray29 h).1
  obtain ⟨f,k,budget,hits,_⟩ := timing ray29 h
  change (∑ j ∈ Finset.range m,f j)+k=h at budget
  let g := fun i => f i - 24
  have split (i : Nat) (hi : i < m) := split_clock i (f i) (hits i hi)
  have pool := product_bound m (Finset.range m) (Finset.card_range m) g
    (fun i hi => (split i (Finset.mem_range.mp hi)).2)
  have elapsed : 24*m + (∑ i ∈ Finset.range m, g i) = ∑ i ∈ Finset.range m, f i := by
    calc
      _ = (∑ i ∈ Finset.range m,24) + (∑ i ∈ Finset.range m, g i) := by simp [Nat.mul_comm]
      _ = ∑ i ∈ Finset.range m,(24+g i) := (Finset.sum_add_distrib).symm
      _ = _ := Finset.sum_congr rfl (fun i hi => by
        have enough := (split i (Finset.mem_range.mp hi)).1
        dsimp [g]; omega)
  change 2^(24*m)*m.factorial^2 ≤ 25^m*2^h
  calc
    _ ≤ _ := Nat.mul_le_mul_left (2^(24*m)) pool
    _ = 25^m*2^(24*m+(∑ i ∈ Finset.range m,g i)) := by rw [pow_add]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem countState {E : Nat} (model : Model ray29 E) (h : Nat) :
    (List.range (h+1)).countP E.testBit = (state ray29 h).1 := by
  induction h with
  | zero => simp [state, model.1]
  | succ h ih =>
    by_cases ev : event ray29 h
    · have he : shortcut (state ray29 h).2 = 1 := ev
      rw [List.range_succ,List.countP_append,ih]; simp [state, he, (model.2 h).mpr ev]
    · have he : shortcut (state ray29 h).2 ≠ 1 := ev
      have hb : E.testBit (h+1) = false :=
        Bool.eq_false_iff.mpr (fun yes => ev ((model.2 h).mp yes))
      rw [List.range_succ,List.countP_append,ih]; simp [state,he,hb]

/-- The actual ordinary completion exponent at its terminal clock. -/
theorem terminal {E : Nat} (model : Model ray29 E) :
    2^(24*ones E)*(ones E).factorial^2 ≤ 25^(ones E)*2^E.log2 := by
  have cnt : ones E = (state ray29 E.log2).1 := countState model _
  rw [cnt]; exact prefix_bound _

#print axioms prefix_bound
#print axioms terminal
end CollatzConjecture.CollatzCompletionDoubleFactorial
