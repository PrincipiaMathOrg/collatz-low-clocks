import Collatz.Community.Ledger.RegistryPooledPhysicalOutput
import Collatz.Community.Ledger.RegistryPooledFastPascal

/-! Evaluate a weighted ballot family with one integer Pascal row. The
terminal count and the lifted output both use the exact original reserves. -/
namespace CollatzConjecture.RegistryPooledOutputArith

open Finset RegistryPooledPhysicalOutput RegistryPooledFastPascal
open RegistryBallotWords RegistryTransferNumerics RegistrySpliceFamilies
open RegistryHeightWordBridge RegistrySplicePrice RegistryEndpointCounts
open private sum_counts all_card from Collatz.Community.Ledger.RegistrySpliceFamilies
open private cross positive_den from Collatz.Community.Ledger.RegistryPooledFastPascal
open private tail_sum from Collatz.Community.Ledger.RegistryPooledPhysicalOutput

def dot (xs : List ℕ) (w : ℕ → ℕ) : ℕ :=
  (xs.zipIdx.map fun (n,i) => n*w i).sum

private theorem dot_range (xs : List ℕ) (w : ℕ → ℕ) :
    dot xs w=((List.range xs.length).map fun i => xs[i]?.getD 0*w i).sum := by
  apply congrArg List.sum
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    have h : i < xs.length := by simpa using h₂
    simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_range,Nat.zero_add]
    rw [List.getElem?_eq_getElem h]
    rfl

theorem dot_family (g : Gate) (R : ℕ) (w : ℕ → ℕ) :
    dot (row g R) w=∑ v ∈ family g R, w (v.count true) := by
  classical
  rw [sum_counts _ R w]
  · have len : (row g R).length=R+1 := by rw [row_eq];cases R <;> simp [FullHorizonOccupancy.ballotRow]
    rw [dot_range,len,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
    apply Finset.sum_congr rfl
    intro i hi
    rw [cell_card,row_cell g (Finset.mem_range.mp hi)]
  · intro v hv
    exact (List.count_le_length (a:=true) (l:=v)).trans_eq (mem_family.mp hv).1

def rescueFast (s : ℚ) (r reserve : ℕ) : ℕ → Bool :=
  fun v => decide ((s.den:ℤ)*2^(reserve+r) ≤ s.num*3^v)

private theorem rescue_eq (s : ℚ) (r reserve : ℕ) : rescueFast s r reserve=rescueGate s r reserve := by
  funext v
  apply Bool.eq_iff_iff.mpr
  simp only [rescueFast,rescueGate,decide_eq_true_eq,cross,le_div_iff₀ (positive_den s r)]
  have castEq : (2:ℚ)^reserve * (((s.den:ℤ)*2^r : ℤ) : ℚ) =
      (((s.den:ℤ)*2^(reserve+r) : ℤ) : ℚ) := by
    push_cast
    rw [pow_add]
    ring
  rw [castEq]
  exact_mod_cast (Iff.rfl :
    (s.den:ℤ)*2^(reserve+r) ≤ s.num*3^v ↔ (s.den:ℤ)*2^(reserve+r) ≤ s.num*3^v)

def fastGood (s : ℚ) (g r : ℕ) : ℕ :=
  dot (row (natGate true s) r) (fun i => if rescueFast s r (g+3-r) i then 1 else 0)

theorem fastGood_eq (s : ℚ) (g r : ℕ) : fastGood s g r=goodCount s g r := by
  classical
  rw [fastGood,strict_eq,rescue_eq,dot_family,goodCount,←card_selected]
  unfold selected
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]

private theorem one_step_le (s : ℚ) (g : ℕ) {r : ℕ} (hr : r < g+2) :
    liftAt s g r ≤ liftWeight s g := by
  have later {xs : List ℕ} (acc : ℕ) : acc ≤ xs.foldl (fun a j => max a (liftAt s g j)) acc := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih => exact (le_max_left _ _).trans (ih _)
  have member {xs : List ℕ} (hit : r ∈ xs) (acc : ℕ) :
      liftAt s g r ≤ xs.foldl (fun a j => max a (liftAt s g j)) acc := by
    induction xs generalizing acc with
    | nil => simp at hit
    | cons x xs ih =>
      rcases List.mem_cons.mp hit with eq | more
      · subst r
        exact (le_max_right _ _).trans (later _)
      · exact ih more _
  exact member (List.mem_range.mpr hr) 0

theorem saturated_weight (s : ℚ) (g : ℕ) (large : (2:ℚ)^(g+3) ≤ s) :
    2^(g+2)/9 ≤ liftWeight s g := by
  have zero : goodCount s g 0=1 := by
    simp only [goodCount,count,if_true]
    have h : rescueGate s 0 (g+3-0) 0=true := by
      exact decide_eq_true (by simpa [height] using large)
    rw [h]
    rfl
  have bound := one_step_le s g (r:=0) (by omega)
  simpa [liftAt,zero,Nat.mod_one] using bound

def lowWeight (s : ℚ) (g : ℕ) : ℕ :=
  let k := (2:ℕ)^(g+2)/9
  if (2:ℚ)^(g+3) ≤ s then k else
    (List.range (g+2)).foldl (fun best r =>
      let G := fastGood s g r
      max best ((k/2^r)*G+(G-(2^r-k%2^r)))) 0

theorem weight_le (s : ℚ) (g : ℕ) : lowWeight s g ≤ liftWeight s g := by
  unfold lowWeight
  dsimp only
  split
  · exact saturated_weight s g ‹_›
  · simp only [fastGood_eq,liftWeight,liftAt,Nat.le_refl]

private theorem tail_sum_exact (s : ℚ) (R g : ℕ) :
    tailCount s R g=∑ t ∈ family (strictGate s) R, liftWeight (s*height R (t.count true)) g :=
  (tail_sum s R g).symm

private theorem all_strict {s : ℚ} {R g : ℕ} (big : (2:ℚ)^(R+g+3) ≤ s) :
    family (strictGate s) R=all R := by
  classical
  ext w
  rw [mem_family,mem_all]
  refine ⟨fun h => h.1,fun len => ⟨len,?_⟩⟩
  intro i _ hi
  rw [len] at hi
  apply decide_eq_true
  unfold height
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity),one_mul]
  have h : (2:ℚ)^i < (2:ℚ)^(R+g+3) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have nneg : 0 ≤ s := (by positivity : 0 ≤ (2:ℚ)^(R+g+3)).trans big
  refine (h.trans_le big).trans_le (le_mul_of_one_le_right nneg ?_)
  exact one_le_pow₀ (by norm_num)

theorem tail_saturated {s : ℚ} {R g : ℕ} (big : (2:ℚ)^(R+g+3) ≤ s) :
    (2^(g+2)/9)*2^R ≤ tailCount s R g := by
  classical
  rw [tail_sum_exact]
  calc
    _ = ∑ w ∈ family (strictGate s) R, (2:ℕ)^(g+2)/9 := by
      simp only [all_strict big,Finset.sum_const,all_card,nsmul_eq_mul,Nat.mul_comm] <;> rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro t ht
      apply saturated_weight
      unfold height
      rw [←mul_div_assoc,le_div_iff₀ (by positivity),←pow_add]
      have nm : 0 ≤ s := (by positivity : 0 ≤ (2:ℚ)^(R+g+3)).trans big
      have known : (2:ℚ)^(g+3+R) ≤ s := by simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using big
      exact known.trans (le_mul_of_one_le_right nm (one_le_pow₀ (by norm_num)))

def lowTail (s : ℚ) (R g : ℕ) : ℕ :=
  if (2:ℚ)^(R+g+3) ≤ s then (2^(g+2)/9)*2^R else
    dot (row (natGate true s) R) (fun v => lowWeight (s*height R v) g)

theorem lowTail_le (s : ℚ) (R g : ℕ) : lowTail s R g ≤ tailCount s R g := by
  unfold lowTail
  split
  · exact tail_saturated ‹_›
  · rw [strict_eq,dot_family,tail_sum_exact]
    exact Finset.sum_le_sum (fun _ _ => weight_le ..)

private theorem family_mono {s t : ℚ} (bound : s ≤ t) (R : ℕ) :
    family (strictGate s) R ⊆ family (strictGate t) R := by
  intro w hw
  obtain ⟨len,pass⟩ := mem_family.mp hw
  refine mem_family.mpr ⟨len,?_⟩
  intro i hi hle
  apply decide_eq_true
  exact (of_decide_eq_true (pass i hi hle)).trans_le (mul_le_mul_of_nonneg_right bound (by unfold height; positivity))

private theorem rescue_mono {s t : ℚ} (bound : s ≤ t) (r reserve : ℕ) :
    selected (strictGate s) r (rescueGate s r reserve) ⊆
      selected (strictGate t) r (rescueGate t r reserve) := by
  intro w hw
  obtain ⟨len,pass,last⟩ := mem_selected.mp hw
  have fam := family_mono bound r (mem_family.mpr ⟨len,pass⟩)
  refine mem_selected.mpr ⟨len,(mem_family.mp fam).2,?_⟩
  apply decide_eq_true
  exact (of_decide_eq_true last).trans (mul_le_mul_of_nonneg_right bound (by unfold height; positivity))

private theorem weight_mono {s t : ℚ} (bound : s ≤ t) (g : ℕ) : liftWeight s g ≤ liftWeight t g := by
  have each (r : ℕ) : liftAt s g r ≤ liftAt t g r := by
    have more : goodCount s g r ≤ goodCount t g r := by
      simp only [goodCount,←card_selected]
      exact Finset.card_le_card (rescue_mono bound ..)
    unfold liftAt
    exact Nat.add_le_add (Nat.mul_le_mul_left _ more) (Nat.sub_le_sub_right more _)
  unfold liftWeight
  generalize List.range (g+2)=rs
  have fold (a b : ℕ) (ord : a ≤ b) : rs.foldl (fun acc r => max acc (liftAt s g r)) a ≤
      rs.foldl (fun acc r => max acc (liftAt t g r)) b := by
    induction rs generalizing a b with
    | nil => exact ord
    | cons r rs ih => exact ih _ _ (max_le_max ord (each r))
  exact fold 0 0 le_rfl

theorem tail_mono {s t : ℚ} (bound : s ≤ t) (R g : ℕ) : tailCount s R g ≤ tailCount t R g := by
  rw [tail_sum_exact,tail_sum_exact]
  calc
    _ ≤ ∑ w ∈ family (strictGate s) R, liftWeight (t*height R (w.count true)) g := by
      apply Finset.sum_le_sum
      intro w _
      exact weight_mono (mul_le_mul_of_nonneg_right bound (by unfold height; positivity)) g
    _ ≤ _ := Finset.sum_le_sum_of_subset (family_mono bound R)

#print axioms lowTail_le
#print axioms tail_mono
end CollatzConjecture.RegistryPooledOutputArith
