import Mathlib

/-! # The shared rational cycle of the repeated original-pair reduction

The denominator stays odd. The 76 cyclic numerators are indexed by
phase, followed by the four lower and three upper transient numerators.
A second integer coordinate records the odd-step count with the
linear drift removed. All finite data below are generated from three
seeds by the same signed shortcut recurrence. -/
namespace CollatzConjecture.OriginalSignedWallFixedCenterCycle

open Function

abbrev den : ℕ := 7551629537

def bit (a : Bool) : ℕ := if a then 1 else 0
def start (a : Bool) : ℕ := if a then 9*1747985061190+den else 1747985061190
def mag (x : ℕ) := if x%2=0 then x/2 else (3*x-den)/2

def center (a : Bool) (i : ℕ) := mag^[i] (start a)

def count (a : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => count a i+center a i%2

def entry (a : Bool) : ℕ := if a then 3 else 4

theorem center_succ (a : Bool) (i : ℕ) : center a (i+1)=mag (center a i) :=
  iterate_succ_apply' _ _ _

theorem count_succ (a : Bool) (i : ℕ) : count a (i+1)=count a i+center a i%2 := rfl

private def score (a : Bool) (i : ℕ) : ℤ :=
  19*((count a i+2*bit a : ℕ):ℤ)-12*i

private def advance (p : ℕ×ℤ) : ℕ×ℤ :=
  (mag p.1,p.2+19*((p.1%2 : ℕ):ℤ)-12)

private def path : ℕ → ℕ×ℤ → List (ℕ×ℤ)
  | 0, _ => []
  | k+1, p => p :: path k (advance p)

private def rows := path 76 (592730526446,-19) ++
  path 4 (start false,0) ++ path 3 (start true,38)

/-- All 83 distinct signed numerator magnitudes, in phase order on the
cycle followed by the two chronological transient strings. -/
def visited : List ℕ := rows.map Prod.fst

private def row (k : ℕ) : ℕ×ℤ := rows[k]!

private def key (a : Bool) (i : ℕ) : ℕ :=
  if i<entry a then 76+4*bit a+i else (i+38*bit a)%76

private def next (k : ℕ) :=
  if k<76 then (k+1)%76 else if k=79 then 4 else if k=82 then 41 else k+1

private theorem key_lt (a : Bool) (i : ℕ) : key a i<83 := by
  unfold key
  split <;> rename_i h
  · cases a <;> simp only [bit,entry,Bool.false_eq_true,ite_false,ite_true] at * <;> omega
  · exact (Nat.mod_lt _ (by decide : 0<76)).trans (by decide)

private theorem key_succ (a : Bool) (i : ℕ) : key a (i+1)=next (key a i) := by
  by_cases early : i<entry a
  · cases a <;> simp [entry] at early <;> interval_cases i <;> decide +kernel
  · have past : ¬i+1<entry a := by omega
    have lim := Nat.mod_lt (i+38*bit a) (by decide : 0<76)
    simp only [key,ite_eq_right early,ite_eq_right past,next,ite_eq_left lim,Nat.mod_add_mod]
    congr 1
    omega

private def Valid (k : ℕ) : Prop :=
  row (next k)=advance (row k) ∧ den≤(row k).1 ∧
    (visited.map (·%16384)).idxOf ((row k).1%16384)=k

private instance (k : ℕ) : Decidable (Valid k) := by unfold Valid;infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem checked : (List.range 83).all (fun k => decide (Valid k))=true := by decide +kernel

private theorem valid {k : ℕ} (small : k<83) : Valid k :=
  of_decide_eq_true (List.all_eq_true.mp checked _ (List.mem_range.mpr small))

private theorem score_succ (a : Bool) (i : ℕ) :
    score a (i+1)=score a i+19*((center a i%2 : ℕ):ℤ)-12 := by
  simp only [score,count_succ,Nat.cast_add,Nat.cast_one];ring

private theorem track (a : Bool) (i : ℕ) : (center a i,score a i)=row (key a i) := by
  induction i with
  | zero => cases a <;> decide +kernel
  | succ i ih =>
    rw [key_succ,(valid (key_lt a i)).1,←ih,center_succ,score_succ]
    rfl

theorem visited_length : visited.length=83 := by decide +kernel

theorem center_mem (a : Bool) (i : ℕ) : center a i∈visited := by
  have lim : key a i<rows.length := (show rows.length=83 by decide +kernel) ▸ key_lt a i
  have x:=congrArg Prod.fst (track a i)
  rw [show center a i=(row (key a i)).1 from x]
  apply List.mem_map_of_mem
  unfold row
  rw [getElem!_pos rows _ lim]
  exact List.getElem_mem lim

theorem center_large (a : Bool) (i : ℕ) : den≤center a i := by
  have eq:=congrArg Prod.fst (track a i)
  exact ((valid (key_lt a i)).2.1).trans_eq eq.symm

private theorem key_of_read {a b : Bool} {i j : ℕ}
    (h : center a i ≡ center b j [MOD 2^14]) : key a i=key b j := by
  have l := congrArg Prod.fst (track a i)
  have r := congrArg Prod.fst (track b j)
  change center a i%16384=center b j%16384 at h
  change center a i=(row (key a i)).1 at l
  change center b j=(row (key b j)).1 at r
  rw [l,r] at h
  exact (valid (key_lt a i)).2.2.symm.trans ((congrArg (fun n => (visited.map (·%16384)).idxOf n) h).trans
    (valid (key_lt b j)).2.2)

/-- Fourteen binary digits identify the exact numerator at all clocks. -/
theorem read_center {a b : Bool} {i j : ℕ} (h : center a i ≡ center b j [MOD 2^14]) :
    center a i=center b j := by
  have e:=key_of_read h
  exact (congrArg Prod.fst (track a i)).trans
    ((congrArg (fun k => (row k).1) e).trans (congrArg Prod.fst (track b j)).symm)

/-- Lower clocks 3 and 78 have distinct numerators with the same thirteen low bits. -/
theorem precision_sharp : center false 3 ≡ center false 78 [MOD 2^13] ∧
    center false 3≠center false 78 := by decide +kernel

private theorem center_iff_key {a b : Bool} {i j : ℕ} : center a i=center b j ↔ key a i=key b j := by
  refine ⟨fun h => key_of_read (h ▸ Nat.ModEq.refl _),fun h=>?_⟩
  exact (congrArg Prod.fst (track a i)).trans
    ((congrArg (fun k => (row k).1) h).trans (congrArg Prod.fst (track b j)).symm)

/-- Transient states coincide exactly at equal clocks on the same arm.
After entry the two phases are separated by 38 on the common 76-cycle. -/
theorem phase_iff {a b : Bool} {i j : ℕ} : center a i=center b j ↔
    (a = b ∧ i = j) ∨ ((entry a) ≤ i ∧ (entry b) ≤ j ∧ (i+38*bit a)%76=(j+38*bit b)%76) := by
  rw [center_iff_key]
  cases a <;> cases b <;> simp [key,entry,bit] <;> split_ifs <;> omega

theorem center_eq_start_iff {a b : Bool} {i : ℕ} : center a i=start b ↔ a=b ∧ i=0 := by
  change center a i=center b 0 ↔ _
  rw [phase_iff]
  have pos : 0<entry b := by cases b <;> decide
  constructor
  · rintro (head|⟨_,late,_⟩)
    · exact head
    · exact (pos.not_ge late).elim
  · exact Or.inl

/-- A meeting fixes the signed half-period displacement. Each half period
adds 24 to the odd count adjusted for the factor 9 on the upper arm. -/
theorem phase_gain {a b : Bool} {i j : ℕ} (eq : center a i=center b j) :
    ∃ h : ℤ, (j:ℤ)-i=38*h ∧ h%2=(if a=b then (0:ℤ) else 1) ∧
      ((count b j+2*bit b : ℕ):ℤ)-((count a i+2*bit a : ℕ):ℤ)=24*h := by
  have same := center_iff_key.mp eq
  have v : score a i=score b j := (congrArg Prod.snd (track a i)).trans
    ((congrArg (fun k => (row k).2) same).trans (congrArg Prod.snd (track b j)).symm)
  rcases phase_iff.mp eq with ⟨rfl,rfl⟩|⟨_,_,phase⟩
  · exact ⟨0,by simp,by simp,by simp⟩
  · let h:ℤ:=((j:ℤ)-i)/38
    have clk : (j:ℤ)-i=38*h := by dsimp only [h];omega
    have parity : h%2=(if a=b then (0:ℤ) else 1) := by
      cases a <;> cases b <;> simp [bit] at phase ⊢ <;> dsimp only [h] <;> omega
    refine ⟨h,clk,parity,?_⟩
    unfold score at v
    omega

/-- No two different arms agree at the same clock, even in the transient. -/
theorem synchronized_iff {a b : Bool} {i : ℕ} : center a i=center b i ↔ a=b := by
  refine ⟨fun eq=>?_,fun same=>same ▸ rfl⟩
  by_contra diff
  obtain ⟨h,offset,parity,_⟩:=phase_gain eq
  simp only [ite_eq_right diff] at parity
  omega

/-- One lap has exactly 76 ordinary steps and 48 odd steps. -/
theorem lap {a : Bool} {i : ℕ} (onCycle : (entry a) ≤ i) :
    center a (i+76)=center a i ∧ count a (i+76)=count a i+48 := by
  have hit : center a i=center a (i+76) := phase_iff.mpr
    (Or.inr ⟨onCycle,by omega,by omega⟩)
  obtain ⟨h,clock,_,tally⟩:=phase_gain hit
  exact ⟨hit.symm,by omega⟩

theorem least_lap {a : Bool} {i k : ℕ} (positive : 0<k) (hit : center a i=center a (i+k)) :
    (entry a) ≤ i ∧ 76≤k := by
  rcases phase_iff.mp hit with ⟨_,same⟩|⟨e,_,phase⟩
  · omega
  · exact ⟨e,by omega⟩

#print axioms phase_iff
#print axioms phase_gain
#print axioms read_center
end CollatzConjecture.OriginalSignedWallFixedCenterCycle
