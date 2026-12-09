import Mathlib

/-!
# Rigidity of a common chart on overlapping affine cuts

For the native and YAH binary alphabets, every nonzero field chart has at
least one bad row per `m+4` shifted mismatches, when every position reaches
matching neighboring letters within `m` steps. All proper overlapping cuts
of a primitive word therefore have no common nonzero chart. Both the window
length and the prime field are unrestricted (apart from characteristics 2,3).

This is a restriction on chart-based tests, not an exclusion of integer cycles.
-/

namespace CollatzConjecture.OverlappingCutRigidity
open Function

def pick {F : Type*} (x₀ x₁ : F) (b : Bool) : F := if b then x₁ else x₀

private theorem pick_injective {F : Type*} {x y : F} (hxy : x ≠ y) :
    Function.Injective (pick x y) := by
  intro u v huv
  cases u <;> cases v <;> simp_all [pick]

private theorem displacements_nonzero {F : Type*} [Field F] {x y l : F}
    (hd : x ≠ 0 ∨ y ≠ 0) (hl : l ≠ 0) (u v : Bool) (huv : u ≠ v)
    (he : pick x y v=l*pick x y u) : x ≠ 0 ∧ y ≠ 0 := by
  cases u <;> cases v
  · exact (huv rfl).elim
  · simp only [pick,Bool.false_eq_true,ite_false,ite_true] at he
    constructor
    · intro hz
      have hz' : y=0 := by simpa [hz] using he
      exact hd.elim (fun h=>h hz) (fun h=>h hz')
    · intro hz
      have hz' : x=0 := (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hl
      exact hd.elim (fun h=>h hz') (fun h=>h hz)
  · simp only [pick,Bool.false_eq_true,ite_false,ite_true] at he
    constructor
    · intro hz
      have hz' : y=0 := (mul_eq_zero.mp (he.symm.trans hz)).resolve_left hl
      exact hd.elim (fun h=>h hz) (fun h=>h hz')
    · intro hz
      have hz' : x=0 := by simpa [hz] using he
      exact hd.elim (fun h=>h hz') (fun h=>h hz)
  · exact (huv rfl).elim

private theorem match_impossible {F : Type*} [Field F]
    {x y d a l m : F} (hxy : x ≠ y) (hd : d ≠ 0) (ha : a ≠ 0)
    (hl : y = l*x) (hm : d = m*d) (hs : m*a = a*l) : False := by
  have hm₁ : m=1 := mul_right_cancel₀ hd (by simpa using hm.symm)
  have hl₁ : l=1 := mul_left_cancel₀ ha (by simpa [hm₁] using hs.symm)
  exact hxy (by simpa [hl₁] using hl.symm)

private theorem same_mismatch_impossible {F : Type*} [Field F]
    {x y a b l m : F} (hx : x ≠ 0) (hy : y ≠ 0) (hab : a ≠ b)
    (hl : y=l*x) (hm : y=m*x) (hs : m*a=b*l) : False := by
  have hl₀ : l ≠ 0 := by intro he; simp [he] at hl; exact hy hl
  have hlm : l=m := mul_right_cancel₀ hx (hl.symm.trans hm)
  rw [← hlm] at hs
  exact hab (mul_left_cancel₀ hl₀ (by simpa [mul_comm] using hs))

/-- A shifted mismatch forces the next mismatch in the opposite direction. -/
theorem mismatch_step {F : Type*} [Field F]
    {a₀ a₁ d₀ d₁ l m : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ ≠ a₁)
    (hd₀ : d₀ ≠ 0) (hd₁ : d₁ ≠ 0) (hd : d₀ ≠ d₁)
    (u v u' v' : Bool) (huv : u ≠ v)
    (hl : pick d₀ d₁ v = l * pick d₀ d₁ u)
    (hm : pick d₀ d₁ v' = m * pick d₀ d₁ u')
    (hs : m * pick a₀ a₁ u' = pick a₀ a₁ v' * l) :
    u' = v ∧ v' = u := by
  cases u <;> cases v
  · exact (huv rfl).elim
  · simp only [pick, Bool.false_eq_true, ite_false, ite_true] at hl
    cases u' <;> cases v'
    · exact (match_impossible hd hd₀ ha₀ hl hm hs).elim
    · exact (same_mismatch_impossible hd₀ hd₁ ha hl hm hs).elim
    · exact ⟨rfl,rfl⟩
    · exact (match_impossible hd hd₁ ha₁ hl hm hs).elim
  · simp only [pick, Bool.false_eq_true, ite_false, ite_true] at hl
    cases u' <;> cases v'
    · exact (match_impossible hd.symm hd₀ ha₀ hl hm hs).elim
    · exact ⟨rfl,rfl⟩
    · exact (same_mismatch_impossible hd₁ hd₀ ha.symm hl hm hs).elim
    · exact (match_impossible hd.symm hd₁ ha₁ hl hm hs).elim
  · exact (huv rfl).elim

/-- This finite-field statement needs only the two overlap identities. -/
theorem no_common_overlap_data {I F : Type*} [Field F]
    (σ : Equiv.Perm I) (τ : I → I) (b : I → Bool)
    (horbit : ∀ i j, ∃ k : ℕ, (σ^[k]) i = j)
    {a₀ a₁ d₀ d₁ : F} (L : I → F)
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ ≠ a₁)
    (hd : d₀ ≠ 0 ∨ d₁ ≠ 0) (hL : ∀ i, L i ≠ 0)
    (hs : ∀ i, L (σ i) * pick a₀ a₁ (b i) = pick a₀ a₁ (b (τ i)) * L i)
    (hc : ∀ i, pick d₀ d₁ (b (τ i)) = L (σ i) * pick d₀ d₁ (b i))
    (hshift : ∃ i, b (τ i) ≠ b i)
    (hmatch : ∃ i, b (σ i) = b i) : False := by
  obtain ⟨i₀, hi₀⟩ := hshift
  have hnz : d₀ ≠ 0 ∧ d₁ ≠ 0 := by
    have hh := hc i₀
    have hl := hL (σ i₀)
    cases he : b i₀ <;> cases ht : b (τ i₀)
    · exact (hi₀ (he.trans ht.symm).symm).elim
    · simp only [he,ht,pick,Bool.false_eq_true,ite_false,ite_true] at hh
      constructor
      · intro hz
        have hz' : d₁=0 := by simpa [hz] using hh
        exact hd.elim (fun h=>h hz) (fun h=>h hz')
      · intro hz
        have hz' : d₀=0 := (mul_eq_zero.mp (hh.symm.trans hz)).resolve_left hl
        exact hd.elim (fun h=>h hz') (fun h=>h hz)
    · simp only [he,ht,pick,Bool.false_eq_true,ite_false,ite_true] at hh
      constructor
      · intro hz
        have hz' : d₁=0 := (mul_eq_zero.mp (hh.symm.trans hz)).resolve_left hl
        exact hd.elim (fun h=>h hz) (fun h=>h hz')
      · intro hz
        have hz' : d₀=0 := by simpa [hz] using hh
        exact hd.elim (fun h=>h hz') (fun h=>h hz)
    · exact (hi₀ (he.trans ht.symm).symm).elim
  have hne : d₀ ≠ d₁ := by
    intro heq
    have hsel (v : Bool) : pick d₀ d₁ v = d₀ := by cases v <;> simp [pick,heq]
    have hL₁ (i : I) : L i=1 := by
      have hh := hc (σ.symm i)
      simp only [Equiv.apply_symm_apply,hsel] at hh
      exact mul_right_cancel₀ hnz.1 (by simpa using hh.symm)
    have hh := hs i₀
    simp only [hL₁,one_mul,mul_one] at hh
    cases he : b i₀ <;> cases ht : b (τ i₀) <;>
      simp_all [pick]
  have propagate (i : I) (hi : b (τ i) ≠ b i) :
      b (τ (σ i)) ≠ b (σ i) ∧ b (σ i) ≠ b i := by
    obtain ⟨hu,hv⟩ := mismatch_step ha₀ ha₁ ha hnz.1 hnz.2 hne
      (b i) (b (τ i)) (b (σ i)) (b (τ (σ i))) hi.symm
      (hc i) (hc (σ i)) (hs (σ i))
    exact ⟨by rw [hu,hv]; exact hi.symm, by rw [hu]; exact hi⟩
  have all_mismatch (k : ℕ) : b (τ ((σ^[k]) i₀)) ≠ b ((σ^[k]) i₀) := by
    induction k with
    | zero => exact hi₀
    | succ k ih => simpa only [iterate_succ_apply'] using (propagate _ ih).1
  obtain ⟨j,hj⟩ := hmatch
  obtain ⟨k,hk⟩ := horbit i₀ j
  have hh := (propagate _ (all_mismatch k)).2
  rw [hk] at hh
  exact hh hj

@[ext] structure Affine (F : Type*) where
  slope : F
  offset : F

namespace Affine
variable {F : Type*} [Field F]
def eval (f : Affine F) (x : F) : F := f.slope*x+f.offset
def comp (f g : Affine F) : Affine F :=
  ⟨f.slope*g.slope, f.slope*g.offset+f.offset⟩

theorem eval_comp (f g : Affine F) (x : F) : (f.comp g).eval x=f.eval (g.eval x) := by
  simp only [comp,eval]
  ring

theorem comp_assoc (f g h : Affine F) : (f.comp g).comp h = f.comp (g.comp h) := by
  ext <;> simp only [comp] <;> ring

def cut {I : Type*} (T : I → Affine F) (σ : I → I) : ℕ → I → Affine F
  | 0, _ => ⟨1,0⟩
  | h+1, i => (cut T σ h (σ i)).comp (T i)

theorem cut_append {I : Type*} (T : I → Affine F) (σ : I → I) (h : ℕ) (i : I) :
    cut T σ (h+1) i = (T ((σ^[h]) i)).comp (cut T σ h i) := by
  induction h generalizing i with
  | zero => ext <;> simp [cut,comp]
  | succ h ih =>
    change (cut T σ (h+1) (σ i)).comp (T i) = _
    rw [ih,comp_assoc]
    simp only [iterate_succ_apply]
    rfl

theorem cut_slope_ne_zero {I : Type*} (T : I → Affine F) (σ : I → I)
    (hT : ∀ i, (T i).slope ≠ 0) (h : ℕ) (i : I) : (cut T σ h i).slope ≠ 0 := by
  induction h generalizing i with
  | zero => exact one_ne_zero
  | succ h ih => exact mul_ne_zero (ih _) (hT _)

theorem overlap_slope {I : Type*} (T : I → Affine F) (σ : I → I) (h : ℕ) (i : I) :
    (cut T σ h (σ i)).slope*(T i).slope =
      (T ((σ^[h]) i)).slope*(cut T σ h i).slope :=
  congrArg Affine.slope (cut_append T σ h i)

theorem overlap_displacement {I : Type*} (T : I → Affine F) (σ : I → I)
    (h : ℕ) (i : I) (r : F)
    (h₀ : (cut T σ h i).eval r=r) (h₁ : (cut T σ h (σ i)).eval r=r) :
    (T ((σ^[h]) i)).eval r-r = (cut T σ h (σ i)).slope*((T i).eval r-r) := by
  have hq := congrArg (fun f : Affine F=>f.eval r) (cut_append T σ h i)
  change ((cut T σ h (σ i)).comp (T i)).eval r = _ at hq
  rw [eval_comp,eval_comp,h₀] at hq
  calc
    _ = (cut T σ h (σ i)).eval ((T i).eval r) - (cut T σ h (σ i)).eval r := by rw [hq,h₁]
    _ = _ := by simp only [eval]; ring
end Affine

def branch {F : Type*} (a₀ a₁ c₀ c₁ : F) (b : Bool) : Affine F :=
  ⟨pick a₀ a₁ b, pick c₀ c₁ b⟩

/-- A local certificate: a band of good cuts propagates a mismatch into
alternating letters. Only this band, rather than the full word, is used. -/
theorem fixed_band_forces_alternation {I F : Type*} [Field F]
    (σ : I → I) (b : I → Bool) {a₀ a₁ c₀ c₁ : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ ≠ a₁)
    (r : F)
    (hd₀ : a₀*r+c₀-r ≠ 0) (hd₁ : a₁*r+c₁-r ≠ 0)
    (hd : a₀*r+c₀-r ≠ a₁*r+c₁-r)
    (h m : ℕ) (i : I) (hshift : b ((σ^[h]) i) ≠ b i)
    (hfix : ∀ j ≤ m+2,
      (Affine.cut (fun i=>branch a₀ a₁ c₀ c₁ (b i)) σ h ((σ^[j]) i)).eval r=r) :
    ∀ j ≤ m, b ((σ^[j+1]) i) ≠ b ((σ^[j]) i) := by
  let T : I → Affine F := fun i=>branch a₀ a₁ c₀ c₁ (b i)
  let A : I → Affine F := Affine.cut T σ h
  let d₀ := a₀*r+c₀-r
  let d₁ := a₁*r+c₁-r
  have hδ (x : I) : pick d₀ d₁ (b x)=(T x).eval r-r := by
    cases he : b x <;> simp [T,branch,pick,he,Affine.eval,d₀,d₁]
  have hf (j : ℕ) (hj : j ≤ m+1) :
      pick d₀ d₁ (b ((σ^[h]) ((σ^[j]) i))) =
        (A (σ ((σ^[j]) i))).slope*pick d₀ d₁ (b ((σ^[j]) i)) := by
    rw [hδ,hδ]
    apply Affine.overlap_displacement
    · exact hfix j (by omega)
    · simpa only [iterate_succ_apply'] using hfix (j+1) (by omega)
  have propagate (j : ℕ) (hj : j ≤ m)
      (hi : b ((σ^[h]) ((σ^[j]) i)) ≠ b ((σ^[j]) i)) :
      b ((σ^[h]) ((σ^[j+1]) i)) ≠ b ((σ^[j+1]) i) ∧
      b ((σ^[j+1]) i) ≠ b ((σ^[j]) i) := by
    have hf₁ := hf (j+1) (by omega)
    rw [iterate_succ_apply'] at hf₁
    obtain ⟨hu,hv⟩ := mismatch_step ha₀ ha₁ ha hd₀ hd₁ hd
      (b ((σ^[j]) i)) (b ((σ^[h]) ((σ^[j]) i)))
      (b (σ ((σ^[j]) i))) (b ((σ^[h]) (σ ((σ^[j]) i)))) hi.symm
      (hf j (by omega)) hf₁ (Affine.overlap_slope T σ h (σ ((σ^[j]) i)))
    rw [iterate_succ_apply']
    exact ⟨by rw [hu,hv]; exact hi.symm, by rw [hu]; exact hi⟩
  have hm (j : ℕ) (hj : j ≤ m+1) : b ((σ^[h]) ((σ^[j]) i)) ≠ b ((σ^[j]) i) := by
    induction j with
    | zero => exact hshift
    | succ j ih => exact (propagate j (by omega) (ih (by omega))).1
  intro j hj
  exact (propagate j hj (hm j (by omega))).2

/-- Therefore a following equal neighboring pair locates an actual failed
cut, within a bounded band after any shifted mismatch. -/
theorem bad_cut_near_mismatch {I F : Type*} [Field F]
    (σ : I → I) (b : I → Bool) {a₀ a₁ c₀ c₁ : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ ≠ a₁)
    (r : F)
    (hd₀ : a₀*r+c₀-r ≠ 0) (hd₁ : a₁*r+c₁-r ≠ 0)
    (hd : a₀*r+c₀-r ≠ a₁*r+c₁-r)
    (h m : ℕ) (i : I) (hshift : b ((σ^[h]) i) ≠ b i)
    (hmatch : ∃ j ≤ m, b ((σ^[j+1]) i)=b ((σ^[j]) i)) :
    ∃ j ≤ m+2,
      (Affine.cut (fun i=>branch a₀ a₁ c₀ c₁ (b i)) σ h ((σ^[j]) i)).eval r ≠ r := by
  by_contra he
  push Not at he
  obtain ⟨j,hj,hj'⟩ := hmatch
  exact (fixed_band_forces_alternation σ b ha₀ ha₁ ha r hd₀ hd₁ hd h m i hshift he j hj) hj'

/-- The local failure certificate for every finite center, including the
three exceptional displacement cases. The band starts one place earlier. -/
theorem bad_cut_near_mismatch_all_centers {I F : Type*} [Field F]
    (σ : Equiv.Perm I) (b : I → Bool) {a₀ a₁ c₀ c₁ : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ ≠ a₁)
    (hshared : ∀ r : F, ¬(a₀*r+c₀=r ∧ a₁*r+c₁=r))
    (r : F) (h m : ℕ) (i : I) (hshift : b ((σ^[h]) i) ≠ b i)
    (hmatch : ∃ j ≤ m, b ((σ^[j+1]) i)=b ((σ^[j]) i)) :
    ∃ j ≤ m+3,
      (Affine.cut (fun i=>branch a₀ a₁ c₀ c₁ (b i)) σ h
        ((σ^[j]) (σ.symm i))).eval r ≠ r := by
  by_contra he
  push Not at he
  let T : I → Affine F := fun i=>branch a₀ a₁ c₀ c₁ (b i)
  let A : I → Affine F := Affine.cut T σ h
  let d₀ := a₀*r+c₀-r
  let d₁ := a₁*r+c₁-r
  have hd : d₀ ≠ 0 ∨ d₁ ≠ 0 := by
    by_contra he'
    push Not at he'
    exact hshared r ⟨sub_eq_zero.mp he'.1,sub_eq_zero.mp he'.2⟩
  have hδ (x : I) : pick d₀ d₁ (b x)=(T x).eval r-r := by
    cases hx : b x <;> simp [T,branch,pick,hx,Affine.eval,d₀,d₁]
  have hgood (j : ℕ) (hj : j ≤ m+2) : (A ((σ^[j]) i)).eval r=r := by
    have hh := he (j+1) (by omega)
    simpa only [iterate_succ_apply,Equiv.apply_symm_apply] using hh
  have hp : (A (σ.symm i)).eval r=r := he 0 (by omega)
  have h₀ : (A i).eval r=r := hgood 0 (by omega)
  have h₁ : (A (σ i)).eval r=r := by simpa using hgood 1 (by omega)
  have hc : pick d₀ d₁ (b ((σ^[h]) i))=(A (σ i)).slope*pick d₀ d₁ (b i) := by
    rw [hδ,hδ]
    exact Affine.overlap_displacement T σ h i r h₀ h₁
  have hslope : ∀ x, (T x).slope ≠ 0 := by
    intro x
    cases hx : b x
    · simpa [T,branch,pick,hx] using ha₀
    · simpa [T,branch,pick,hx] using ha₁
  have hnz := displacements_nonzero hd (Affine.cut_slope_ne_zero T σ hslope h (σ i))
    (b i) (b ((σ^[h]) i)) hshift.symm hc
  have hne : d₀ ≠ d₁ := by
    intro heq
    have hsel (v : Bool) : pick d₀ d₁ v=d₀ := by cases v <;> simp [pick,heq]
    have hprev := Affine.overlap_displacement T σ h (σ.symm i) r hp (by simpa using h₀)
    rw [← hδ,← hδ,Equiv.apply_symm_apply,hsel,hsel] at hprev
    have hL₀ : (A i).slope=1 := mul_right_cancel₀ hnz.1 (by simpa using hprev.symm)
    rw [hsel,hsel] at hc
    have hL₁ : (A (σ i)).slope=1 := mul_right_cancel₀ hnz.1 (by simpa using hc.symm)
    have hh := Affine.overlap_slope T σ h i
    rw [hL₀,hL₁,one_mul,mul_one] at hh
    change pick a₀ a₁ (b i)=pick a₀ a₁ (b ((σ^[h]) i)) at hh
    exact hshift ((pick_injective ha hh).symm)
  obtain ⟨j,hj,hj'⟩ := bad_cut_near_mismatch σ b ha₀ ha₁ ha r hnz.1 hnz.2 hne h m i hshift hmatch
  exact hj' (hgood j hj)

/-- A common fixed point of all overlapping windows forces a shorter period
or the alternating word. Both alternatives are explicitly excluded here. -/
theorem no_common_window_point {I F : Type*} [Field F]
    (σ : Equiv.Perm I) (b : I → Bool)
    (horbit : ∀ i j, ∃ k : ℕ, (σ^[k]) i = j)
    {a₀ a₁ c₀ c₁ : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ ≠ a₁)
    (hshared : ∀ r : F, ¬(a₀*r+c₀=r ∧ a₁*r+c₁=r))
    (h : ℕ) (hshift : ∃ i, b ((σ^[h]) i) ≠ b i)
    (hmatch : ∃ i, b (σ i) = b i)
    (r : F)
    (hfix : ∀ i, (Affine.cut (fun i=>branch a₀ a₁ c₀ c₁ (b i)) σ h i).eval r=r) :
    False := by
  let T : I → Affine F := fun i=>branch a₀ a₁ c₀ c₁ (b i)
  let A : I → Affine F := Affine.cut T σ h
  let d₀ := a₀*r+c₀-r
  let d₁ := a₁*r+c₁-r
  have hd : d₀ ≠ 0 ∨ d₁ ≠ 0 := by
    by_contra he
    push Not at he
    apply hshared r
    exact ⟨sub_eq_zero.mp he.1, sub_eq_zero.mp he.2⟩
  have hδ (i : I) : pick d₀ d₁ (b i)=(T i).eval r-r := by
    cases he : b i <;> simp [T,branch,pick,he,Affine.eval,d₀,d₁]
  have hAfix (i : I) : (A i).eval r=r := hfix i
  have hstep (i : I) : (A (σ i)).comp (T i) =
      (T ((σ^[h]) i)).comp (A i) := Affine.cut_append T σ h i
  apply no_common_overlap_data σ (σ^[h]) b horbit (fun i=>(A i).slope)
    ha₀ ha₁ ha hd
  · intro i
    apply Affine.cut_slope_ne_zero
    intro j
    cases he : b j
    · simpa [T,branch,pick,he] using ha₀
    · simpa [T,branch,pick,he] using ha₁
  · intro i
    exact congrArg Affine.slope (hstep i)
  · intro i
    rw [hδ,hδ]
    have hq := congrArg (fun f : Affine F=>f.eval r) (hstep i)
    rw [Affine.eval_comp,Affine.eval_comp] at hq
    rw [hAfix i] at hq
    calc
      _ = (A (σ i)).eval ((T i).eval r) - (A (σ i)).eval r := by rw [hq,hAfix]
      _ = _ := by simp only [Affine.eval]; ring
  · exact hshift
  · exact hmatch

/-- Projective charts at infinity are also excluded. -/
theorem no_common_window_chart {I F : Type*} [Field F]
    (σ : Equiv.Perm I) (b : I → Bool)
    (horbit : ∀ i j, ∃ k : ℕ, (σ^[k]) i = j)
    {a₀ a₁ c₀ c₁ : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ ≠ a₁)
    (hshared : ∀ r : F, ¬(a₀*r+c₀=r ∧ a₁*r+c₁=r))
    (h : ℕ) (hshift : ∃ i, b ((σ^[h]) i) ≠ b i)
    (hmatch : ∃ i, b (σ i) = b i)
    (K B : F)
    (he : ∀ i, let A := Affine.cut (fun i=>branch a₀ a₁ c₀ c₁ (b i)) σ h i
      K*A.offset-(1-A.slope)*B=0) : K=0 ∧ B=0 := by
  let T : I → Affine F := fun i=>branch a₀ a₁ c₀ c₁ (b i)
  let A : I → Affine F := Affine.cut T σ h
  by_cases hK : K=0
  · refine ⟨hK,?_⟩
    by_contra hB
    have hs (i : I) : (A i).slope=1 := by
      have hh := he i
      change K*(A i).offset-(1-(A i).slope)*B=0 at hh
      rw [hK,zero_mul,zero_sub,neg_eq_zero] at hh
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hB)).symm
    obtain ⟨i,hi⟩ := hshift
    have hh := congrArg Affine.slope (Affine.cut_append T σ h i)
    change (A (σ i)).slope * (T i).slope = (T ((σ^[h]) i)).slope * (A i).slope at hh
    rw [hs,hs,one_mul,mul_one] at hh
    cases hx : b i <;> cases hy : b ((σ^[h]) i) <;> simp_all [T,branch,pick]
  · exfalso
    apply no_common_window_point σ b horbit ha₀ ha₁ ha hshared h hshift hmatch (B/K)
    intro i
    have hh := he i
    change K*(A i).offset-(1-(A i).slope)*B=0 at hh
    change (A i).slope*(B/K)+(A i).offset=B/K
    field_simp
    linear_combination hh

def chartError {I F : Type*} [Field F] (T : I → Affine F) (σ : I → I)
    (h : ℕ) (K B : F) (i : I) : F :=
  K*(Affine.cut T σ h i).offset-(1-(Affine.cut T σ h i).slope)*B

/-- Any shifted mismatch and nearby equal neighboring letters force a bad
chart row. This includes points at infinity and all exceptional centers. -/
theorem bad_chart_near_mismatch {I F : Type*} [Field F]
    (σ : Equiv.Perm I) (b : I → Bool) {a₀ a₁ c₀ c₁ : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ ≠ a₁)
    (hshared : ∀ r : F, ¬(a₀*r+c₀=r ∧ a₁*r+c₁=r))
    (h m : ℕ) (i : I) (hshift : b ((σ^[h]) i) ≠ b i)
    (hmatch : ∃ j ≤ m, b ((σ^[j+1]) i)=b ((σ^[j]) i))
    (K B : F) (hKB : K ≠ 0 ∨ B ≠ 0) :
    ∃ j ≤ m+3, chartError (fun i=>branch a₀ a₁ c₀ c₁ (b i)) σ h K B
      ((σ^[j]) (σ.symm i)) ≠ 0 := by
  by_contra he
  push Not at he
  let T : I → Affine F := fun i=>branch a₀ a₁ c₀ c₁ (b i)
  let A : I → Affine F := Affine.cut T σ h
  by_cases hK : K=0
  · have hB : B ≠ 0 := hKB.resolve_left (not_not.mpr hK)
    have hrow (j : ℕ) (hj : j ≤ m+3) : (A ((σ^[j]) (σ.symm i))).slope=1 := by
      have hh := he j hj
      change K*(A _).offset-(1-(A _).slope)*B=0 at hh
      rw [hK,zero_mul,zero_sub,neg_eq_zero] at hh
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hB)).symm
    have h₀ : (A i).slope=1 := by simpa using hrow 1 (by omega)
    have h₁ : (A (σ i)).slope=1 := by
      simpa only [iterate_succ_apply',iterate_zero_apply,Equiv.apply_symm_apply] using hrow 2 (by omega)
    have hh := Affine.overlap_slope T σ h i
    rw [h₀,h₁,one_mul,mul_one] at hh
    change pick a₀ a₁ (b i)=pick a₀ a₁ (b ((σ^[h]) i)) at hh
    exact hshift ((pick_injective ha hh).symm)
  · obtain ⟨j,hj,hj'⟩ := bad_cut_near_mismatch_all_centers σ b ha₀ ha₁ ha hshared
      (B/K) h m i hshift hmatch
    apply hj'
    have hh := he j hj
    change K*(A _).offset-(1-(A _).slope)*B=0 at hh
    change (A _).slope*(B/K)+(A _).offset=B/K
    field_simp
    linear_combination hh

private theorem card_of_rotated_cover {I : Type*} [DecidableEq I]
    (σ : Equiv.Perm I) (s t : Finset I) (L : ℕ)
    (hc : ∀ i ∈ s, ∃ j < L, (σ^[j]) (σ.symm i) ∈ t) :
    s.card ≤ L*t.card := by
  classical
  let θ (j : ℕ) : Equiv.Perm I := (σ^j)*σ.symm
  have hθ (j : ℕ) (i : I) : θ j i=(σ^[j]) (σ.symm i) := by
    simp only [θ,Equiv.Perm.coe_mul,Equiv.Perm.coe_pow,comp_apply]
  have hsub : s ⊆ (Finset.range L).biUnion (fun j=>t.map (θ j).symm.toEmbedding) := by
    intro i hi
    obtain ⟨j,hj,hj'⟩ := hc i hi
    apply Finset.mem_biUnion.mpr
    refine ⟨j,Finset.mem_range.mpr hj,?_⟩
    apply Finset.mem_map.mpr
    refine ⟨θ j i,?_,by simp⟩
    simpa only [hθ] using hj'
  calc
    _ ≤ ((Finset.range L).biUnion (fun j=>t.map (θ j).symm.toEmbedding)).card := Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range L, (t.map (θ j).symm.toEmbedding).card := Finset.card_biUnion_le
    _ = _ := by simp

/-- Quantitative sparse-exception obstruction. If every position sees a
matching neighbor within m steps, each nonzero chart has at least one bad
row per m+4 shifted mismatches. The modulus and window length may vary. -/
theorem chart_error_count {I F : Type*} [Fintype I] [Field F] [DecidableEq F]
    (σ : Equiv.Perm I) (b : I → Bool) {a₀ a₁ c₀ c₁ : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ ≠ a₁)
    (hshared : ∀ r : F, ¬(a₀*r+c₀=r ∧ a₁*r+c₁=r))
    (h m : ℕ) (hmatch : ∀ i, ∃ j ≤ m, b ((σ^[j+1]) i)=b ((σ^[j]) i))
    (K B : F) (hKB : K ≠ 0 ∨ B ≠ 0) :
    (Finset.univ.filter (fun i=>b ((σ^[h]) i) ≠ b i)).card ≤
      (m+4)*(Finset.univ.filter (fun i=>chartError
        (fun i=>branch a₀ a₁ c₀ c₁ (b i)) σ h K B i ≠ 0)).card := by
  classical
  apply card_of_rotated_cover σ
  intro i hi
  have hshift := (Finset.mem_filter.mp hi).2
  obtain ⟨j,hj,hj'⟩ := bad_chart_near_mismatch σ b ha₀ ha₁ ha hshared
    h m i hshift (hmatch i) K B hKB
  exact ⟨j,by omega,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj'⟩⟩

def rotate (n : ℕ) : Equiv.Perm (ZMod n) := Equiv.addRight 1

theorem rotate_iterate (n k : ℕ) (i : ZMod n) : ((rotate n)^[k]) i=i+k := by
  change (·+(1 : ZMod n))^[k] i=i+k
  simp

theorem rotate_orbit (n : ℕ) [NeZero n] (i j : ZMod n) :
    ∃ k : ℕ, ((rotate n)^[k]) i=j := by
  refine ⟨(j-i).val,?_⟩
  rw [rotate_iterate,ZMod.natCast_zmod_val]
  abel

/-- Every proper positive rotation changes the word. -/
def PrimitiveBinaryWord {n : ℕ} (b : ZMod n → Bool) : Prop :=
  ∀ h : ℕ, 0<h → h<n → ∃ i, b (i+h) ≠ b i

theorem primitive_has_matching_neighbors {n : ℕ} (hn : 3 ≤ n)
    (b : ZMod n → Bool) (hb : PrimitiveBinaryWord b) :
    ∃ i, b ((rotate n) i)=b i := by
  by_contra he
  push Not at he
  obtain ⟨i,hi⟩ := hb 2 (by omega) (by omega)
  have h₀ := he i
  have h₁ := he ((rotate n) i)
  have hs : (rotate n) ((rotate n) i)=i+2 := by
    change i+1+1=i+2
    ring
  rw [hs] at h₁
  have hh : b (i+2)=b i := by
    cases hx : b i <;> cases hy : b ((rotate n) i) <;> cases hz : b (i+2) <;>
      simp_all
  exact hi hh

/-- All proper overlapping cuts of a primitive cyclic binary word are
covered, with no upper bound on its period or cut length. -/
theorem primitive_no_common_chart {n : ℕ} [NeZero n] {F : Type*} [Field F]
    (hn : 3 ≤ n) (b : ZMod n → Bool) (hb : PrimitiveBinaryWord b)
    {a₀ a₁ c₀ c₁ : F}
    (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0) (ha : a₀ ≠ a₁)
    (hshared : ∀ r : F, ¬(a₀*r+c₀=r ∧ a₁*r+c₁=r))
    (h : ℕ) (hh : 0<h) (hhn : h<n) (K B : F)
    (he : ∀ i, let A := Affine.cut (fun i=>branch a₀ a₁ c₀ c₁ (b i)) (rotate n) h i
      K*A.offset-(1-A.slope)*B=0) : K=0 ∧ B=0 := by
  apply no_common_window_chart (rotate n) b (rotate_orbit n) ha₀ ha₁ ha hshared h
    ?_ (primitive_has_matching_neighbors hn b hb) K B he
  simpa only [rotate_iterate] using hb h hh hhn

private theorem native_parameters {F : Type*} [Field F]
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) :
    (3/4:F) ≠ 0 ∧ (9/8:F) ≠ 0 ∧ (3/4:F) ≠ 9/8 ∧
      ∀ r : F, ¬((3/4)*r+1/4=r ∧ (9/8)*r+5/8=r) := by
  have h₄ : (4:F) ≠ 0 := by convert pow_ne_zero 2 h₂ using 1; norm_num
  have h₈ : (8:F) ≠ 0 := by convert pow_ne_zero 3 h₂ using 1; norm_num
  have h₉ : (9:F) ≠ 0 := by convert pow_ne_zero 2 h₃ using 1; norm_num
  have h₆ : (6:F) ≠ 0 := by convert mul_ne_zero h₂ h₃ using 1; norm_num
  refine ⟨div_ne_zero h₃ h₄,div_ne_zero h₉ h₈,?_,?_⟩
  · intro he
    field_simp [h₄,h₈] at he
    have hh : (3:F)*4=0 := by linear_combination -he
    exact mul_ne_zero h₃ h₄ hh
  · intro r ⟨h₀,h₁⟩
    field_simp [h₄] at h₀
    field_simp [h₈] at h₁
    exact h₆ (by linear_combination h₀+h₁)

/-- In every prime field other than characteristics two and three, there is
no common nonzero chart for all proper overlapping cuts of the native
mixed-sign episode alphabet U=(3x+1)/4, V=(9x+5)/8. -/
theorem native_no_common_chart {n : ℕ} [NeZero n] {F : Type*} [Field F]
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (hn : 3 ≤ n) (b : ZMod n → Bool) (hb : PrimitiveBinaryWord b)
    (h : ℕ) (hh : 0<h) (hhn : h<n) (K B : F)
    (he : ∀ i, let A := Affine.cut (fun i=>branch (3/4:F) (9/8) (1/4) (5/8) (b i)) (rotate n) h i
      K*A.offset-(1-A.slope)*B=0) : K=0 ∧ B=0 := by
  obtain ⟨ha₀,ha₁,ha,hs⟩ := native_parameters h₂ h₃
  exact primitive_no_common_chart hn b hb ha₀ ha₁ ha hs h hh hhn K B he

/-- The sparse-exception consumer for the actual native episode alphabet. -/
theorem native_chart_error_count {I F : Type*} [Fintype I] [Field F] [DecidableEq F]
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (σ : Equiv.Perm I) (b : I → Bool) (h m : ℕ)
    (hmatch : ∀ i, ∃ j ≤ m, b ((σ^[j+1]) i)=b ((σ^[j]) i))
    (K B : F) (hKB : K ≠ 0 ∨ B ≠ 0) :
    (Finset.univ.filter (fun i=>b ((σ^[h]) i) ≠ b i)).card ≤
      (m+4)*(Finset.univ.filter (fun i=>chartError
        (fun i=>branch (3/4:F) (9/8) (1/4) (5/8) (b i)) σ h K B i ≠ 0)).card := by
  obtain ⟨ha₀,ha₁,ha,hs⟩ := native_parameters h₂ h₃
  exact chart_error_count σ b ha₀ ha₁ ha hs h m hmatch K B hKB

private theorem no_shared_of_determinant {F : Type*} [Field F] {a₀ a₁ c₀ c₁ : F}
    (hd : (1-a₀)*c₁-(1-a₁)*c₀ ≠ 0) :
    ∀ r : F, ¬(a₀*r+c₀=r ∧ a₁*r+c₁=r) := by
  intro r ⟨h₀,h₁⟩
  apply hd
  linear_combination (1-a₀)*h₁-(1-a₁)*h₀

private theorem yah_parameters {F : Type*} [Field F]
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0) :
    (243/256:F) ≠ 0 ∧ (2187/2048:F) ≠ 0 ∧ (243/256:F) ≠ 2187/2048 ∧
      ∀ r : F, ¬((243/256)*r+51/256=r ∧ (2187/2048)*r+651/2048=r) := by
  have h₂₅₆ : (256:F) ≠ 0 := by convert pow_ne_zero 8 h₂ using 1; norm_num
  have h₂₀₄₈ : (2048:F) ≠ 0 := by convert pow_ne_zero 11 h₂ using 1; norm_num
  have h₈₁₉₂ : (8192:F) ≠ 0 := by convert pow_ne_zero 13 h₂ using 1; norm_num
  have h₂₄₃ : (243:F) ≠ 0 := by convert pow_ne_zero 5 h₃ using 1; norm_num
  have h₂₁₈₇ : (2187:F) ≠ 0 := by convert pow_ne_zero 7 h₃ using 1; norm_num
  refine ⟨div_ne_zero h₂₄₃ h₂₅₆,div_ne_zero h₂₁₈₇ h₂₀₄₈,?_,?_⟩
  · intro he
    field_simp [h₂₅₆,h₂₀₄₈] at he
    have hh : (256:F)*243=0 := by linear_combination -he
    exact mul_ne_zero h₂₅₆ h₂₄₃ hh
  · apply no_shared_of_determinant
    have he : (1-(243/256:F))*(651/2048)-(1-2187/2048)*(51/256)=243/8192 := by
      field_simp [h₂₅₆,h₂₀₄₈,h₈₁₉₂]
      ring
    rw [he]
    exact div_ne_zero h₂₄₃ h₈₁₉₂

/-- The same conclusion holds for the YAH dimer blocks B^2 A and B^3 A. -/
theorem yah_no_common_chart {n : ℕ} [NeZero n] {F : Type*} [Field F]
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (hn : 3 ≤ n) (b : ZMod n → Bool) (hb : PrimitiveBinaryWord b)
    (h : ℕ) (hh : 0<h) (hhn : h<n) (K B : F)
    (he : ∀ i, let A := Affine.cut (fun i=>branch (243/256:F) (2187/2048) (51/256) (651/2048) (b i)) (rotate n) h i
      K*A.offset-(1-A.slope)*B=0) : K=0 ∧ B=0 := by
  obtain ⟨ha₀,ha₁,ha,hs⟩ := yah_parameters h₂ h₃
  exact primitive_no_common_chart hn b hb ha₀ ha₁ ha hs h hh hhn K B he

/-- The sparse-exception consumer for the YAH dimer alphabet. -/
theorem yah_chart_error_count {I F : Type*} [Fintype I] [Field F] [DecidableEq F]
    (h₂ : (2:F) ≠ 0) (h₃ : (3:F) ≠ 0)
    (σ : Equiv.Perm I) (b : I → Bool) (h m : ℕ)
    (hmatch : ∀ i, ∃ j ≤ m, b ((σ^[j+1]) i)=b ((σ^[j]) i))
    (K B : F) (hKB : K ≠ 0 ∨ B ≠ 0) :
    (Finset.univ.filter (fun i=>b ((σ^[h]) i) ≠ b i)).card ≤
      (m+4)*(Finset.univ.filter (fun i=>chartError
        (fun i=>branch (243/256:F) (2187/2048) (51/256) (651/2048) (b i)) σ h K B i ≠ 0)).card := by
  obtain ⟨ha₀,ha₁,ha,hs⟩ := yah_parameters h₂ h₃
  exact chart_error_count σ b ha₀ ha₁ ha hs h m hmatch K B hKB

#print axioms native_no_common_chart
#print axioms yah_no_common_chart

end CollatzConjecture.OverlappingCutRigidity
