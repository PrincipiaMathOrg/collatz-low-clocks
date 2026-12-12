import Collatz.Community.Ledger.TriplingReturnWindows
import Collatz.Community.Ledger.TriplingMersennePostSynchronization

/-! A phase obstruction for every finite gap bound. -/
namespace CollatzConjecture.TriplingReturnIsolation
open Function TriplingReturnWindows

def Isolated (P : ℕ → Prop) (m W h : ℕ) : Prop :=
  ∀ k, h < k → k ≤ h+W → ¬ (P (crest m h) ↔ P (crest m k))

/-- A single change of a binary label forces arbitrarily wide isolation.
Only invariance under synchronous meetings is needed. -/
theorem isolation {P : ℕ → Prop}
    (sync : ∀ x y t, shortcutStep^[t] x = shortcutStep^[t] y → (P x ↔ P y))
    {m H : ℕ} (om : Odd m) (bad : ¬ (P (crest m H) ↔ P (crest m (H+1)))) (W : ℕ) :
    ∃ h, H ≤ h ∧ Isolated P m W h := by
  obtain ⟨b,D,t,large,_,all⟩ := windows m om (H+1) W
  have slab (i : ℕ) (hi : i ≤ W) : P (crest m (b+i)) ↔ P (crest m b) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : shortcutStep^[t] (crest m (b+i)) =
          shortcutStep^[t] (crest m (b+i+1)) := by simpa using all 0 i (by omega)
      rw [← add_assoc]
      exact (sync _ _ _ e).symm.trans (ih (by omega))
  classical
  let A := (Finset.Icc H b).filter fun i => ¬ (P (crest m i) ↔ P (crest m b))
  have ne : A.Nonempty := by
    by_cases v : P (crest m H) ↔ P (crest m b)
    · exact ⟨H+1,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,large⟩,
        fun e => bad (v.trans e.symm)⟩⟩
    · exact ⟨H,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩,v⟩⟩
  let h := A.max' ne
  obtain ⟨ih,diff⟩ := Finset.mem_filter.mp (show h ∈ A from Finset.max'_mem _ _)
  obtain ⟨ph,le⟩ := Finset.mem_Icc.mp ih
  refine ⟨h,ph,?_⟩
  intro k hk kw same
  by_cases kb : k ≤ b
  · have ka : k ∈ A := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega,kb⟩, fun e => diff (same.trans e)⟩
    exact hk.not_ge (Finset.le_max' A k ka)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show b ≤ k by omega)
  exact diff (same.trans (slab i (by omega)))

private def Light (x : ℕ) := ∃ i : ℕ, shortcutStep^[2*i] x = 1

private theorem period (i : ℕ) : shortcutStep^[2*i] 1 = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,iterate_add_apply,show shortcutStep^[2] 1=1 by decide,ih]

private theorem transfer {x y a b : ℕ} (par : a%2=b%2)
    (e : shortcutStep^[a] x = shortcutStep^[b] y) (l : Light x) : Light y := by
  obtain ⟨i,f⟩ := l
  refine ⟨(2*i+a+b)/2,?_⟩
  rw [show 2*((2*i+a+b)/2)=2*i+a+b by omega,
    iterate_add_apply _ (2*i+a) b,←e,←iterate_add_apply,
    show 2*i+a+a=2*a+2*i by omega,iterate_add_apply _ (2*a) (2*i),f,period]

private theorem change_of_phase : ¬ (Light (crest 1 10) ↔ Light (crest 1 11)) := by
  have a : shortcutStep^[32] (crest 1 10) = 1 := by decide +kernel
  have b : shortcutStep^[88] (crest 1 11) = 2 := by decide +kernel
  intro eq
  obtain ⟨i,e⟩ := eq.mp ⟨16,a⟩
  have p2 (j : ℕ) : shortcutStep^[2*j] 2 = 2 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.mul_succ,iterate_add_apply,show shortcutStep^[2] 2=2 by decide,ih]
  have f : shortcutStep^[2*i+88] (crest 1 11) = 2 := by
    rw [iterate_add_apply _ (2*i) 88,b,p2]
  rw [add_comm,iterate_add_apply _ 88 (2*i),e,show shortcutStep^[88] 1 = 1 from period 44] at f
  omega

/-- There is no finite W even at m=1 for which all forward returns
can have clocks of the same parity. -/
theorem odd_required (W : ℕ) :
    ∃ h, 10 ≤ h ∧ ∀ k, h < k → k ≤ h+W → ∀ a b : ℕ,
      shortcutStep^[a] (crest 1 h) = shortcutStep^[b] (crest 1 k) →
        a%2 ≠ b%2 ∧ h < max a b := by
  have sync : ∀ x y t, shortcutStep^[t] x = shortcutStep^[t] y → (Light x ↔ Light y) :=
    fun _ _ _ e => ⟨transfer rfl e,transfer rfl e.symm⟩
  obtain ⟨h,ph,iso⟩ := isolation sync (by decide) change_of_phase W
  refine ⟨h,ph,?_⟩
  intro k hk kw a b e
  have neq : a%2 ≠ b%2 := fun p => iso k hk kw ⟨transfer p e,transfer p.symm e.symm⟩
  refine ⟨neq,?_⟩
  by_contra! le
  have ca : crest 1 h+1=1*3^h := by
    unfold crest; have : 0 < 3^h := by positivity
    omega
  have cb : crest 1 k+1=3^(k-h)*3^h := by
    rw [←pow_add,Nat.sub_add_cancel hk.le]
    unfold crest; have : 0 < 3^k := by positivity
    omega
  have ab := (TriplingMersennePostSynchronization.synchronize ca cb
    (by decide) ((by decide : Odd (3:ℕ)).pow)
    (Nat.pow_le_pow_right (by decide) le) e).1
  exact neq (by rw [ab])

#print axioms isolation
#print axioms odd_required
end CollatzConjecture.TriplingReturnIsolation
