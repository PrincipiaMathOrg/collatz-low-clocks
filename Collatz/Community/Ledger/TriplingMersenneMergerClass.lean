import Collatz.Ledger.MixedResiduesMore

/-! Detecting a synchronized merger for the two ternary-center arms of
@adriendeliege's Mersenne analysis (n-0fd29b698e). The affine translation
of each arm is the ledger theorem `shortcutIterate_add_pow`. -/
namespace CollatzConjecture.TriplingMersenneMergerClass

def Merger (h x : ℕ) : Prop :=
  shortcutStep^[h] (27*x-1) = shortcutStep^[h] (x-1)

def Criterion (h r : ℕ) : Prop :=
  Merger h r ∧ 27*shortcutSlope h (27*r-1) = shortcutSlope h (r-1)

private theorem progression_form {h r : ℕ} (hr : 0<r) (t : ℕ) :
    Merger h (r+2^h*t) ↔
    shortcutStep^[h] (27*r-1) + (27*shortcutSlope h (27*r-1))*t =
      shortcutStep^[h] (r-1) + shortcutSlope h (r-1)*t := by
  have upper : 27*(r+2^h*t)-1 = (27*r-1)+2^h*(27*t) := by
    rw [Nat.mul_add, show 27*(2^h*t) = 2^h*(27*t) by ring]
    omega
  have lower : r+2^h*t-1 = (r-1)+2^h*t := by omega
  unfold Merger
  rw [upper, lower, shortcutIterate_add_pow, shortcutIterate_add_pow,
      show shortcutSlope h (27*r-1)*(27*t) = (27*shortcutSlope h (27*r-1))*t by ring]

theorem on_progression {h r : ℕ} (hr : 0<r) (cert : Criterion h r) (t : ℕ) :
    Merger h (r+2^h*t) := by
  obtain ⟨base,slope⟩ := cert
  unfold Merger at base
  apply (progression_form hr t).mpr
  rw [base,slope]

private theorem affine_rigid {a b c d s t : ℕ} (ne : s≠t)
    (es : a+b*s=c+d*s) (et : a+b*t=c+d*t) : a=c ∧ b=d := by
  have ezs : (a:ℤ)+b*s=c+d*s := by exact_mod_cast es
  have ezt : (a:ℤ)+b*t=c+d*t := by exact_mod_cast et
  have prod : ((b:ℤ)-d)*((s:ℤ)-t)=0 := by linear_combination ezs-ezt
  have bd : b=d := by
    rcases mul_eq_zero.mp prod with e|e <;> omega
  subst d
  exact ⟨by omega,rfl⟩

theorem of_two_parameters {h r s t : ℕ} (hr : 0<r) (ne : s≠t)
    (hs : Merger h (r+2^h*s)) (ht : Merger h (r+2^h*t)) : Criterion h r :=
  affine_rigid ne ((progression_form hr s).mp hs) ((progression_form hr t).mp ht)

theorem on_progression_iff {h r : ℕ} (hr : 0<r) :
    (∀ t : ℕ, Merger h (r+2^h*t)) ↔ Criterion h r :=
  ⟨fun f => of_two_parameters hr (show 0≠1 by decide) (f 0) (f 1),
   fun c => on_progression hr c⟩

private theorem as_parameter {h r x : ℕ} (le : r≤x) (cell : x ≡ r [MOD 2^h]) :
    ∃ t : ℕ, x=r+2^h*t := by
  obtain ⟨t,et⟩ := (Nat.modEq_iff_dvd' le).mp cell.symm
  exact ⟨t,by omega⟩

theorem on_cell {h r x : ℕ} (hr : 0<r) (cert : Criterion h r)
    (le : r≤x) (cell : x ≡ r [MOD 2^h]) : Merger h x := by
  obtain ⟨t,rfl⟩ := as_parameter le cell
  exact on_progression hr cert t

/-- Any distinct positive witnesses in the class suffice, even when the
chosen positive representative is larger than either witness. -/
theorem of_two {h r x y : ℕ} (hr : 0<r) (hx : 0<x) (hy : 0<y) (ne : x≠y)
    (cx : x ≡ r [MOD 2^h]) (cy : y ≡ r [MOD 2^h])
    (mx : Merger h x) (my : Merger h y) : Criterion h r := by
  let b := min r (min x y)
  have pb : 0<b := lt_min hr (lt_min hx hy)
  have br : b≤r := min_le_left _ _
  have bx : b≤x := (min_le_right _ _).trans (min_le_left _ _)
  have by' : b≤y := (min_le_right _ _).trans (min_le_right _ _)
  have cb : b ≡ r [MOD 2^h] := by
    dsimp [b]
    rcases min_choice x y with e|e <;> rw [e]
    · rcases min_choice r x with e|e
      · rw [e]
      · rw [e]; exact cx
    · rcases min_choice r y with e|e
      · rw [e]
      · rw [e]; exact cy
  obtain ⟨i,ei⟩ := as_parameter bx (cx.trans cb.symm)
  obtain ⟨j,ej⟩ := as_parameter by' (cy.trans cb.symm)
  have nij : i≠j := fun eq => ne (by rw [ei,ej,eq])
  have cert := of_two_parameters pb nij (ei ▸ mx) (ej ▸ my)
  obtain ⟨k,ek⟩ := as_parameter br cb.symm
  apply (on_progression_iff hr).mp
  intro t
  rw [ek, show b+2^h*k+2^h*t=b+2^h*(k+t) by ring]
  exact on_progression pb cert _

theorem positive_cell_iff {h r : ℕ} (hr : 0<r) :
    (∀ x : ℕ, 0<x → x ≡ r [MOD 2^h] → Merger h x) ↔ Criterion h r := by
  constructor
  · intro all
    apply (on_progression_iff hr).mp
    intro t
    exact all _ (by omega) (Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _))
  · intro cert x hx cx
    have step := on_progression hr cert 1
    have cnext : r+2^h*1 ≡ r [MOD 2^h] := by
      change (r+2^h*1)%(2^h)=r%(2^h)
      exact Nat.add_mul_mod_self_left _ _ _
    exact (of_two hx hr (by omega) (by have := Nat.two_pow_pos h; omega)
      cx.symm (cnext.trans cx.symm) cert.1 step).1

#print axioms on_cell
#print axioms on_progression_iff
#print axioms of_two
#print axioms positive_cell_iff
end CollatzConjecture.TriplingMersenneMergerClass
