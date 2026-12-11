import Collatz.Community.Ledger.OriginalUpperWindowDensity

/-! # Hitting every fixed index class in a block with vanishing exclusions -/
namespace CollatzConjecture.OriginalSparseBlockResidues

open Finset Function Filter
open OriginalUpperWindowDensity (Success sites)
open WidePaidEnumeration (count)
open WidePaidDiophantine (CZRational23)
open OriginalRowZeroTwelveShortPath (accepts)
set_option Elab.async false

/-- At most one in 2d indices may be missing. Then every residue modulo
d occurs among the retained indices, including in an incomplete final period. -/
theorem hit {N d a : ℕ} {G : Finset ℕ} (pos : 0<d) (large : d≤N) (res : a<d)
    (sub : G⊆range N) (loss : (2*d)*(N-G.card)≤N) :
    ∃ t∈G,t%d=a := by
  classical
  by_contra! absent
  let f (k : ℕ):=a+d*k
  have inj : Injective f := fun i j eq=>Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel eq)
  have cover : (range (N/d)).image f⊆range N \ G := by
    intro x hx
    obtain ⟨k,hk,rfl⟩:=mem_image.mp hx
    have kmax:=mem_range.mp hk
    have endrow : d*(k+1)≤N := (Nat.mul_le_mul_left _ kmax).trans (Nat.mul_div_le N d)
    have inside : f k<N := by
      dsimp only [f]
      rw [Nat.mul_add,Nat.mul_one] at endrow
      omega
    refine mem_sdiff.mpr ⟨mem_range.mpr inside,fun hg=>absent _ hg ?_⟩
    dsimp only [f]
    have co : a+d*k ≡ a [MOD d] := Nat.add_modulus_mul_modEq_iff.mpr (Nat.ModEq.refl a)
    exact Eq.trans co (Nat.mod_eq_of_lt res)
  have min:=card_le_card cover
  rw [card_image_of_injective _ inj,card_range,card_sdiff_of_subset sub,card_range] at min
  have allowed:= (Nat.mul_le_mul_left (2*d) min).trans loss
  have qpos : 1≤N/d := (Nat.le_div_iff_mul_le pos).mpr (by simpa using large)
  have full : N<d*(N/d+1) := by
    have eq:=Nat.mod_add_div N d
    have rem:=Nat.mod_lt N pos
    rw [Nat.mul_add,Nat.mul_one];omega
  have cap := Nat.mul_le_mul_left d (show N/d+1≤2*(N/d) by omega)
  have tw : d*(2*(N/d))=(2*d)*(N/d) := by ring
  exact full.not_ge ((cap.trans_eq tw).trans allowed)

/-- The congruence may change with the scale. The allowed density still
forces every residue class of the fixed modulus eventually. -/
theorem all_residues {A : ℕ→ℕ} (cz : CZRational23)
    (floor : ∀ᶠ m in atTop,2^(1000*m)≤A m)
    (short : ∀ K, ∀ᶠ m in atTop,K*(accepts m (A m)).card≤count m)
    (G : ℕ→ℕ→Prop) (transfer : ∀ᶠ m in atTop,∀ t<count m, Success A m t → G m t)
    (d : ℕ) (pos : 0<d) : ∀ᶠ m in atTop,∀ a<d,∃ t<count m,t%d=a ∧ G m t := by
  filter_upwards [OriginalUpperWindowDensity.deficit cz A floor short G transfer (2*d),
    eventually_ge_atTop (max 4 d)] with m budget big
  intro a residue
  have four : 4 ≤ m := (le_max_left 4 d).trans big
  have many:=WidePaidEnumeration.count_lower four
  have hsize : d≤count m := ((le_max_right 4 d).trans big).trans
    (Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide : 0<2) (show m ≤ 200*m by omega)).trans many))
  have sub : sites G m⊆range (count m) := fun _ h=>mem_range.mpr (OriginalUpperWindowDensity.mem_sites.mp h).1
  obtain ⟨t,ht,entry⟩:=hit pos hsize residue sub budget
  obtain ⟨lt,good⟩:=OriginalUpperWindowDensity.mem_sites.mp ht
  exact ⟨t,lt,entry,good⟩

#print axioms hit
#print axioms all_residues
end CollatzConjecture.OriginalSparseBlockResidues
