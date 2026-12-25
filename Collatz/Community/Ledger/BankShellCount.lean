import Collatz.Community.Ledger.BankShellMembership
import Collatz.Community.Ledger.BankRayShellFractionCore

namespace CollatzConjecture.BankShellCount
open BankShellScan BankShellTest BankRayIntervals BankExitWords
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem residue_count {m r L T : ℕ} (lt : r < m) (E : m * L = T)
    (X : Finset ℕ) (mem : ∀ z, z ∈ X ↔ z < T ∧ z % m = r) :
    X.card = L := by
  have pos : 0 < m := Nat.zero_lt_of_lt lt
  let f := fun j : ℕ => r + m*j
  have same : X = (Finset.range L).image f := by
    ext z
    simp only [mem z,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨hz,hr⟩
      refine ⟨z/m,(Nat.div_lt_iff_lt_mul pos).mpr ?_,?_⟩
      · rwa [mul_comm,E]
      · change z%m=r at hr
        unfold f
        rw [← hr,Nat.mod_add_div]
    · rintro ⟨j,hj,rfl⟩
      constructor
      · calc
          f j < m*(j+1) := by unfold f; rw [Nat.mul_succ]; omega
          _ ≤ m*L := Nat.mul_le_mul_left m hj
          _ = T := E
      · change (r + m*j)%m = r
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  have injf : Function.Injective f := by
    intro x y he
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel he)
  rw [same,Finset.card_image_of_injective _ injf,Finset.card_range]

def cell (n a : ℕ) := (Finset.range (3^35)).filter (matchesCode n a)
def bank := (Finset.range (3^35)).filter valid
def units := (Finset.range (3^35)).filter (fun x => ¬ 3 ∣ x)

theorem cell_count {n a} (ha : Accepted n a) : (cell n a).card = weight n a := by
  have E : 3^e n a * weight n a = 3^35 := by
    unfold weight
    rw [← pow_add,Nat.add_sub_of_le (cert ha).2.2.2.2]
  apply residue_count (Nat.mod_lt (BankShellScan.code n a) (by positivity : 0 < 3^e n a)) E
  intro z
  simp only [cell,Finset.mem_filter,Finset.mem_range,matchesCode,Nat.ModEq]

theorem rowCount (s : Finset ℕ) (n : ℕ) (h : ∀ a ∈ s, Accepted n a) :
    (s.biUnion (cell n)).card = ∑ a ∈ s, weight n a := by
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun a ha => cell_count (h a ha)
  · intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro x hx hy
    unfold cell at hx hy
    exact ne (BankShellLift.unique (x:=x) (h a ha) (h b hb)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2).2

theorem decompose :
    bank = words15.toFinset.biUnion (cell 15) ∪ words14.toFinset.biUnion (cell 14) := by
  ext x
  simp only [bank,cell,Finset.mem_filter,Finset.mem_range,Finset.mem_union,Finset.mem_biUnion,
    List.mem_toFinset,valid]
  constructor
  · rintro ⟨lt,n,a,h,v⟩
    rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · exact Or.inl ⟨a,h,lt,v⟩
    · exact Or.inr ⟨a,h,lt,v⟩
  · rintro (⟨a,h,lt,v⟩ | ⟨a,h,lt,v⟩)
    · exact ⟨lt,15,a,Or.inl ⟨rfl,h⟩,v⟩
    · exact ⟨lt,14,a,Or.inr ⟨rfl,h⟩,v⟩

theorem distinct (s t : Finset ℕ) (hs : ∀ a ∈ s, Accepted 15 a)
    (ht : ∀ b ∈ t, Accepted 14 b) :
    Disjoint (s.biUnion (cell 15)) (t.biUnion (cell 14)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  simp only [Finset.mem_biUnion,cell,Finset.mem_filter] at hx hy
  obtain ⟨a,ha,_,p⟩ := hx
  obtain ⟨b,hb,_,q⟩ := hy
  have H := BankShellLift.unique (x:=x) (hs a ha) (ht b hb) p q
  exact (by decide : (15:ℕ) ≠ 14) H.1

theorem count : bank.card = 12113730 := by
  have H := rowCount words15.toFinset 15 (fun _ h => Or.inl ⟨rfl,List.mem_toFinset.mp h⟩)
  have J := rowCount words14.toFinset 14 (fun _ h => Or.inr ⟨rfl,List.mem_toFinset.mp h⟩)
  have E := distinct words15.toFinset words14.toFinset
    (fun _ h => Or.inl ⟨rfl,List.mem_toFinset.mp h⟩)
    (fun _ h => Or.inr ⟨rfl,List.mem_toFinset.mp h⟩)
  rw [decompose,Finset.card_union_of_disjoint E,H,J,total]

theorem subset : bank ⊆ units := by
  intro x h
  simp only [bank,units,Finset.mem_filter] at h ⊢
  obtain ⟨lt,n,a,ha,v⟩ := h
  exact ⟨lt,isUnit ha v⟩

theorem unitCount : units.card = 2*3^34 := by
  let R := Finset.range (3^35)
  let V := R.filter (fun x => 3 ∣ x)
  have v : V.card = 3^34 := by
    apply residue_count (by decide : 0 < 3) (by decide +kernel : 3*3^34=3^35)
    intro z
    simp only [V,R,Finset.mem_filter,Finset.mem_range,Nat.dvd_iff_mod_eq_zero]
  have E : units = R \ V := by
    ext x
    simp only [units,R,V,Finset.mem_filter,Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1,fun v => h.2 v.2⟩,fun h => ⟨h.1,fun d => h.2 ⟨h.1,d⟩⟩⟩
  have sub : V ⊆ R := Finset.filter_subset _ _
  rw [E,Finset.card_sdiff_of_subset sub,v]
  unfold R
  rw [Finset.card_range]
  exact BankRayShellFractionCore.unit_count.1

theorem fraction : (bank.card:ℚ)/units.card = 672985/3^32 := by
  rw [count,unitCount]
  norm_num

#print axioms count
theorem periodic (x : ℕ) : x % 3^35 ∈ bank ↔ valid x := by
  have E {n a : ℕ} (h : Accepted n a) :
      matchesCode n a (x % 3^35) ↔ matchesCode n a x := by
    unfold matchesCode Nat.ModEq
    rw [Nat.mod_mod_of_dvd x (pow_dvd_pow 3 (cert h).2.2.2.2)]
  have lt := Nat.mod_lt x (by positivity : 0 < 3^35)
  simp only [bank,Finset.mem_filter,Finset.mem_range,lt,true_and,valid]
  refine exists_congr fun n => exists_congr fun a => ?_
  exact and_congr_right (fun ha => E ha)

theorem shell {i : Fin 5} {r u z : ℕ} (hr : 13 ≤ r)
    (hu : ¬ 3 ∣ u) (hy : BankRayCoordinate.Y (BankOriginalPurchases.families i) z =
    3^BankRayDensity.depth i r*u) :
    BankRayDensity.U i z ↔ normalized i r u % 3^35 ∈ bank :=
  (criterion hr hu hy).trans (periodic _).symm

#print axioms shell
#print axioms fraction
end
end CollatzConjecture.BankShellCount
