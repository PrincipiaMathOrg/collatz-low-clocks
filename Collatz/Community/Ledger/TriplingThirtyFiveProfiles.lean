import Collatz.Community.Ledger.TriplingThirtyFiveAffineShift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace CollatzConjecture.TriplingThirtyFiveProfiles

/-- The admitted CRT form of the thirteen-cell dyadic charged core.
On admitted inputs, this is M35 with its rare `-8 mod 2^40` charge removed. -/
def core : List (ℕ × ℕ) :=
  [(288,64),(1152,784),(1152,1072),(576,136),(1152,856),
   (576,388),(576,172),(288,226),(144,10),(288,262),
   (36,1),(144,19),(72,55)]

/-- The literal M35 list with the remaining rare partial charge removed. -/
def relaxed : List (ℕ × ℕ) :=
  TriplingThirtyFiveAffineShift.marks.filter (fun c => c ≠ (1099511627776,1099511627768))

/-- The thirteen remaining `(g,d,D)` indices. -/
def profiles : List (ℕ × ℕ × ℕ) :=
  [(2,1,3),(2,2,4),(2,2,5),(2,3,5),(2,3,6),(2,4,6),(2,4,7),
   (3,0,3),(3,1,3),(3,1,4),(3,2,4),(3,2,5),(3,3,5)]

private def coarseFree (d i : ℕ) : Prop :=
  ∀ c ∈ core, c.1 ∣ 2^d*144 → (2^d*i)%c.1 ≠ c.2

private instance (d i : ℕ) : Decidable (coarseFree d i) := by unfold coarseFree; infer_instance
private def modulus (c : Fin 3) : ℕ := if c = 0 then 8 else 16
private def residue (c : Fin 3) : ℕ := if c = 0 then 5 else if c = 1 then 9 else 1

private theorem table : ∀ (d : Fin 5) (i : Fin 144) (t : Fin 2) (c : Fin 3),
    let D := d.val+2+t.val
    i.val%2=1 → (2^d.val*i.val)%9=1 → (3^D*i.val)%modulus c=residue c →
    coarseFree d.val i.val → (2+c.val,d.val,D) ∈ profiles := by decide +kernel

private theorem reduce (k u m : ℕ) (h : m ∣ k*144) : (k*(u%144))%m = (k*u)%m := by
  obtain ⟨j,hj⟩ := h
  have e : k*u = k*(u%144)+m*(j*(u/144)) := by
    calc k*u = k*(u%144+144*(u/144)) := by rw [Nat.mod_add_div]
         _ = k*(u%144)+(k*144)*(u/144) := by ring
         _ = _ := by rw [hj]; ring
  rw [e]
  simp

/-- The mask leaves no other physical index at an admitted free parent. -/
theorem profile_of_core_free {d D g u v : ℕ} (free : ∀ c∈core, (2^d*u)%c.1 ≠ c.2)
    (adm : (2^d*u)%9=1) (ou : Odd u) (ov : Odd v) (hg : 2≤g)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v) : (g,d,D) ∈ profiles := by
  have hd : d<5 := by
    by_contra! h
    have div : 32∣2^d*u := (Nat.pow_dvd_pow 2 h).trans (dvd_mul_right _ _)
    have rem32 : (2^d*u)%32=0 := Nat.mod_eq_zero_of_dvd div
    exact free (288,64) (by decide) (by change (2^d*u)%288=64; omega)
  obtain ⟨t,ht⟩ : ∃ t : Fin 2, D=d+2+t.val := by
    rcases phase with rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨q,hv⟩ := ov
  have useTable (c : Fin 3) (mark : (3^D*u)%modulus c=residue c) : (2+c.val,d,D) ∈ profiles := by
    have hm : modulus c ∣ 144 := by unfold modulus; split <;> decide
    have answer := table ⟨d,hd⟩ ⟨u%144,Nat.mod_lt _ (by decide)⟩ t c
    dsimp only at answer
    rw [←ht] at answer
    apply answer
    · obtain ⟨w,hw⟩ := ou; omega
    · rw [reduce _ _ _ (dvd_mul_of_dvd_right (by decide : 9∣144) _)]; exact adm
    · rw [reduce _ _ _ (dvd_mul_of_dvd_right hm _)]; exact mark
    · intro z hz hdiv; rw [reduce _ _ _ hdiv]; exact free z hz
  rcases (show g=2 ∨ g=3 ∨ 4≤g by omega) with rfl | rfl | high
  · apply useTable 0
    change (3^D*u)%8=5; rw [shape]; norm_num; omega
  · apply useTable 1
    change (3^D*u)%16=9; rw [shape]; norm_num; omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le high
    have e : 2^(4+j)*v=16*(2^j*v) := by rw [pow_add]; ring
    have noClockFour := useTable 2 (by change (3^D*u)%16=1; rw [shape,e]; omega)
    exact False.elim ((by simp [profiles] : (4,d,D) ∉ profiles) noClockFour)

#print axioms profile_of_core_free
end CollatzConjecture.TriplingThirtyFiveProfiles
