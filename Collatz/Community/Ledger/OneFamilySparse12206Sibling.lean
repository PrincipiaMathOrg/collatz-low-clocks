import Collatz.Community.Ledger.OneFamilyResidual
import Collatz.Community.Ledger.OneFamilySparseTwoSiblings
import Collatz.Community.Ledger.HeightOneSparseJacobiOriginal
namespace CollatzConjecture.OneFamilySparse12206Sibling
open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd

private def coeff (a s h : ℕ) :=
  (shortcutStep^[h] a, shortcutSlope h a*(s/2^h))

private theorem affine (a s h t : ℕ) (stride : 2^h ∣ s) :
    shortcutStep^[h] (a+s*t) = (coeff a s h).1+(coeff a s h).2*t := by
  obtain ⟨r,rfl⟩ := stride
  unfold coeff
  rw [Nat.mul_assoc,shortcutIterate_add_pow,
      Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide) : 0 < 2^h)]
  simp only [Nat.mul_assoc]

private theorem row (a s h x d j : ℕ) (stride : 2^h ∣ s) (checked : coeff a s h = (x,d)) :
    shortcutStep^[h] (a+s*j) = x+d*j := by
  rw [affine _ _ _ _ stride,checked]

def buyer (j : ℕ) := 64070585939098+200385994162176*j
def left (j : ℕ) := 1425398472586+4458050224128*j
def right (j : ℕ) := 12655918210186+39582418599936*j
private def n (j : ℕ) := 3344549911+10460353203*j
private def common (j : ℕ) := 200446660207+626913312768*j
private theorem along {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ h x : ℕ, P x ↔ P (shortcutStep^[h] x)
  | 0, _ => Iff.rfl
  | h+1, x => by rw [Function.iterate_succ_apply]; exact (inv x).trans (along inv h _)

private theorem step_even (n : ℕ) : shortcutStep (2*n)=n := by
  have even : Even (2*n) := ⟨n,by omega⟩
  simp [shortcutStep,even]

private theorem step_odd (n : ℕ) : shortcutStep (2*n+1)=3*n+2 := by
  have odd : ¬Even (2*n+1) := by rintro ⟨r,hr⟩; omega
  simp [shortcutStep,odd]
  omega

private theorem odd_prefix (a w : ℕ) (pos : 0 < w) :
    shortcutStep^[a] (2^a*w-1)=3^a*w-1 := by
  induction a generalizing w with
  | zero => simp
  | succ a ih =>
    have p : 0 < 2^a*w := Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) pos
    have start : 2^(a+1)*w-1=2*(2^a*w-1)+1 := by
      rw [show 2^(a+1)*w = 2*(2^a*w) by rw [pow_succ]; ring]; omega
    have next : 3*(2^a*w-1)+2=2^a*(3*w)-1 := by
      rw [show 2^a*(3*w)=3*(2^a*w) by ring]; omega
    rw [Function.iterate_succ_apply,start,step_odd,next,ih (3*w) (by omega)]
    rw [show 3^(a+1)*w=3^a*(3*w) by rw [pow_succ]; ring]

private theorem two_more (v : ℕ) (phase : v%4=3) :
    shortcutStep^[2] (v-1)=shortcutStep^[2] (3*v-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, v=4*k+3 := ⟨v/4,by omega⟩
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
  rw [show 4*k+3-1=2*(2*k+1) by omega,step_even,step_odd,
    show 3*(4*k+3)-1=2*(2*(3*k+2)) by omega,step_even,step_even]


private theorem middle {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (v : ℕ) (pos : 0 < v) :
    (P (9*v-1) ↔ P (3*v-1)) ∨ (P (9*v-1) ↔ P (27*v-1)) := by
  obtain ⟨g,z,odd,form⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  have zp : 0 < z := by obtain ⟨j,eq⟩ := odd; omega
  let w := 3^g*z
  have op : ∀ g : ℕ, Odd (3^g : ℕ) := by
    intro k
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih => rw [pow_succ]; exact ih.mul (show Odd (3:ℕ) from ⟨1,rfl⟩)
  have wo : Odd w := (op g).mul odd
  have phase := Nat.odd_iff.mp wo
  have lead (c : ℕ) (pc : 0 < c) : P (c*v-1) ↔ P (c*w-1) := by
    have h := along inv g (2^g*(c*z)-1)
    rw [odd_prefix _ _ (Nat.mul_pos pc zp)] at h
    rw [form,Nat.mul_left_comm c (2^g) z]
    simpa only [w,Nat.mul_left_comm (3^g) c z] using h
  have meet (a : ℕ) (ha : a%4=3) : P (a-1) ↔ P (3*a-1) := by
    have h := along inv 2 (a-1)
    rw [two_more a ha] at h
    exact h.trans (along inv 2 (3*a-1)).symm
  by_cases first : (3*w)%4=3
  · have h := meet (3*w) first
    rw [show 3*(3*w)=9*w by omega] at h
    exact Or.inl ((lead 9 (by decide)).trans (h.symm.trans (lead 3 (by decide)).symm))
  · have h := meet (9*w) (by omega)
    rw [show 3*(9*w)=27*w by omega] at h
    exact Or.inr ((lead 9 (by decide)).trans (h.trans (lead 27 (by decide)).symm))

private theorem path0 (j : ℕ) : shortcutStep^[23] (left j) = 27*n j-1 := by
  have e := row 1425398472586 4458050224128 23 90302847596 282429536481 j (by decide +kernel) (by decide +kernel)
  have l : left j = 1425398472586+4458050224128*j := by unfold left; omega
  have r : 27*n j-1 = 90302847596+282429536481*j := by unfold n; omega
  rw [l,r]
  exact e

private theorem path1 (j : ℕ) : shortcutStep^[23] (9*left j-1) = 3*n j-1 := by
  have e := row 12828586253273 40122452017152 23 10033649732 31381059609 j (by decide +kernel) (by decide +kernel)
  have l : 9*left j-1 = 12828586253273+40122452017152*j := by unfold left; omega
  have r : 3*n j-1 = 10033649732+31381059609*j := by unfold n; omega
  rw [l,r]
  exact e

private theorem path2 (j : ℕ) : shortcutStep^[38] (buyer j) = 27*n j-1 := by
  have e := row 64070585939098 200385994162176 38 90302847596 282429536481 j (by decide +kernel) (by decide +kernel)
  have l : buyer j = 64070585939098+200385994162176*j := by unfold buyer; omega
  have r : 27*n j-1 = 90302847596+282429536481*j := by unfold n; omega
  rw [l,r]
  exact e

private theorem path3 (j : ℕ) : shortcutStep^[21] (9*buyer j-1) = common j := by
  have e := row 576635273451881 1803473947459584 21 200446660207 626913312768 j (by decide +kernel) (by decide +kernel)
  have l : 9*buyer j-1 = 576635273451881+1803473947459584*j := by unfold buyer; omega
  have r : common j = 200446660207+626913312768*j := by unfold common; omega
  rw [l,r]
  exact e

private theorem path4 (j : ℕ) : shortcutStep^[42] (right j) = 9*n j-1 := by
  have e := row 12655918210186 39582418599936 42 30100949198 94143178827 j (by decide +kernel) (by decide +kernel)
  have l : right j = 12655918210186+39582418599936*j := by unfold right; omega
  have r : 9*n j-1 = 30100949198+94143178827*j := by unfold n; omega
  rw [l,r]
  exact e

private theorem path5 (j : ℕ) : shortcutStep^[25] (9*right j-1) = common j := by
  have e := row 113903263891673 356241767399424 25 200446660207 626913312768 j (by decide +kernel) (by decide +kernel)
  have l : 9*right j-1 = 113903263891673+356241767399424*j := by unfold right; omega
  have r : common j = 200446660207+626913312768*j := by unfold common; omega
  rw [l,r]
  exact e

theorem paid_at_siblings {P : ℕ → Prop} (inv : ∀ m, P m ↔ P (shortcutStep m)) (j : ℕ)
    (pl : Q P (left j)) (pr : Q P (right j)) : Q P (buyer j) := by
  change P (left j) ↔ P (9*left j-1) at pl
  change P (right j) ↔ P (9*right j-1) at pr
  have h0 := along inv 23 (left j); rw [path0] at h0
  have h1 := along inv 23 (9*left j-1); rw [path1] at h1
  have h2 := along inv 38 (buyer j); rw [path2] at h2
  have h3 := along inv 21 (9*buyer j-1); rw [path3] at h3
  have h4 := along inv 42 (right j); rw [path4] at h4
  have h5 := along inv 25 (9*right j-1); rw [path5] at h5
  have outer := h0.symm.trans (pl.trans h1)
  have finish := h4.symm.trans (pr.trans h5)
  rcases middle inv (n j) (by unfold n; omega) with h | h
  · exact h2.trans (outer.trans (h.symm.trans (finish.trans h3.symm)))
  · exact h2.trans (h.symm.trans (finish.trans h3.symm))

theorem paid_at_prices {P : ℕ → Prop} (inv : ∀ m, P m ↔ P (shortcutStep m)) (j : ℕ)
    (sl : S (left j)) (sr : S (right j)) (below : TriplingAgreementBelowWith V P (buyer j)) :
    Q P (buyer j) := by
  have cash : buyer j ≤ V (buyer j) := by unfold V rank; split <;> omega
  apply paid_at_siblings inv
  · apply below (left j) (by unfold left; omega) (by unfold left; omega)
    have price : V (left j) = left j := rank_at_sparse (K:=196609) sl
    rw [price]
    exact lt_of_lt_of_le (by unfold left buyer; omega) cash
  · apply below (right j) (by unfold right; omega) (by unfold right; omega)
    have price : V (right j) = right j := rank_at_sparse (K:=196609) sr
    rw [price]
    exact lt_of_lt_of_le (by unfold right buyer; omega) cash

#print axioms paid_at_siblings
#print axioms paid_at_prices
end CollatzConjecture.OneFamilySparse12206Sibling
