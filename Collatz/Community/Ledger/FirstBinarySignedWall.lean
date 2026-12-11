import Collatz.Community.Ledger.DeepTowerSignedWallet

namespace CollatzConjecture.FirstBinarySignedWall

open DeepTowerSignedWallet
open private Projects InComponent InComponent.phase5 InComponent.before ordinary_projects
  slopeMul scale_ordinary affine_envelope envelope Good phase_exponent reweight flight9
  halve_scale component_excludes foreign cofinal_affine
  from Collatz.Community.Ledger.DeepTowerSignedWallet

/-- Signed affine forms on the cofinal class w=3·2^j·t−1. -/
def wallet (j : ℕ) : Aff := ⟨6*2^j,2⟩
def lowerStart (j : ℕ) : Aff := ⟨24*2^j,9⟩
def earlier (j : ℕ) (v : Aff) : Prop :=
  ∃ T : ℕ, ∀ t : ℕ, T ≤ t → val v t < val (wallet j) t

inductive Route (j : ℕ) : Aff → Aff → Prop
  | nil (x : Aff) : Route j x x
  | forward {x y z} : Route j x y → Ordinary y z → Route j x z
  | backward {x y z} : Route j x y → Ordinary z y → Route j x z
  | up {x v} : Route j x (lower v) → earlier j v → Route j x (upper v)
  | down {x v} : Route j x (upper v) → earlier j v → Route j x (lower v)

private theorem fee {j : ℕ} {v : Aff} (h : earlier j v) :
    v.m<6*2^j ∨ (v.m=6*2^j ∧ 2<v.p) := by
  obtain ⟨T,h⟩ := h
  have e := cofinal_affine (v.m:Int) (1-v.p) (6*(2^j:ℕ):ℕ) (-2) (by
    refine ⟨T,?_⟩
    intro t ht
    have f := h t ht
    change (v.m:Int)*t-v.p < ((6*(2^j:ℕ):ℕ):Int)*t-2 at f
    omega)
  omega

private def Shadow (j : ℕ) (x : Aff) := Projects (j+5) (slopeMul 3 x)

private theorem nine : InComponent (9,2) := by
  apply InComponent.before
  apply InComponent.before
  apply InComponent.before
  apply InComponent.before
  apply InComponent.before
  apply InComponent.before
  apply InComponent.before
  exact InComponent.phase5

private theorem initial (j : ℕ) : Shadow j (lowerStart j) := by
  refine ⟨j+3,2,9,?_,rfl,?_⟩
  · change 3*(24*2^j)=2^(j+3)*3^2; ring
  · apply reweight nine; push_cast; omega

private theorem ordinary {j : ℕ} {x y : Aff} (h : Ordinary x y) :
    Shadow j x ↔ Shadow j y := ordinary_projects (scale_ordinary h 3)

/-- The phase (9,2) has at least two ternary factors on the rescaled chart. -/
private theorem nine_min (j a b m : ℕ) (slope : 12*m=2^a*3^b)
    (phase : (2:Int)*a+3*b-2*(j+5)=2) : 6*2^j ≤ m := by
  have bp : 0<b := by
    by_contra! h
    have bz : b=0 := by omega
    rw [bz,pow_zero,mul_one] at slope
    have prime : Nat.Prime 3 := by decide
    have div : 3∣(2:ℕ)^a := slope ▸ ⟨4*m,by ring⟩
    have := prime.dvd_of_dvd_pow div
    omega
  obtain ⟨h,rfl⟩ : ∃ h : ℕ, b=2+2*h := ⟨(b-2)/2,by omega⟩
  have idx : a+3*h=j+3 := by omega
  have growth := Nat.pow_le_pow_left (show (8:ℕ) ≤ 9 by decide) h
  have bound : 9*(2^a*8^h) ≤ 9*(2^a*9^h) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ growth)
  have L : 2^a*8^h=8*2^j := by
    calc
      2^a*8^h = 2^(a+3*h) := by rw [pow_add,pow_mul]; norm_num
      _ = 8*2^j := by rw [idx];ring
  have R : 2^a*3^(2+2*h)=9*(2^a*9^h) := by rw [pow_add,pow_mul];ring
  rw [L] at bound
  rw [R] at slope
  omega

private theorem facts {j : ℕ} {x : Aff} {a b p : ℕ} (slope : (slopeMul 3 x).m=2^a*3^b)
    (hs : InComponent (p,2*(a:Int)+3*b-2*(j+5))) :
    5 ≤ p ∧ p*(32*2^j) ≤ 15*x.m := by
  have low := (envelope hs).1
  have bound := affine_envelope hs a b (j+5) (by push_cast; omega)
  change 3*x.m=2^a*3^b at slope
  rw [←slope, show (2:ℕ)^(j+5)=32*2^j by ring] at bound
  exact ⟨low,by simpa only [show 5*(3*x.m)=15*x.m by ring] using bound⟩

private theorem upper_preserves {j : ℕ} {v : Aff} (cost : earlier j v)
    (h : Shadow j (lower v)) : Shadow j (upper v) := by
  obtain ⟨a,b,p,slope,inter,hs⟩ := h
  obtain ⟨low,bound⟩ := facts slope hs
  have vm := fee cost
  have lim : v.m ≤ 6*2^j := by omega
  have zp : 0<(2:ℕ)^j := by positivity
  have pmax : p ≤ 11 := by
    by_contra! hlarge
    have hle := Nat.mul_le_mul_right (32*2^j) hlarge
    change p*(32*2^j) ≤ 15*(4*v.m) at bound
    omega
  change 4*v.p+1=(p:Int) at inter
  change 3*(4*v.m)=2^a*3^b at slope
  have poss : p=5 ∨ p=9 := by omega
  rcases poss with rfl|rfl
  · have e := (phase_exponent hs).1 rfl
    change 2*(a:Int)+3*b-2*(j+5)=0 at e
    refine ⟨a+1,b,9,?_,?_,?_⟩
    · change 3*(8*v.m)=2^(a+1)*3^b
      calc
        3*(8*v.m)=2*(3*(4*v.m)) := by ring
        _ = 2^(a+1)*3^b := by rw [slope,pow_succ];ring
    · change 8*v.p+1=(9:Int);omega
    · apply reweight nine; push_cast; omega
  · have q := flight9 _ hs
    have minimum := nine_min j a b v.m (by omega) (by simpa using q)
    omega

private theorem lower_preserves {j : ℕ} {v : Aff} (cost : earlier j v)
    (h : Shadow j (upper v)) : Shadow j (lower v) := by
  obtain ⟨a,b,p,slope,inter,hs⟩ := h
  obtain ⟨low,bound⟩ := facts slope hs
  have vm := fee cost
  have lim : v.m ≤ 6*2^j := by omega
  have zp : 0<(2:ℕ)^j := by positivity
  have pmax : p ≤ 22 := by
    by_contra! hlarge
    have hle := Nat.mul_le_mul_right (32*2^j) hlarge
    change p*(32*2^j) ≤ 15*(8*v.m) at bound
    omega
  change 8*v.p+1=(p:Int) at inter
  change 3*(8*v.m)=2^a*3^b at slope
  have poss : p=9 ∨ p=17 := by omega
  rcases poss with rfl|rfl
  · have e := flight9 _ hs
    obtain ⟨l,rfl,hm⟩ := halve_scale (3*(4*v.m)) a b (by omega)
    refine ⟨l,b,5,hm,?_,?_⟩
    · change 4*v.p+1=(5:Int);omega
    · apply reweight InComponent.phase5; push_cast; omega
  · exact False.elim ((component_excludes hs) (by exact Or.inr (Or.inl rfl)))

/-- Any two-way affine route at strictly earlier binary prices preserves the
negative signed component on this canonical grade-one unit family. -/
theorem lower_slope {j : ℕ} {y : Aff} (route : Route j (lowerStart j) y) :
    32*2^j  ≤  3*y.m := by
  have preserve {x z : Aff} (r : Route j x z) : Shadow j x → Shadow j z := by
    induction r with
    | nil => exact id
    | forward _ step ih => exact fun s => (ordinary step).mp (ih s)
    | backward _ step ih => exact fun s => (ordinary step).mpr (ih s)
    | up _ fee ih => exact fun s => upper_preserves fee (ih s)
    | down _ fee ih => exact fun s => lower_preserves fee (ih s)
  obtain ⟨a,b,p,s,_,hs⟩ := preserve route (initial j)
  obtain ⟨low,bound⟩ := facts s hs
  have lb := Nat.mul_le_mul_right (32*2^j) low
  omega

/-- The 8/9 paid interval cannot be reached by any one uniform affine word on
the whole positive tail, for any dyadic refinement exponent j. -/
theorem no_paid_hit {j : ℕ} {y : Aff} (r : Route j (lowerStart j) y) :
    ¬∃ T : ℕ, ∀ t : ℕ, T ≤ t → 8*(val y t+1)<9*val (wallet j) t := by
  intro ⟨T,h⟩
  have slope := lower_slope r
  have e := cofinal_affine (8*(y.m:Int)) (8-8*y.p) (54*(2^j:ℕ):ℕ) (-18) (by
    refine ⟨T,?_⟩
    intro t ht
    have w := le_of_lt (h t ht)
    change 8*((y.m:Int)*t-y.p+1) ≤ 9*(((6*(2^j:ℕ):ℕ):Int)*t-2) at w
    push_cast at w ⊢
    linarith)
  have pos : 0<(2:ℕ)^j := by positivity
  have le : 8*y.m ≤ 54*(2^j:ℕ) := by
    exact_mod_cast e.elim le_of_lt (fun h => h.1.le)
  omega


/-- Every positive member is a genuine nonfree, ternary-unit grade-one
parameter, and the affine start is its lower binary endpoint. -/
theorem canonical_family (j t : ℕ) (hj : 2 ≤ j) (ht : 0<t) :
    ∃ w u : ℕ, 0<w ∧ Odd w ∧ w%3≠0 ∧ u=2*w ∧ u%3≠0 ∧ (3*w)%4=1 ∧
      val (wallet j) t=(u:Int) ∧ val (lowerStart j) t=(4*u-1:ℕ) := by
  obtain ⟨s,rfl⟩ : ∃ s, j=s+2 := ⟨j-2,by omega⟩
  let x := 2^s*t
  have xp : 0<x := Nat.mul_pos (by positivity) ht
  let w := 12*x-1
  refine ⟨w,2*w,?_,?_,?_,rfl,?_,?_,?_,?_⟩
  · dsimp [w];omega
  · exact ⟨6*x-1,by dsimp [w];omega⟩
  · dsimp [w];omega
  · dsimp [w];omega
  · dsimp [w];omega
  · have m : 6*2^(s+2)*t=24*x := by dsimp [x];ring
    change ((6*2^(s+2):ℕ):Int)*t-2=((2*w:ℕ):Int)
    rw [← Nat.cast_mul, m]
    dsimp [w];omega
  · have m : 24*2^(s+2)*t=96*x := by dsimp [x];ring
    change ((24*2^(s+2):ℕ):Int)*t-9=((4*(2*w)-1:ℕ):Int)
    rw [← Nat.cast_mul,m]
    dsimp [w];omega

#print axioms no_paid_hit
#print axioms canonical_family

end CollatzConjecture.FirstBinarySignedWall
