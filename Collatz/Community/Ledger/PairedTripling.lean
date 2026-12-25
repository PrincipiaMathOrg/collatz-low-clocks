import Collatz.Community.Ledger.PairedGapTransfer

/-!
# One common adjacent test for both ordinary orbit covers

Use the cheaper of the physical price and the right price where both
requests are present. At this same price one need only rule out two
consecutive successes followed by two consecutive failures at 3x−1.
The right input admits a single witness for all four paid neighbours.
-/
namespace CollatzConjecture.PairedTripling
open PairedOrbitCover (B C Hit Covers Stable Same)
open PairedGapTransfer (threshold band)

local notation "T" => shortcutStep
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

variable {x y v p q : ℕ} {P : ℕ → Prop}

def physical (x : ℕ) := x/2^40 + 1

/-- A right index only reduces the budget if its price is lower. -/
def price (x : ℕ) :=
  let v := (x+17)/2^67
  if 0 < v ∧ x=C v then min (physical x) (threshold v) else physical x

theorem right_price (o : 0 < v) : price (C v) = min (physical (C v)) (threshold v) := by
  have e : (C v+17)/2^67 = v := by unfold C; omega
  unfold price
  rw [e]
  simp [o]

theorem price_le (x : ℕ) : price x ≤ physical x := by
  unfold price
  dsimp only
  split <;> omega

theorem ticket (o : 0 < v) : 4*v < price (C v) := by
  rw [right_price o]
  have h := Nat.mul_le_mul_right v (band v).1
  unfold physical C threshold
  rw [Nat.mul_assoc 4608]
  omega

private theorem ray {a b d k t : ℕ} (o : 0 < v) (ab : b < a) (dvd : 2^k ∣ a)
    (base : T^[k] (a-b)=d-t) (rate : shortcutSlope k (a-b) * (a/2^k) = d) :
    T^[k] (a*v-b)=d*v-t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
  rw [Nat.mul_succ,show a*n+a-b = a-b+a*n by omega,
    shortcutIterate_add_mul_of_dvd dvd,base,rate,Nat.mul_succ]
  have h : t ≤ d ∨ d < t := le_or_gt _ _
  rcases h with h|h
  · omega
  have pos := shortcutIterate_pos (show 0 < a-b from by omega) k
  omega

def center (v : ℕ) := 2^59*3^4*v-5

/-- All four neighbours hit the same affordable visitor at the same endpoint. -/
theorem right_neighbors (o : 0 < v) :
    T^[8] (3*C v) = center v ∧ T^[8] (3*C v-1) = center v ∧
    T^[9] (2*C v-1) = center v ∧ T^[8] (C v-1) = center v ∧
    T^[6] (B (4*v)) = center v := by
  unfold center B C
  rw [show 3*(2^67*v-17)= (3*2^67)*v-51 by omega,
    show (3*2^67)*v-51-1 = (3*2^67)*v-52 by omega,
    show 2*(2^67*v-17)-1 = (2*2^67)*v-35 by omega,
    show 2^67*v-17-1 = 2^67*v-18 by omega,
    ← Nat.mul_assoc (2^63) 4 v]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals apply ray o <;> decide +kernel

/-- Affine shift of the opposite-sign pair on the right. -/
theorem right_upper (o : 0 < v) :
    T^[12] (2*C v+1) = T^[11] (C v) := by
  unfold C
  rw [show 2*(2^67*v-17)+1=(2*2^67)*v-33 by omega]
  have a : T^[12] ((2*2^67)*v-33)= (2^56*3^7)*v-17 :=
    ray o (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  rw [a]
  symm
  apply ray o <;> decide +kernel

private theorem via (a : Same x y) (h : Hit y p) (l : p ≤ q) : Hit x q := by
  rcases h with b | ⟨u,o,lt,b⟩
  · exact .inl (ShortcutMeets.trans a b)
  exact .inr ⟨u,o,lt.trans_le l,ShortcutMeets.trans a b⟩

private theorem more (h : Hit x p) (l : p ≤ q) : Hit x q := via ⟨0,0,rfl⟩ h l

theorem stable (q : ℕ) : Stable (fun n => Hit n q) :=
  fun n => ⟨fun h => via (ShortcutMeets.symm (shortcutMeets_step n)) h le_rfl,
            fun h => via (shortcutMeets_step n) h le_rfl⟩

theorem right_paid (o : 0 < v) :
    Hit (3*C v) (price (C v)) ∧ Hit (3*C v-1) (price (C v)) ∧
    Hit (2*C v-1) (price (C v)) ∧ Hit (C v-1) (price (C v)) := by
  obtain ⟨a,b,c,d,e⟩ := right_neighbors o
  have l := ticket o
  have hit {x k : ℕ} (h : T^[k] x = center v) : Hit x (price (C v)) :=
    .inr ⟨4*v,by omega,l,k,6,h.trans e.symm⟩
  exact ⟨hit a,hit b,hit c,hit d⟩

/-- Common binary shape of a physical first omission and every right input. -/
def Shape (x : ℕ) := x%8=7 ∨ x%32=27

/-- The two centre labels in this shape are read strictly below x.
    These are the small clocks used in PowerTriplingBand.paid. -/
theorem triple_lower (h : Shape x) :
    ∃ y, 0 < y ∧ y < x ∧ y ≤ (3*x-1)/4 ∧ Same (3*x) y := by
  rcases h with h|h
  · refine ⟨(3*x-1)/4,by omega,by omega,by omega,3,1,?_⟩
    obtain ⟨k,rfl⟩ : ∃ k, x=7+8*k := ⟨x/8,by omega⟩
    rw [show 3*(7+8*k)=21+24*k by omega,show (21+24*k-1)/4 = 5+6*k by omega,
      shortcutIterate_add_mul_of_dvd (k:=3) (b:=24) (by decide),
      shortcutIterate_add_mul_of_dvd (k:=1) (b:=6) (by decide)]
    exact congrArg₂ Nat.add (by decide +kernel)
      (congrArg (· * k) (by decide +kernel))
  refine ⟨(9*x-3)/16,by omega,by omega,by omega,5,1,?_⟩
  obtain ⟨k,rfl⟩ : ∃ k, x=27+32*k := ⟨x/32,by omega⟩
  rw [show 3*(27+32*k)=81+96*k by omega,show (9*(27+32*k)-3)/16 = 15+18*k by omega,
    shortcutIterate_add_mul_of_dvd (k:=5) (b:=96) (by decide),
    shortcutIterate_add_mul_of_dvd (k:=1) (b:=18) (by decide)]
  exact congrArg₂ Nat.add (by decide +kernel)
    (congrArg (· * k) (by decide +kernel))

private theorem exits (i : Stable P) (e : x%4=3) : P (x-1) ↔ P (3*x-1) := by
  rw [i (x-1),i (3*x-1),shortcutStep_of_mod_two_eq_zero (n:=x-1) (by omega),
    shortcutStep_of_mod_two_eq_zero (n:=3*x-1) (by omega),
    i ((x-1)/2),i ((3*x-1)/2),shortcutStep_of_mod_two_eq_one (n:=(x-1)/2) (by omega),
    shortcutStep_of_mod_two_eq_zero (n:=(3*x-1)/2) (by omega),
    show (3*((x-1)/2)+1)/2=((3*x-1)/2)/2 by omega]

private theorem shift {h z : ℕ} (i : Stable P)
    (e : x+1=2^h*z) (t : 3^h*z%4=3) : P x ↔ P (2*x+1) := by
  have f : 2*x+1=2^(h+1)*z-1 := by rw [pow_succ',mul_assoc,← e]; omega
  rw [f,show x=2^h*z-1 by omega,shortcutLabel_two_pow_mul_sub_one i,
    shortcutLabel_two_pow_mul_sub_one i,pow_succ' (3:ℕ),mul_assoc]
  exact exits i t

/-- The upper sign is forced by the discrepancy when the lower sign is paid. -/
theorem upper (i : Stable P) (odd : x%2=1)
    (low : P (x/2)) (bad : ¬P x) : ¬P (2*x+1) := by
  obtain ⟨h,z,d,e⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
  change x+1=2^h*z at e
  have hz := Nat.odd_iff.mp d
  have pos : 0 < h := by
    by_contra! n
    rw [show h=0 by omega,pow_zero,one_mul] at e
    omega
  have g : x/2+1=2^(h-1)*z := by
    have j : x+1=2*(2^(h-1)*z) := by
      rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel pos,e]
    omega
  have no : 3^(h-1)*z%4≠3 := by
    intro t
    have k := (shift i g t).mp low
    rw [show 2*(x/2)+1=x by omega] at k
    exact bad k
  have w : Odd ((3:ℕ)^(h-1)) := (show Odd (3:ℕ) by decide).pow
  have odd' := Nat.odd_iff.mp (w.mul d)
  have t : 3^h*z%4=3 := by
    rw [show 3^h*z=3*(3^(h-1)*z) by rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel pos]]
    omega
  exact fun p => bad ((shift i e t).mpr p)

private theorem first_shape (i : Stable P) (high : 1 < x)
    (miss : ¬P x) (prior : ∀ y, 0 < y → y < x → P y) : Shape x := by
  have short {n : ℕ} (h : n%4=1) : P n ↔ P ((3*n+1)/4) := by
    rw [i n,shortcutStep_of_mod_two_eq_one (by omega),
      i ((3*n+1)/2),shortcutStep_of_mod_two_eq_zero (by omega),
      show (3*n+1)/2/2=(3*n+1)/4 by omega]
  have odd : x%2=1 := by
    by_contra no
    have b := i x
    rw [shortcutStep_of_mod_two_eq_zero (by omega)] at b
    exact miss (b.mpr (prior _ (by omega) (by omega)))
  have four : x%4=3 := by
    by_contra no
    exact miss ((short (n:=x) (by omega)).mpr (prior _ (by omega) (by omega)))
  by_cases h : x%8=7
  · exact .inl h
  right
  have step : P x ↔ P ((9*x+5)/8) := by
    rw [i x,shortcutStep_of_mod_two_eq_one odd,
      short (n:=(3*x+1)/2) (by omega),
      show (3*((3*x+1)/2)+1)/4=(9*x+5)/8 by omega]
  have o : (9*x+5)/8%2=1 := by
    by_contra no
    have b := i ((9*x+5)/8)
    rw [shortcutStep_of_mod_two_eq_zero (by omega)] at b
    exact miss (step.mpr (b.mpr (prior _ (by omega) (by omega))))
  by_contra no
  have b := short (n:=(9*x+5)/8) (by omega)
  exact miss (step.mpr (b.mpr (prior _ (by omega) (by omega))))

/-- Both inputs can be demanded at a lower price. In particular the
    allowed B-index is at most 4v on the entire right family. -/
def inside (x : ℕ) :=
  let v := (x+17)/2^67
  if 0 < v ∧ x=C v then 4*v+1 else physical ((3*x-1)/4)

theorem right_inside (o : 0 < v) : inside (C v) = 4*v+1 := by
  have e : (C v+17)/2^67 = v := by unfold C; omega
  unfold inside
  rw [e]
  simp [o]

theorem inside_le (x : ℕ) : inside x ≤ price x := by
  by_cases g : 0 < (x+17)/2^67 ∧ x=C ((x+17)/2^67)
  · have a (v) (p : 0 < v) : inside (C v) ≤ price (C v) := by
      rw [right_inside p]
      exact ticket p
    rw [g.2]
    exact a _ g.1
  simp only [inside,price,ite_eq_right g,physical]
  omega

def Down := ∀ x : ℕ, x%4=3 → Hit (3*x) (price x) → Hit x (price x)

def Adjacent (budget : ℕ → ℕ) := ∀ x : ℕ, Shape x →
  Hit (3*x-1) (budget x) → Hit (3*x) (budget x) →
  Hit (3*x+1) (price x) ∨ Hit (3*x+2) (price x)

theorem down_of_covers (h : Covers threshold) : Down := by
  intro n odd _
  have hit : Hit n (physical n) := h.1 _ (by omega)
  unfold price
  dsimp only
  split
  · rename_i e
    rcases le_total (physical n) (threshold ((n+17)/2^67)) with a | a
    · rwa [min_eq_left a]
    rw [min_eq_right a]
    have r := h.2 _ e.1
    rw [←e.2] at r
    exact r
  exact hit

theorem adjacent_of_down (h : Down) : Adjacent price := by
  intro n a _ good
  unfold Shape at a
  have k := h n (by omega) good
  left
  refine via ⟨1,1,?_⟩ k le_rfl
  rw [Function.iterate_one,shortcutStep_of_mod_two_eq_zero (by omega),
    shortcutStep_of_mod_two_eq_one (by omega)]

theorem reduce_budget (h : Adjacent price) : Adjacent inside :=
  fun n a l r => h n a (more l (inside_le n)) (more r (inside_le n))

theorem right (h : Adjacent inside) (o : 0 < v) : Hit (C v) (price (C v)) := by
  obtain ⟨a,b,_,_,e⟩ := right_neighbors o
  have paid {x : ℕ} (f : T^[8] x = center v) : Hit x (inside (C v)) := by
    rw [right_inside o]
    exact .inr ⟨4*v,by omega,by omega,8,6,f.trans e.symm⟩
  rcases h _ (.inl (by unfold C;omega)) (paid b) (paid a) with l | r
  · refine via ⟨1,1,?_⟩ l le_rfl
    rw [Function.iterate_one,shortcutStep_of_mod_two_eq_one (n:=C v) (by unfold C; omega),
      shortcutStep_of_mod_two_eq_zero (by unfold C;omega)]
  have z : Hit (2*C v+1) (price (C v)) := via ⟨1,0,shortcutStep_two_mul_add_one _⟩ r le_rfl
  exact via ⟨11,12,(right_upper o).symm⟩ z le_rfl

private theorem paid_inputs (h : Shape x)
    (prior : ∀ y, 0 < y → y < x → Hit y (physical y)) :
    Hit (3*x-1) (physical ((3*x-1)/4)) ∧ Hit (3*x) (physical ((3*x-1)/4)) := by
  have lo : x%4=3 := by unfold Shape at h; omega
  constructor
  · have t := more (prior (x/2) (by omega) (by omega))
      (show physical (x/2) ≤ physical ((3*x-1)/4) from by unfold physical; omega)
    apply (exits (stable _) lo).mp
    exact via ⟨1,0,shortcutStep_of_mod_two_eq_zero (by omega) |>.trans
      (show (x-1)/2=x/2 by omega)⟩ t le_rfl
  obtain ⟨y,p,lt,_,meet⟩ := triple_lower h
  exact via meet (prior y p lt) (by unfold physical;omega)

theorem physical_hit (h : Adjacent inside) (o : 0 < x) : Hit x (physical x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    have prior : ∀ y, 0 < y → y < x → Hit y (physical y) := fun y a b => ih y b a
    by_cases g : 0 < (x+17)/2^67 ∧ x=C ((x+17)/2^67)
    · rw [g.2]
      exact more (right h g.1) (price_le _)
    by_contra miss
    have high : 1 < x := by
      by_contra! no
      exact miss (.inl ⟨0,0,show x=1 by omega⟩)
    have s := stable (physical x)
    have cheap (y) (p : 0 < y) (l : y < x) :=
      more (prior y p l) (show physical y ≤ physical x from by unfold physical;omega)
    have shape := first_shape s high miss cheap
    have y := paid_inputs shape prior
    have e : inside x = physical ((3*x-1)/4) := by simp only [inside,ite_eq_right g]
    rw [←e] at y
    have odd : x%2=1 := by unfold Shape at shape; omega
    rcases h x shape y.1 y.2 with l|r
    · apply miss
      refine via ⟨1,1,?_⟩ l (price_le x)
      rw [Function.iterate_one,shortcutStep_of_mod_two_eq_one odd,
        shortcutStep_of_mod_two_eq_zero (by omega)]
    apply upper s odd (cheap _ (by omega) (by omega)) miss
    exact via ⟨1,0,shortcutStep_two_mul_add_one _⟩ r (price_le x)

theorem covers_of_adjacent (h : Adjacent inside) : Covers threshold := by
  refine ⟨fun _ o => physical_hit h o,fun v o => more (right h o) ?_⟩
  rw [right_price o]
  exact min_le_right _ _

theorem down_iff : Covers threshold ↔ Down :=
  ⟨down_of_covers,fun h => covers_of_adjacent (reduce_budget (adjacent_of_down h))⟩

theorem adjacent_iff : Covers threshold ↔ Adjacent price :=
  ⟨fun h => adjacent_of_down (down_of_covers h),fun h => covers_of_adjacent (reduce_budget h)⟩

theorem inside_iff : Covers threshold ↔ Adjacent inside :=
  ⟨fun h => reduce_budget (adjacent_of_down (down_of_covers h)),covers_of_adjacent⟩

#print axioms right_neighbors
#print axioms right_upper
#print axioms triple_lower
#print axioms down_iff
#print axioms adjacent_iff
#print axioms inside_iff

end CollatzConjecture.PairedTripling

/-! The right member of the shared two-arm family. -/
namespace CollatzConjecture.PairedTripling
open PairedOrbitCover (A B C Same)
open PairedGapTransfer (threshold band)
local notation "T" => shortcutStep
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

private theorem endpoint {a b k v : ℕ} (o : 0 < v) (ab : b ≤ a) (dvd : 2^k ∣ a)
    (base : T^[k] (a-b)=243*2^55-1)
    (rate : shortcutSlope k (a-b) * (a/2^k) = 243*2^55) :
    T^[k] (a*v-b)=243*2^55*v-1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
  rw [Nat.mul_succ,show a*n+a-b = a-b+a*n by omega,
    shortcutIterate_add_mul_of_dvd dvd,base,rate,Nat.mul_succ]
  omega

theorem shared_clocks {v h : ℕ} (o : 0 < v) (eq : h=3*2^65*v-13) :
    T^[6] h = T^[6] (B (4*v)) ∧ T^[10] (3*h) = 243*2^55*v-1 ∧
    T^[11] (6*h+1) = 243*2^55*v-1 ∧ T^[5] (A (2^20*v)) = 243*2^55*v-1 := by
  constructor
  · have p := right_neighbors o
    have a : T^[2] (3*C v-1)=h := by
      rw [show 3*C v-1=2^2*h by unfold C; omega,shortcutIterate_two_pow_mul]
    rw [←a,← Function.iterate_add_apply]
    exact p.2.1.trans p.2.2.2.2.symm
  unfold A
  rw [show 3*h=(9*2^65)*v-39 by omega,
    show 6*h+1=(18*2^65)*v-77 by omega,←Nat.mul_assoc (2^40) (2^20) v]
  refine ⟨?_,?_,?_⟩
  all_goals apply endpoint o <;> decide +kernel

theorem shared_right {v h : ℕ} (o : 0 < v) (eq : h=3*2^65*v-13) :
    Same h (B (4*v)) ∧ Same (3*h) (A (2^20*v)) ∧ Same (6*h+1) (A (2^20*v)) ∧
    2^20*v < threshold v := by
  obtain ⟨a,b,c,d⟩ := shared_clocks o eq
  refine ⟨⟨6,6,a⟩,⟨10,5,b.trans d.symm⟩,⟨11,5,c.trans d.symm⟩,?_⟩
  have l := Nat.mul_le_mul_right v (band v).1
  unfold threshold
  rw [Nat.mul_assoc 4608]
  omega

#print axioms shared_clocks
#print axioms shared_right
end CollatzConjecture.PairedTripling

/-! Canonical odd-run exit. This is an ordinary contact criterion, without
using an unlicensed paired rule. It always operates on inputs 2 modulo 3. -/
namespace CollatzConjecture.PairedTripling
open PairedOrbitCover (A B C Hit Covers Stable Same)
open PairedGapTransfer (threshold band)
local notation "T" => shortcutStep
set_option maxHeartbeats 4200000
set_option maxRecDepth 40000

def F (v : ℕ) := 27*2^61*v-7

theorem folded_right {v : ℕ} (o : 0 < v) :
    T^[2] (F v) = T^[6] (B (4*v)) ∧ T^[5] (C v) = 6*F v+1 ∧
    T^[5] (3*F v) = T^[11] (C v) := by
  obtain ⟨_,_,_,_,b⟩ := right_neighbors o
  rw [b]
  unfold center F C
  refine ⟨ray o (by decide) (by decide) (by decide +kernel) (by decide +kernel),?_,?_⟩
  · rw [show 6*(27*2^61*v-7)+1=(162*2^61)*v-41 by omega]
    apply ray o <;> decide +kernel
  · rw [show 3*(27*2^61*v-7)=(81*2^61)*v-21 by omega]
    have e : T^[5] ((81*2^61)*v-21) = 2187*2^56*v-17 := by
      apply ray o <;> decide +kernel
    rw [e]
    symm
    apply ray o <;> decide +kernel

/-- Each primitive exit takes its original input, its halved price,
and no assumption about the lengths of later orbits. -/
def Exit (x y : ℕ) :=
  Shape x ∧ ∃ a u : ℕ, 0 < a ∧ u%2=1 ∧ ¬3∣u ∧ x+1=2^(a+1)*u ∧ 4*y+1=3^a*u

theorem exit_row {x y : ℕ} (e : Exit x y) : y%3=2 ∧ Same y (x/2) ∧ Same (6*y+1) x := by
  obtain ⟨_,a,u,p,_,_,r,s⟩ := e
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have small : x/2=2^(b+1)*u-1 := by rw [pow_succ',mul_assoc] at r;omega
  have six : 3^(b+1+1)*u-1=2*(6*y+1) := by rw [pow_succ',mul_assoc,←s];omega
  have trit : y%3=2 := by rw [pow_succ',mul_assoc] at s;omega
  refine ⟨trit,?_,?_⟩
  · have i : Stable (fun z => Same y z) := by
      intro z
      exact ⟨fun a => ShortcutMeets.trans a (shortcutMeets_step z),
        fun a => ShortcutMeets.trans a (ShortcutMeets.symm (shortcutMeets_step z))⟩
    rw [small]
    apply (shortcutLabel_two_pow_mul_sub_one i _ _).mpr
    rw [←s, Nat.add_sub_cancel]
    exact ⟨0,2,(shortcutIterate_two_pow_mul 2 y).symm⟩
  · have i : Stable (fun z => Same (6*y+1) z) := by
      intro z
      exact ⟨fun a => ShortcutMeets.trans a (shortcutMeets_step z),
        fun a => ShortcutMeets.trans a (ShortcutMeets.symm (shortcutMeets_step z))⟩
    rw [show x=2^(b+1+1)*u-1 by rw [←r];omega]
    apply (shortcutLabel_two_pow_mul_sub_one i _ _).mpr
    rw [six]
    exact ⟨0,1,(shortcutIterate_two_pow_mul 1 (6*y+1)).symm⟩

/-- The common relation records an original strict budget q and a paid
predecessor budget p. At a right address both use the true tariff. -/
def Gate (y p q : ℕ) :=
    (∃ x, Exit x y ∧ p=physical (x/2) ∧ q=physical x) ∨
    (∃ v, 0 < v ∧ y=F v ∧ p=4*v+1 ∧ q=threshold v)

def Folded := ∀ y p q, y%3=2 → Gate y p q → Hit y p → Hit (6*y+1) q

theorem of_covers (c : Covers threshold) : Folded := by
  rintro y p q _ (⟨x,e,rfl,rfl⟩|⟨v,o,rfl,rfl,rfl⟩) _
  · have s := e.1
    unfold Shape at s
    exact via (exit_row e).2.2 (c.1 x (by omega)) le_rfl
  · exact via ⟨0,5,(folded_right o).2.1.symm⟩ (c.2 v o) le_rfl

theorem Folded.H (g : Folded) (n : ℕ) (o : 0 < n) : Hit n (physical n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_contra bad
    have pos : 1 < n := by
      by_contra! r
      exact bad (.inl ⟨0,0,show n=1 by omega⟩)
    have earlier (z) (p : 0 < z) (l : z < n) : Hit z (physical n) :=
      more (ih z l p) (by unfold physical;omega)
    have sh := first_shape (stable _) pos bad earlier
    have odd : n%4=3 := by unfold Shape at sh;omega
    have tr : n%3≠2 := by
      intro h
      apply bad
      refine via ⟨0,1,?_⟩ (earlier ((2*n-1)/3) (by omega) (by omega)) le_rfl
      rw [Function.iterate_zero_apply,Function.iterate_one,shortcutStep_of_mod_two_eq_one (by omega)]
      omega
    obtain ⟨l,u,r,f⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero n)
    change n+1=2^l*u at f
    have hi : 1 < l := by
      by_contra! a
      have := Nat.odd_iff.mp r
      interval_cases l <;> omega
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l≠0 by omega)
    have g0 : n/2+1=2^a*u := by rw [pow_succ',mul_assoc] at f;omega
    have paid := ih (n/2) (by omega) (by omega)
    have nt : 3^a*u%4≠3 := by
      intro t
      have s := (shift (stable _) g0 t).mp (earlier _ (by omega) (by omega))
      rw [show 2*(n/2)+1=n by omega] at s
      exact bad s
    have od : Odd (3^a : ℕ) := (show Odd (3:ℕ) by decide).pow
    have t := Nat.odd_iff.mp (od.mul r)
    have unit : ¬3∣u := by
      intro h
      have d : 3∣n+1 := f.symm ▸ dvd_mul_of_dvd_right h _
      omega
    let y := 3^a*u/4
    have e : Exit n y := ⟨sh,a,u,by omega,Nat.odd_iff.mp r,unit,f,by unfold y;omega⟩
    obtain ⟨ry,low,high⟩ := exit_row e
    exact bad (via (ShortcutMeets.symm high)
      (g _ _ _ ry (.inl ⟨n,e,rfl,rfl⟩) (via low paid le_rfl)) le_rfl)

theorem Folded.J (g : Folded) (v : ℕ) (o : 0 < v) : Hit (C v) (threshold v) := by
  obtain ⟨a,b,_⟩ := folded_right o
  have paid : Hit (F v) (4*v+1) := .inr ⟨4*v,by omega,by omega,2,6,a⟩
  exact via ⟨5,0,b⟩ (g _ _ _ (by unfold F;omega) (.inr ⟨v,o,rfl,rfl,rfl⟩) paid) le_rfl

theorem folded_iff : Covers threshold ↔ Folded :=
  ⟨of_covers,fun g => ⟨g.H,g.J⟩⟩

#print axioms folded_right
#print axioms exit_row
#print axioms folded_iff
end CollatzConjecture.PairedTripling

/-!
# Three valid ordinary comparisons on a common cofactor

All three comparisons lie on 10 mod 144 and use the same cofactor.
Offsets −134 and −854 recover the exact right and left discrepancies,
and every pair implies the third. No rule changes
the tariff. In particular the smaller integer need not have lower rank.
-/
namespace CollatzConjecture.PairedTriangle214
open PairedOrbitCover (A B C Stable Covers Prefix Right Sharp)
open PairedGapTransfer (Valid Q Active threshold wide left right Costs)
local notation "T" => shortcutStep
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

def X (v : ℕ) := 2^45*3^19*v-3590
def Y (v : ℕ) := 2^37*3^21*v-134
def Z (v : ℕ) := 2^66*3^3*v-854

variable {v : ℕ} {P : ℕ → Prop} {r f : ℕ → ℕ}

theorem progressions (o : 0 < v) :
    X v%144=10 ∧ Y v%144=10 ∧ Z v%144=10 ∧
    Valid (X v) ∧ Valid (Y v) ∧ Valid (Z v) ∧
    Y v < Z v ∧ Z v < X v ∧ 7500*Y v < right v ∧ 5400*Z v < left v ∧ 266*X v < left v := by
  unfold Valid X Y Z right left
  omega

private theorem contact {a b d e k j : ℕ} (o : 0 < v)
    (ab : b ≤ a) (de : e ≤ d) (u : 2^k ∣ a) (w : 2^j ∣ d)
    (base : T^[k] (a-b) = T^[j] (d-e))
    (rate : shortcutSlope k (a-b) * (a/2^k) = shortcutSlope j (d-e) * (d/2^j)) :
    T^[k] (a*v-b)=T^[j] (d*v-e) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
  rw [Nat.mul_succ,Nat.mul_succ,
    show a*n+a-b=a-b+a*n by omega,show d*n+d-e=d-e+d*n by omega,
    shortcutIterate_add_mul_of_dvd u,shortcutIterate_add_mul_of_dvd w,base,rate]

theorem X_clocks (o : 0 < v) :
    T^[33] (X v) = T^[55] (C v) ∧ T^[45] (9*X v-1) = T^[40] (A v) := by
  unfold X A C
  rw [show 9*(2^45*3^19*v-3590)-1=(9*2^45*3^19)*v-32311 by omega]
  constructor <;> apply contact o <;> decide +kernel

theorem Y_clocks (o : 0 < v) :
    T^[14] (Y v) = T^[44] (C v) ∧ T^[19] (9*Y v-1) = T^[45] (B v) := by
  unfold Y B C
  rw [show 9*(2^37*3^21*v-134)-1=(9*2^37*3^21)*v-1207 by omega]
  constructor <;> apply contact o <;> decide +kernel

theorem Z_clocks (o : 0 < v) :
    T^[9] (Z v) = T^[6] (B v) ∧ T^[62] (9*Z v-1) = T^[36] (A v) := by
  unfold Z A B
  rw [show 9*(2^66*3^3*v-854)-1=(9*2^66*3^3)*v-7687 by omega]
  constructor <;> apply contact o <;> decide +kernel

theorem X_iff (i : Stable P) (o : 0 < v) : Q P (X v) ↔ (P (C v) ↔ P (A v)) := by
  obtain ⟨a,b⟩ := X_clocks o
  exact iff_congr (invariantLabel_of_meet i a) (invariantLabel_of_meet i b)

theorem Y_iff (i : Stable P) (o : 0 < v) : Q P (Y v) ↔ (P (C v) ↔ P (B v)) := by
  obtain ⟨a,b⟩ := Y_clocks o
  exact iff_congr (invariantLabel_of_meet i a) (invariantLabel_of_meet i b)

theorem Z_iff (i : Stable P) (o : 0 < v) : Q P (Z v) ↔ (P (B v) ↔ P (A v)) := by
  obtain ⟨a,b⟩ := Z_clocks o
  exact iff_congr (invariantLabel_of_meet i a) (invariantLabel_of_meet i b)

theorem triangle (i : Stable P) (o : 0 < v) :
    Q P (X v) ↔ (Q P (Y v) ↔ Q P (Z v)) := by
  rw [X_iff i o,Y_iff i o,Z_iff i o]
  tauto

theorem right_iff (cost : Costs r f) (i : Stable P) (o : 0 < v) :
    Q P (right v) ↔ Q P (Y v) :=
  (cost.second i o).trans (Y_iff i o).symm

theorem left_iff (cost : Costs r f) (i : Stable P) (o : 0 < v) :
    Q P (left v) ↔ Q P (Z v) :=
  (cost.first i o).trans (Z_iff i o).symm

theorem active_right (cost : Costs r f) (o : 0 < v) (h : Active r (right v)) :
    r (right v) ≤ r (Y v) ∧ (r (left v) < r (right v) → r (right v) ≤ r (X v)) := by
  obtain ⟨_,P,i,prior,bad⟩ := h
  obtain ⟨_,_,_,x,y,_⟩ := progressions o
  have miss : ¬Q P (Y v) := fun q => bad ((right_iff cost i o).mpr q)
  refine ⟨le_of_not_gt (fun l => miss (prior _ y.1 y.2 l)),fun l => ?_⟩
  have paid := (left_iff cost i o).mp (prior _ (by unfold left;omega) (by unfold left;omega) l)
  exact le_of_not_gt (fun t => miss (((triangle i o).mp (prior _ x.1 x.2 t)).mpr paid))

def Priced (caller : ℕ → ℕ) := ∀ v, 0 < v → ∀ P : ℕ → Prop, Stable P →
  (∀ p, 0 < p → p < threshold v → Q P (Z p)) → Q P (caller v)

theorem Y_test : Priced Y ↔ Right threshold := by
  constructor
  · intro h v o P i pre
    exact (Y_iff i o).mp (h v o P i (fun p u l => (Z_iff i u).mpr (pre p u l)))
  intro h v o P i pre
  exact (Y_iff i o).mpr (h v o P i (fun p u l => (Z_iff i u).mp (pre p u l)))

theorem X_test : Priced X ↔ Priced Y := by
  constructor
  · intro h v o P i pre
    exact ((triangle i o).mp (h v o P i pre)).mpr (pre v o (wide v o))
  intro h v o P i pre
  exact (triangle i o).mpr (iff_of_true (h v o P i pre) (pre v o (wide v o)))

theorem covers_iff : Covers threshold ↔ Sharp ∧ Priced Y := by
  rw [Y_test,PairedOrbitCover.sharp_iff_cover wide]

/-- Only comparisons from the original 10 modulo 144 family appear in
    this physical test. The index threshold is unchanged. -/
def Physical := ∀ q, 0 < q → ∀ P : ℕ → Prop, Stable P →
  (∀ p, 0 < p → p < q → Q P (Z p)) → ∀ n, 0 < n → n < 2^40*q → (P n ↔ P 1)

theorem physical_iff : Physical ↔ Sharp := by
  constructor
  · intro h q o P i pre
    exact h q o P i (fun p u l => (Z_iff i u).mpr (pre p u l))
  intro h q o P i pre
  exact h q o P i (fun p u l => (Z_iff i u).mp (pre p u l))

theorem profile_iff : Covers threshold ↔ Physical ∧ Priced Y := by
  rw [physical_iff,covers_iff]

theorem active_left (cost : Costs r f) (o : 0 < v) (h : Active r (left v)) :
    r (left v) ≤ r (Z v) := by
  obtain ⟨_,P,i,prior,bad⟩ := h
  obtain ⟨_,_,_,_,_,z,_⟩ := progressions o
  exact le_of_not_gt (fun l => bad ((left_iff cost i o).mpr (prior _ z.1 z.2 l)))

#print axioms active_left
#print axioms profile_iff
#print axioms progressions
#print axioms X_clocks
#print axioms Y_clocks
#print axioms Z_clocks
#print axioms triangle
#print axioms active_right
#print axioms X_test
#print axioms covers_iff

end CollatzConjecture.PairedTriangle214

namespace CollatzConjecture.PairedTripling
open PairedOrbitCover (A B C Hit Covers Stable Same)
open PairedGapTransfer (threshold band Q)
local notation "T" => shortcutStep
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

/-- An ordinary tripling pair at the very same cofactor as a right door. -/
def G (v : ℕ) := 2^17*3^31*v-7

theorem G_clocks {v : ℕ} (o : 0 < v) :
    T^[2] (G v) = T^[48] (B v) ∧ T^[5] (3*G v) = T^[55] (C v) ∧
    6*G v+1 = T^[49] (C v) := by
  unfold G B C
  rw [show 3*(2^17*3^31*v-7)=(3*(2^17*3^31))*v-21 by omega,
      show 6*(2^17*3^31*v-7)+1=(6*(2^17*3^31))*v-41 by omega]
  have b : T^[48] (2^63*v-5)=(2^15*3^32)*v-5 := by
    apply ray o <;> decide +kernel
  have c : T^[55] (2^67*v-17)=(2^12*3^35)*v-17 := by
    apply ray o <;> decide +kernel
  rw [b,c]
  refine ⟨?_,?_,?_⟩
  · apply ray o <;> decide +kernel
  · apply ray o <;> decide +kernel
  · symm
    apply ray o <;> decide +kernel

/-- In the physical case request x, with 3y either x or its upper mate.
    The extra equality prevents any inference from the upper mate alone.
    Both physical alternatives use y strictly smaller than x. -/
def Offer (y p q : ℕ) :=
    (∃ x, Shape x ∧ (3*y=x ∨ 3*y=2*x+1) ∧ Same (3*y) x ∧
      p=physical y ∧ q=physical x) ∨
    (∃ v, 0 < v ∧ y=G v ∧ p=v+1 ∧ q=threshold v)

def Up := ∀ y p q, y%4=1 → Offer y p q → Hit y p → Hit (3*y) q

theorem offer_paid (g : Covers threshold) : Up := by
  rintro y p q _ (⟨x,s,_,a,rfl,rfl⟩|⟨v,o,rfl,rfl,rfl⟩) _
  · unfold Shape at s
    exact via a (g.1 x (by omega)) le_rfl
  exact via ⟨5,55,(G_clocks o).2.1⟩ (g.2 v o) le_rfl

theorem Up.H (g : Up) (x : ℕ) (o : 0 < x) : Hit x (physical x) := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_contra bad
    have pos : 1 < x := by
      by_contra! r
      exact bad (.inl ⟨0,0,show x=1 by omega⟩)
    have earlier (z) (p : 0 < z) (l : z < x) : Hit z (physical x) :=
      more (ih z l p) (by unfold physical;omega)
    have sh := first_shape (stable _) pos bad earlier
    have odd : x%4=3 := by unfold Shape at sh;omega
    have tr : x%3≠2 := by
      intro h
      apply bad
      refine via ⟨0,1,?_⟩ (earlier ((2*x-1)/3) (by omega) (by omega)) le_rfl
      rw [Function.iterate_zero_apply,Function.iterate_one,shortcutStep_of_mod_two_eq_one (by omega)]
      omega
    have use (y : ℕ) (a : 3*y=x ∨ 3*y=2*x+1) (b : Same (3*y) x) : False := by
      have s := g y _ _ (by omega) (.inl ⟨x,sh,a,b,rfl,rfl⟩) (ih y (by omega) (by omega))
      exact bad (via (ShortcutMeets.symm b) s le_rfl)
    by_cases h : x%3=0
    · have e : 3*(x/3)=x := by omega
      exact use (x/3) (.inl e) ⟨0,0,e⟩
    have z : Same x (2*x+1) := by
      have j : Stable (fun n => Same x n) := by
        intro z
        exact ⟨fun a => ShortcutMeets.trans a (shortcutMeets_step z),
          fun a => ShortcutMeets.trans a (ShortcutMeets.symm (shortcutMeets_step z))⟩
      obtain ⟨k,u,d,e⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero x)
      change x+1=2^k*u at e
      have p : 0 < k := by
        have := Nat.odd_iff.mp d
        by_contra! n
        rw [show k=0 by omega,pow_zero,one_mul] at e;omega
      have f : x/2+1=2^(k-1)*u := by
        have jx : x+1=2*(2^(k-1)*u) := by
          rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel p,e]
        omega
      have t : 3^(k-1)*u%4≠3 := by
        intro a
        have b := (shift (stable _) f a).mp (earlier _ (by omega) (by omega))
        rw [show 2*(x/2)+1=x by omega] at b
        exact bad b
      have w : Odd ((3:ℕ)^(k-1)) := (show Odd (3:ℕ) by decide).pow
      have od := Nat.odd_iff.mp (w.mul d)
      have t' : 3^k*u%4=3 := by
        rw [show 3^k*u=3*(3^(k-1)*u) by rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel p]]
        omega
      exact (shift j e t').mp ⟨0,0,rfl⟩
    have e : 3*((2*x+1)/3)=2*x+1 := by omega
    apply use _ (.inr e)
    rw [e]
    exact ShortcutMeets.symm z

theorem Up.J (g : Up) (v : ℕ) (o : 0 < v) : Hit (C v) (threshold v) := by
  obtain ⟨a,b,_⟩ := G_clocks o
  have paid : Hit (G v) (v+1) := .inr ⟨v,o,by omega,2,48,a⟩
  exact via ⟨55,5,b.symm⟩ (g _ _ _ (by unfold G;omega) (.inr ⟨v,o,rfl,rfl,rfl⟩) paid) le_rfl

theorem up_iff : Covers threshold ↔ Up :=
  ⟨offer_paid,fun h => ⟨h.H,h.J⟩⟩

theorem G_profile {v : ℕ} {P : ℕ → Prop} (o : 0 < v) (i : Stable P) :
    Q P (PairedTriangle214.Y v) ↔ (P (G v) ↔ P (3*G v)) := by
  obtain ⟨a,b,_⟩ := G_clocks o
  rw [PairedTriangle214.Y_iff i o,invariantLabel_of_meet i a,invariantLabel_of_meet i b]
  exact iff_comm

#print axioms G_clocks
#print axioms G_profile
#print axioms up_iff
end CollatzConjecture.PairedTripling

namespace CollatzConjecture.PairedTripling
open PairedOrbitCover (A B C Hit Covers)
open PairedGapTransfer (threshold band)
local notation "T" => shortcutStep
set_option maxHeartbeats 5000000

/-- The ordinary predecessor of C at a contracted binary-ternary scale.
A dozen trits suffice even at the very lowest right price. -/
theorem cheaper_right {v : ℕ} (o : 0 < v) (t : 3^12 ∣ 2^63*v-1) :
    ∃ x, 0 < x ∧ x < 2^40*threshold v ∧ T^[12] x = C v := by
  obtain ⟨u,e⟩ := t
  have b := Nat.mul_le_mul_right v (band v).1
  refine ⟨2^16*u-1,by omega,?_,?_⟩
  · unfold threshold
    rw [Nat.mul_assoc 4608];omega
  rw [show 2^16*u=2^12*(16*u) by omega,shortcutIterate_two_pow_mul_sub_one]
  unfold C
  omega

theorem paid_right {v : ℕ} (o : 0 < v) (t : 3^12 ∣ 2^63*v-1)
    (early : ∀ x, 0 < x → x < 2^40*threshold v → Hit x (physical x)) :
    Hit (C v) (threshold v) := by
  obtain ⟨x,p,l,e⟩ := cheaper_right o t
  exact via ⟨0,12,e.symm⟩ (early x p l) (by unfold physical; omega)

#print axioms cheaper_right
#print axioms paid_right
end CollatzConjecture.PairedTripling

namespace CollatzConjecture.PairedTriangle214

open PairedOrbitCover (A B C Stable)
open PairedGapTransfer (Valid Q Below Active threshold)
local notation "T" => shortcutStep

/-- The original one-family order, including its off-row tariff. -/
def W (c : ℕ) := if c%144=10 then c else 1769481*c

/-- The same label and the same physical floor are kept at the new
    buyer. The two last bounds use the short forward normalizations of
    the lower and upper endpoints respectively. -/
structure Record214 (P : ℕ → Prop) (m c : ℕ) : Prop where
  valid : Valid c
  row : c%144=10
  prior : Below W P c
  fail : ¬Q P c
  floor : m ≤ 9*c-1
  sharp : 4*m+2 ≤ 27*c
  lower : ¬P c → 16*m ≤ 3*c+2
  upper : ¬P (9*c-1) → 4*m+2 ≤ 27*c

variable {m n v c d : ℕ} {P : ℕ → Prop}

theorem Record214.active (a : Record214 P m c) (i : Stable P) :
    Active W c := ⟨a.valid,P,i,a.prior,a.fail⟩

theorem Record214.least (a : Record214 P m c) (u : Valid d) (f : ¬Q P d) :
    W c ≤ W d := le_of_not_gt (fun t => f (a.prior d u.1 u.2 t))

private theorem normalized (r : c%144=10) :
    16*T^[4] c = 3*c+2 ∧ 4*T^[2] (9*c-1) = 27*c-2 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,shortcutStep_eq_ite_mod]
  split_ifs <;> omega

/-- Any failure costing at most 196609 m gives an actual least failure
    on 10 mod 144. This includes a tie at the upper budget. -/
theorem record_of_failure (i : Stable P)
    (early : ∀ x, 0 < x → x < m → P x)
    (ok : Valid d) (fail : ¬Q P d) (cost : W d ≤ 196609*m) :
    ∃ c, Record214 P m c ∧ c ≤ W d := by
  classical
  have ex : ∃ b, ∃ c, Valid c ∧ ¬Q P c ∧ W c=b := ⟨_,d,ok,fail,rfl⟩
  obtain ⟨c,good,bad,e⟩ := Nat.find_spec ex
  have b := e.le.trans (Nat.find_min' ex (m:=W d) ⟨d,ok,fail,rfl⟩)
  have p := good.1
  have f : m ≤ 9*c-1 := by
    by_contra h
    exact bad (iff_of_true (early _ p (by omega)) (early _ (by omega) (by omega)))
  have row : c%144=10 := by
    by_contra o
    have l := b.trans cost
    rw [W,ite_eq_right o] at l
    omega
  have key : W c=c := by rw [W,ite_eq_left row]
  have prior : Below W P c := by
    intro x u r l
    by_contra k
    exact (Nat.find_min ex (l.trans_eq e)) ⟨x,⟨u,r⟩,k,rfl⟩
  obtain ⟨z,w⟩ := normalized row
  have low : ¬P c → 16*m ≤ 3*c+2 := by
    intro t
    have g : m ≤ T^[4] c := le_of_not_gt fun h =>
      t ((invariantLabel_iterate i 4 c).mpr (early _ (by omega) h))
    omega
  have high : ¬P (9*c-1) → 4*m+2 ≤ 27*c := by
    intro t
    have g : m ≤ T^[2] (9*c-1) := le_of_not_gt fun h =>
      t ((invariantLabel_iterate i 2 (9*c-1)).mpr (early _ (by omega) h))
    omega
  refine ⟨c,⟨good,row,prior,bad,f,?_,low,high⟩,key.ge.trans b⟩
  by_cases h : P c
  · exact high fun a => bad (iff_of_true h a)
  have := low h
  omega

theorem Y_size (o : 0 < v) : Y v < 1105*(2^40*threshold v) := by
  have h := Nat.mul_le_mul_right v (PairedGapTransfer.band v).1
  unfold threshold Y
  rw [Nat.mul_assoc 4608]
  omega

/-- A least failure for the very same label as the failed right test.
    No prior active address or assumption on the rank of Y is used. -/
theorem right_record (o : 0 < v) (i : Stable P)
    (early : ∀ x, 0 < x → x < 2^40*threshold v → P x)
    (paid : P (B v)) (miss : ¬P (C v)) :
    ∃ c, Record214 P (2^40*threshold v) c ∧ c ≤ Y v := by
  obtain ⟨_,row,_,_,ok,_⟩ := progressions o
  have f : ¬Q P (Y v) := fun e => miss (((Y_iff i o).mp e).mpr paid)
  have w : W (Y v)=Y v := by rw [W,ite_eq_left row]
  rw [←w]
  exact record_of_failure i early ok f (by rw [w]; have := Y_size o; omega)

/-- Input supplied by EvenCoverCert.invariant_below_of_low0. -/
def EvenRule :=
  ∀ {P : ℕ → Prop}, Stable P → ∀ N,
    (∀ k, 10+288*k < 196609*N → Q P (10+288*k)) →
    ∀ x, 0 < x → x ≤ N → (P x ↔ P 1)

/-- At a first physical omission the sharp inequality and full prefix
    hold as above, with a strict upper bound from the even cover. -/
theorem first_record (rule : EvenRule) (i : Stable P)
    (one : P 1) (pos : 0 < n) (early : ∀ x, 0 < x → x < n → P x) (miss : ¬P n) :
    ∃ c, Record214 P n c ∧ c < 196609*n := by
  classical
  have ex : ∃ k, 10+288*k < 196609*n ∧ ¬Q P (10+288*k) := by
    by_contra h
    exact miss ((rule i n (fun k b =>
      Classical.byContradiction fun f => h ⟨k,b,f⟩) _ pos le_rfl).mpr one)
  obtain ⟨k,l,f⟩ := ex
  have b : W (10+288*k) < 196609*n := by
    rw [W,ite_eq_left (by omega)]
    exact l
  obtain ⟨c,a,u⟩ := record_of_failure i early (by unfold Valid;omega) f b.le
  exact ⟨c,a,u.trans_lt b⟩

#print axioms Record214.active
#print axioms Record214.least
#print axioms record_of_failure
#print axioms right_record
#print axioms first_record

end CollatzConjecture.PairedTriangle214

namespace CollatzConjecture.PairedTriangle214
open PairedOrbitCover (B C Hit Stable)
open PairedGapTransfer (threshold band Costs Sites Q)
local notation "T" => shortcutStep
set_option maxHeartbeats 5000000
set_option maxRecDepth 40000

def shortY (v : ℕ) := 2^59*3^7*v-134

theorem short_clocks {v : ℕ} (o : 0 < v) :
    T^[4] (shortY v)=T^[12] (C v) ∧ T^[18] (9*shortY v-1)=T^[23] (B (2*v)) := by
  unfold shortY C B
  rw [show 9*(2^59*3^7*v-134)-1=(9*(2^59*3^7))*v-1207 by omega,
      ←mul_assoc (2^63) 2 v]
  constructor <;> apply contact o <;> decide +kernel

/-- A failure at the true price supplies a record for its ordinary label,
including the entire earlier one-family prefix with that same label. -/
theorem right_hit_record {v : ℕ} (o : 0 < v)
    (early : ∀ x, 0 < x → x < 2^40*threshold v → Hit x (threshold v))
    (miss : ¬Hit (C v) (threshold v)) :
    ∃ c, Record214 (fun n => Hit n (threshold v)) (2^40*threshold v) c ∧
        c ≤ shortY v ∧ shortY v < 969*(2^40*threshold v) := by
  have i := PairedTripling.stable (threshold v)
  have pos : 0 < shortY v := by unfold shortY;omega
  have row : shortY v%144=10 := by unfold shortY;omega
  have h := Nat.mul_le_mul_right v (band v).1
  have low : 2*v < threshold v := by unfold threshold;rw [Nat.mul_assoc 4608];omega
  have limit : shortY v < 969*(2^40*threshold v) := by
    unfold shortY threshold
    rw [Nat.mul_assoc 4608]
    omega
  obtain ⟨a,b⟩ := short_clocks o
  have f : ¬Q (fun n => Hit n (threshold v)) (shortY v) := by
    intro q
    apply miss
    exact (invariantLabel_of_meet i a).mp (q.mpr (.inr ⟨2*v,by omega,low,18,23,b⟩))
  have w : W (shortY v)=shortY v := by rw [W,ite_eq_left row]
  obtain ⟨c,r,b⟩ := record_of_failure i early ⟨pos,by omega⟩ f (by omega)
  exact ⟨c,r,by omega,limit⟩

variable {α : Type} {R fee : ℕ → ℕ} {d m : α → ℕ} {label : α → ℕ → Prop}
  {U Affordable : α → Prop}

theorem gapA_214 (r : Costs R fee) (s : Sites R d m label U Affordable) :
    (∀ a, U a → Affordable a) ↔ Physical ∧ Priced Y :=
  (PairedGapTransfer.gapA_iff r s).trans profile_iff

theorem gapA_up (r : Costs R fee) (s : Sites R d m label U Affordable) :
    (∀ a, U a → Affordable a) ↔ PairedTripling.Up :=
  (PairedGapTransfer.gapA_iff r s).trans PairedTripling.up_iff

#print axioms short_clocks
#print axioms right_hit_record
#print axioms gapA_214
#print axioms gapA_up
end CollatzConjecture.PairedTriangle214
