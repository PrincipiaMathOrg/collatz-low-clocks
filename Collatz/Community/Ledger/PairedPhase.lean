import Collatz.Community.Ledger.PairedPacking

/-!
# The odd steps alone pay for shortcut growth

Charging only odd steps telescopes against the next reciprocal.
On any high simple prefix the resulting distortion is strictly below
three halves. No condition on the rest of the orbit is required.
-/
namespace CollatzConjecture.PairedPhase
open Function Finset
local notation "T" => shortcutStep
local notation "S" => shortcutSlope
set_option maxHeartbeats 3000000

private def toll (y : ℕ) : ℚ := if Even y then 0 else 1/(y:ℚ)
private def cost (x i : ℕ) := ∑ j ∈ range i, toll (T^[j] x)

private theorem toll_pos (y : ℕ) : 0≤toll y := by unfold toll; split <;> positivity

private theorem rebate {y : ℕ} (o : 0<y) :
    4*toll y + 3/(T y:ℚ) ≤ 6/(y:ℚ) := by
  have p : 0<(y:ℚ) := by positivity
  have q : 0<(T y:ℚ) := by exact_mod_cast (shortcutIterate_pos o 1)
  unfold toll
  split
  · rw [mul_zero,zero_add,div_le_div_iff₀ q p]
    exact_mod_cast (show 3*y≤6*T y by unfold shortcutStep; simp only [Nat.even_iff] at *; split <;> omega)
  have g : (3:ℚ)/T y ≤ 2/(y:ℚ) := by
    rw [div_le_div_iff₀ q p]
    exact_mod_cast (show 3*y≤2*T y by unfold shortcutStep; simp only [Nat.even_iff] at *; split <;> omega)
  exact (add_le_add_right g _).trans_eq (by ring)

private theorem telescoped {x : ℕ} (o : 0<x) (i : ℕ) :
    4*cost x i + 3/(T^[i] x:ℚ) ≤
      3*(∑ j ∈ range i, (1:ℚ)/(T^[j] x:ℚ)) + 3/(x:ℚ) := by
  induction i with
  | zero => simp [cost]
  | succ i ih =>
    rw [show cost x (i+1) = cost x i + toll (T^[i] x) by unfold cost; rw [sum_range_succ],
      iterate_succ_apply',sum_range_succ]
    have p := rebate (shortcutIterate_pos o i)
    rw [show (6:ℚ)/(T^[i] x:ℚ)=2*(3/(T^[i] x:ℚ)) by ring] at p
    rw [show (1:ℚ)/(T^[i] x:ℚ)=(3/(T^[i] x:ℚ))/3 by ring]
    linarith only [p,ih]

private theorem odd_step {y : ℕ} {s : ℚ} (o : 0<y) (hs : 0 ≤ s)
    (h : s + toll y ≤ 23/20) :
    2*(T y:ℚ)*(1-(s+toll y)/12)^4 ≤ (S 1 y:ℚ)*y*(1-s/12)^4 := by
  let z := toll y/3
  let r := 1-(s+toll y)/12
  have nz : 0≤z := div_nonneg (toll_pos _) (by norm_num)
  have nr : 0≤r := by unfold r; linarith
  have u : 2*(T y:ℚ) ≤ (S 1 y:ℚ)*y*(1+z) := by
    have g : 2*(T y:ℚ) ≤ (S 1 y:ℚ)*y + if Even y then 0 else 1 := by
      split
      · exact_mod_cast (show 2*T y ≤ S 1 y*y+0 by
          simp only [shortcutStep,shortcutSlope,mul_one,Nat.even_iff] at *; split <;> omega)
      exact_mod_cast (show 2*T y ≤ S 1 y*y+1 by
        simp only [shortcutStep,shortcutSlope,mul_one,Nat.even_iff] at *; split <;> omega)
    apply g.trans
    rw [mul_add,mul_one,mul_assoc]
    unfold z toll
    split
    · simp
    have yp : 0<(y:ℚ) := by positivity
    have s1 : S 1 y=3 := by simp only [shortcutSlope,mul_one]; split <;> simp_all
    rw [s1,←mul_div_assoc (y:ℚ),mul_div_cancel₀ _ yp.ne']
    norm_num
  have v : 1+z ≤ (1+z/4)^4 := by
    have b := one_add_mul_le_pow (show -2 ≤ z/4 by linarith) 4
    norm_num at b
    linarith
  have w : (1+z/4)*r ≤ 1-s/12 := by
    have rl : r≤1 := by unfold r; have := toll_pos y; linarith
    have f := mul_le_of_le_one_right (by positivity : 0≤z/4) rl
    rw [add_mul,one_mul]
    exact (add_le_add_right f _).trans_eq (by unfold r z; ring)
  calc
    _ ≤ (S 1 y:ℚ)*y*(1+z)*r^4 := mul_le_mul_of_nonneg_right u (by positivity)
    _ ≤ (S 1 y:ℚ)*y*(1+z/4)^4*r^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left v (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc _ ((1+z/4)^4),←mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w 4) (by positivity)

private theorem odd_partial {x i : ℕ} (o : 0<x) (h : cost x i ≤ 23/20) :
    (2:ℚ)^i*(T^[i] x:ℚ)*(1-cost x i/12)^4 ≤ (S i x:ℚ)*x := by
  induction i with
  | zero => simp [cost,shortcutSlope]
  | succ i ih =>
    let y := T^[i] x
    rw [show cost x (i+1)=cost x i+toll y by unfold y cost; rw [sum_range_succ]] at h ⊢
    have a := ih ((le_add_of_nonneg_right (toll_pos _)).trans h)
    have s : 0≤cost x i := sum_nonneg fun _ _ => toll_pos _
    have b := odd_step (shortcutIterate_pos o i) s h
    rw [iterate_succ_apply',shortcutSlope_add i 1 x,Nat.cast_mul]
    calc
      _ = (2:ℚ)^i*(2*(T y:ℚ)*(1-(cost x i+toll y)/12)^4) := by unfold y; rw [pow_succ]; ring
      _ ≤ (2:ℚ)^i*((S 1 y:ℚ)*y*(1-cost x i/12)^4) :=
        mul_le_mul_of_nonneg_left b (by positivity)
      _ = (S 1 y:ℚ)*((2:ℚ)^i*y*(1-cost x i/12)^4) := by ring
      _ ≤ (S 1 y:ℚ)*((S i x:ℚ)*x) := mul_le_mul_of_nonneg_left a (by positivity)
      _ = _ := by unfold y; ring

theorem band32 {x i : ℕ} (o : 0<x) (h : PairedLocal.High x i) :
    2*(2^i*T^[i] x) < 3*(S i x*x) := by
  by_cases z : i=0
  · rw [z]
    simp only [pow_zero,one_mul,shortcutSlope,iterate_zero_apply]
    omega
  have lo : (30:ℚ)≤x := by
    have a := h.2 0 (by omega)
    rw [iterate_zero_apply] at a
    exact_mod_cast (show 30≤x by omega)
  have s : cost x i ≤ 23/20 := by
    have v := telescoped o i
    have u := PairedPacking.prefix60 o h.1 h.2
    have t := div_le_div_of_nonneg_left (by norm_num : (0:ℚ)≤3) (by norm_num) lo
    have p : (0:ℚ)≤3/(T^[i] x:ℚ) := by positivity
    linarith only [u,v,t,p]
  have b : (2:ℚ)/3 < (1-cost x i/12)^4 :=
    lt_of_lt_of_le (by norm_num : (2:ℚ)/3 < (217/240)^4)
      (pow_le_pow_left₀ (by norm_num) (by linarith) 4)
  have w : 0<(T^[i] x:ℚ) := by exact_mod_cast shortcutIterate_pos o i
  have a := (mul_lt_mul_of_pos_left b (by positivity : (0:ℚ)<2^i*(T^[i] x:ℚ))).trans_le (odd_partial o s)
  have c : 2*((2:ℚ)^i*(T^[i] x:ℚ)) < 3*((S i x:ℚ)*x) := by linarith only [a]
  exact_mod_cast c

#print axioms band32
end CollatzConjecture.PairedPhase

namespace CollatzConjecture.PairedPhase
theorem band {x i : ℕ} (o : 0<x) (h : PairedLocal.High x i) :
    3*(2^i*shortcutStep^[i] x) ≤ 5*(shortcutSlope i x*x) := by
  have := band32 o h
  omega
end CollatzConjecture.PairedPhase

/-!
# Synchronous classes and their integer layers

Take a class with no repeats and with the physical floor at least 2^60.
Within it, points meeting at the same clock define a finer partition.
At each phase the least positive representative maximizes the number
of odd inputs to a common endpoint. Any affordable index on the B arm
lies in one of just fifteen possible odd-count layers.
-/
namespace CollatzConjecture.PairedPhase
open Function PairedOrbitCover PairedOrbitTurns PairedPeriodic PairedLocal PairedGapTransfer
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount
local notation "S" => shortcutSlope
noncomputable section
open Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

structure Live (x : ℕ) : Prop where
  pos : 0<x
  floor : Floor x (2^60)
  inj : Injective (fun t : ℕ => T^[t] x)

def Sync (x y : ℕ) := ∃ k, T^[k] x=T^[k] y
variable {x y z k p v : ℕ}

theorem Live.high (h : Live x) (k : ℕ) : High x k :=
  ⟨h.inj.injOn,fun j _ => h.floor _ (shortcutIterate_pos h.pos j) ⟨j,0,rfl⟩⟩

theorem Live.transfer (h : Live x) (m : Same x y) : Live y := by
  obtain ⟨a,b,e⟩ := m
  have pos : 0<y := by
    by_contra! no
    have u : ∀ i, T^[i] y=0 := by
      intro i
      induction i with
      | zero => simpa using (show y=0 by omega)
      | succ i ih => rw [iterate_succ_apply',ih,shortcutStep_zero]
    have := shortcutIterate_pos h.pos a
    rw [e,u] at this
    omega
  refine ⟨pos,?_,?_⟩
  · rintro u t ⟨c,d,w⟩
    apply h.floor u t
    refine ⟨c+a,b+d,?_⟩
    rw [iterate_add_apply,e,←iterate_add_apply,Nat.add_comm c b,iterate_add_apply,w,
      ←iterate_add_apply]
  intro i j g
  change T^[i] y=T^[j] y at g
  have u : i+a=j+a := h.inj (by
    dsimp; rw [iterate_add_apply,e,←iterate_add_apply,Nat.add_comm i b,iterate_add_apply,g,
      ←iterate_add_apply,Nat.add_comm b j,iterate_add_apply,←e,←iterate_add_apply])
  omega

theorem Live.next (h : Live x) : Live (T x) := h.transfer ⟨1,0,rfl⟩

private theorem self (x : ℕ) : Sync x x := ⟨0,rfl⟩
theorem Sync.rev (m : Sync x y) : Sync y x := by obtain ⟨i,h⟩:=m; exact ⟨i,h.symm⟩
theorem Sync.merge (m : Sync x y) (n : Sync y z) : Sync x z := by
  obtain ⟨i,h⟩ := m
  obtain ⟨j,g⟩ := n
  exact ⟨j+i,by rw [iterate_add_apply,h,←iterate_add_apply,Nat.add_comm j i,
    iterate_add_apply,g,←iterate_add_apply]⟩
theorem Sync.same (m : Sync x y) : Same x y := by obtain ⟨i,h⟩:=m; exact ⟨i,i,h⟩
theorem Sync.down (m : Sync x y) : Sync (T x) (T y) := by
  obtain ⟨i,h⟩ := m
  exact ⟨i,by rw [←iterate_succ_apply,←iterate_succ_apply,iterate_succ_apply',
    iterate_succ_apply',h]⟩

def base (x : ℕ) := Nat.find (show ∃ z, Sync x z from ⟨x,self x⟩)

theorem into (x : ℕ) : Sync x (base x) :=
  Nat.find_spec (show ∃ z, Sync x z from ⟨x,self x⟩)
theorem least (m : Sync x y) : base x ≤ y :=
  Nat.find_min' (show ∃ z, Sync x z from ⟨x,self x⟩) m
theorem Sync.eq (m : Sync x y) : base x=base y :=
  Nat.le_antisymm (least (m.merge (into y))) (least (m.rev.merge (into x)))
theorem base_pos (h : Live x) : 0<base x := (h.transfer (into x).same).pos

private def time (x : ℕ) := Nat.find (into x)
def depth (x : ℕ) := O (time x) (base x) - O (time x) x

private theorem at_base (h : Live x) (e : T^[k] x=T^[k] (base x)) :
    O k x ≤ O k (base x) := by
  have a := band (base_pos h) ((h.transfer (into x).same).high k)
  rw [←e] at a
  have b := (Nat.mul_le_mul_left 3 (shortcutSlope_mul_le_shortcutIterate k x)).trans a
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow] at b
  by_contra! lt
  have w := Nat.pow_le_pow_right (by decide : 0<3) lt
  rw [pow_succ] at w
  have p := Nat.mul_le_mul w (least (self x))
  have u := Nat.mul_pos (Nat.pow_pos (a:=3) (n:=O k (base x)) (by decide)) (base_pos h)
  rw [Nat.mul_right_comm] at p
  omega

theorem depth_eq (h : Live x) (e : T^[k] x=T^[k] (base x)) :
    O k (base x)=O k x+depth x := by
  have m : T^[time x] x=T^[time x] (base x) := Nat.find_spec (into x)
  have g : O (k+time x) (base x) + O k x + O (time x) x =
      O (k+time x) x + O k (base x) + O (time x) x := by
    rw [shortcutOddCount_iterate_add,shortcutOddCount_iterate_add,e]; omega
  rw [Nat.add_comm k,shortcutOddCount_iterate_add,shortcutOddCount_iterate_add,m] at g
  have := at_base h m
  unfold depth
  omega

theorem interval (h : Live x) :
    3*(3^depth x*base x) ≤ 5*x ∧ 3*x ≤ 5*(3^depth x*base x) := by
  obtain ⟨i,e⟩ := into x
  have r := band h.pos (h.high i)
  have t := band (base_pos h) ((h.transfer (into x).same).high i)
  have u := shortcutSlope_mul_le_shortcutIterate i x
  have w := shortcutSlope_mul_le_shortcutIterate i (base x)
  rw [←e] at t w
  have a := (Nat.mul_le_mul_left 3 w).trans r
  have b := (Nat.mul_le_mul_left 3 u).trans t
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow,depth_eq h e,pow_add] at a b
  have pos := Nat.pow_pos (a:=3) (n:=O i x) (by decide)
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    convert a using 1 <;> ring
  apply Nat.le_of_mul_le_mul_left _ pos
  convert b using 1 <;> ring

theorem depth_base (x : ℕ) : depth (base x)=0 := by
  unfold depth
  rw [←(into x).eq,Nat.sub_self]

theorem Sync.back (m : Sync (T x) (T y)) : Sync x y := by
  obtain ⟨i,h⟩ := m
  exact ⟨i+1,by rw [iterate_succ_apply,iterate_succ_apply,h]⟩

theorem Sync.halve (m : Sync (T x) y) : Sync x (2*y) :=
  Sync.back (by rw [shortcutStep_two_mul]; exact m)

private theorem compare_next (h : Live x) :
    depth (T x)+base x%2 = depth x+x%2+depth (T (base x)) := by
  obtain ⟨i,a⟩ := into (T x)
  obtain ⟨j,b⟩ := into (T (base x))
  have c : T^[j+i] (T x)=T^[j+i] (base (T x)) := by rw [iterate_add_apply,a,←iterate_add_apply]
  have e : T^[j+i] (T (base x))=T^[j+i] (base (T (base x))) := by
    rw [Nat.add_comm,iterate_add_apply,b,←iterate_add_apply]
  have u := depth_eq h.next c
  have w := depth_eq (h.transfer (into x).same).next e
  rw [←(into x).down.eq] at w e
  have f := depth_eq h (k:=j+i+1) (by rw [iterate_succ_apply,iterate_succ_apply,c,e])
  rw [shortcutOddCount_succ_mod,shortcutOddCount_succ_mod] at f
  omega

/-- New layer index of the even predecessor of the next minimum. -/
def turn (x : ℕ) := base x%2 - depth (T (base x))

theorem Sync.turn_eq (m : Sync x y) : turn x=turn y := by unfold turn; rw [m.eq]
theorem turn_le (x : ℕ) : turn x ≤ 1 := by unfold turn; omega

theorem step (h : Live x) : depth (T x)+turn x=depth x+x%2 := by
  have m := (into (T x)).halve
  have z := compare_next (h.transfer m.same)
  rw [shortcutStep_two_mul,depth_base,←m.eq] at z
  have := compare_next h
  unfold turn
  omega

theorem step_iff (h : Live x) : turn x=1 ↔
    ∃ y, Sync (T x) y ∧ depth y=0 ∧ y%3=2 := by
  constructor
  · intro r
    have a := step (h.transfer (into x).same)
    rw [←(into x).turn_eq,r,depth_base] at a
    refine ⟨_,(into x).down,by omega,?_⟩
    have e : base x=2*(base x/2)+1 := by omega
    conv => lhs; arg 1; arg 1; rw [e]
    rw [shortcutStep_two_mul_add_one]; omega
  rintro ⟨y,f,d,r⟩
  have e : T (2*(y/3)+1)=y := by rw [shortcutStep_two_mul_add_one]; omega
  have g : Sync x (2*(y/3)+1) := Sync.back (by rw [e]; exact f)
  have a := step (h.transfer g.same)
  rw [←g.turn_eq,e,d] at a
  have := turn_le x
  omega

theorem Sync.ordered (m : Sync x y) (h : Live x) (e : depth x<depth y) : x<y := by
  have a := (interval h).2
  have b := (interval (h.transfer m.same)).1
  have g := Nat.mul_le_mul_right (base y) (Nat.pow_le_pow_right (by decide : 0<3) e)
  rw [pow_succ,Nat.mul_right_comm] at g
  rw [m.eq] at a
  have := h.pos
  omega

theorem Sync.ratio (m : Sync x y) (h : Live x) {d : ℕ} (l : depth y ≤ depth x+d) :
    3*y ≤ 5*(3^d*x) := by
  obtain ⟨i,u⟩ := m
  obtain ⟨j,v⟩ := into x
  have w : T^[i+j] x=T^[i+j] y := by rw [Nat.add_comm,iterate_add_apply,u,←iterate_add_apply]
  have b : T^[i+j] x=T^[i+j] (base x) := by rw [iterate_add_apply,v,←iterate_add_apply]
  have a := depth_eq h b
  have t := depth_eq (h.transfer (show Sync x y from ⟨i,u⟩).same)
    (w.symm.trans (b.trans (by rw [(show Sync x y from ⟨i,u⟩).eq])))
  rw [←(show Sync x y from ⟨i,u⟩).eq] at t
  have e : O (i+j) x ≤ O (i+j) y+d := by omega
  have f := band h.pos (h.high (i+j))
  rw [w] at f
  have g := (Nat.mul_le_mul_left 3 (shortcutSlope_mul_le_shortcutIterate (i+j) y)).trans f
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow] at g
  apply Nat.le_of_mul_le_mul_left _ (show 0<3^O (i+j) y by positivity)
  calc
    _ = 3*(3^O (i+j) y*y) := by ring
    _ ≤ _ := g
    _ ≤ 5*(3^(O (i+j) y+d)*x) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e))
    _ = _ := by rw [pow_add]; ring

theorem cap_B {q : ℕ} (h : Live x) (f : Floor x q) (m : Same x (B p))
    (b : 2^40*p≤q) : depth (B p)≤14 := by
  have g := h.transfer m
  have r := (interval g).1
  have u := f _ (base_pos g) (by
    obtain ⟨i,j,e⟩ := m
    obtain ⟨k,d⟩ := into (B p)
    exact ⟨k+i,j+k,by rw [iterate_add_apply,e,←iterate_add_apply,Nat.add_comm k j,
      iterate_add_apply,d,←iterate_add_apply]⟩)
  by_contra! z
  have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3)
    (show 15≤depth (B p) from z)) u
  have w := g.pos
  unfold B at r this w
  omega

theorem cap_C {q : ℕ} (h : Live x) (f : Floor x q) (m : Same x (C v))
    (b : 2^40*threshold v≤q) : depth (C v)≤4 := by
  have g := h.transfer m
  have r := (interval g).1
  have u := f _ (base_pos g) (by
    obtain ⟨i,j,e⟩ := m
    obtain ⟨k,d⟩ := into (C v)
    exact ⟨k+i,j+k,by rw [iterate_add_apply,e,←iterate_add_apply,Nat.add_comm k j,
      iterate_add_apply,d,←iterate_add_apply]⟩)
  by_contra! z
  have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<3)
    (show 5≤depth (C v) from z)) u
  have w := g.pos
  have l := Nat.mul_le_mul_right v (Nat.mul_le_mul_left 4608 (PairedGapTransfer.band v).1)
  unfold threshold at b
  unfold C at r this w
  omega

theorem liveH (a : HardH x) (b : 2^60≤x) (e : ¬Repeats x) : Live x :=
  ⟨by omega,fun y r m => b.trans (a.least y r m),PairedDistortion.injective_of_no_repeat e⟩

theorem liveJ (a : HardJ v) (e : ¬Repeats (C v)) : Live (C v) :=
  ⟨by have := a.pos; unfold C; omega, floor_J a,PairedDistortion.injective_of_no_repeat e⟩

/-- At a global minimum the synchronous price on the B arm is exactly
the depth cutoff. There is no approximation in this equivalence. -/
theorem H_price (a : HardH x) (b : 2^60≤x) (e : ¬Repeats x)
    (m : Sync x (B p)) : p<x/2^40+1 ↔ depth (B p)≤14 := by
  have h := liveH a b e
  constructor
  · intro r
    exact cap_B h a.least m.same (by omega)
  intro r
  have t := m.ratio h (d:=14) (by omega)
  unfold B at t
  omega

theorem J_price (a : HardJ v) (e : ¬Repeats (C v)) (m : Sync (C v) (B p)) :
    (depth (B p)≤depth (C v)+9 → p<threshold v) ∧
    (p<threshold v → depth (B p)≤14) := by
  have h := liveJ a e
  constructor
  · intro r
    have t := m.ratio h r
    have l := Nat.mul_le_mul_right v (Nat.mul_le_mul_left 4608 (PairedGapTransfer.band v).1)
    have := a.pos
    unfold B C at t
    unfold threshold
    omega
  intro l
  exact cap_B h a.floor m.same (by omega)

/-- The global minimum in a live class necessarily initiates a turn. -/
theorem at_minimum (h : Live x) (f : Floor x x) :
    depth x=0 ∧ turn x=1 ∧ depth (T x)=0 := by
  have m : x=base x := Nat.le_antisymm (f _ (base_pos h) (into x).same) (least (self x))
  have d : depth x=0 := by conv => lhs; arg 1; rw [m]
                           exact depth_base x
  have g := f _ (base_pos h.next) (by
    obtain ⟨i,e⟩ := into (T x)
    exact ⟨i+1,i,by rw [iterate_succ_apply,e]⟩)
  have u := g.trans (least (self (T x)))
  have p := h.floor _ h.pos ⟨0,0,rfl⟩
  have a := (interval h.next).1
  have b := step h
  have z := turn_le x
  have o : x%2=1 := by
    unfold shortcutStep at u
    simp only [Nat.even_iff] at u
    split at u <;> omega
  have e : T x=3*(x/2)+2 := by
    conv => lhs; arg 1; rw [show x=2*(x/2)+1 by omega]
    rw [shortcutStep_two_mul_add_one]
  by_cases t : depth (T x)=0
  · exact ⟨d,by omega,t⟩
  have i : depth (T x)=1 := by omega
  rw [i] at a
  omega

#print axioms step
#print axioms step_iff
#print axioms Sync.ordered
#print axioms cap_B
#print axioms cap_C
#print axioms H_price
#print axioms J_price
#print axioms at_minimum
end
end CollatzConjecture.PairedPhase

/-! # Two forbidden words in the phase sequence

A zero turn realizes every depth-zero point of the next phase via its
even predecessor. A pair of zeros forces all resulting points to be
multiples of three. For odd y the lift 4y+1 uses the same number of
odd steps to reach T y as y itself, at a delay of two.
-/
namespace CollatzConjecture.PairedPhase
open Function
local notation "T" => shortcutStep
set_option maxHeartbeats 5000000
variable {x y : ℕ}

private theorem backEven (h : Live x) (m : Sync (T x) y) :
    Sync x (2*y) ∧ depth (2*y)=depth y+turn x := by
  have w := m.halve
  have d := step (h.transfer w.same)
  rw [shortcutStep_two_mul,←Sync.turn_eq w] at d
  exact ⟨w,by omega⟩

private theorem backOdd (h : Live x) (m : Sync (T x) y) (o : y%3=2) :
    Sync x ((2*y-1)/3) ∧ depth y+turn x=depth ((2*y-1)/3)+1 := by
  have z : (2*y-1)/3%2=1 := by omega
  have e : T ((2*y-1)/3)=y := by
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have w : Sync x ((2*y-1)/3) := Sync.back (by rw [e]; exact m)
  have d := step (h.transfer w.same)
  rw [e,←Sync.turn_eq w,z] at d
  exact ⟨w,d⟩

private theorem backFour (h : Live x) (m : Sync (T (T x)) y) (o : y%2=1) :
    Sync x (4*y+1) ∧ depth (4*y+1)=depth y+turn x+turn (T x) := by
  let a := 4*y+1
  have e : T a=2*(3*y+1) := by
    unfold a
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have b : T (T a)=3*y+1 := by
    rw [e,shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  have c : T (T (T a))=T y := by
    rw [b,shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega),
      shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
  have s : Sync x a := Sync.back (Sync.back (Sync.back (by rw [c]; exact m.down)))
  have v := h.transfer s.same
  have d := step v
  have f := step v.next
  have g := step v.next.next
  have t := step (h.next.next.transfer m.same)
  rw [←Sync.turn_eq s] at d
  rw [←Sync.turn_eq s.down] at f
  rw [←Sync.turn_eq s.down.down,c] at g
  rw [←Sync.turn_eq m] at t
  have oa : a%2=1 := by unfold a; omega
  exact ⟨s,by change depth a=_; omega⟩

/-- Two zero phases force all depth-zero successors to be multiples of 3. -/
theorem zero_pair (h : Live x) (a : turn x=0) (b : turn (T x)=0)
    (m : Sync (T (T x)) y) (d : depth y=0) : y%3=0 := by
  have u : y%3 ≠ 2 := fun e => by
    have := (step_iff h.next).mpr ⟨y,m,d,e⟩
    omega
  obtain ⟨g,z⟩ := backEven h.next m
  have v : (2*y)%3 ≠ 2 := fun e => by
    have := (step_iff h).mpr ⟨2*y,g,by omega,e⟩
    omega
  omega

private theorem smaller (h : Live x) (a : turn x=0) : base (T x) < base x := by
  obtain ⟨m,d⟩ := backEven h (into (T x))
  rw [depth_base,a] at d
  have r := (interval (h.transfer m.same)).2
  rw [d,←m.eq] at r
  have := base_pos h
  omega

private theorem oddBase (h : Live x) (a : turn x=1) : base x%2=1 := by
  have r := step (h.transfer (into x).same)
  rw [←(into x).turn_eq,a,depth_base] at r
  omega

/-- A run of four zero phases is impossible. If a fifth zero followed,
    shifting the start would strictly decrease the minimum. Otherwise
    the odd lift 4y+1 violates the first pair of zeros. -/
theorem no_four {x : ℕ} (h : Live x) :
    ¬(turn x=0 ∧ turn (T x)=0 ∧ turn (T^[2] x)=0 ∧ turn (T^[3] x)=0) := by
  rintro ⟨a,b,c,d⟩
  by_cases e : turn (T^[4] x)=0
  · exact no_four h.next ⟨b,c,d,e⟩
  have p : Live (T^[4] x) := h.next.next.next.next
  have r : turn (T^[4] x)=1 := by have := turn_le (T^[4] x); omega
  obtain ⟨m,z⟩ := backFour h.next.next (into (T^[4] x)) (oddBase p r)
  change turn (T (T x))=0 at c
  change turn (T (T (T x)))=0 at d
  rw [depth_base,c,d] at z
  have q := zero_pair h a b m z
  have w := zero_pair h.next.next c d (into (T^[4] x)) (depth_base _)
  omega
termination_by base x
decreasing_by exact smaller h a

/-- Repetition of 0001 would require two earlier depth-zero points to
    impose incompatible ternary conditions on the final minimum. -/
theorem no_00010001 (h : Live x) :
    ¬(turn x=0 ∧ turn (T x)=0 ∧ turn (T^[2] x)=0 ∧ turn (T^[3] x)=1 ∧
      turn (T^[4] x)=0 ∧ turn (T^[5] x)=0 ∧ turn (T^[6] x)=0 ∧ turn (T^[7] x)=1) := by
  rintro ⟨a,b,c,d,e,f,g,u⟩
  have h2 : Live (T^[2] x) := h.next.next
  have h3 : Live (T^[3] x) := h2.next
  have h4 : Live (T^[4] x) := h3.next
  have h5 : Live (T^[5] x) := h4.next
  have h7 : Live (T^[7] x) := h5.next.next
  let y := base (T^[7] x)
  have m : Sync (T^[7] x) y := into _
  have dy : depth y=0 := depth_base _
  have oy : y%2=1 := oddBase h7 u
  have ty : y%3=0 := zero_pair h5 f g m dy
  obtain ⟨s,k⟩ := backFour h5 m oy
  change turn (T (T^[5] x))=0 at g
  rw [dy,f,g] at k
  obtain ⟨t,j⟩ := backEven h4 s
  rw [e,k] at j
  obtain ⟨w,l⟩ := backOdd h3 t (by omega)
  rw [j,d] at l
  have r := zero_pair h.next b c w (by omega)
  obtain ⟨v,z⟩ := backFour h3 s (by omega)
  change turn (T (T^[3] x))=0 at e
  rw [k,d,e] at z
  obtain ⟨i,n⟩ := backOdd h2 v (by omega)
  rw [z,c] at n
  have q := zero_pair h a b i (by omega)
  omega

#print axioms zero_pair
#print axioms no_four
#print axioms no_00010001
end CollatzConjecture.PairedPhase

namespace CollatzConjecture.PairedPhase
open Function PairedOrbitTurns PairedOrbitCover
local notation "T" => shortcutStep
variable {x y : ℕ}

theorem Sync.close (m : Sync x y) (h : Live x) (d : depth y=0) : 2*y<3*x := by
  obtain ⟨i,u⟩ := m
  obtain ⟨j,v⟩ := into y
  have b : T^[i+j] y=T^[i+j] (base y) := by rw [iterate_add_apply,v,←iterate_add_apply]
  have w : T^[i+j] x=T^[i+j] y := by rw [Nat.add_comm,iterate_add_apply,u,←iterate_add_apply]
  have c := (show Sync x y from ⟨i,u⟩).eq
  have r := depth_eq h (w.trans (b.trans (by rw [c])))
  rw [c,depth_eq (h.transfer ⟨i,i,u⟩) b,d] at r
  have a := band32 h.pos (h.high (i+j))
  rw [w] at a
  have g := lt_of_le_of_lt (Nat.mul_le_mul_left 2
    (shortcutSlope_mul_le_shortcutIterate (i+j) y)) a
  rw [shortcutSlope_eq_three_pow,shortcutSlope_eq_three_pow] at g
  have f := Nat.pow_le_pow_right (by decide : 0<3) (show shortcutOddCount (i+j) x ≤
    shortcutOddCount (i+j) y by omega)
  apply Nat.lt_of_mul_lt_mul_left (a:=3^shortcutOddCount (i+j) y)
  rw [Nat.mul_left_comm _ 2,Nat.mul_left_comm _ 3]
  exact lt_of_lt_of_le g (Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ f))

/-- A strict distortion inequality fixes the bit immediately before
the phase at the global minimum, even on a different inverse branch. -/
theorem before_minimum (h : Live x) (f : Floor x x) : turn (2*x)=0 := by
  have s : Same x (2*x) := ⟨0,1,(shortcutStep_two_mul _).symm⟩
  by_contra! n
  have t : turn (2*x)=1 := by have := turn_le (2*x); omega
  obtain ⟨y,u,d,b⟩ := (step_iff (h.transfer s)).mp t
  rw [shortcutStep_two_mul] at u
  have a := u.close h d
  have e : T (2*(y/3)+1)=y := by rw [shortcutStep_two_mul_add_one]; omega
  obtain ⟨i,r⟩ := u
  have := f (2*(y/3)+1) (by omega) ⟨i,i+1,by rw [iterate_succ_apply,e,r]⟩
  omega

#print axioms Sync.close
#print axioms before_minimum
end CollatzConjecture.PairedPhase
