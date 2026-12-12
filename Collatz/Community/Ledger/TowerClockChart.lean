import Collatz.Community.Ledger.SparseRow6138Meeting

/-!
# Exact synchronized ordinary meetings on adjacent and gap-two towers

At a crest `c ≡ 5 mod 8`, the upper starts `3c−1` and `9c−1` agree after
two ordinary shortcut steps. The third step identifies both pairs with the
chart of request 6138. At each grade and each extra clock, one explicit
dyadic cofactor class realizes the two exact first meetings. Every
prescribed ternary class occurs cofinally within it.
-/

namespace CollatzConjecture.TowerClockChart

open Function
open TriplingProfile214ThickOriginalS (T even_step odd_step worst_halvings odd_run_survives)

/-- First synchronized meeting of arbitrary two ordinary starts. -/
structure FirstPair (x y j z : ℕ) : Prop where
  lower : T^[j] x=z
  upper : T^[j] y=z
  earlier : ∀ i<j, T^[i] x≠T^[i] y

/-- Exact first meetings for the adjacent and gap-two canonical towers. -/
structure Both (c j z : ℕ) : Prop where
  adjacent : FirstPair (c-1) (3*c-1) j z
  gap : FirstPair (c-1) (9*c-1) j z

/-- The upper two towers coincide at clock two. At clock three the two
distinct starts are exactly the original arms of the affine chart at D. -/
theorem prefix_values {c D : ℕ} (crest : c%8=5) (hd : 8*D=3*c+1) :
    T^[2] (3*c-1)=T^[2] (9*c-1) ∧ T^[3] (c-1)=D ∧
      T^[3] (3*c-1)=9*D-1 ∧ T^[3] (9*c-1)=9*D-1 := by
  let k:=c/8
  have cform : c=8*k+5 := by dsimp only [k]; omega
  have dform : D=3*k+2 := by omega
  have low : T^[3] (c-1)=3*k+2 := by
    change T (T (T (c-1)))=_
    rw [show c-1=2*(2*(2*k+1)) by omega,even_step,even_step,odd_step]
  have adj : T^[2] (3*c-1)=2*(9*k+5)+1 := by
    change T (T (3*c-1))=_
    rw [show 3*c-1=2*(2*(6*k+3)+1) by omega,even_step,odd_step]
    omega
  have gap : T^[2] (9*c-1)=2*(9*k+5)+1 := by
    change T (T (9*c-1))=_
    rw [show 9*c-1=2*(2*(2*(9*k+5)+1)) by omega,even_step,even_step]
  have third : T (2*(9*k+5)+1)=9*D-1 := by rw [odd_step]; omega
  exact ⟨adj.trans gap.symm,low.trans dform.symm,(congrArg T adj).trans third,
    (congrArg T gap).trans third⟩

/-- The upper arms share every ordinary iterate starting at clock two. -/
theorem upper_tail {c i : ℕ} (crest : c%8=5) (hi : 2 ≤ i) :
    T^[i] (3*c-1)=T^[i] (9*c-1) := by
  have p:=prefix_values (D:=(3*c+1)/8) crest (by omega)
  rw [show i=(i-2)+2 by omega,iterate_add_apply,iterate_add_apply,p.1]

private theorem prepend {c D y n z : ℕ}
    (low : T^[3] (c-1)=D) (up : T^[3] y=9*D-1)
    (meet : SparseRow6138Meeting.FirstMeeting D (n+18) z) :
    FirstPair (c-1) y (n+21) z := by
  have later (i : ℕ) : T^[i+3] (c-1)=T^[i] D ∧ T^[i+3] y=T^[i] (9*D-1) := by
    simp only [iterate_add_apply,low,up,and_self]
  have before : T^[n+20] (c-1)≠T^[n+20] y := by
    obtain ⟨l,r⟩:=later (n+17)
    rw [show n+20=n+17+3 by omega,l,r]
    exact meet.earlier _ (by omega)
  obtain ⟨l,r⟩:=later (n+18)
  refine ⟨l.trans meet.lower,r.trans meet.upper,?_⟩
  intro i hi eqn
  apply before
  rw [show n+20=(n+20-i)+i by omega,iterate_add_apply,iterate_add_apply,eqn]

private theorem chart_crest {c n v : ℕ} (eqn : 81*c+58283=2^(19+n)*v) :
    c%8=5 ∧ 8*((3*c+1)/8)=3*c+1 ∧
      27*((3*c+1)/8)+7282=2^(16+n)*v := by
  have h : 81*c+58283=8*(2^(16+n)*v) := by
    calc 81*c+58283=2^(19+n)*v := eqn
         _=8*(2^(16+n)*v) := by rw [show 19+n=3+(16+n) by omega,pow_add];ring
  omega

/-- The direct chart on the common crest gives both exact first clocks. -/
theorem direct {c n v : ℕ} (vp : 0<v) (chart : 81*c+58283=2^(19+n)*v)
    (phase : 9*3^n*v%4=3) : Both c (n+21) ((27*3^n*v-1)/4) := by
  obtain ⟨crest,hd,old⟩:=chart_crest chart
  obtain ⟨_,lower,adj,gap⟩:=prefix_values crest hd
  have meet:=SparseRow6138Meeting.first_meeting vp old phase
  exact ⟨prepend lower adj meet,prepend lower gap meet⟩

private theorem floor_through_tower {x n a i : ℕ} (ap : 0<a)
    (start : T^[19] x=2^n*a-1) (hi : i ≤ n+21) : x ≤ 2^21*T^[i] x := by
  by_cases early : i ≤ 19
  · exact (worst_halvings x i).trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<2) (show i ≤ 21 by omega)))
  let k:=min n (i-19)
  let f:=i-(19+k)
  have hk : k ≤ n := min_le_left _ _
  have hf : f ≤ 2 := by dsimp only [f,k]; omega
  have pos : i=f+(k+19) := by dsimp only [f,k]; omega
  have rise : T^[19] x ≤ T^[k+19] x := by
    rw [iterate_add_apply,start]
    exact odd_run_survives n a ap k hk
  have last := (worst_halvings (T^[k+19] x) f).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hf))
  rw [←iterate_add_apply,←pos] at last
  calc x ≤ 2^19*T^[19] x := worst_halvings x 19
       _ ≤ 2^19*T^[k+19] x := Nat.mul_le_mul_left _ rise
       _ ≤ 2^19*(2^2*T^[i] x) := Nat.mul_le_mul_left _ last
       _ = 2^21*T^[i] x := by ring

/-- None of the three ordinary arms drops below the fixed fraction of the
initial lower arm through the proposed meeting clock. This floor already
holds before the final residue test. -/
theorem direct_floor {c n v : ℕ} (vp : 0<v) (chart : 81*c+58283=2^(19+n)*v)
    (i : ℕ) (hi : i ≤ n+21) : c-1 ≤ 2^21*T^[i] (c-1) ∧
      c-1 ≤ 2^21*T^[i] (3*c-1) ∧ c-1 ≤ 2^21*T^[i] (9*c-1) := by
  obtain ⟨crest,hd,old⟩:=chart_crest chart
  obtain ⟨_,lo,adj,gap⟩:=prefix_values crest hd
  rw [pow_add,Nat.mul_assoc] at old
  obtain ⟨left,right⟩:=SparseRow6138Meeting.arms_at_sixteen (v:=2^n*v) old
  have arm {x d r : ℕ} (hp : 0<r) (head : T^[3] x=d)
      (enter : T^[16] d=r*(2^n*v)-1) : x ≤ 2^21*T^[i] x := by
    apply floor_through_tower (a:=r*v) (by positivity) _ hi
    rw [show 19=16+3 by decide,iterate_add_apply,head,enter]
    exact congrArg (·-1) (by ring)
  exact ⟨arm (by decide) lo left,(show c-1 ≤ 3*c-1 by omega).trans (arm (by decide) adj right),
    (show c-1 ≤ 9*c-1 by omega).trans (arm (by decide) gap right)⟩

private abbrev scale (n : ℕ) : ℕ := 2^(19+n)

/-- The extra two terminal parity bits put the cofactor in one class. -/
def modulus (n : ℕ) : ℕ := 2^(n+21)

private theorem modulus_eq (n : ℕ) : modulus n=scale n*4 := by
  unfold modulus scale
  rw [show n+21=(19+n)+2 by omega,pow_add]
  rfl

private theorem offset_le (n : ℕ) : 58283 ≤ scale n*3^(n+1) := by
  have l : 0<2^n*3^(n+1) := by positivity
  change 58283≤2^(19+n)*3^(n+1)
  rw [pow_add,Nat.mul_assoc]
  norm_num
  omega

private def rhs (n : ℕ) : ℕ := scale n*3^(n+1)-58283

private theorem rhs_eq (n : ℕ) : rhs n+58283=scale n*3^(n+1) :=
  Nat.sub_add_cancel (offset_le n)

private def coefficient (g : ℕ) : ℕ := 3^(g+4)

private theorem coefficient_eq (g w : ℕ) : coefficient g*w=81*(3^g*w) := by
  unfold coefficient
  rw [pow_add]
  ring

private theorem coprime (g n : ℕ) : (coefficient g).Coprime (modulus n) :=
  (by decide : Nat.Coprime 3 2).pow _ _

/-- Computable representative for w. Chinese remaindering a multiple of
the odd coefficient computes its inverse in the indicated dyadic class. -/
def residue (g n : ℕ) : ℕ :=
  ((Nat.chineseRemainder (coprime g n) 0 (rhs n)).val / coefficient g) % modulus n

theorem residue_spec (g n : ℕ) : residue g n < modulus n ∧
    81*(3^g*residue g n)+58283 ≡ 2^(19+n)*3^(n+1) [MOD modulus n] := by
  let z:=Nat.chineseRemainder (coprime g n) 0 (rhs n)
  obtain ⟨a,eqn⟩:=Nat.modEq_zero_iff_dvd.mp z.prop.1
  change z.val=coefficient g*a at eqn
  have rep : residue g n=a%modulus n := by
    change (z.val/coefficient g)%modulus n=_
    rw [eqn,Nat.mul_div_cancel_left _ (show 0<coefficient g by dsimp [coefficient];positivity)]
  have h : coefficient g*residue g n ≡ rhs n [MOD modulus n] := by
    rw [rep]
    exact ((Nat.mod_modEq a (modulus n)).mul_left (coefficient g)).trans (eqn ▸ z.prop.2)
  rw [coefficient_eq] at h
  exact ⟨rep ▸ Nat.mod_lt _ (by dsimp [modulus];positivity),
    (h.add_right 58283).trans (rhs_eq n ▸ Nat.ModEq.refl _)⟩

private theorem mod_four (n : ℕ) : 9*3^n*3^(n+1) ≡ 3 [MOD 4] := by
  have factor : 9*3^n*3^(n+1)=27*(3^2)^n := by rw [pow_succ,pow_right_comm]; ring
  rw [factor]
  have h := ((show (3:ℕ)^2 ≡ 1 [MOD 4] by decide).pow n).mul_left 27
  simpa only [one_pow,Nat.mul_one] using h.trans (by simp only [one_pow,Nat.mul_one]; decide)

/-- The full output for one member of the chosen dyadic class. -/
structure Certificate (g n w v : ℕ) : Prop where
  positive : 0<v
  odd : Odd w
  crest : (3^g*w)%8=5
  equation : 81*(3^g*w)+58283=2^(19+n)*v
  phase : 9*3^n*v%4=3
  meeting : Both (3^g*w) (n+21) ((27*3^n*v-1)/4)

/-- Every member of the dyadic class satisfies the chart for both pairs. -/
theorem of_residue {g n w : ℕ} (hw : w ≡ residue g n [MOD modulus n]) :
    ∃ v, Certificate g n w v := by
  let A:=81*(3^g*w)+58283
  have h : A ≡ scale n*3^(n+1) [MOD modulus n] :=
    ((((hw.mul_left (3^g)).mul_left 81).add_right 58283)).trans (residue_spec g n).2
  rw [modulus_eq] at h
  have hd : scale n ∣ A := Nat.modEq_zero_iff_dvd.mp
    ((h.of_dvd (dvd_mul_right (scale n) 4)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right (scale n) (3^(n+1)))))
  obtain ⟨v,eqn⟩:=hd
  have vp : 0<v := by
    by_contra! hv
    have : v=0 := by omega
    simp [this,A] at eqn
  have vv : v ≡ 3^(n+1) [MOD 4] := Nat.ModEq.mul_left_cancel' (by dsimp [scale]; positivity) (eqn ▸ h)
  have phase : 9*3^n*v%4=3 := (vv.mul_left (9*3^n)).trans (mod_four n)
  have crest:=(chart_crest eqn).1
  have odd : Odd w := by
    apply Nat.odd_iff.mpr
    by_contra! he
    have ev:w=2*(w/2) := by omega
    have f : 3^g*w=2*(3^g*(w/2)) := (congrArg (3^g*·) ev).trans (by ring)
    rw [f] at crest
    omega
  exact ⟨v,vp,odd,crest,eqn,phase,direct vp eqn phase⟩

/-- An odd cofactor outside the zero ternary class is a unit modulo six. -/
theorem Certificate.unit {g n w v : ℕ} (h : Certificate g n w v) (nz : w%3≠0) :
    w.Coprime 6 := by
  have h₂ : Nat.Coprime 2 w := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
    have := Nat.odd_iff.mp h.odd; omega)
  have h₃ : Nat.Coprime 3 w := ((by decide : Nat.Prime 3).coprime_iff_not_dvd).mpr
    (by intro hc; exact nz (Nat.mod_eq_zero_of_dvd hc))
  exact (h₂.mul_left h₃).symm

/-- Every prescribed ternary address occurs arbitrarily far out in the
dyadic meeting chart at each independently prescribed grade and clock. -/
theorem cofinal_at (g n H a N : ℕ) : ∃ w v, N<w ∧
    w ≡ a [MOD 3^H] ∧ w ≡ residue g n [MOD modulus n] ∧ Certificate g n w v := by
  let P:=modulus n
  let Q:=3^H
  have cp:P.Coprime Q := (by decide : Nat.Coprime 2 3).pow _ _
  let z:=Nat.chineseRemainder cp (residue g n) a
  let w:=z.val+(N+1)*(P*Q)
  have grow : N<w := by
    have pp : 0<P*Q := by dsimp only [P,Q,modulus]; positivity
    have := Nat.le_mul_of_pos_right (N+1) pp
    dsimp only [w]; omega
  have step : w ≡ z.val [MOD P*Q] := Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have dy : w ≡ residue g n [MOD modulus n] := (step.of_dvd (dvd_mul_right P Q)).trans z.prop.1
  have tr : w ≡ a [MOD 3^H] := (step.of_dvd (dvd_mul_left Q P)).trans z.prop.2
  obtain ⟨v,cert⟩:=of_residue dy
  exact ⟨w,v,grow,tr,dy,cert⟩

/-- Cofinal ternary-unit cofactors for both exact tower meetings. -/
theorem cofinal (g n N : ℕ) : ∃ w v, N<w ∧ w%3=1 ∧
    w ≡ residue g n [MOD modulus n] ∧ Certificate g n w v :=
  cofinal_at g n 1 1 N

/-- A grade-one ordinary trajectory, with all three starts evaluated on
both sides of its first meeting clock. -/
theorem numerical_check :
    T^[20] (14646981-1)=30550 ∧ T^[20] (3*14646981-1)=10183 ∧
    T^[20] (9*14646981-1)=10183 ∧ T^[21] (14646981-1)=15275 ∧
    T^[21] (3*14646981-1)=15275 ∧ T^[21] (9*14646981-1)=15275 := by decide +kernel

end CollatzConjecture.TowerClockChart
