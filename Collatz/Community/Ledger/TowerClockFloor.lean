import Collatz.Community.Ledger.TowerClockChart

/-!
# Sharp ordinary floor before the synchronized tower meeting

Writing `a = 2^n v` gives `729(c−1)+988 = 2^19(9a−1)`. The odd towers
entered at clock nineteen cannot fall before their final two steps. A
finite table of affine intercepts and slopes checks all earlier clocks.
The upper arm attains equality at clock twenty whenever n is zero.
-/

namespace CollatzConjecture.TowerClockChart

open Function
open TriplingProfile214ThickOriginalS (T even_step odd_run_survives worst_halvings)
open private chart_crest from Collatz.Community.Ledger.TowerClockChart

/-- The three starts enter two odd towers at ordinary clock nineteen. -/
theorem at_nineteen {c n v : ℕ} (chart : 81*c+58283=2^(19+n)*v) :
    T^[19] (c-1)=27*(2^n*v)-1 ∧ T^[19] (3*c-1)=9*(2^n*v)-1 ∧
      T^[19] (9*c-1)=9*(2^n*v)-1 := by
  obtain ⟨crest,hd,old⟩:=chart_crest chart
  obtain ⟨_,lo,adj,gap⟩:=prefix_values crest hd
  rw [pow_add,Nat.mul_assoc] at old
  obtain ⟨left,right⟩:=SparseRow6138Meeting.arms_at_sixteen (v:=2^n*v) old
  simp only [show 19=16+3 by decide,iterate_add_apply,lo,adj,gap,left,right,and_self]

/-- Intercept and linear coefficient on c = 491205 + 524288k. -/
private def HeadFloor (r : ℕ) : Prop := ∀ i : Fin 20,
  729*491204+988 ≤ 2^20*T^[i.val] (r*491205-1) ∧
  729*524288 ≤ 2^20*shortcutSlope i.val (r*491205-1)*2^(19-i.val)*r

private theorem head_table : HeadFloor 1 ∧ HeadFloor 3 ∧ HeadFloor 9 := by
  unfold HeadFloor
  decide +kernel

private theorem head_floor {c r i : ℕ} (hc : c ≡ 491205 [MOD 524288])
    (hl : i ≤ 19) (rp : 0<r) (tab : HeadFloor r) :
    729*(c-1)+988 ≤ 2^20*T^[i] (r*c-1) := by
  let k:=c/524288
  have form : c=491205+524288*k := by
    change c%524288=491205 at hc
    exact (Nat.mod_add_div c 524288).symm.trans (by rw [hc])
  let x:=r*491205-1
  have xp : r*491205=x+1 := by
    have xp : 0<r*491205 := by positivity
    dsimp only [x]; omega
  have factor : 524288=2^i*2^(19-i) := by
    rw [←pow_add,show i+(19-i)=19 by omega]
    rfl
  have shift : r*c-1=x+2^i*(2^(19-i)*(r*k)) := by
    have f: r*c=(x+1)+2^i*(2^(19-i)*(r*k)) := by
      calc r*c=r*(491205+524288*k) := congrArg (r*·) form
           _=(x+1)+2^i*(2^(19-i)*(r*k)) := by rw [Nat.mul_add,xp,factor];ring
    omega
  have step:=shortcutIterate_add_pow i x (2^(19-i)*(r*k))
  change T^[i] (x+2^i*(2^(19-i)*(r*k)))=T^[i] x+shortcutSlope i x*(2^(19-i)*(r*k)) at step
  rw [shift,step]
  obtain ⟨a,b⟩:=tab ⟨i,by omega⟩
  calc 729*(c-1)+988=(729*491204+988)+(729*524288)*k := by omega
       _ ≤ 2^20*T^[i] x+(2^20*shortcutSlope i x*2^(19-i)*r)*k :=
         Nat.add_le_add a (Nat.mul_le_mul_right k b)
       _ = _ := by ring

private theorem before_last {x n a i : ℕ} (ap : 0<a)
    (start : T^[19] x=2^n*a-1) (hi : 19 ≤ i) (last : i ≤ n+20) :
    2^n*a-1 ≤ 2*T^[i] x := by
  let k:=min n (i-19)
  let f:=i-(19+k)
  have hk : k ≤ n := min_le_left _ _
  have hf : f ≤ 1 := by dsimp only [f,k];omega
  have pos : i=f+(k+19) := by dsimp only [f,k];omega
  have rise : 2^n*a-1 ≤ T^[k+19] x := by
    rw [iterate_add_apply,start]
    exact odd_run_survives n a ap k hk
  have tail := (worst_halvings (T^[k+19] x) f).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<2) hf))
  rw [←iterate_add_apply,←pos] at tail
  exact rise.trans tail

private theorem scaled_crest {c a : ℕ} (ap : 0<a) (eqn : 81*c+58283=524288*a) :
    729*(c-1)+988=524288*(9*a-1) := by omega

/-- Every ordinary iterate of each arm through the first meeting satisfies
this uniform rational floor. -/
theorem sharp_floor {c n v : ℕ} (vp : 0<v) (chart : 81*c+58283=2^(19+n)*v)
    (phase : 9*3^n*v%4=3) (i : ℕ) (hi : i ≤ n+21) :
    729*(c-1)+988 ≤ 2^20*T^[i] (c-1) ∧ 729*(c-1)+988 ≤ 2^20*T^[i] (3*c-1) ∧
      729*(c-1)+988 ≤ 2^20*T^[i] (9*c-1) := by
  have eqn : 81*c+58283=524288*(2^n*v) := by rw [chart,pow_add,Nat.mul_assoc]; rfl
  by_cases early : i ≤ 19
  · have z : 81*c+58283 ≡ 0 [MOD 524288] := Nat.modEq_zero_iff_dvd.mpr ⟨_,eqn⟩
    have co : c ≡ 491205 [MOD 524288] := Nat.ModEq.cancel_left_of_coprime
      (by decide : Nat.gcd 524288 81=1) (Nat.ModEq.add_right_cancel' 58283 (z.trans (by decide)))
    exact ⟨by simpa only [Nat.one_mul] using head_floor co early (by decide) head_table.1,
      head_floor co early (by decide) head_table.2.1,head_floor co early (by decide) head_table.2.2⟩
  have pos : 0<2^n*v := by positivity
  have compare:=scaled_crest pos eqn
  have apply_floor {x : ℕ} (h : 9*(2^n*v)-1 ≤ 2*T^[i] x) :
      729*(c-1)+988 ≤ 2^20*T^[i] x := by
    exact compare.le.trans ((Nat.mul_le_mul_left 524288 h).trans_eq (by ring))
  by_cases pen : i ≤ n+20
  · obtain ⟨lo,adj,gap⟩:=at_nineteen chart
    have arm {x r : ℕ} (r9 : 9 ≤ r) (s : T^[19] x=r*(2^n*v)-1) :
        729*(c-1)+988 ≤ 2^20*T^[i] x := by
      apply apply_floor
      have hb := Nat.mul_le_mul_right (2^n*v) r9
      rw [show r*(2^n*v)=2^n*(r*v) by ring] at hb s
      exact (Nat.sub_le_sub_right hb 1).trans (before_last (by positivity) s (by omega) pen)
    exact ⟨arm (by decide) lo,arm (by decide) adj,arm (by decide) gap⟩
  · have e : i=n+21 := by omega
    have meet:=direct vp chart phase
    have gr : 2^n*v ≤ 3^n*v :=
      Nat.mul_le_mul_right v (Nat.pow_le_pow_left (by decide : 2 ≤ 3) n)
    have endpt : 9*(2^n*v)-1 ≤ 2*((27*3^n*v-1)/4) := by rw [Nat.mul_assoc];omega
    exact ⟨apply_floor (e ▸ meet.adjacent.lower ▸ endpt),
      apply_floor (e ▸ meet.adjacent.upper ▸ endpt),apply_floor (e ▸ meet.gap.upper ▸ endpt)⟩

private theorem even_terminal {v : ℕ} (phase : 9*v%4=3) :
    0<v ∧ 9*v-1=2*((9*v-1)/2) := by constructor <;> omega

/-- At extra height zero the affine floor is attained at clock twenty on
both upper arms, independently of the cofactor. -/
theorem sharp_at_zero {c v : ℕ} (chart : 81*c+58283=2^19*v) (phase : 9*v%4=3) :
    729*(c-1)+988=2^20*T^[20] (3*c-1) ∧
      729*(c-1)+988=2^20*T^[20] (9*c-1) := by
  obtain ⟨vp,form⟩:=even_terminal phase
  have price : 729*(c-1)+988=1048576*((9*v-1)/2) :=
    calc 729*(c-1)+988=524288*(9*v-1) := scaled_crest vp chart
         _=524288*(2*((9*v-1)/2)) := congrArg (524288*·) form
         _=1048576*((9*v-1)/2) := by ring
  have next {x : ℕ} (s : T^[19] x=9*v-1) : T^[20] x=(9*v-1)/2 :=
    calc T^[20] x=T (T^[19] x) := iterate_succ_apply' T 19 x
         _=T (9*v-1) := congrArg T s
         _=T (2*((9*v-1)/2)) := congrArg T form
         _=(9*v-1)/2 := even_step _
  obtain ⟨_,adj,gap⟩:=at_nineteen (n:=0) (c:=c) (v:=v) chart
  simp only [pow_zero,Nat.one_mul] at adj gap
  exact ⟨price.trans (congrArg (1048576*·) (next adj).symm),
    price.trans (congrArg (1048576*·) (next gap).symm)⟩

/-- Every smaller rate fails cofinally at each fixed grade, even after
requiring the cofactor to be one modulo three. Thus the rational constant
is the optimal uniform one on these actual charts. -/
theorem sharpness (g N numerator denominator : ℕ)
    (lt : 729*numerator < 2^20*denominator) :
    ∃ w v, N < w ∧ w%3=1 ∧ Certificate g 0 w v ∧
      numerator*T^[20] (3*(3^g*w)-1) < denominator*(3^g*w-1) := by
  obtain ⟨w,v,grow,unit,_,cert⟩:=cofinal g 0 (N+1048576*(988*denominator+1)+1)
  let c:=3^g*w
  let t:=T^[20] (3*c-1)
  have eqn : 729*(c-1)+988=1048576*t :=
    (sharp_at_zero cert.equation (by simpa only [pow_zero,Nat.mul_one] using cert.phase)).1
  have cw : w ≤ c := Nat.le_mul_of_pos_left w (by positivity)
  have ht : 988*denominator<t := by omega
  norm_num at lt
  have hj := Nat.mul_le_mul_right t (show 729*numerator+1 ≤ 1048576*denominator by omega)
  refine ⟨w,v,by omega,unit,cert,?_⟩
  change numerator*t < denominator*(c-1)
  by_contra! fail
  have hb:=Nat.mul_le_mul_left 729 fail
  have eqd:=congrArg (denominator*·) eqn
  nlinarith only [hb,hj,eqd,ht]

/-- The integer factor 1438 fails already within the displayed grade-one
ordinary trajectory; the rational floor gives the integer factor 1439. -/
theorem integer_witness :
    81*14646981+58283=2^19*2263 ∧ 9*2263%4=3 ∧
      1438*T^[20] (3*14646981-1)<14646981-1 := by decide +kernel

end CollatzConjecture.TowerClockChart
