import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.TriplingBinarySurvivalRays
open Function

def Survives (n : ℕ) : Prop := ∀ i ≤ n.size, n ≤ shortcutStep^[i] n

private theorem odd_step (a : ℕ) (ha : 0<a) : shortcutStep (2*a-1)=3*a-1 := by
  have odd : ¬ Even (2*a-1) := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right odd]
  omega

private theorem odd_run (h v : ℕ) (hv : 0<v) :
    shortcutStep^[h] (2^h*v-1)=3^h*v-1 := by
  induction h generalizing v with
  | zero => simp
  | succ h ih =>
    rw [iterate_succ_apply,pow_succ,show 2^h*2*v=2*(2^h*v) by ring,
      odd_step _ (by positivity),show 3*(2^h*v)=2^h*(3*v) by ring,ih _ (by omega),pow_succ]
    ring_nf

private theorem worst_halving (i x : ℕ) : x ≤ 2^i * shortcutStep^[i] x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have one : x ≤ 2*shortcutStep x := by
      unfold shortcutStep
      split
      next h => rw [Nat.even_iff] at h; omega
      next => omega
    rw [iterate_succ_apply,pow_succ]
    calc
      x ≤ 2*shortcutStep x := one
      _ ≤ 2*(2^i*shortcutStep^[i] (shortcutStep x)) := Nat.mul_le_mul_left 2 (ih (shortcutStep x))
      _ = _ := by ring

theorem survives_crest {n m h d q : ℕ} (hq : 0<q)
    (prefix_ok : ∀ i ≤ m, n ≤ shortcutStep^[i] n)
    (crest : shortcutStep^[m] n=2^h*q-1)
    (bits : n<2^(h+d)) (buffer : 2^d*n ≤ 3^h*q-1) : Survives n := by
  intro i hi
  by_cases first : i ≤ m
  · exact prefix_ok i first
  have size : n.size ≤ h+d := Nat.size_le.mpr bits
  by_cases middle : i ≤ m+h
  · let j := i-m
    have hj : j ≤ h := by dsimp [j]; omega
    have si : i=j+m := by dsimp [j]; omega
    rw [si,iterate_add_apply,crest]
    have fac : 2^h*q = 2^j * (2^(h-j)*q) := by
      rw [←Nat.mul_assoc,←pow_add,show j+(h-j)=h by omega]
    have start := prefix_ok m le_rfl
    rw [crest,fac] at start
    rw [fac,odd_run _ _ (by positivity)]
    exact start.trans (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) j)) 1)
  · let s:=i-(m+h)
    have hs : s ≤ d := by dsimp [s]; omega
    have si : i=s+(h+m) := by dsimp [s]; omega
    rw [si,iterate_add_apply,iterate_add_apply,crest,odd_run _ _ hq]
    have price : 2^s*n ≤ 2^d*n := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (by decide : 0<2) hs)
    exact Nat.le_of_mul_le_mul_left (price.trans (buffer.trans (worst_halving s _))) (by positivity)

private theorem drift (h : ℕ) : (h+2)*2^h ≤ 2*3^h := by
  induction h with
  | zero => decide
  | succ h ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [ih,Nat.zero_le (h*2^h)]

private theorem lift_period {p v z : ℕ} (hp : 2^p=1+v*z) (j : ℕ) :
    ∃ w, 2^(p*j)=1+v*w := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+z+v*w*z,?_⟩
    rw [Nat.mul_succ,pow_add,hw,hp]
    ring

/-- A nonfalling prefix and a period for its odd endpoint stride supply arbitrarily
large parameters whose sources survive through binary length. -/
theorem infinitely_many {a b m u v p z start : ℕ} (hv : 0<v) (hp : 0<p)
    (period : 2^p=1+v*z)
    (fixed : ∀ t, shortcutStep^[m] (a+b*t)=u+v*t)
    (prefix_ok : ∀ t, start ≤ t → ∀ i ≤ m, a+b*t ≤ shortcutStep^[i] (a+b*t)) :
    ∀ N, ∃ t, N ≤ t ∧ Survives (a+b*t) := by
  intro N
  let C := a+b*(u+1)+1
  let d := C.size
  let threshold := max N start
  let j := v*(threshold+1)+2*(2^d*C+1)+1
  let h := p*j
  have large : j ≤ h := by dsimp [h]; simpa using Nat.mul_le_mul_right j hp
  obtain ⟨w,hw⟩ := lift_period period j
  change 2^h=1+v*w at hw
  have powgrow : h<2^h := Nat.lt_two_pow_self
  have tw : threshold ≤ w := by
    by_contra bad
    have sm := Nat.mul_le_mul_left v (Nat.le_of_lt (lt_of_not_ge bad))
    dsimp [j] at large
    nlinarith only [large,powgrow,hw,sm,hv,Nat.zero_le (2^d*C)]
  let t := (u+1)*w
  have wt : w ≤ t := by dsimp [t]; nlinarith only [Nat.zero_le (u*w)]
  have nt : N ≤ t := (le_max_left N start).trans (tw.trans wt)
  have st : start ≤ t := (le_max_right N start).trans (tw.trans wt)
  have sub : w ≤ 2^h := by nlinarith only [hw,Nat.mul_le_mul_right w hv]
  have aa : a ≤ a*2^h := Nat.le_mul_of_pos_right _ (by positivity)
  have bt := Nat.mul_le_mul_left (b*(u+1)) sub
  have cap : a+b*t ≤ 2^h*C := by dsimp [C,t]; nlinarith only [aa,bt,Nat.zero_le (2^h)]
  refine ⟨t,nt,survives_crest (m:=m) (h:=h) (d:=d) (q:=u+1) (by omega) (prefix_ok t st) ?_ ?_ ?_⟩
  · rw [fixed,hw]
    dsimp [t]
    exact Nat.eq_sub_of_add_eq (by ring)
  · have cd : C < 2^d := Nat.size_le.mp (le_refl C.size)
    exact cap.trans_lt (by rw [pow_add]; exact Nat.mul_lt_mul_of_pos_left cd (by positivity))
  · have steps : 2*(2^d*C+1) ≤ h+2 := by dsimp [j] at large; omega
    have div : (2^d*C+1)*2^h ≤ 3^h := by
      nlinarith only [Nat.mul_le_mul_right (2^h) steps,drift h]
    have extra : 3^h ≤ 3^h*(u+1) := Nat.le_mul_of_pos_right _ (by omega)
    have mulcap := Nat.mul_le_mul_left (2^d) cap
    have pospow : 0 < 2^h := by positivity
    have strict : 2^d*(a+b*t)<3^h*(u+1) := by nlinarith only [mulcap,div,extra,pospow]
    omega

theorem finite_of_lower_slope {a b y s i : ℕ} (slope : s<b)
    (word : ∀ t, shortcutStep^[i] (a+b*t)=y+s*t) (t : ℕ)
    (large : y+2^i<t) : ¬ Survives (a+b*t) := by
  intro survive
  have bt : t ≤ b*t := by nlinarith only [Nat.mul_le_mul_right t (by omega : 1 ≤ b)]
  have bits : i ≤ (a+b*t).size := by
    by_contra bad
    have upper := Nat.size_le.mp (Nat.le_of_lt (lt_of_not_ge bad))
    omega
  have h := survive i bits
  rw [word] at h
  have grow : s*t+t ≤ b*t := by
    simpa only [Nat.add_mul,Nat.one_mul] using Nat.mul_le_mul_right t (show s+1 ≤ b by omega)
  have ys : y < t := lt_of_le_of_lt (Nat.le_add_right y _) large
  have contradiction_bound : y+s*t < a+b*t := calc
    y+s*t < t+s*t := Nat.add_lt_add_right ys _
    _ = s*t+t := Nat.add_comm _ _
    _ ≤ b*t := grow
    _ ≤ a+b*t := Nat.le_add_left _ _
  exact (Nat.not_lt_of_ge h) contradiction_bound

#print axioms survives_crest
#print axioms infinitely_many
#print axioms finite_of_lower_slope

end CollatzConjecture.TriplingBinarySurvivalRays
