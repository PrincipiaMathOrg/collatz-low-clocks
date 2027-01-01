import Collatz.Community.Ledger.InverseGainScore

/-! An EO exit criterion at an arbitrary phase. The two registers may run
for arbitrarily many odd steps before an even step followed by an odd one.
Comparison is always against the original starting height. -/
namespace CollatzConjecture.InverseForkAtPhase
open Function ProtectedRunReturnAlgebra Q5InversePrefix InverseGainScore InversePhaseSynchronization
set_option autoImplicit false
set_option maxHeartbeats 4000000

/-- The next parity string begins with O^b EO. -/
def Exit : ℕ → ℕ → Prop
  | x,0 => Even x ∧ ¬Even (shortcutStep x)
  | x,b+1 => ¬Even x ∧ Exit (shortcutStep x) b

theorem fork_run (x b : ℕ) (he : Exit x b) :
    shortcutStep^[b+2] (3*x+2) = shortcutStep^[b+2] x := by
  induction b generalizing x with
  | zero =>
    rw [Exit] at he
    obtain ⟨h,h'⟩ := he
    have h1 := two_mul_step x
    rw [ite_eq_left h] at h1
    have h2 := two_mul_step (3*x+2)
    rw [ite_eq_left (show Even (3*x+2) by rw [Nat.even_iff]; omega)] at h2
    have h3 := two_mul_step (shortcutStep x)
    rw [ite_eq_right h'] at h3
    have h4 := two_mul_step (shortcutStep (3*x+2))
    rw [Nat.even_iff] at h'
    rw [ite_eq_left (show Even (shortcutStep (3*x+2)) by rw [Nat.even_iff]; omega)] at h4
    change shortcutStep (shortcutStep (3*x+2)) = shortcutStep (shortcutStep x)
    omega
  | succ b ih =>
    rw [Exit] at he
    obtain ⟨h,h'⟩ := he
    have h1 := two_mul_step x
    rw [ite_eq_right h] at h1
    have h2 := two_mul_step (3*x+2)
    rw [Nat.even_iff] at h
    rw [ite_eq_right (show ¬Even (3*x+2) by rw [Nat.even_iff]; omega)] at h2
    rw [iterate_succ_apply,iterate_succ_apply,show shortcutStep (3*x+2)=3*shortcutStep x+2 by omega]
    exact ih _ h'

/-- The extra factor covers the +2 of the larger visitor. -/
theorem fork_price (h k j a : ℕ) (ha : a ≤ 20)
    (hg : 279*(k+1)+176*j < 279*a+176*h) :
    2^j * (6146 * 6145^k) ≤ 3^a * (2^h * 2048^(k+1)) := by
  have h1 : (6145:ℕ)^176 ≤ 2^279 * 2048^176 := by decide +kernel
  have h2 : (2:ℕ)^(279*a)*6146^176 ≤ 2 * (3^176)^a * 6145^176 := by
    interval_cases a <;> decide +kernel
  have hu : 2 * (2^j * 6145^(k+1))^176 ≤
      2^(279*a) * (2^(176*h) * (2048^176)^(k+1)) := by
    calc
      _ = 2 * (2^(176*j) * (6145^176)^(k+1)) := by
        rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j 176,Nat.mul_comm (k+1) 176,pow_mul 6145]
      _ ≤ 2 * (2^(176*j) * (2^279 * 2048^176)^(k+1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _))
      _ = 2^((279*(k+1)+176*j)+1) * (2048^176)^(k+1) := by
        rw [mul_pow,← pow_mul,pow_succ 2 (279*(k+1)+176*j),pow_add 2 (279*(k+1)) (176*j)]
        exact (show ∀ a b c d : ℕ, a * (b * (c * d)) = (c * b * a) * d from
          fun _ _ _ _ => by ac_rfl) _ _ _ _
      _ ≤ 2^(279*a+176*h) * (2048^176)^(k+1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hg)
      _ = _ := by rw [pow_add,mul_assoc]
  have hv : 2 * ((2^j * (6146 * 6145^k))*6145)^176 ≤
      2 * ((3^a * (2^h * 2048^(k+1)))*6145)^176 := by
    calc
      _ = (2 * (2^j * 6145^(k+1))^176)*6146^176 := by
        rw [show 2^j * (6146 * 6145^k)*6145 = 2^j * 6145^(k+1) * 6146 by rw [pow_succ 6145 k]; ring,
          mul_pow _ 6146, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ hu
      _ = (2^(279*a)*6146^176) * (2^(176*h) * (2048^176)^(k+1)) :=
        mul_right_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ h2
      _ = _ := by
        rw [mul_right_comm (2*(3^176)^a) (6145^176),mul_pow _ 6145,← mul_assoc 2]
        congr 1
        rw [mul_pow (3^a),mul_pow (2^h),← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul,
          Nat.mul_comm a 176,Nat.mul_comm (k+1) 176,Nat.mul_comm h 176,mul_assoc]
  by_contra! hlt
  have ht := Nat.pow_lt_pow_left (Nat.mul_lt_mul_of_pos_right hlt (by decide : 0<(6145:ℕ)))
    (by decide : (176:ℕ) ≠ 0)
  omega

theorem fork_merger (n h b d s r : ℕ) (hn : 2048 ≤ n)
    (he : Exit (shortcutStep^[h] n) b) (hd : d ≤ 20)
    (hr : 3*(shortcutStep^[h] n)+2 ≡ r [MOD 3^d])
    (hw : Witness d r s) (hs : 0 < s)
    (hg : 279*(odds n h+1) < 176*h+s) : MeetsSmaller n := by
  by_contra hno
  obtain ⟨w,a,ha,hm,hf,hp⟩ := transport hw hr
  obtain ⟨hpos,hbound⟩ := phase_bound n h hn hno
  let x := shortcutStep^[h] n
  have hx : n ≤ x := by
    by_contra! hlt
    exact hno (via_target n x h 0 hpos hlt rfl)
  have hb := fork_price h (odds n h) w.length a (by omega) (by omega)
  have hc : 2^w.length*(3*x+2) ≤ mul3 w*n := by
    apply le_of_mul_le_mul_left _ (show 0 < 2^h * 2048^(odds n h+1) by positivity)
    rw [hm]
    calc
      _ = (2^w.length*(2^h*2048^(odds n h)))*(2048*(3*x+2)) := by
        rw [pow_succ 2048 (odds n h)]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (show 2048*(3*x+2) ≤ 6146*x by omega)
      _ = (2^w.length*6146) * (2^h*2048^(odds n h)*x) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hbound
      _ = (2^w.length*(6146*6145^(odds n h)))*n := by ring
      _ ≤ _ := by convert Nat.mul_le_mul_right n hb using 1; ring
  obtain ⟨m,hp',hs',ht⟩ := cheaper w n (3*x+2) (by omega) hf
    (by rw [hm]; exact one_lt_pow₀ (by decide) (by omega)) hc
  apply hno
  refine via_target n m (b+2+h) (b+2+w.length) hp' hs' ?_
  rw [iterate_add_apply,ht,iterate_add_apply shortcutStep (b+2) h n]
  exact fork_run _ b he

/-- A pair of paid visitors may reject the entire cylinder without
waiting for the end of its odd run. -/
theorem alternative (x v : ℕ) (hx : x = 2*v+1) :
    (∃ i : ℕ, shortcutStep^[i] v = shortcutStep^[i+1] x) ∨
    (∃ b : ℕ, Exit x b) := by
  obtain ⟨t,u,hu,hv⟩ := Nat.exists_eq_two_pow_mul_odd (show v+1 ≠ 0 by omega)
  induction t generalizing v x u with
  | zero =>
    rw [pow_zero,one_mul] at hv
    obtain ⟨r,hr⟩ := hu
    have tx := two_mul_step x
    rw [ite_eq_right (show ¬Even x by rw [Nat.even_iff]; omega)] at tx
    have a : shortcutStep x = 6*r+2 := by omega
    have b := two_mul_step (shortcutStep x)
    have h : Even (shortcutStep x) := by rw [Nat.even_iff]; omega
    rw [ite_eq_left h] at b
    by_cases ho : Even r
    · right
      refine ⟨1,?_⟩
      rw [Nat.even_iff] at ho
      rw [Exit,Exit]
      exact ⟨by rw [Nat.even_iff]; omega,h,by rw [Nat.even_iff]; omega⟩
    · left
      have c := two_mul_step (shortcutStep (shortcutStep x))
      rw [Nat.even_iff] at ho
      rw [ite_eq_left (show Even (shortcutStep (shortcutStep x)) by rw [Nat.even_iff]; omega)] at c
      have e := two_mul_step v
      rw [ite_eq_left (show Even v by rw [Nat.even_iff]; omega)] at e
      have f := two_mul_step (shortcutStep v)
      rw [ite_eq_right (show ¬Even (shortcutStep v) by rw [Nat.even_iff]; omega)] at f
      refine ⟨2,?_⟩
      change shortcutStep (shortcutStep v) = shortcutStep (shortcutStep (shortcutStep x))
      omega
  | succ t ih =>
    rw [pow_succ,mul_right_comm] at hv
    have hvo : ¬Even v := by rw [Nat.even_iff]; omega
    have hxo : ¬Even x := by rw [Nat.even_iff]; omega
    have tx := two_mul_step x
    have tv := two_mul_step v
    rw [ite_eq_right hxo] at tx
    rw [ite_eq_right hvo] at tv
    have he : shortcutStep v + 1 = 2^t*(3*u) := by
      rw [show 2^t*(3*u)=3*(2^t*u) by ring]
      omega
    have ih' := ih (x := shortcutStep x) (v := shortcutStep v) (u := 3*u)
        (by omega) ((show Odd (3:ℕ) by decide).mul hu) he
    rcases ih' with ⟨i,hi⟩|⟨b,hb⟩
    · left
      exact ⟨i+1,by rw [iterate_succ_apply,iterate_succ_apply shortcutStep (i+1) x]; exact hi⟩
    · exact Or.inr ⟨b+1,by rw [Exit]; exact ⟨hxo,hb⟩⟩

theorem either_visitor (n h x v m j : ℕ)
    (hh : shortcutStep^[h] n = x) (hx : x = 2*v+1)
    (hv : 0 < v) (hv' : v < n) (hm : 0 < m) (hm' : m < n)
    (hit : shortcutStep^[j] m = 3*x+2) : MeetsSmaller n := by
  rcases alternative x v hx with ⟨i,hi⟩ | ⟨b,hb⟩
  · apply via_target n v (i+1+h) i hv hv'
    rw [iterate_add_apply shortcutStep (i+1) h n,hh]
    exact hi
  · apply via_target n m (b+2+h) (b+2+j) hm hm'
    rw [iterate_add_apply shortcutStep (b+2) j m,hit,iterate_add_apply shortcutStep (b+2) h n,hh]
    exact fork_run x b hb

private theorem step_calc {x y : ℕ}
    (he : (x%2=0 ∧ x=2*y) ∨ (x%2=1 ∧ 3*x+1=2*y)) : shortcutStep x=y := by
  have h := two_mul_step x
  split at h <;> rename_i hx <;> rw [Nat.even_iff] at hx <;> omega

private theorem chain {a b c j : ℕ} (h : shortcutStep^[j] a = b)
    (e : shortcutStep b = c) : shortcutStep^[j+1] a = c := by
  rw [iterate_succ_apply',h,e]

private theorem start_phase (t : ℕ) : shortcutStep^[15] (59135+65536*t) = 106565+118098*t := by
  have p0 : shortcutStep^[0] (59135+65536*t) = (59135+65536*t) := rfl
  have p1 := chain (c := 88703+98304*t) p0 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p0
  have p2 := chain (c := 133055+147456*t) p1 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p1
  have p3 := chain (c := 199583+221184*t) p2 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p2
  have p4 := chain (c := 299375+331776*t) p3 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p3
  have p5 := chain (c := 449063+497664*t) p4 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p4
  have p6 := chain (c := 673595+746496*t) p5 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p5
  have p7 := chain (c := 1010393+1119744*t) p6 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p6
  have p8 := chain (c := 1515590+1679616*t) p7 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p7
  have p9 := chain (c := 757795+839808*t) p8 (step_calc (Or.inl ⟨by omega,by omega⟩))
  clear p8
  have p10 := chain (c := 1136693+1259712*t) p9 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p9
  have p11 := chain (c := 1705040+1889568*t) p10 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p10
  have p12 := chain (c := 852520+944784*t) p11 (step_calc (Or.inl ⟨by omega,by omega⟩))
  clear p11
  have p13 := chain (c := 426260+472392*t) p12 (step_calc (Or.inl ⟨by omega,by omega⟩))
  clear p12
  have p14 := chain (c := 213130+236196*t) p13 (step_calc (Or.inl ⟨by omega,by omega⟩))
  clear p13
  have p15 := chain (c := 106565+118098*t) p14 (step_calc (Or.inl ⟨by omega,by omega⟩))
  clear p14
  exact p15

private theorem fork_phase (t : ℕ) : shortcutStep^[13] (14783+16384*t) = 319697+354294*t := by
  have p0 : shortcutStep^[0] (14783+16384*t) = (14783+16384*t) := rfl
  have p1 := chain (c := 22175+24576*t) p0 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p0
  have p2 := chain (c := 33263+36864*t) p1 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p1
  have p3 := chain (c := 49895+55296*t) p2 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p2
  have p4 := chain (c := 74843+82944*t) p3 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p3
  have p5 := chain (c := 112265+124416*t) p4 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p4
  have p6 := chain (c := 168398+186624*t) p5 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p5
  have p7 := chain (c := 84199+93312*t) p6 (step_calc (Or.inl ⟨by omega,by omega⟩))
  clear p6
  have p8 := chain (c := 126299+139968*t) p7 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p7
  have p9 := chain (c := 189449+209952*t) p8 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p8
  have p10 := chain (c := 284174+314928*t) p9 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p9
  have p11 := chain (c := 142087+157464*t) p10 (step_calc (Or.inl ⟨by omega,by omega⟩))
  clear p10
  have p12 := chain (c := 213131+236196*t) p11 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p11
  have p13 := chain (c := 319697+354294*t) p12 (step_calc (Or.inr ⟨by omega,by omega⟩))
  clear p12
  exact p13

theorem progression (t : ℕ) : MeetsSmaller (59135+65536*t) := by
  apply either_visitor _ 15 (106565+118098*t) (53282+59049*t) (14783+16384*t) 13
    (start_phase t) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [fork_phase]
  omega

#print axioms progression
#print axioms fork_merger
end CollatzConjecture.InverseForkAtPhase
