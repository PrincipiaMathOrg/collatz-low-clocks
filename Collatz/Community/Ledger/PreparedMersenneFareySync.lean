import Collatz.Community.Ledger.PreparedMersenneCountSync
import Collatz.Community.Ledger.DirectFareyGap

namespace CollatzConjecture.PreparedMersenneFareySync
open Function
open PreparedMersenneClockSync (signedCarry close_powers)
open PreparedMersenneCountSync (count_bounds dyadic_room)
open private count_monotone from Collatz.Community.Ledger.PreparedMersenneCountSync
open private base_le exp_le odd_pow even_scaled
  from Collatz.Community.Ledger.PreparedMersenneClockSync
set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

private theorem scaled_difference (x y g E : ℕ)
    (h1 : g*x≤g*y+E) (h2 : g*y≤g*x+E) :
    g*((x-y)+(y-x))≤E := by
  rcases le_total x y with h|h
  · have he : x+(y-x)=y := by omega
    have hs : g*x+g*(y-x)=g*y := by rw [←Nat.mul_add,he]
    rw [Nat.sub_eq_zero_of_le h,zero_add]
    omega
  · have he : y+(x-y)=x := by omega
    have hs : g*y+g*(x-y)=g*x := by rw [←Nat.mul_add,he]
    rw [Nat.sub_eq_zero_of_le h,add_zero]
    omega

private theorem dyadic_relative (r n : ℕ)
    (hr : r≤15600) (hn : 0<n) :
    (2:ℕ)^r≤32532*((2^r-3^n)+(3^n-2^r)) := by
  by_cases hs : n≤15600
  · exact DirectFareyGap.fixed_bound hn hs
  · have h1 := base_le (by decide : (2:ℕ)≤3) r
    have h2 := exp_le 3 (r+1) n (by decide) (by omega)
    rw [pow_succ] at h2
    omega

private theorem power_relative (r n : ℕ) (hr : r≤15600) (hn : 0<n) :
    (3:ℕ)^n≤32533*((2^r-3^n)+(3^n-2^r)) := by
  have h := dyadic_relative r n hr hn
  omega

/-- Relative separation of the two leading scaled powers, only the
difference of clocks is capped. -/
theorem leading_equal (H J u v E : ℕ)
    (skew : max H J-min H J≤15600)
    (h1 : 2^(max H J-H)*3^u≤2^(max H J-J)*3^v+E)
    (h2 : 2^(max H J-J)*3^v≤2^(max H J-H)*3^u+E)
    (head : 32533*E<(2:ℕ)^(max H J-H)*3^u) :
    (2:ℕ)^(max H J-H)*3^u=2^(max H J-J)*3^v := by
  rcases lt_trichotomy H J with hj|hj|hj
  · simp only [max_eq_right hj.le,min_eq_left hj.le] at skew
    simp only [max_eq_right hj.le,Nat.sub_self,pow_zero,one_mul] at h1 h2 head ⊢
    by_cases huv : v≤u
    · have hp : 2≤(2:ℕ)^(J-H) := exp_le 2 1 _ (by decide) (by omega)
      have hb := exp_le 3 v u (by decide) huv
      have hh : 2*3^v≤(2:ℕ)^(J-H)*3^u :=
        (Nat.mul_le_mul_left 2 hb).trans (Nat.mul_le_mul_right _ hp)
      omega
    · let r := J-H
      let n := v-u
      let g := (3:ℕ)^u
      let D := ((2:ℕ)^r-3^n)+(3^n-2^r)
      have e1 : (2:ℕ)^(J-H)*3^u=g*2^r := by dsimp [g,r];ring
      have e2 : (3:ℕ)^v=g*3^n := by dsimp [g,n];rw [←pow_add,show u+(v-u)=v by omega]
      rw [e1,e2] at h1 h2
      rw [e1] at head
      have hD : g*D≤E := scaled_difference _ _ _ _ h1 h2
      have hg := dyadic_relative r n (by dsimp [r];omega) (by dsimp [n];omega)
      have he : g*2^r≤32532*E := calc
        _ ≤ g*(32532*D) := Nat.mul_le_mul_left _ hg
        _ = 32532*(g*D) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hD
      omega
  · simp only [hj,max_self,Nat.sub_self,pow_zero,one_mul] at h1 h2 head ⊢
    have hE : E<(3:ℕ)^u := by omega
    have hF : E<(3:ℕ)^v := by omega
    simpa only [one_mul] using close_powers u v 1 1 E hE hF
      (by simpa only [one_mul] using h1) (by simpa only [one_mul] using h2)
  · simp only [max_eq_left hj.le,min_eq_right hj.le] at skew
    simp only [max_eq_left hj.le,Nat.sub_self,pow_zero,one_mul] at h1 h2 head ⊢
    by_cases huv : u≤v
    · have hp : 2≤(2:ℕ)^(H-J) := exp_le 2 1 _ (by decide) (by omega)
      have hb := exp_le 3 u v (by decide) huv
      have hh : 2*3^u≤(2:ℕ)^(H-J)*3^v :=
        (Nat.mul_le_mul_left 2 hb).trans (Nat.mul_le_mul_right _ hp)
      omega
    · let r := H-J
      let n := u-v
      let g := (3:ℕ)^v
      let D := ((2:ℕ)^r-3^n)+(3^n-2^r)
      have e1 : (3:ℕ)^u=g*3^n := by dsimp [g,n];rw [←pow_add,show v+(u-v)=u by omega]
      have e2 : (2:ℕ)^(H-J)*3^v=g*2^r := by dsimp [g,r];ring
      rw [e1,e2] at h1 h2
      rw [e1] at head
      have hD : g*D≤E := scaled_difference _ _ _ _ h2 h1
      have hg := power_relative r n (by dsimp [r];omega) (by dsimp [n];omega)
      have he : g*3^n≤32533*E := calc
        _ ≤ g*(32533*D) := Nat.mul_le_mul_left _ hg
        _ = 32533*(g*D) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hD
      omega

/-- Actual prepared contact synchronization with relative gap bound. -/
theorem sync (b h d H J n : ℕ) (hd : 1≤d) (hbd : d≤3^b)
    (hit : shortcutStep^[H] (3^b-d)=shortcutStep^[J] (3^h-1))
    (ho : shortcutOddCount H (3^b-d)≤n) (hs : shortcutOddCount J (3^h-1)≤n)
    (hn : n≤ max H J)
    (skew : max H J-min H J≤15600)
    (head : 32533*((d+1)*(2:ℕ)^(max H J-n)*3^n)<
      2^(max H J-H)*3^(b+shortcutOddCount H (3^b-d))) :
    H=J ∧ b+shortcutOddCount H (3^b-d)=h+shortcutOddCount J (3^h-1) ∧
    signedCarry b d H=signedCarry h 1 J ∧ h≤b+H ∧ b≤h+H := by
  let M := max H J
  let p := (2:ℕ)^(M-H)
  let q := (2:ℕ)^(M-J)
  let z := shortcutStep^[J] (3^h-1)
  let o := shortcutOddCount H (3^b-d)
  let s := shortcutOddCount J (3^h-1)
  let u := b+o
  let v := h+s
  let R := (2:ℕ)^(M-n)*3^n
  let E := (d+1)*R
  have hH : H≤M := le_max_left _ _
  have hJ : J≤M := le_max_right _ _
  have hp : 1≤p := by
    dsimp [p]
    have : 0<(2:ℕ)^(M-H) := by positivity
    omega
  have hq : 1≤q := by
    dsimp [q]
    have : 0<(2:ℕ)^(M-J) := by positivity
    omega
  have hh : 1≤(3:ℕ)^h := by
    have : 0<(3:ℕ)^h := by positivity
    omega
  obtain ⟨ll,lu⟩ := count_bounds b d H M z hbd hH hit
  obtain ⟨rl,ru⟩ := count_bounds h 1 J M z hh hJ rfl
  change 2^M*z≤p*3^u+2^(M-o)*3^o at ll
  change p*3^u≤2^M*z+d*(2^(M-o)*3^o) at lu
  change 2^M*z≤q*3^v+2^(M-s)*3^s at rl
  change q*3^v≤2^M*z+1*(2^(M-s)*3^s) at ru
  have r1 : (2:ℕ)^(M-o)*3^o≤R := count_monotone M o n ho hn
  have r2 : (2:ℕ)^(M-s)*3^s≤R := count_monotone M s n hs hn
  have ll' := ll.trans (Nat.add_le_add_left r1 _)
  have lu' := lu.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d r1) _)
  have rl' := rl.trans (Nat.add_le_add_left r2 _)
  have ru' := ru.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 1 r2) _)
  have h1 : p*3^u≤q*3^v+E := by dsimp only [E];rw [Nat.add_mul,one_mul];omega
  have h2 : q*3^v≤p*3^u+E := by
    have hsmall : R≤d*R := by simpa only [one_mul] using Nat.mul_le_mul_right R hd
    dsimp only [E];rw [Nat.add_mul,one_mul];omega
  have hh' : 32533*E<p*3^u := by
    change 32533*((d+1)*2^(M-n)*3^n)<p*3^u at head
    simpa only [E,R,mul_assoc] using head
  have heq : p*3^u=q*3^v := leading_equal H J u v E skew h1 h2 hh'
  have clocks : H=J := by
    rcases lt_trichotomy H J with hj|hj|hj
    · have pm : M=J := max_eq_right hj.le
      have pe : p*3^u%2=0 := by dsimp only [p];exact even_scaled _ _ (by omega)
      have qe : q=1 := by dsimp only [q];rw [pm,Nat.sub_self,pow_zero]
      rw [heq,qe,one_mul,odd_pow] at pe
      omega
    · exact hj
    · have pm : M=H := max_eq_left hj.le
      have pe : p=1 := by dsimp only [p];rw [pm,Nat.sub_self,pow_zero]
      have qe : q*3^v%2=0 := by dsimp only [q];exact even_scaled _ _ (by omega)
      rw [←heq,pe,one_mul,odd_pow] at qe
      omega
  have pm : M=H := max_eq_left (by omega)
  have p0 : p=1 := by dsimp only [p];rw [pm,Nat.sub_self,pow_zero]
  have q0 : q=1 := by dsimp only [q];rw [pm,clocks,Nat.sub_self,pow_zero]
  simp only [p0,q0,one_mul] at heq
  have counts : b+shortcutOddCount H (3^b-d)=h+shortcutOddCount J (3^h-1) :=
    Nat.pow_right_injective (by decide : 2≤(3:ℕ)) heq
  have hb := shortcutOddCount_le H (3^b-d)
  have hc := shortcutOddCount_le J (3^h-1)
  refine ⟨clocks,counts,?_,by omega,by omega⟩
  unfold signedCarry
  rw [counts,hit,clocks]


/-- No penalty in the difference of clocks within the separation cap;
the first clock, not the larger one, controls the even-count budget. -/
theorem count_head (b d H J o n c : ℕ)
    (hn : n≤ max H J)
    (constant : 32533*(d+1)<(3:ℕ)^c)
    (wedge : 665*(H-n)+1054*(n+c)≤1054*(b+o)) :
    32533*((d+1)*(2:ℕ)^(max H J-n)*3^n)<
      2^(max H J-H)*3^(b+o) := by
  let M := max H J
  let p := (2:ℕ)^(M-H)
  let w := b+o-n-c
  have hh : n+c≤b+o := by omega
  have hw : 665*(H-n)≤1054*w := by dsimp [w];omega
  have hH : H≤M := le_max_left _ _
  have dr := dyadic_room (H-n) w hw
  have h2 : (2:ℕ)^(M-n)≤p*2^(H-n) := by
    dsimp [p]
    rw [←pow_add]
    exact exp_le 2 _ _ (by decide) (by omega)
  have pos : 0<p*2^(H-n)*3^n := by dsimp [p];positivity
  change 32533*((d+1)*2^(M-n)*3^n)<p*3^(b+o)
  calc
    _ = (32533*(d+1))*(2^(M-n)*3^n) := by ring
    _ ≤ (32533*(d+1))*(p*2^(H-n)*3^n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h2)
    _ < (3^c)*(p*2^(H-n)*3^n) := Nat.mul_lt_mul_of_pos_right constant pos
    _ ≤ (3^c)*(p*3^w*3^n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ dr))
    _ = _ := by
      rw [show 3^c*(p*3^w*3^n)=p*(3^c*(3^w*3^n)) by ring,
        ←pow_add,←pow_add,show c+(w+n)=b+o by dsimp [w];omega]

theorem pure_upper (t h H J n : ℕ)
    (ho : shortcutOddCount H (3^(517+42*t)-17)≤n)
    (hs : shortcutOddCount J (3^h-1)≤n) (hn : n≤ max H J)
    (skew : max H J-min H J≤15600)
    (wedge : 665*(H-n)+1054*(n+13)≤
      1054*(517+42*t+shortcutOddCount H (3^(517+42*t)-17)))
    (hit : shortcutStep^[H] (3^(517+42*t)-17)=shortcutStep^[J] (3^h-1)) :
    H=J ∧ 517+42*t+shortcutOddCount H (3^(517+42*t)-17)
      =h+shortcutOddCount J (3^h-1) ∧
    signedCarry (517+42*t) 17 H=signedCarry h 1 J ∧
    h≤517+42*t+H ∧ 517+42*t≤h+H := by
  have hd : 17≤(3:ℕ)^(517+42*t) :=
    (by decide : 17≤(3:ℕ)^3).trans (exp_le 3 3 _ (by decide) (by omega))
  exact sync _ _ _ _ _ _ (by decide) hd hit ho hs hn skew
    (count_head _ _ _ _ _ _ 13 hn (by decide) wedge)

theorem pure_lower (t h H J n : ℕ)
    (ho : shortcutOddCount H (3^(808+66*t)-1)≤n)
    (hs : shortcutOddCount J (3^h-1)≤n) (hn : n≤ max H J)
    (skew : max H J-min H J≤15600)
    (wedge : 665*(H-n)+1054*(n+11)≤
      1054*(808+66*t+shortcutOddCount H (3^(808+66*t)-1)))
    (hit : shortcutStep^[H] (3^(808+66*t)-1)=shortcutStep^[J] (3^h-1)) :
    H=J ∧ 808+66*t+shortcutOddCount H (3^(808+66*t)-1)
      =h+shortcutOddCount J (3^h-1) ∧
    signedCarry (808+66*t) 1 H=signedCarry h 1 J ∧
    h≤808+66*t+H ∧ 808+66*t≤h+H := by
  have hd : 1≤(3:ℕ)^(808+66*t) := by
    have : 0<(3:ℕ)^(808+66*t) := by positivity
    omega
  exact sync _ _ _ _ _ _ (by decide) hd hit ho hs hn skew
    (count_head _ _ _ _ _ _ 11 hn (by decide) wedge)



/-- Count-free synchronization cap, conditional on an actual contact. -/
theorem pure_upper_cap (t h H J : ℕ)
    (skew : max H J-min H J≤15600)
    (cap : max H J≤504+42*t)
    (hit : shortcutStep^[H] (3^(517+42*t)-17)=shortcutStep^[J] (3^h-1)) :
    H=J ∧ 517+42*t+shortcutOddCount H (3^(517+42*t)-17)
      =h+shortcutOddCount J (3^h-1) ∧
    signedCarry (517+42*t) 17 H=signedCarry h 1 J ∧
    h≤517+42*t+H ∧ 517+42*t≤h+H := by
  have hz : H-max H J=0 := Nat.sub_eq_zero_of_le (le_max_left _ _)
  exact pure_upper t h H J (max H J)
    ((shortcutOddCount_le H _).trans (le_max_left _ _))
    ((shortcutOddCount_le J _).trans (le_max_right _ _)) (le_refl _) skew
    (by rw [hz];omega) hit

/-- Count-free synchronization cap, conditional on an actual contact. -/
theorem pure_lower_cap (t h H J : ℕ)
    (skew : max H J-min H J≤15600)
    (cap : max H J≤797+66*t)
    (hit : shortcutStep^[H] (3^(808+66*t)-1)=shortcutStep^[J] (3^h-1)) :
    H=J ∧ 808+66*t+shortcutOddCount H (3^(808+66*t)-1)
      =h+shortcutOddCount J (3^h-1) ∧
    signedCarry (808+66*t) 1 H=signedCarry h 1 J ∧
    h≤808+66*t+H ∧ 808+66*t≤h+H := by
  have hz : H-max H J=0 := Nat.sub_eq_zero_of_le (le_max_left _ _)
  exact pure_lower t h H J (max H J)
    ((shortcutOddCount_le H _).trans (le_max_left _ _))
    ((shortcutOddCount_le J _).trans (le_max_right _ _)) (le_refl _) skew
    (by rw [hz];omega) hit
#print axioms leading_equal
#print axioms sync
#print axioms count_head
#print axioms pure_upper
#print axioms pure_lower
#print axioms pure_upper_cap
#print axioms pure_lower_cap
end CollatzConjecture.PreparedMersenneFareySync
