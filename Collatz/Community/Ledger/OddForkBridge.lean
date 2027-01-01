import Collatz.Community.Ledger.OddForkIncoming

/- A positive inverse segment can accommodate any prescribed finite
   ternary residue. Each inverse odd step needs at most three doublings.
   A further initial odd run pays for that segment and the negative tail. -/
namespace CollatzConjecture.OddForkBridge
open Function NegativePrefix OddForkIncoming OddForkConstruction
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- Invert one odd step, keeping the source prime to three so that
    the construction can continue. Two extra doublings replace v by 4v+1. -/
private theorem inverse_one {y : ℕ} (hy : y%3≠0) :
    ∃ b v : ℕ, b≤3 ∧ v%3≠0 ∧ 3*v+1=2*(2^b*y) := by
  have aux : ∃ d w : ℕ, d≤1 ∧ 3*w+1=2*(2^d*y) := by
    by_cases h : y%3=2
    · exact ⟨0,(2*y-1)/3,by decide,by simp; omega⟩
    · exact ⟨1,(4*y-1)/3,by decide,by norm_num; omega⟩
  obtain ⟨d,w,hd,hw⟩ := aux
  by_cases h : w%3=0
  · refine ⟨d+2,4*w+1,by omega,by omega,?_⟩
    rw [pow_add,mul_right_comm]
    linarith only [hw]
  · exact ⟨d,w,by omega,h,hw⟩

theorem inverse {y : ℕ} (hy : y%3≠0) (K : ℕ) :
    ∃ L w : ℕ, L≤4*K ∧ w%3≠0 ∧ shortcutStep^[L] w=y ∧ shortcutOddCount L w=K := by
  induction K with
  | zero => exact ⟨0,y,le_rfl,hy,rfl,rfl⟩
  | succ K ih =>
    obtain ⟨L,x,hL,hx,ht,hc⟩ := ih
    obtain ⟨b,v,hb,hv,he⟩ := inverse_one hx
    have ho : v%2=1 := by omega
    have hf : shortcutStep v=2^b*x := by rw [shortcutStep_of_mod_two_eq_one ho,he]; omega
    refine ⟨b+L+1,v,by omega,hv,?_,?_⟩
    · rw [iterate_succ_apply,hf,add_comm b,iterate_add_apply,shortcutIterate_two_pow_mul,ht]
    · rw [shortcutOddCount_succ_mod,hf,ho,shortcutOddCount_iterate_add,
        shortcutOddCount_two_pow_mul,shortcutIterate_two_pow_mul,hc,zero_add]

/-- Every lift in this progression admits a smaller source. No assumption
    of a known visitor to the lifted positive point is required. -/
theorem bridge {n c h e u K s L y w A : ℕ} {a : List Bool}
    (hp : Path a e u) (hw : a.length=h+e) (he : 0<e)
    (ho : 2^h ∣ n+1) (hn : n=c+3^K*s) (hy : y+u=2^e*(c+1))
    (ht : shortcutStep^[L] w=y) (hc : shortcutOddCount L w=K)
    (ha : 0<A) (hg : 2^(A+L+e)<3^(A+K))
    (hd : 3^A ∣ w+2^(L+e)*s+1) : Contact n h (A+L+(h+e)) := by
  let W := w+2^(L+e)*s
  obtain ⟨v,hv⟩ := hd
  change W+1=3^A*v at hv
  have hvp : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have hz : shortcutStep^[L] W+u=2^e*(n+1) := by
    unfold W
    rw [pow_add,mul_assoc,shortcutIterate_add_two_pow_mul,ht,hc,add_right_comm,hy,hn]; ring
  have hb : 3^K*(W+1) ≤ 2^(L+e)*(n+1) := by
    have hs := (shortcutIterate_add_one_bounds L W).1
    have ho' : shortcutSlope L W=3^K := by
      unfold W
      rw [pow_add,mul_assoc,shortcutSlope_add_pow,shortcutSlope_eq_three_pow,hc]
    rw [ho'] at hs
    rw [pow_add,mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left _ (by have := (bounds hp).1; omega))
  have hm : 2^A*v<n+1 := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3^(A+K))
    calc
      _ = 2^A*(3^K*(W+1)) := by rw [hv,pow_add]; ring
      _ ≤ 2^A*(2^(L+e)*(n+1)) := Nat.mul_le_mul_left _ hb
      _ = 2^(A+L+e)*(n+1) := by simp only [pow_add]; ring
      _ < (n+1)*3^(A+K) := by
        rw [mul_comm (n+1)]
        exact Nat.mul_lt_mul_of_pos_right hg (by omega)
  have hv2 : 2 ≤ 2^A*v :=
    (Nat.pow_le_pow_right (by decide : 0<2) (show 1≤A by omega)).trans
      (Nat.le_mul_of_pos_right _ hvp)
  have hi : shortcutStep^[A+L+(h+e)-1] (2^A*v-1)=2*shortcutStep^[h] n := by
    rw [show A+L+(h+e)-1=h+e-1+(L+A) by omega,iterate_add_apply,iterate_add_apply,
      shortcutIterate_two_pow_mul_sub_one,← hv,Nat.add_sub_cancel]
    exact extension ho hp hw he hz
  refine ⟨2^A*v-1,by omega,by omega,hi,?_⟩
  conv => lhs; rw [show A+L+(h+e)=(A+L+(h+e)-1)+1 by omega,
    iterate_succ_apply',hi,shortcutStep_two_mul]

/-- At the last inverse odd step avoid a specified residue depending
    on c. For c=2 this keeps the inverse magnitude prime to three and
    permits the induction. -/
private theorem avoid (h c : ℕ) (h0 : h=0 → c=2) :
    ∃ w e u, Path w e u ∧ 0<e ∧ e≤3*h+1 ∧ w.length=h+e ∧
      1<u ∧ u%3≠(2^e*(c+1))%3 := by
  induction h generalizing c with
  | zero =>
    rw [h0 rfl]
    exact ⟨[true],1,2,.dbl .root rfl,by decide,by decide,rfl,by decide,by decide⟩
  | succ h ih =>
    obtain ⟨w,e,u,p,he,hb,hw,hu,hm⟩ := ih 2 (fun _ => rfl)
    have hm' : u%3≠0 := by
      rw [show 2+1=3 by decide,Nat.mul_mod_left] at hm
      exact hm
    have ready : ∃ z f v, Path z f v ∧ e≤f ∧ f≤e+1 ∧ z.length=h+f ∧
        1<v ∧ v%3=1 := by
      by_cases h1 : u%3=1
      · exact ⟨w,e,u,p,le_rfl,by omega,hw,hu,h1⟩
      exact ⟨true::w,e+1,2*u,.dbl p rfl,by omega,by omega,by simp; omega,by omega,by omega⟩
    obtain ⟨z,f,v,hp,hf,hg,hl,hv,h3⟩ := ready
    let a := (2*v+1)/3
    have ha : 3*a=2*v+1 := by unfold a; omega
    by_cases hbad : a%3=(2^f*(c+1))%3
    · have hp2 : Path (true::true::z) (f+2) (4*v) := .dbl (.dbl hp rfl) (by omega)
      refine ⟨_,_,4*a-1,.odd hp2 (by omega) (by omega),by omega,by omega,
        by simp; omega,by omega,?_⟩
      rw [pow_add]
      have ht : 2^f*2^2*(c+1)=4*(2^f*(c+1)) := by ring
      rw [ht]
      omega
    · exact ⟨_,_,a,.odd hp hv ha,by omega,by omega,by simp; omega,by omega,hbad⟩

/-- Select one rule covering a subprogression of any ternary class.
    The two congruences are independent (powers of two versus three).
    The input n is allowed to have any longer odd run. -/
theorem rule (h K c : ℕ) (hh : 0<h) :
    ∃ J A B w : ℕ, J≤10*h+3+9*K ∧ K+A≤6*(h+K)+2 ∧
      ∀ s, 2^h ∣ c+3^K*s+1 → 3^A ∣ w+2^B*s+1 →
        Contact (c+3^K*s) h J := by
  obtain ⟨a,e,u,hp,he,hb,hw,_,hne⟩ := avoid h c (by omega)
  let y := 2^e*(c+1)-u
  have hy : y+u=2^e*(c+1) :=
    Nat.sub_add_cancel ((bounds hp).2.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have hy3 : y%3≠0 := by rw [← hy] at hne; omega
  obtain ⟨L,w,hL,_,ht,hc⟩ := inverse hy3 K
  let A := 2*e+5*K
  have hg : 2^(A+L+e)<3^(A+K) := by
    calc
      _ ≤ 2^(3*e+9*K) := Nat.pow_le_pow_right (by decide) (by unfold A; omega)
      _ < 3^(2*e+6*K) := by
        rw [pow_add,pow_add 3,pow_mul,pow_mul,pow_mul,pow_mul]
        exact Nat.mul_lt_mul_of_lt_of_le
          (Nat.pow_lt_pow_left (by decide : (2:ℕ)^3<3^2) he.ne')
          (Nat.pow_le_pow_left (by decide : (2:ℕ)^9≤3^6) K) (by positivity)
      _ = _ := by rw [show A+K=2*e+6*K by unfold A; omega]
  exact ⟨A+L+(h+e),A,L+e,w,by unfold A; omega,by unfold A; omega,
    fun _ ho hd => bridge hp hw he ho rfl hy ht hc (by unfold A; omega) hg hd⟩

private theorem solve {m a : ℕ} (hm : 0 < m) (h : Nat.Coprime a m) (b : ℕ) :
    ∃ s, m ∣ b+a*s := by
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder h 0 ((m-1)*b)
  obtain ⟨s,hs⟩ := Nat.modEq_zero_iff_dvd.mp hx
  refine ⟨s,?_⟩
  rw [← hs]
  have he : b+x ≡ m*b [MOD m] := by
    have h1 := hy.add_left b
    rwa [show b+(m-1)*b=m*b by
      rw [Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ hm)]] at h1
  exact Nat.modEq_zero_iff_dvd.mp (he.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)))

/-- Inside any prescribed class c modulo 3^K, a full progression with
    the requested initial H odds and arrival depth h. In particular the
    first example is below 2^H * 3^(6*(h+K)+2). -/
theorem progression {h H K c : ℕ} (hh : 0<h) (hH : h≤H) (hc : c<3^K) :
    ∃ n J D : ℕ, K≤D ∧ D≤6*(h+K)+2 ∧ J≤10*h+3+9*K ∧
      n<2^H*3^D ∧ ∀ t : ℕ, let x := n+2^H*3^D*t
        x ≡ c [MOD 3^K] ∧ 2^H ∣ x+1 ∧ Contact x h J ∧ MeetsSmaller x := by
  obtain ⟨J,A,B,w,hJ,hA,hs⟩ := rule h K c hh
  have cp (d a : ℕ) : Nat.Coprime (2^d) (3^a) :=
    ((show Nat.Coprime 2 3 by decide).pow_left _).pow_right _
  obtain ⟨u,hu⟩ := solve (by positivity) (cp H K).symm (c+1)
  obtain ⟨v,hv⟩ := solve (by positivity) (cp B A) (w+1)
  let s := Nat.chineseRemainder (cp H A) u v
  have hlt : s.val<2^H*3^A := Nat.chineseRemainder_lt_mul (cp H A) u v
    (by positivity) (by positivity)
  refine ⟨c+3^K*s.val,J,K+A,by omega,hA,hJ,?_,?_⟩
  · have h1 := Nat.mul_le_mul_left (3^K) (show s.val+1≤2^H*3^A from hlt)
    rw [mul_add,mul_one] at h1
    rw [pow_add,mul_left_comm]
    omega
  intro t x
  let l := s.val+2^H*3^A*t
  have hx : x=c+3^K*l := by unfold x l; rw [pow_add]; ring
  have hl : l ≡ s.val [MOD 2^H*3^A] := Nat.ModEq.symm
    (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _))
  have h2 : l ≡ u [MOD 2^H] := (hl.of_dvd (dvd_mul_right _ _)).trans s.property.1
  have h3 : l ≡ v [MOD 3^A] := (hl.of_dvd (dvd_mul_left _ _)).trans s.property.2
  have hH' : 2^H ∣ c+3^K*l+1 := by
    rw [add_right_comm]
    exact Nat.modEq_zero_iff_dvd.mp (((h2.mul_left _).add_left _).trans
      (Nat.modEq_zero_iff_dvd.mpr hu))
  have hA' : 3^A ∣ w+2^B*l+1 := by
    rw [add_right_comm]
    exact Nat.modEq_zero_iff_dvd.mp (((h3.mul_left _).add_left _).trans
      (Nat.modEq_zero_iff_dvd.mpr hv))
  have hm := hs l ((pow_dvd_pow 2 hH).trans hH') hA'
  rw [hx]
  exact ⟨Nat.ModEq.symm (Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _)),
    hH',hm,hm.smaller⟩

#print axioms bridge
#print axioms rule
#print axioms progression
end CollatzConjecture.OddForkBridge
