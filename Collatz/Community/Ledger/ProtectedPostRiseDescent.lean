import Collatz.Community.Ledger.ProtectedMerger

namespace CollatzConjecture.ProtectedPostRise
open Function

private theorem pairs (r v : ℕ) :
    shortcutStep^[2*r] (1+4^r*v) = 1+3^r*v := by
  induction r generalizing v with
  | zero => simp
  | succ r ih =>
    let x := 4^r*v
    have h1 : shortcutStep (1+4*x)=2+6*x := by
      have ho : ¬Even (1+4*x) := by rw [Nat.even_iff]; omega
      simp only [shortcutStep,ite_eq_right ho]
      omega
    have h2 : shortcutStep (2+6*x)=1+3*x := by
      have he : Even (2+6*x) := Nat.even_iff.mpr (by omega)
      simp only [shortcutStep,ite_eq_left he]
      omega
    rw [show 2*(r+1)=2*r+2 by ring, iterate_add_apply]
    have hinit : 1+4^(r+1)*v=1+4*x := by dsimp [x]; ring
    rw [hinit,show shortcutStep^[2] (1+4*x)=1+3*x by simp only [iterate_succ_apply',iterate_zero_apply,h1,h2]]
    rw [show 1+3*x=1+4^r*(3*v) by dsimp [x];ring, ih];ring

theorem residual_descent {k r t u n : ℕ} (hn : n+1=2^(k+1)*t)
    (hs : 3^k*t=4^(r+1)*u+1) (hu : 0<u) (hr : 2*k≤r) :
    let z := 1+6*3^r*u
    shortcutStep^[2*r+(k+2)] n=z ∧ 0<z ∧ z<n ∧ MeetsSmaller n := by
  let z := 1+6*3^r*u
  have h := shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one (show 2^(k+1) ∣ n+1 from ⟨t,hn⟩))
  rw [hn,show 3^(k+1)*(2^(k+1)*t)=2^(k+1)*(3*(3^k*t)) by ring] at h
  have hy := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^(k+1)) h
  rw [hs,pow_succ 4] at hy
  let a := shortcutStep^[k+1] n
  have haa : a+1=12*(4^r*u)+3 := by
    change shortcutStep^[k+1] n+1 = _
    rw [hy]; ring
  have ha : shortcutStep a=1+4^r*(6*u) := by
    have he : Even a := Nat.even_iff.mpr (by omega)
    rw [shortcutStep,ite_eq_left he,show 4^r*(6*u)=6*(4^r*u) by ring]
    omega
  have hm : shortcutStep^[2*r+(k+2)] n=z := by
    rw [iterate_add_apply,iterate_succ_apply' shortcutStep (k+1)]
    change shortcutStep^[2*r] (shortcutStep a)=z
    rw [ha,pairs];dsimp [z];ring
  have hcmp : 3^(k+r)≤2^k*4^r := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hr
    rw [hd,show k+(2*k+d)=3*k+d by omega,pow_add,pow_add 4,pow_mul,pow_mul]
    have H := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide : 27≤32) k)
      (Nat.pow_le_pow_left (by decide : 3≤4) d)
    calc
      _ ≤ 32^k*4^d := H
      _ = _ := by rw [show (32:ℕ)=2*(4^2) by decide,mul_pow];ring
  have hzpos : 0<z := by dsimp [z]; positivity
  have hsmall : z<n := by
    have h1 : z+1≤8*(3^r*u) := by
      have hp : 0<3^r*u := by positivity
      dsimp [z]; nlinarith only [hp]
    have h2 : 3^k*(z+1) ≤ 8*(2^k*4^r)*u := calc
      _ ≤ 3^k*(8*(3^r*u)) := Nat.mul_le_mul_left _ h1
      _ = 8*3^(k+r)*u := by rw [pow_add];ring
      _ ≤ _ := Nat.mul_le_mul_right u (Nat.mul_le_mul_left 8 hcmp)
    have he : 3^k*(n+1)=8*(2^k*4^r)*u+2^(k+1) := by
      rw [hn,show 3^k*(2^(k+1)*t)=2^(k+1)*(3^k*t) by ring,hs];ring
    have hp : 0<2^(k+1) := by positivity
    by_contra! hbad
    have hh := Nat.mul_le_mul_left (3^k) (Nat.add_le_add_right hbad 1)
    omega
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (2*r+(k+2)) n
  exact ⟨hm,hzpos,hsmall,⟨z,i,0,hzpos,hsmall,hi.trans hm⟩⟩

private theorem inv_coeff {a b : ℕ} (hc : Nat.Coprime a b) :
    ∃ x : ℕ, a*x ≡ 1 [MOD b] := by
  let v := Nat.chineseRemainder hc 0 1
  obtain ⟨x,hx⟩ := Nat.modEq_zero_iff_dvd.mp v.property.1
  exact ⟨x,hx ▸ v.property.2⟩

/-- Protected residual starts occur for every rise length and every sufficiently
long prescribed return toward the trivial cycle. -/
theorem exists_protected_descent (k r : ℕ) (hk : 12≤k) (hr : 2*k≤r) :
    ∃ n z : ℕ, MixedShortcutCandidate n ∧ ShortcutClockProtected (k+1) (k+1) n ∧
      0<z ∧ z<n ∧ shortcutStep^[2*r+(k+2)] n=z ∧ MeetsSmaller n := by
  let A := 2^(k+1)
  let B := 3^(k+1)
  let C := 4^(r+1)
  have hab : Nat.Coprime A B := ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have hbc : Nat.Coprime B C := ((by decide : Nat.Coprime 3 4).pow_left _).pow_right _
  have hsc : Nat.Coprime (3^k) C := ((by decide : Nat.Coprime 3 4).pow_left _).pow_right _
  obtain ⟨x,hx⟩ := inv_coeff hab
  obtain ⟨y,hy⟩ := inv_coeff hsc
  let v := Nat.chineseRemainder hbc x y
  let t := (v:ℕ)+B*C*2
  have htB : t ≡ x [MOD B] := by
    apply Nat.ModEq.trans _ v.property.1
    change ((v:ℕ)+B*C*2)%B=(v:ℕ)%B
    rw [show B*C*2=(C*2)*B by ring,Nat.add_mul_mod_self_right]
  have htC : t ≡ y [MOD C] := by
    apply Nat.ModEq.trans _ v.property.2
    change ((v:ℕ)+B*C*2)%C=(v:ℕ)%C
    rw [show B*C*2=(B*2)*C by ring,Nat.add_mul_mod_self_right]
  have hB : A*t ≡ 1 [MOD B] := (htB.mul_left A).trans hx
  have hC : 3^k*t ≡ 1 [MOD C] := (htC.mul_left _).trans hy
  have hBp : 0<B := by dsimp [B]; positivity
  have hCp : 0<C := by dsimp [C]; positivity
  have hAp : 0<A := by dsimp [A]; positivity
  have htp : 1<t := by dsimp [t]; nlinarith [Nat.mul_pos hBp hCp]
  let n := A*t-1
  have hn : n+1=A*t := Nat.sub_add_cancel (show 0<A*t by positivity)
  have hnb : B ∣ n := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact Nat.ModEq.add_right_cancel' 1 (by simpa only [hn,zero_add] using hB : n+1 ≡ 0+1 [MOD B])
  have hst : 0<3^k*t := by positivity
  have huc : C ∣ 3^k*t-1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact Nat.ModEq.add_right_cancel' 1 (by simpa only [Nat.sub_add_cancel hst,zero_add] using hC :
      (3^k*t-1)+1 ≡ 0+1 [MOD C])
  obtain ⟨u,hu⟩ := huc
  have hs0 : 3^k*t = C*u+1 := by omega
  have hup : 0<u := by
    have hp : 1 ≤ 3^k := Nat.one_le_pow _ _ (by decide)
    by_contra! hz
    have he : u=0 := by omega
    rw [he,mul_zero] at hs0
    nlinarith
  obtain ⟨hm,hzp,hzlt,hd⟩ := residual_descent (k:=k) (r:=r) hn hs0 hup hr
  have hnf : 0<n := by nlinarith
  have hdiv : 2^(k+1) ∣ n+1 := ⟨t,hn⟩
  exact ⟨n,_,mixedShortcutCandidate_of_dvd ((pow_dvd_pow 2 (by omega : 12≤k+1)).trans hdiv)
    ((pow_dvd_pow 3 (by omega : 7≤k+1)).trans hnb),shortcutClockProtected_of_dvd hnf hdiv hnb,
    hzp,hzlt,hm,hd⟩

end CollatzConjecture.ProtectedPostRise
