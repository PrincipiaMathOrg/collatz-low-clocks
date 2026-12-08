import Collatz.Ledger.ProtectedShortcutClocks

/-! Formalization for existing lean-50d710edcb90.
Mathematics: Hercher Lemma9; kolpakovalexander/c-delort variable-depth
statement and hand proof. Theorem search located the already verified
allOddExit_shortcutMerger. Its short proof is retained privately below to
avoid its unrelated density imports. This replaces the failed rewrite in
the earlier unlanded job518200df. All canonical proof authors retain credit.
GPT-6.1-Sol. -/
namespace CollatzConjecture.VariableDepthVisitorFromSwitch
open Function

private theorem odd_prefix (d a : ℕ) (ha : 0<a) :
    shortcutStep^[d] (2^d*a-1)=3^d*a-1 := by
  have hp : 0<2^d*a := by positivity
  have hb : 2^d*a-1+1=2^d*a := Nat.sub_add_cancel hp
  have hpre : AllOddShortcutPrefix d (2^d*a-1) :=
    allOddShortcutPrefix_of_dvd_add_one (by rw [hb];exact dvd_mul_right _ _)
  have h := shortcutIterate_add_one_of_allOdd hpre
  rw [hb,show 3^d*(2^d*a)=2^d*(3^d*a) by ring] at h
  have he := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^d) h
  omega

/-- Same proof as the existing AllOddExitSwitch theorem, kept private:
only the all-odd prefix identity and exact parity-period transport occur. -/
private theorem exit_switch {j u : ℕ} (hu : 0<u) (hmod : 3^j*u%4=3) :
    shortcutStep^[3+j] (2^(j+1)*u-1)=shortcutStep^[2+j] (2^j*u-1) := by
  let w := 3^j*u
  let q := w/4
  have hw : w=4*q+3 := by change w%4=3 at hmod;dsimp only [q];omega
  have ha : shortcutStep^[j] (2^(j+1)*u-1)=5+2^3*q := by
    rw [pow_succ,Nat.mul_assoc,odd_prefix j (2*u) (by positivity)]
    rw [show 3^j*(2*u)=2*w by dsimp [w];ring]
    norm_num
    omega
  have hb : shortcutStep^[j] (2^j*u-1)=2+2^2*q := by
    rw [odd_prefix j u hu]
    change w-1=_
    norm_num
    omega
  rw [iterate_add_apply,iterate_add_apply,ha,hb,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[3] 5=2 by decide,show shortcutStep^[2] 2=2 by decide,
    show shortcutSlope 3 5=3 by decide,show shortcutSlope 2 2=3 by decide]

/-- The equal-clock neighbour merger follows from the existing switch. -/
theorem neighbour_merger {k u n : ℕ} (hk : 1≤k) (hu : 0<u)
    (hn : n=2^k*u-1) (hmod : 3^k*u%4=1) :
    shortcutStep^[k+2] (n-1)=shortcutStep^[k+2] n := by
  cases k with
  | zero => omega
  | succ j =>
    have hpos : 0<2^(j+1)*u := by positivity
    have ha : 0<2^j*u := by positivity
    have hp : 2^(j+1)*u=2*(2^j*u) := by rw [pow_succ];ring
    have hn2 : n+1=2*(2^j*u) := by omega
    have hstep : shortcutStep (n-1)=2^j*u-1 := by
      have he : Even (n-1) := ⟨2^j*u-1,by omega⟩
      rw [shortcutStep,ite_eq_left he]
      omega
    have hpow : 3^(j+1)*u=3*(3^j*u) := by rw [pow_succ];ring
    rw [hpow] at hmod
    have hm : 3^j*u%4=3 := by omega
    have hswitch := exit_switch (j:=j) (u:=u) hu hm
    rw [←hn] at hswitch
    rw [show j+1+2=3+j by omega]
    calc
      shortcutStep^[3+j] (n-1)=shortcutStep^[2+j] (shortcutStep (n-1)) := by
        rw [show 3+j=(2+j)+1 by omega,iterate_succ_apply]
      _ = shortcutStep^[2+j] (2^j*u-1) := by rw [hstep]
      _ = shortcutStep^[3+j] n := hswitch.symm

theorem variableDepth_visitor {k u d a n : ℕ} (hk : 1≤k) (hu : Odd u)
    (hn : n=2^k*u-1) (hn1 : 1<n) (hmod : 3^k*u%4=1)
    (hda : n=3^d*a) :
    0<2^d*a-1 ∧ 2^d*a-1<n ∧
      shortcutStep^[d] (2^d*a-1)=n-1 ∧
      shortcutStep^[d+k+2] (2^d*a-1)=shortcutStep^[k+2] n := by
  have hu0 : 0<u := by have h:=Nat.odd_iff.mp hu;omega
  have ha : 0<a := by
    by_contra! h
    have ha0 : a=0 := by omega
    subst a
    simp at hda
    omega
  have hpow : 2≤2^d*a := by
    by_cases hd : d=0
    · subst d
      simp only [pow_zero,one_mul] at hda ⊢
      omega
    · have htwo : 2≤(2:ℕ)^d := by
        simpa using Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 1≤d by omega)
      have hm : 2^d≤2^d*a := by simpa using Nat.mul_le_mul_left (2^d) (show 1≤a by omega)
      omega
  have hb : 0<2^d*a-1 := by omega
  have hle : 2^d*a≤3^d*a := by gcongr;norm_num
  have hbn : 2^d*a-1<n := by omega
  have hprefix : shortcutStep^[d] (2^d*a-1)=n-1 := by rw [odd_prefix d a ha,←hda]
  have hneighbour := neighbour_merger hk hu0 hn hmod
  refine ⟨hb,hbn,hprefix,?_⟩
  rw [show d+k+2=(k+2)+d by omega,iterate_add_apply,hprefix]
  exact hneighbour

theorem meetsSmaller_variableDepth {k u d a n : ℕ} (hk : 1≤k) (hu : Odd u)
    (hn : n=2^k*u-1) (hn1 : 1<n) (hmod : 3^k*u%4=1)
    (hda : n=3^d*a) : MeetsSmaller n := by
  obtain ⟨hb,hbn,_,hmeet⟩ := variableDepth_visitor hk hu hn hn1 hmod hda
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (k+2) n
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate (d+k+2) (2^d*a-1)
  exact ⟨2^d*a-1,i,j,hb,hbn,hi.trans (hmeet.symm.trans hj.symm)⟩

/-- The task's actual mixed-residual regression. -/
theorem meetsSmaller_273375 : MeetsSmaller 273375 :=
  meetsSmaller_variableDepth (k:=5) (u:=8543) (d:=7) (a:=125)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem regression_endpoints :
    shortcutStep^[7] 273375=518987 ∧ shortcutStep^[14] 15999=518987 := by decide +kernel

#print axioms neighbour_merger
#print axioms variableDepth_visitor
#print axioms meetsSmaller_variableDepth
#print axioms meetsSmaller_273375
#print axioms regression_endpoints
end CollatzConjecture.VariableDepthVisitorFromSwitch
