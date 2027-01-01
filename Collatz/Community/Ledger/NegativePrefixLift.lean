import Collatz.Community.Ledger.NegativePrefix
import Collatz.Community.Ledger.FirstForkClock

/- Use the negative inverse tree constructively. A run can be extended
   without a precomputed path, then ended with a prescribed residue. -/
namespace CollatzConjecture.NegativePrefix
open Function ProtectedRunReturnAlgebra
set_option autoImplicit false
set_option maxHeartbeats 900000

private theorem ready {w e u} (p : Path w e u) (hu : 1 < u) (hm : u%3≠0) :
    ∃ z f v, Path z f v ∧ e ≤ f ∧ f ≤ e+1 ∧ z.length+e=w.length+f ∧
      1 < v ∧ v%3=1 := by
  by_cases h : u%3=1
  · exact ⟨w,e,u,p,le_rfl,by omega,rfl,hu,h⟩
  exact ⟨true::w,e+1,2*u,.dbl p rfl,by omega,by omega,by simp; omega,by omega,by omega⟩

/-- After at most three doubles we can add an odd inverse while preserving
    the option to take arbitrarily many more odd inverses. -/
private theorem advance {w e u} (p : Path w e u) (hu : 1 < u) (hm : u%3≠0) :
    ∃ z f v, Path z f v ∧ e ≤ f ∧ f ≤ e+3 ∧ z.length+e=w.length+f+1 ∧
      1 < v ∧ v%3≠0 := by
  obtain ⟨z,f,v,hp,hf,he,hl,hv,h3⟩ := ready p hu hm
  let a := (2*v+1)/3
  have ha : 3*a=2*v+1 := by unfold a; omega
  by_cases h : a%3=0
  · have hp2 : Path (true::true::z) (f+2) (4*v) :=
      .dbl (.dbl hp rfl) (by omega)
    exact ⟨_,_,4*a-1,.odd hp2 (by omega) (by omega),by omega,by omega,
      by simp; omega,by omega,by omega⟩
  exact ⟨_,_,a,.odd hp hv ha,by omega,by omega,by simp; omega,by omega,h⟩

private theorem extend (h : ℕ) :
    ∃ w e u, Path w e u ∧ 0 < e ∧ e ≤ 3*h+1 ∧ w.length=h+e ∧ 1 < u ∧ u%3≠0 := by
  induction h with
  | zero => exact ⟨[true],1,2,.dbl .root rfl,by decide,by decide,rfl,by decide,by decide⟩
  | succ h ih =>
    obtain ⟨w,e,u,p,he,hb,hw,hu,hm⟩ := ih
    obtain ⟨z,f,v,hp,hf,hg,hl,hv,h3⟩ := advance p hu hm
    exact ⟨z,f,v,hp,by omega,by omega,by omega,hv,h3⟩

/-- Two extra doubles change an odd inverse a to 4a-1. This moves its
    residue down one modulo three and preserves the parity of e. -/
theorem choose_path {h : ℕ} (hh : 0 < h) :
    ∃ w e u, Path w e u ∧ 0 < e ∧ e ≤ 3*h+3 ∧ w.length=h+e ∧
      u ≡ 2^e+1 [MOD 3] := by
  obtain ⟨w,e,u,p,he,hb,hw,hu,hm⟩ := extend (h-1)
  obtain ⟨z,f,v,hp,hf,hg,hl,hv,h3⟩ := ready p hu hm
  let a := (2*v+1)/3
  have ha : 3*a=2*v+1 := by unfold a; omega
  by_cases h1 : a%3=(2^f+1)%3
  · exact ⟨_,_,a,.odd hp hv ha,by omega,by omega,by simp; omega,h1⟩
  have hp2 : Path (true::true::z) (f+2) (4*v) := .dbl (.dbl hp rfl) (by omega)
  by_cases h2 : (4*a-1)%3=(2^f+1)%3
  · refine ⟨_,_,4*a-1,.odd hp2 (by omega) (by omega),by omega,by omega,by simp; omega,?_⟩
    unfold Nat.ModEq
    rw [pow_add]; norm_num; omega
  have hp4 : Path (true::true::true::true::z) (f+4) (16*v) := .dbl (.dbl hp2 rfl) (by omega)
  refine ⟨_,_,16*a-5,.odd hp4 (by omega) (by omega),by omega,by omega,by simp; omega,?_⟩
  unfold Nat.ModEq
  have ex : (4*a-1)%3=(a%3+2)%3 := by
    rw [Nat.mod_add_mod]
    omega
  rw [ex] at h2
  rw [pow_add, show (2:ℕ)^4=16 by decide]
  have hx : (16*a-5)%3=(a%3+1)%3 := by
    rw [Nat.mod_add_mod]
    omega
  have hy : (2^f*16+1)%3=(2^f+1)%3 := by omega
  rw [hx,hy]
  have tri (i j : ℕ) (hi : i<3) (hj : j<3)
      (hne : i ≠ j) (hne' : (i+2)%3 ≠ j) : (i+1)%3=j := by
    by_cases h : i=0
    · subst i; norm_num at hne' ⊢; omega
    by_cases ht : i=1
    · subst i; norm_num at hne' ⊢; omega
    have hi2 : i=2 := by omega
    subst i
    norm_num at hne' ⊢
    omega
  exact tri _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) h1 h2

/-- Transfer to a positive trajectory. The positive endpoint is entered
    from its double. This explicitly retains the final edge. -/
theorem lift_positive {w e u} (p : Path w e u) {h v z : ℕ} (hv : 0 < v)
    (hw : w.length=h+e) (he : 0 < e) (hz : z+u=2^w.length*v) :
    shortcutStep^[w.length-1] z=2*(3^h*v-1) := by
  induction p generalizing h v z with
  | root => omega
  | @dbl w e u y p hy ih =>
    rw [List.length_cons,pow_succ,mul_right_comm] at hz
    rw [List.length_cons] at hw ⊢
    have ho : Even z := by rw [Nat.even_iff]; omega
    have ht : 2*shortcutStep z=z := by rw [two_mul_step,ite_eq_left ho]
    have hb : shortcutStep z+u=2^w.length*v := by omega
    by_cases hw0 : w=[]
    · subst w
      cases p
      simp at hw hz
      subst h
      simp
      omega
    have hw1 : 0 < w.length := List.length_pos_iff.mpr hw0
    have he1 : 0 < e := by
      by_contra! hg
      have ha := (bounds p).2
      rw [show e=0 by omega,pow_zero] at ha
      have hu := (bounds p).1
      exact hw0 (unique p Path.root (by omega))
    rw [Nat.add_sub_cancel,show w.length=(w.length-1)+1 by omega,iterate_succ_apply]
    exact ih hv (by omega) he1 hb
  | @odd w e u y p hu hy ih =>
    rw [List.length_cons,pow_succ,mul_right_comm] at hz
    rw [List.length_cons] at hw ⊢
    have ho : ¬Even z := by rw [Nat.even_iff]; omega
    have ht : 2*shortcutStep z=3*z+1 := by rw [two_mul_step,ite_eq_right ho]
    have hb : shortcutStep z+u=2^w.length*(3*v) := by rw [mul_left_comm]; omega
    have hle : e ≤ w.length := by
      have aux {w e u} (q : Path w e u) : e ≤ w.length := by
        induction q with
        | root => simp
        | dbl _ _ h => simp [h]
        | odd _ _ _ h => simp; omega
      exact aux p
    have ht' := ih (h:=h-1) (by positivity : 0 < 3*v) (by omega) he hb
    rw [Nat.add_sub_cancel,show w.length=(w.length-1)+1 by omega,iterate_succ_apply,ht']
    rw [← mul_assoc,←pow_succ,show h-1+1=h by omega]

#print axioms choose_path
#print axioms lift_positive
end CollatzConjecture.NegativePrefix
