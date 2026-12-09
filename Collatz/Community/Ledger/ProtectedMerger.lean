import Collatz.Ledger.ProtectedShortcutClocks

namespace CollatzConjecture.ProtectedMerger
open Function

private theorem rise {k n t : ℕ} (h : n+1=2^k*t) :
    shortcutStep^[k] n + 1 = 3^k*t := by
  have hh := shortcutIterate_add_one_of_allOdd (allOddShortcutPrefix_of_dvd_add_one (show 2^k ∣ n+1 from ⟨t,h⟩))
  rw [h, show 3^k*(2^k*t)=2^k*(3^k*t) by ring] at hh
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hh

theorem half_visitor {k t n z : ℕ} (hn : n+1=2^(k+1)*t)
    (hz : z+1=2^k*t) (ht : 3^k*t%4=3) :
    shortcutStep^[k+3] n = shortcutStep^[k+2] z := by
  have hx := rise hn
  have hy := rise hz
  rw [pow_succ] at hx
  let a := shortcutStep^[k+1] n
  let b := shortcutStep^[k] z
  have ha : a+1=3*(3^k*t) := by dsimp only [a]; rw [hx]; ring
  have hb : b+1=3^k*t := hy
  have he : Even a := Nat.even_iff.mpr (by omega)
  have hf : Even b := Nat.even_iff.mpr (by omega)
  have hg : Even (a/2) := Nat.even_iff.mpr (by omega)
  have hh : ¬ Even (b/2) := by rw [Nat.even_iff]; omega
  have lastTwo (h x : ℕ) : shortcutStep^[h+2] x = shortcutStep (shortcutStep (shortcutStep^[h] x)) := by
    rw [iterate_succ_apply' shortcutStep (h+1), iterate_succ_apply' shortcutStep h]
  rw [lastTwo (k+1) n, lastTwo k z]
  change shortcutStep (shortcutStep a) = shortcutStep (shortcutStep b)
  simp only [shortcutStep, ite_eq_left he, ite_eq_left hf, ite_eq_left hg, ite_eq_right hh]
  omega

/-- Arbitrarily protected residual starts with an actual smaller visitor just
two clocks past their obstruction, and size bounded exponentially in F. -/
theorem protected_family (L : ℕ) (hL : 12≤L) :
    let F := 2*L+1
    ∃ n z : ℕ, 3^F ≤ n ∧ n < 4*6^F ∧ 0<z ∧ z<n ∧
      MixedShortcutCandidate n ∧ ShortcutClockProtected F F n ∧
      shortcutStep^[F+2] n = shortcutStep^[F+1] z ∧ MeetsSmaller n := by
  let k := 2*L
  let F := k+1
  change ∃ n z : ℕ, 3^F ≤ n ∧ n < 4*6^F ∧ 0<z ∧ z<n ∧ _ ∧ _ ∧ _ ∧ _
  let A := 2^F
  let D := 2^(F+2)
  have hD : D=4*A := by dsimp [D,A]; ring
  have hA : 1≤A := by exact Nat.one_le_pow _ _ (by decide)
  have hc := ((by decide : Nat.Coprime 2 3).pow_left (F+2)).pow_right F
  let q := Nat.chineseRemainder hc (3*A-1) 0
  let n : ℕ := q
  have hmod : n % D = 3*A-1 := by
    exact (show n % D = (3*A-1) % D from q.property.1).trans (Nat.mod_eq_of_lt (by omega))
  have hthree : 3^F ∣ n := Nat.modEq_zero_iff_dvd.mp q.property.2
  have hsize : n < D*3^F := Nat.chineseRemainder_lt_mul hc _ _ (by positivity) (by positivity)
  let t := 4*(n/D)+3
  have hnt : n+1=A*t := by
    have hh := Nat.mod_add_div n D
    rw [hmod,hD] at hh
    dsimp [t]
    rw [hD]
    nlinarith [Nat.sub_add_cancel (by omega : 1≤3*A)]
  have hkd : 2^F ∣ n+1 := ⟨t,hnt⟩
  have nf : 0<n := by
    have ht3 : 3≤t := by dsimp [t]; omega
    nlinarith
  have hnf := Nat.le_of_dvd nf hthree
  have hflen : 12≤F := by dsimp [F,k]; omega
  have hmix := mixedShortcutCandidate_of_dvd ((pow_dvd_pow 2 hflen).trans hkd)
    ((pow_dvd_pow 3 (by omega : 7≤F)).trans hthree)
  have h3 : 3^k%4=1 := by
    dsimp [k]
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have ht : 3^k*t%4=3 := by rw [Nat.mul_mod,h3]; simp [t,Nat.add_mod]
  let z := 2^k*t-1
  have hprod : 0<2^k*t := by
    have ht0 : 0<t := by dsimp [t]; omega
    positivity
  have hz : z+1=2^k*t := Nat.sub_add_cancel hprod
  have hnt' : n+1=2*(2^k*t) := by rw [hnt]; dsimp [A,F]; ring
  have hzpos : 0<z := by
    have hp : 1≤2^k := Nat.one_le_pow _ _ (by decide)
    have htp : 3≤t := by dsimp [t]; omega
    nlinarith
  have hzn : z<n := by omega
  have hmeet := half_visitor (k:=k) (t:=t) (n:=n) (z:=z) hnt hz ht
  obtain ⟨i,hi⟩ := exists_collatzIterate_eq_shortcutIterate (F+2) n
  obtain ⟨j,hj⟩ := exists_collatzIterate_eq_shortcutIterate (F+1) z
  have hbound : D*3^F=4*6^F := by rw [hD]; dsimp [A]; rw [mul_assoc,←mul_pow]; norm_num
  exact ⟨n,z,hnf,hsize.trans_eq hbound,hzpos,hzn,hmix,shortcutClockProtected_of_dvd nf hkd hthree,
    hmeet, ⟨z,i,j,hzpos,hzn,hi.trans (hmeet.trans hj.symm)⟩⟩

end CollatzConjecture.ProtectedMerger
