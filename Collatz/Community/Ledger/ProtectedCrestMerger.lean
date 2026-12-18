import Collatz.Ledger.ProtectedShortcutClocks

/-!
# Protected mixed candidates with a smaller visitor before their first drop

For a prescribed visitor depth D ≥ 3, take k = 2·3^(D-1) and let F be
the first height for which 2^(F+k) ≤ 3^F. Choose the cofactor w by CRT,
so that n = 2^F*w-1 retains its ternary protection and the all-odd
prefix is followed by at least F halvings. At clock F+k the target
has not yet dropped below n. Its value plus one is divisible by 3^D;
the all-odd inverse visitor is smaller than n and reaches it in D
steps. The next target step is the first strict forward drop.
-/

namespace CollatzConjecture.ProtectedCrestMerger
open Function

private theorem odd_arrival (f n u : ℕ) (shape : n+1 = 2^f*u) :
    shortcutStep^[f] n + 1 = 3^f*u := by
  have h := shortcutIterate_add_one_of_allOdd
    (allOddShortcutPrefix_of_dvd_add_one (show 2^f ∣ n+1 from ⟨u, shape⟩))
  rw [shape] at h
  apply Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos f)
  calc
    _ = 3^f*(2^f*u) := h
    _ = _ := by ring

private theorem halve_exact (j q : ℕ) : shortcutStep^[j] (2^j*q) = q := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show (2 : ℕ)^(j+1)*q = 2*(2^j*q) by rw [pow_succ]; ring, iterate_succ_apply]
    have step (m : ℕ) : shortcutStep (2*m) = m := by
      have even : Even (2*m) := ⟨m, by omega⟩
      rw [shortcutStep, ite_eq_left even]
      omega
    rw [step]
    exact ih

private theorem odd_release_unit (d : ℕ) :
    ∃ a : ℕ, 2^(2*3^d) = 1 + 3^(d+1)*a := by
  induction d with
  | zero => exact ⟨1, by decide⟩
  | succ d ih =>
    obtain ⟨a, ha⟩ := ih
    refine ⟨a + 3^(d+1)*a^2 + 3^d*3^(d+1)*a^3, ?_⟩
    rw [show 2*3^(d+1) = (2*3^d)*3 by rw [pow_succ]; ring, pow_mul, ha]
    rw [show 3^(d+2) = 3^(d+1)*3 by exact pow_succ _ _]
    rw [show (3 : ℕ)^(d+1) = 3^d*3 by exact pow_succ _ _]
    ring

private theorem clock_height (k : ℕ) (hk : 0 < k) :
    ∃ f : ℕ, k < f ∧ 2^(f+k) ≤ 3^f ∧ 3^f < 2^(f+k+1) := by
  have he : ∃ f : ℕ, 2^(f+k) ≤ 3^f := by
    refine ⟨2*k, ?_⟩
    rw [show 2*k+k=3*k by omega, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  let f := Nat.find he
  have good : 2^(f+k) ≤ 3^f := Nat.find_spec he
  have hf : 0 < f := by
    by_contra! hz
    have hzero : f = 0 := by omega
    rw [hzero, Nat.zero_add, pow_zero] at good
    have big : 2 ≤ (2 : ℕ)^k := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ k by omega)
    omega
  have hlt : k < f := by
    by_contra! hkf
    have hp : (2 : ℕ)^(f+f) ≤ 2^(f+k) := Nat.pow_le_pow_right (by decide) (by omega)
    have ht : (3 : ℕ)^f < 4^f := Nat.pow_lt_pow_left (by decide) (by omega)
    rw [show (2 : ℕ)^(f+f)=4^f by rw [← two_mul, pow_mul]; rfl] at hp
    exact (not_lt_of_ge (hp.trans good)) ht
  let j := f-1
  have fj : f = j+1 := by dsimp [j]; omega
  have hj : j < Nat.find he := by change j < f; omega
  have before : (3 : ℕ)^j < 2^(j+k) := Nat.lt_of_not_ge (Nat.find_min he hj)
  refine ⟨f,hlt,good,?_⟩
  calc
    3^f = 3^j*3 := by rw [fj, pow_succ]
    _ < 2^(j+k)*3 := Nat.mul_lt_mul_of_pos_right before (by decide)
    _ ≤ 2^(j+k)*4 := Nat.mul_le_mul_left _ (by decide)
    _ = 2^(f+k+1) := by rw [show f+k+1=(j+k)+2 by omega, pow_add (2 : ℕ) (j+k) 2]; rfl

private theorem dvd_pred_of_unit {x m : ℕ} (hm : 1 < m) (h : x ≡ 1 [MOD m]) :
    m ∣ x-1 := by
  have hr : x % m = 1 := (show x % m = 1 % m from h).trans (Nat.mod_eq_of_lt hm)
  have eq := Nat.mod_add_div x m
  rw [hr] at eq
  exact ⟨x/m, by omega⟩

private theorem cofactor_progression (f J : ℕ) (hf : 0 < f) (hJ : 0 < J) :
    ∃ w0 < 2^f*3^J, ∀ t : ℕ,
      let w := w0 + (2^f*3^J)*(t+1)
      2^f ≤ w ∧ 3^J ∣ 2^f*w-1 ∧ 2^f ∣ 3^f*w-1 := by
  have two : 1 < (2 : ℕ)^f := by
    have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ f by omega)
    exact lt_of_lt_of_le (by decide : 1 < 2) h
  have three : 1 < (3 : ℕ)^J := by
    have h : 3 ≤ (3 : ℕ)^J := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 1 ≤ J by omega)
    omega
  obtain ⟨r, _, rlt, hplus, q, rq⟩ := exists_dyadic_ternary_class f f hf
  rw [rq] at rlt
  have qlt : q < 2^f := Nat.lt_of_mul_lt_mul_left
    (show 3^f*q < 3^f*2^f from by simpa only [Nat.mul_comm (3^f) (2^f)] using rlt)
  let a := 2^f-q
  have cancel : a+q = 2^f := Nat.sub_add_cancel qlt.le
  have identity : 3^f*a+(r+1) = 1+2^f*3^f := by
    rw [rq, ← add_assoc, ← Nat.mul_add, cancel]
    ring
  have ma : 3^f*a ≡ 1 [MOD 2^f] := by
    have hzero : (r+1) ≡ 0 [MOD 2^f] := Nat.modEq_zero_iff_dvd.mpr hplus
    have amend := hzero.add_left (3^f*a)
    have excess : (2^f*3^f) ≡ 0 [MOD 2^f] := Nat.modEq_zero_iff_dvd.mpr ⟨_, rfl⟩
    have hright := excess.add_left (1 : ℕ)
    rw [identity, add_zero] at amend
    simpa only [add_zero] using amend.symm.trans hright
  obtain ⟨s, _, _, ⟨b, sb⟩, hsd⟩ := exists_dyadic_ternary_class f J hf
  have mb : 2^f*b ≡ 1 [MOD 3^J] := by
    have hs := (Nat.modEq_zero_iff_dvd.mpr hsd).add_right 1
    simpa only [sb, zero_add] using hs
  have hc : Nat.Coprime ((2 : ℕ)^f) ((3 : ℕ)^J) :=
    ((by decide : Nat.Coprime 2 3).pow_left f).pow_right J
  let w0 := Nat.chineseRemainder hc a b
  refine ⟨w0, Nat.chineseRemainder_lt_mul hc _ _ (by positivity) (by positivity), ?_⟩
  intro t
  let e := (2^f*3^J)*(t+1)
  have ed2 : 2^f ∣ e := ⟨3^J*(t+1), by dsimp [e]; ring⟩
  have ed3 : 3^J ∣ e := ⟨2^f*(t+1), by dsimp [e]; ring⟩
  have h2 : ((w0 : ℕ)+e) ≡ a [MOD 2^f] := by
    simpa only [add_zero] using w0.property.1.add (Nat.modEq_zero_iff_dvd.mpr ed2)
  have h3 : ((w0 : ℕ)+e) ≡ b [MOD 3^J] := by
    simpa only [add_zero] using w0.property.2.add (Nat.modEq_zero_iff_dvd.mpr ed3)
  have hw : 2^f ≤ (w0 : ℕ)+e := by
    have epos : 0 < 3^J*(t+1) := by positivity
    have he : 2^f ≤ e := by
      rw [show e=2^f*(3^J*(t+1)) by dsimp [e]; ring]
      simpa using Nat.mul_le_mul_left (2^f) (show 1 ≤ 3^J*(t+1) by omega)
    exact he.trans (Nat.le_add_left _ _)
  exact ⟨hw, dvd_pred_of_unit three ((h3.mul_left _).trans mb),
    dvd_pred_of_unit two ((h2.mul_left _).trans ma)⟩

private theorem visits_before_drop {f k D w a : ℕ} (hk : k < f) (hD : 2 ≤ D)
    (hDf : D ≤ f) (hw : 2^f ≤ w) (hlow : 2^(f+k) ≤ 3^f) (hhigh : 3^f < 2^(f+k+1))
    (hunit : 2^k = 1 + 3^D*a) (hdy : 2^f ∣ 3^f*w-1) :
    let n := 2^f*w-1
    (∀ i ≤ f+k, n ≤ shortcutStep^[i] n) ∧
    (0 < shortcutStep^[f+k+1] n ∧ shortcutStep^[f+k+1] n < n) ∧
    ∃ z : ℕ, 0 < z ∧ z < n ∧ shortcutStep^[D] z = shortcutStep^[f+k] n ∧ MeetsSmaller n := by
  let n := 2^f*w-1
  let y := 3^f*w-1
  have wp : 0 < w := (Nat.two_pow_pos f).trans_le hw
  have hn : n+1 = 2^f*w := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos f) wp)
  have hy : y+1 = 3^f*w := Nat.sub_add_cancel (Nat.mul_pos (by positivity) wp)
  have oa : shortcutStep^[f] n = y := by have h := odd_arrival f n w hn; omega
  obtain ⟨u, hu⟩ := ((pow_dvd_pow 2 (show k+1 ≤ f by omega)).trans hdy)
  change y = 2^(k+1)*u at hu
  let q := 2*u
  have yq : y = 2^k*q := by rw [hu, pow_succ]; ring
  have arr (j : ℕ) (hj : j ≤ k+1) :
      shortcutStep^[f+j] n = 2^(k+1-j)*u := by
    rw [Nat.add_comm, iterate_add_apply, oa, hu]
    have fact : (2 : ℕ)^(k+1) = 2^j*2^(k+1-j) := by rw [← pow_add, Nat.add_sub_of_le hj]
    rw [fact, Nat.mul_assoc, halve_exact]
  have atq : shortcutStep^[f+k] n = q := by rw [arr k (by omega), show k+1-k=1 by omega]; rfl
  have atnext : shortcutStep^[f+k+1] n = u := by
    simpa only [← Nat.add_assoc, Nat.sub_self, pow_zero, one_mul] using arr (k+1) le_rfl
  have lowQ : n ≤ q := by
    have h := Nat.mul_le_mul_right w hlow
    rw [pow_add, show 2^f*2^k*w = 2^k*(2^f*w) by ring, ← hn, ← hy, yq, Nat.mul_add] at h
    have one : 1 ≤ (2 : ℕ)^k := Nat.two_pow_pos k
    exact Nat.le_of_mul_le_mul_left (by omega : 2^k*n ≤ 2^k*q) (Nat.two_pow_pos k)
  have upQ : q+1 ≤ 2*(n+1) := by
    have h := Nat.mul_lt_mul_of_pos_right hhigh wp
    rw [show f+k+1 = f+(k+1) by omega, pow_add, pow_succ,
      show 2^f*(2^k*2)*w=2^k*(2*(2^f*w)) by ring, ← hn, ← hy, yq] at h
    have : q < 2*(n+1) := Nat.lt_of_mul_lt_mul_left (by omega : 2^k*q < 2^k*(2*(n+1)))
    omega
  have upU : u < n := by
    have hs : 3^f+1 ≤ 2^(f+k+1) := Nat.succ_le_of_lt hhigh
    have right : (2 : ℕ)^(f+k+1)*w = 2^(k+1)*(n+1) := by
      rw [show f+k+1=f+(k+1) by omega, pow_add (2 : ℕ) f (k+1), hn]
      ring
    have h := Nat.mul_le_mul_right w hs
    rw [Nat.add_mul, Nat.one_mul, ← hy, hu, right, Nat.mul_add] at h
    have wbig := (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show k+1 ≤ f by omega)).trans hw
    exact Nat.lt_of_mul_lt_mul_left (by omega : 2^(k+1)*u < 2^(k+1)*n)
  have upos : 0 < u := by
    have big : 3 ≤ (3 : ℕ)^f := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 1 ≤ f by omega)
    have small := Nat.le_mul_of_pos_right (3^f) wp
    by_contra! bad
    have z : u = 0 := by omega
    rw [z, mul_zero] at hu
    omega
  have qdiv : 3^D ∣ q+1 := by
    have hp : 3^D ∣ 3^f*w := dvd_mul_of_dvd_left (pow_dvd_pow 3 hDf) _
    have heq : 3^f*w = (q+1)+3^D*(a*q) := by rw [← hy, yq, hunit]; ring
    rw [heq] at hp
    have hd : 3^D ∣ 3^D*(a*q) := ⟨_, rfl⟩
    have hsub := Nat.dvd_sub hp hd
    simpa only [Nat.add_sub_cancel] using hsub
  obtain ⟨v, hv⟩ := qdiv
  let z := 2^D*v-1
  have vp : 0 < v := by
    by_contra! bad
    have zz : v=0 := by omega
    rw [zz, mul_zero] at hv
    omega
  have zshape : z+1 = 2^D*v := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos D) vp)
  have zpos : 0 < z := by
    have big : 2 ≤ (2 : ℕ)^D := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ D by omega)
    have := big.trans (Nat.le_mul_of_pos_right (2^D) vp)
    omega
  have ratio : 2^D*2 < (3 : ℕ)^D := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hD
    rw [he, pow_add, pow_add, show (2 : ℕ)^2*2^e*2=8*2^e by norm_num; ring,
      show (3 : ℕ)^2=9 by decide]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 8 < 9) (Nat.two_pow_pos _))
      (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (by decide) _))
  have zlt : z < n := by
    have scale : 3^D*(z+1) = 2^D*(q+1) := by rw [zshape, hv]; ring
    have h : 3^D*(z+1) < 3^D*(n+1) := calc
      _ = 2^D*(q+1) := scale
      _ ≤ 2^D*(2*(n+1)) := Nat.mul_le_mul_left _ upQ
      _ < _ := by rw [← Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right ratio (by omega)
    have := Nat.lt_of_mul_lt_mul_left h
    omega
  have visit : shortcutStep^[D] z = shortcutStep^[f+k] n := by
    rw [atq]
    have h := odd_arrival D z v zshape
    omega
  refine ⟨?_, by rw [atnext]; exact ⟨upos, upU⟩, z, zpos, zlt, visit, ?_⟩
  · intro i hi
    by_cases hif : i ≤ f
    · exact le_shortcutIterate_of_allOdd (allOddShortcutPrefix_of_dvd_add_one
        ((pow_dvd_pow 2 hif).trans (show 2^f ∣ n+1 from ⟨w, hn⟩)))
    · let j := i-f
      have hij : i=f+j := by dsimp [j]; omega
      have hj : j ≤ k := by omega
      rw [hij, arr j (by omega)]
      have two : 2 ≤ (2 : ℕ)^(k+1-j) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ k+1-j by omega)
      exact lowQ.trans (Nat.mul_le_mul_right u two)
  · obtain ⟨i, hi⟩ := exists_collatzIterate_eq_shortcutIterate (f+k) n
    obtain ⟨j, hj⟩ := exists_collatzIterate_eq_shortcutIterate D z
    exact ⟨z,i,j,zpos,zlt,hi.trans (visit.symm.trans hj.symm)⟩

/-- At every visitor depth D ≥ 3 and every protection budget J ≥ 7 there is
a whole progression of actual mixed candidates. Their displayed smaller
visitor meets before the first forward drop. At each target clock i ≤ f,
protection excludes every smaller visitor with at most i+J odd steps. -/
theorem protected_merger_progressions (D J : ℕ) (hD : 3 ≤ D) (hJ : 7 ≤ J) :
    ∃ f k w0 : ℕ, 12 ≤ f ∧ k = 2*3^(D-1) ∧ D ≤ k ∧ k < f ∧
      w0 < 2^f*3^J ∧ ∀ t : ℕ,
        let w := w0 + (2^f*3^J)*(t+1)
        let n := 2^f*w-1
        1 < n ∧ MixedShortcutCandidate n ∧ ShortcutClockProtected f J n ∧
        (∀ i ≤ f+k, n ≤ shortcutStep^[i] n) ∧
        (0 < shortcutStep^[f+k+1] n ∧ shortcutStep^[f+k+1] n < n) ∧
        ∃ z : ℕ, 0 < z ∧ z < n ∧ shortcutStep^[D] z = shortcutStep^[f+k] n ∧ MeetsSmaller n := by
  let k := 2*3^(D-1)
  have kp : 0 < k := by dsimp [k]; positivity
  have hpow (d : ℕ) : d+1 ≤ 3^d := by
    induction d with
    | zero => decide
    | succ d ih => rw [pow_succ]; omega
  have Dk : D ≤ k := by have h := hpow (D-1); dsimp [k]; omega
  have big : 9 ≤ (3 : ℕ)^(D-1) := by
    exact Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (by omega : 2 ≤ D-1)
  obtain ⟨f,hkf,lo,hi⟩ := clock_height k kp
  have hf : 12 ≤ f := by dsimp [k] at hkf; omega
  obtain ⟨w0,hw0,cofac⟩ := cofactor_progression f J (by omega) (by omega)
  obtain ⟨a,ha⟩ := odd_release_unit (D-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ D)] at ha
  refine ⟨f,k,w0,hf,rfl,Dk,hkf,hw0,fun t => ?_⟩
  obtain ⟨hw,h3,h2⟩ := cofac t
  let w := w0 + (2^f*3^J)*(t+1)
  let n := 2^f*w-1
  have wp : 0 < w := (Nat.two_pow_pos f).trans_le hw
  have hn : n+1 = 2^f*w := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos f) wp)
  have hdiv2 : 2^f ∣ n+1 := ⟨w,hn⟩
  have hd3 : 2187 ∣ n := (pow_dvd_pow 3 hJ).trans h3
  have hd2 : 4096 ∣ n+1 := (pow_dvd_pow 2 hf).trans hdiv2
  have bigN : 4096 ≤ n+1 := Nat.le_of_dvd (by omega) hd2
  have n1 : 1 < n := by omega
  refine ⟨n1, mixedShortcutCandidate_of_dvd hd2 hd3,
    shortcutClockProtected_of_dvd (Nat.zero_lt_one.trans n1) hdiv2 h3, ?_⟩
  exact visits_before_drop hkf (by omega) (by omega) hw lo hi ha h2

#print axioms protected_merger_progressions

/-- Both clock budgets can be made arbitrarily large on inputs for which
a smaller-start merger is nevertheless certified. -/
theorem delayed_but_certified (H I : ℕ) :
    ∃ n : ℕ, 1 < n ∧ MixedShortcutCandidate n ∧ MeetsSmaller n ∧
      ∀ i ≤ H, ∀ j ≤ I, ∀ z < n, shortcutStep^[j] z ≠ shortcutStep^[i] n := by
  let D := max H 3
  let J := max I 7
  obtain ⟨f,k,w0,_,_,hDk,hkf,_,all⟩ := protected_merger_progressions D J
    (Nat.le_max_right H 3) (Nat.le_max_right I 7)
  have hH : H ≤ f := (Nat.le_max_left H 3).trans (hDk.trans hkf.le)
  have hI : I ≤ J := Nat.le_max_left I 7
  obtain ⟨hpos,hcand,hprot,_,_,_,_,_,_,hm⟩ := all 0
  refine ⟨_,hpos,hcand,hm,fun i hi j hj z hz => ?_⟩
  exact shortcutClockProtected_ne_of_le hprot (hi.trans hH) (by omega) hz

#print axioms delayed_but_certified

end CollatzConjecture.ProtectedCrestMerger
