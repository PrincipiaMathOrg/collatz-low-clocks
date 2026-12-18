import Collatz.Community.Ledger.OddForkIncoming

/- Project every visitor through the even parent of an odd stretch to an
   arbitrary positive representative of the original ternary class.
   The test goes in both directions and preserves the exact clocks. -/
namespace CollatzConjecture.OddForkProjection
open Function NegativePrefix OddForkIncoming
set_option autoImplicit false
set_option maxHeartbeats 1200000

theorem suffix_count {w e u} (p : Path w e u) {n z h : ℕ} (hd : 2^h ∣ n+1)
    (hw : w.length=h+e) (he : 0<e) (hz : z+u=2^e*(n+1)) :
    shortcutOddCount (h+e) z = h := by
  obtain ⟨v,hv⟩ := hd
  have hvp : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at hv)
  have aux {a b : ℕ} (ha : 0<a) (hb : b+u=2^w.length*a) :
      shortcutStep^[h+e] b + 1=3^h*a := by
    have hs := lift_positive p ha hw he hb
    rw [hw] at hs
    have hm : 0<3^h*a := by positivity
    have hi : h+e=(h+e-1)+1 := by omega
    rw [hi,iterate_succ_apply',hs,shortcutStep_two_mul,Nat.sub_add_cancel hm]
  have hz' : z+u=2^w.length*v := by
    rw [hw,add_comm h e,pow_add,mul_assoc,← hv,hz]
  have hf := aux hvp hz'
  have hg := aux (Nat.succ_pos v) (b:=z+2^(h+e)*1) (by
    rw [add_right_comm,hz',hw,Nat.succ_eq_add_one]; ring)
  rw [shortcutIterate_add_two_pow_mul,mul_one,Nat.succ_eq_add_one,mul_add,mul_one] at hg
  exact Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ)) (show 3^shortcutOddCount (h+e) z=3^h by omega)

theorem cost {w e u} (p : Path w e u) {h : ℕ}
    (hw : w.length=h+e) (hh : 0<h) : 3 ≤ u ∧ 2 ≤ e := by
  have aux {w e u} (hp : Path w e u) : e<w.length → 3≤u := by
    induction hp with
    | root => simp
    | dbl p hy ih =>
      simp only [List.length_cons]
      intro hs
      have := ih (by omega)
      omega
    | odd => omega
  have hu := aux p (by omega)
  refine ⟨hu,?_⟩
  by_contra! hl
  have hb := (bounds p).2
  have := Nat.pow_le_pow_right (by decide : 0<2) (show e≤1 by omega)
  omega

/-- A projected positive trajectory ending at the translated cut.
    A fixed representative c need not start with even one odd step. -/
def Test (n c h K J : ℕ) : Prop :=
  ∃ (p a e u : ℕ) (w : List Bool), Path w e u ∧ w.length=h+e ∧ 0<e ∧
    p+(h+e)=J ∧ 0<a ∧ a≤c ∧ shortcutOddCount p a ≤ K ∧
    (∃ v, n=c+3^shortcutOddCount p a*v ∧ a+2^(p+e)*v<n) ∧ shortcutStep^[p] a+u=2^e*(c+1)

/-- Recover a smaller, positive trajectory by subtracting a complete
    number of terminal ternary blocks. -/
theorem project {n c m z p e u K : ℕ} (hn : c<n) (hc : 0<c)
    (hd : 3^K ∣ n-c) (hm : m < n) (hu : 0<u) (hb : u≤2^e)
    (ht : shortcutStep^[p] m=z) (hz : z+u=2^e*(n+1))
    (hk : shortcutOddCount p m ≤ K) :
    ∃ a, 0<a ∧ a≤c ∧ shortcutOddCount p a=shortcutOddCount p m ∧
      (∃ v, n=c+3^shortcutOddCount p a*v ∧ a+2^(p+e)*v=m) ∧ shortcutStep^[p] a+u=2^e*(c+1) := by
  let A := shortcutSlope p m
  obtain ⟨v,hv⟩ : A ∣ n-c := by
    unfold A
    rw [shortcutSlope_eq_three_pow]
    exact (pow_dvd_pow 3 hk).trans hd
  have hn' : n=c+A*v := by omega
  have hlow : 2^e*n ≤ z := by rw [mul_add,mul_one] at hz; omega
  have hra : A*(2^e*v) ≤ shortcutStep^[p] m := by
    rw [ht,mul_left_comm]
    exact (Nat.mul_le_mul_left _ (show A*v≤n by omega)).trans hlow
  have hu' : 2^p*(2^e*v) ≤ m :=
    Nat.le_of_not_gt fun h => (not_lt_of_ge hra)
      ((shortcutIterate_lt_slope_mul_iff p m _).mpr h)
  let a := m-2^p*(2^e*v)
  obtain ⟨hs,hw⟩ := shortcutIterate_sub_pow_block p m (2^e*v) hra
  change shortcutSlope p a=A at hs
  change shortcutStep^[p] a=shortcutStep^[p] m-A*(2^e*v) at hw
  have hx : shortcutStep^[p] a+u=2^e*(c+1) := by
    rw [ht] at hra hw
    have ht' : z+u=2^e*(c+1)+A*(2^e*v) := by rw [hz,hn']; ring
    omega
  have hy : 2^e*c ≤ shortcutStep^[p] a := by rw [mul_add,mul_one] at hx; omega
  have ha : 0<a := Nat.pos_of_ne_zero (by
    intro h
    rw [h,shortcutIterate_zero] at hy
    exact (not_le_of_gt (by positivity : 0<2^e*c)) hy)
  have hma : a+2^(p+e)*v=m := by
    rw [pow_add,mul_assoc]; exact Nat.sub_add_cancel hu'
  have hbound := shortcutSlope_mul_le_shortcutIterate p a
  rw [hs] at hbound
  have ha' : a≤c := by
    by_cases hg : 2^(p+e)<A
    case neg =>
      have hmv := Nat.mul_le_mul_right v (le_of_not_gt hg)
      omega
    apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a:=A)
    have hhigh : shortcutStep^[p] a<2^e*(c+1) := by omega
    calc
      _ ≤ 2^p*shortcutStep^[p] a := hbound
      _ < 2^p*(2^e*(c+1)) := Nat.mul_lt_mul_of_pos_left hhigh (by positivity)
      _ = 2^(p+e)*(c+1) := by rw [pow_add,mul_assoc]
      _ ≤ A*(c+1) := Nat.mul_le_mul_right _ hg.le
  have hcount : shortcutOddCount p a=shortcutOddCount p m := by
    apply Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ))
    change 3^shortcutOddCount p a=3^shortcutOddCount p m
    rw [← shortcutSlope_eq_three_pow,← shortcutSlope_eq_three_pow]
    exact hs
  exact ⟨a,ha,ha',hcount,⟨v,by rw [hcount,← shortcutSlope_eq_three_pow]; exact hn',hma⟩,hx⟩

/-- Project or lift an actual arrival, preserving the same J and odd budget.
    There is no assumption on the gain of the visitor. -/
theorem iff_test {h n c K j : ℕ} (hh : 0<h) (ho : 2^h ∣ n+1)
    (hn : c<n) (hc : 0<c) (hd : 3^K ∣ n-c) :
    (∃ m, 0 < m ∧ m < n ∧ shortcutStep^[j] m=2*shortcutStep^[h] n ∧
      shortcutOddCount (j+1) m ≤ h+K) ↔ Test n c h K (j+1) := by
  constructor
  · rintro ⟨m,_,hm,hs,hk⟩
    obtain ⟨p,w,e,u,hp,hw,he,hj,_,hz⟩ := (arrival_iff hh ho hm).mp hs
    rw [← hj,shortcutOddCount_iterate_add,suffix_count hp ho hw he hz] at hk
    obtain ⟨a,ha,ha',hr,⟨v,hv,hmv⟩,hx⟩ :=
      project (p:=p) hn hc hd hm (bounds hp).1 (bounds hp).2 rfl hz (by omega)
    exact ⟨p,a,e,u,w,hp,hw,he,hj,ha,ha',by omega,⟨v,hv,hmv.trans_lt hm⟩,hx⟩
  · rintro ⟨p,a,e,u,w,hp,hw,he,hj,ha,_,hr,⟨v,hv,hm⟩,hx⟩
    let m := a+2^(p+e)*v
    have heq : m=a+2^p*(2^e*v) := by unfold m; rw [pow_add,mul_assoc]
    have hcount : shortcutOddCount p m=shortcutOddCount p a := by
      apply Nat.pow_right_injective (by decide : 2 ≤ (3:ℕ))
      change 3^shortcutOddCount p m=3^shortcutOddCount p a
      rw [← shortcutSlope_eq_three_pow,← shortcutSlope_eq_three_pow,heq,shortcutSlope_add_pow]
    have hz : shortcutStep^[p] m+u=2^e*(n+1) := by
      rw [heq,shortcutIterate_add_two_pow_mul,add_right_comm,hx,hv]; ring
    refine ⟨m,by unfold m; omega,hm,?_,?_⟩
    · rw [show j=h+e-1+p by omega,iterate_add_apply]
      exact extension ho hp hw he hz
    · rw [← hj,shortcutOddCount_iterate_add,suffix_count hp ho hw he hz,hcount]
      omega

/-- Enough to control all positive trajectories from a≤c, without
    enumerating the negative paths or the lengths of the visitors. -/
theorem exclude_edge {h n c K j m : ℕ} (hh : 0<h) (ho : 2^h ∣ n+1)
    (hn : c<n) (hc : 0<c) (hd : 3^K ∣ n-c)
    (small : ∀ a, 0<a → a≤c → ∀ p, shortcutStep^[p] a < 4*c)
    (hm : 0 < m) (hlt : m < n) (hs : shortcutStep^[j] m=2*shortcutStep^[h] n) :
    h+K < shortcutOddCount (j+1) m := by
  by_contra! h
  obtain ⟨p,a,e,u,w,hp,hw,_,_,ha,ha',_,_,hx⟩ :=
    (iff_test hh ho hn hc hd).mp ⟨m,hm,hlt,hs,h⟩
  have he := (cost hp hw hh).2
  have hb := (bounds hp).2
  have hl := Nat.mul_le_mul_right c (Nat.pow_le_pow_right (by decide : 0<2) he)
  have := small a ha ha' p
  rw [mul_add,mul_one] at hx
  omega

/-- Include arrivals that have already met the original run earlier.
    The initial point itself, a multiple of three, has no smaller source. -/
theorem all_visits {h n c K j m : ℕ} (ho : 2^h ∣ n+1) (hn3 : 3 ∣ n)
    (hn : c<n) (hc : 0<c) (hd : 3^K ∣ n-c)
    (small : ∀ a, 0<a → a≤c → ∀ p, shortcutStep^[p] a < 4*c)
    (hm : 0 < m) (hlt : m < n) (hs : shortcutStep^[j] m=shortcutStep^[h] n) :
    h+K < shortcutOddCount j m := by
  induction h generalizing j with
  | zero =>
    rw [iterate_zero_apply] at hs
    exact False.elim ((not_le_of_gt hlt) (FirstForkClock.triple hs hn3))
  | succ h ih =>
    have hp := OddForkConstruction.odd_run ho
    have hx : n < shortcutStep^[h+1] n :=
      OddForkFour.survives hp (Nat.pow_lt_pow_left (by decide : 2<3) (Nat.succ_ne_zero _))
        (Nat.succ_pos _) le_rfl
    obtain ⟨i,rfl,hi⟩ := FirstForkClock.peel hs (hlt.trans hx)
    rcases hi with he|he
    · exact exclude_edge (Nat.succ_pos _) ho hn hc hd small hm hlt he
    · have heq : shortcutStep^[i] m=shortcutStep^[h] n := by
        rw [iterate_succ_apply',shortcutStep,ite_eq_right (hp h (by omega))] at he
        have odd := hp h (by omega)
        rw [Nat.even_iff] at odd
        omega
      have ho' : 2^h ∣ n+1 := (pow_dvd_pow 2 (Nat.le_succ _)).trans ho
      have hcount := ih ho' heq
      rw [shortcutOddCount_succ_last,heq,Nat.not_even_iff.mp (hp h (by omega))]
      omega

private theorem small_six {a : ℕ} (ha : a≤6) (p : ℕ) :
    shortcutStep^[p] a ≤ 6 ∨ shortcutStep^[p] a = 8 := by
  induction p with
  | zero => exact Or.inl ha
  | succ p ih =>
    rw [iterate_succ_apply',shortcutStep]
    split_ifs with he <;> rw [Nat.even_iff] at he <;> omega

/-- For either c = 3 or c = 6, valuation of n-c controls the odd count.
    For K at least two, n itself is divisible by three exactly once. -/
theorem shifted {h n c K j m : ℕ} (ho : 2^h ∣ n+1) (hc : c=3 ∨ c=6)
    (hn : c<n) (hk : 0<K) (hd : 3^K ∣ n-c)
    (hm : 0 < m) (hlt : m < n) (hs : shortcutStep^[j] m=shortcutStep^[h] n) :
    h+K < shortcutOddCount j m := by
  have hd3 := (dvd_pow_self 3 hk.ne').trans hd
  have hn3 : 3 ∣ n := by omega
  refine all_visits ho hn3 hn (by omega) hd ?_ hm hlt hs
  intro a ha hle p
  have := small_six (a:=a) (by omega) p
  omega

#print axioms shifted
#print axioms all_visits
#print axioms iff_test
#print axioms exclude_edge
end CollatzConjecture.OddForkProjection
