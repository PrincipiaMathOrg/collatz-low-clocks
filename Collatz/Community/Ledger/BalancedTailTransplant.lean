import Collatz.Community.Ledger.TriplingOneFamilySparseRequests

namespace CollatzConjecture.BalancedTailTransplant
open Function TriplingOneFamilySparseRequests

/-- Moving downward within a parity class costs at most one parity period minus one. -/
theorem transplant_at {i n y : ℕ} (lower : y ≤ n) (same : y ≡ n [MOD 2^i])
    (survives : n ≤ shortcutStep^[i] n) : y+1 ≤ shortcutStep^[i] y+2^i := by
  let p := 2^i
  let r := n%p
  let a := n/p
  let b := y/p
  let s := shortcutSlope i r
  let c := shortcutStep^[i] r
  have pp : 0 < p := by dsimp [p]; positivity
  have rr : r < p := Nat.mod_lt _ pp
  have nr : r+p*a=n := Nat.mod_add_div _ _
  have yr : r+p*b=y := by
    change n%p+p*(y/p)=y
    rw [← show y%p=n%p from same]
    exact Nat.mod_add_div _ _
  have na : shortcutStep^[i] n=c+s*a := by rw [←nr]; exact shortcutIterate_add_pow i r a
  have ya : shortcutStep^[i] y=c+s*b := by rw [←yr]; exact shortcutIterate_add_pow i r b
  change y+1 ≤ shortcutStep^[i] y+p
  by_cases ps : p ≤ s
  · have := Nat.mul_le_mul_right b ps; omega
  · have ba : b ≤ a := Nat.div_le_div_right lower
    let d := a-b
    have ad : a=b+d := by dsimp [d]; omega
    have loss := Nat.mul_le_mul_right d (Nat.le_of_not_ge ps)
    rw [ad,Nat.mul_add] at nr na
    omega

private theorem one_halving (x : ℕ) : x ≤ 2*shortcutStep x := by
  simp only [shortcutStep,Nat.even_iff]
  split <;> omega

private theorem many_halvings (j x : ℕ) : x ≤ 2^j*shortcutStep^[j] x := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    calc x ≤ 2*shortcutStep x := one_halving x
         _ ≤ 2*(2^j*shortcutStep^[j] (shortcutStep x)) := Nat.mul_le_mul_left _ (ih _)
         _ = 2^(j+1)*shortcutStep^[j+1] x := by rw [iterate_succ_apply]; ring

/-- The dyadic scale of an input and of its ternary-addressed output. -/
structure Chart (Q residue n h t : ℕ) : Prop where
  source_lo : 10*Q*2^h ≤ n
  source_hi : n < 20*Q*2^h
  target_lo : Q*2^h ≤ t
  target_hi : t < 2*Q*2^h
  ternary : t ≡ residue [MOD Q]
  binary : t-1 ≡ n [MOD 2^h]

/-- The CRT selects a parameter in the requested output-size band for each original source. -/
theorem exists_chart {Q n : ℕ} (qp : 0 < Q) (odd : Nat.Coprime Q 2)
    (large : 10*Q ≤ n) (residue : ℕ) : ∃ h t, Chart Q residue n h t := by
  let m := n/(10*Q)
  have pos : 0 < 10*Q := by omega
  have mp : 0 < m := (Nat.le_div_iff_mul_le pos).mpr (by simpa using large)
  let h := m.log2
  have lo : 2^h ≤ m := Nat.log2_self_le (by omega)
  have hi : m < 2^(h+1) := Nat.lt_log2_self
  have l' : 2^h*(10*Q) ≤ n := (Nat.le_div_iff_mul_le pos).mp lo
  have h' : n < 2^(h+1)*(10*Q) := (Nat.div_lt_iff_lt_mul pos).mp hi
  have co : Nat.Coprime Q (2^h) := odd.pow_right h
  let z := Nat.chineseRemainder co residue (n+1)
  have zl : z.val < Q*2^h := Nat.chineseRemainder_lt_mul co _ _ (by omega) (by positivity)
  let t := z.val+Q*2^h
  have powpos : 0 < (2:ℕ)^h := by positivity
  have step : 0 < Q*2^h := Nat.mul_pos qp powpos
  have tp : 0 < t := by dsimp [t]; omega
  have tzQ : t ≡ z.val [MOD Q] := by
    change z.val+Q*2^h ≡ z.val [MOD Q]
    rw [Nat.mul_comm Q]
    exact Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  have tzP : t ≡ z.val [MOD 2^h] :=
    Nat.add_mul_modulus_modEq_iff.mpr (Nat.ModEq.refl _)
  refine ⟨h,t,?_,?_,?_,?_,tzQ.trans z.prop.1,?_⟩
  · simpa only [Nat.mul_comm (2^h)] using l'
  · rw [pow_succ] at h'
    convert h' using 1; ring
  · dsimp [t]; omega
  · dsimp [t]; rw [Nat.mul_assoc]; omega
  · apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)]
    exact tzP.trans z.prop.2

/-- An output alone determines the dyadic exponent used to manufacture it. -/
theorem Chart.scale {Q residue n h t : ℕ} (ch : Chart Q residue n h t) (qp : 0 < Q) :
    (t/Q).log2=h := by
  have lo : 2^h ≤ t/Q := (Nat.le_div_iff_mul_le qp).mpr (by simpa only [Nat.mul_comm] using ch.target_lo)
  have hi : t/Q < 2^(h+1) := (Nat.div_lt_iff_lt_mul qp).mpr (by
    rw [pow_succ]; convert ch.target_hi using 1; ring)
  have p : 0 < (2:ℕ)^h := by positivity
  have : t/Q≠0 := by omega
  have := (Nat.le_log2 this).mpr lo
  have := (Nat.log2_lt ‹t/Q≠0›).mpr hi
  omega

/-- The output plus a tag smaller than 20Q reconstructs the original source.
This gives a uniform finite fiber bound at every cutoff. -/
theorem Chart.reconstruct {Q residue n h t : ℕ} (ch : Chart Q residue n h t) (qp : 0 < Q) :
    ∃ tag < 20*Q, n = (t-1)%2^((t/Q).log2) + 2^((t/Q).log2)*tag := by
  rw [ch.scale qp]
  refine ⟨n/2^h,Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm (2^h)] using ch.source_hi),?_⟩
  rw [show (t-1)%2^h=n%2^h from ch.binary]
  exact (Nat.mod_add_div _ _).symm

/-- The new paid parent can be used at the same cutoff, even when the original
live source is only known to be at most five times that cutoff. -/
theorem Chart.placement {Q residue n h t : ℕ} (ch : Chart Q residue n h t) :
    5*t < n ∧ n < 20*t := by
  obtain ⟨a,b,c,d,_,_⟩:=ch
  rw [Nat.mul_assoc] at a b d
  omega

private theorem no_drop_of_bound {a z f : ℕ} (stay : ∀ i ≤ f, a ≤ shortcutStep^[i] z) :
    drops a f z=false := by
  induction f generalizing z with
  | zero =>
    have b : a ≤ z := stay 0 (by omega)
    simp only [drops, decide_eq_false_iff_not]
    omega
  | succ f ih =>
    have b : a ≤ z := stay 0 (by omega)
    have h0 : ¬(0 < z ∧ z < a) := by omega
    simp only [drops,decide_eq_false h0,Bool.false_or]
    apply ih
    intro i h
    exact stay (i+1) (by omega)

private theorem bound_of_no_drop {a z f : ℕ} (positive : 0 < z) (live : drops a f z=false) :
    ∀ i ≤ f, a ≤ shortcutStep^[i] z := by
  induction f generalizing z with
  | zero =>
    intro i hi
    have iz : i=0:=by omega
    subst i
    simp only [drops,decide_eq_false_iff_not] at live
    change a ≤ z
    omega
  | succ f ih =>
    simp only [drops,Bool.or_eq_false_iff,decide_eq_false_iff_not] at live
    intro i hi
    cases i with
    | zero => change a ≤ z; omega
    | succ i =>
      have pos : 0 < shortcutStep z := by have:=one_halving z; omega
      exact ih pos live.2 i (by omega)

/-- Any source head which leaves at most ten extra steps beyond the copied
binary window can use the same terminal comparison. -/
theorem terminal_from_size {Q p residue n h t X : ℕ} (ch : Chart Q residue n h t)
    (qlo : 2 ≤ Q) (space : 8192*X < t) (live : drops n (Nat.size n) n=false)
    (length : Nat.size X ≤ h+p+10) :
    ∀ i ≤ Nat.size X-p, X ≤ shortcutStep^[i] (t-1) := by
  obtain ⟨srcLo,_,tlo,thi,_,bin⟩ := ch
  have pm : 0 < (2:ℕ)^h := by positivity
  have qp : 0 < Q := by omega
  have big : 2*2^h ≤ Q*2^h := Nat.mul_le_mul_right _ qlo
  have cap : 2^h ≤ n := by
    have w : Q*2^h ≤ 10*(Q*2^h) := by omega
    rw [Nat.mul_assoc] at srcLo
    omega
  have hn : 0 < n := by omega
  have stay := bound_of_no_drop hn live
  have hs : h < Nat.size n := Nat.lt_size.mpr cap
  have yt : t-1 ≤ n := by rw [Nat.mul_assoc] at srcLo thi; omega
  have copy (i : ℕ) (ip : i ≤ h) : t ≤ shortcutStep^[i] (t-1)+2^i := by
    have c := transplant_at yt (Nat.ModEq.of_dvd (pow_dvd_pow 2 ip) bin) (stay i (by omega))
    omega
  intro i hi
  by_cases ih : i ≤ h
  · have ci := copy i ih
    have small : (2:ℕ)^i ≤ 2^h := Nat.pow_le_pow_right (by decide) ih
    omega
  · let j:=i-h
    have jh : j+h=i := Nat.sub_add_cancel (by omega)
    have jl : j ≤ 10 := by dsimp [j]; omega
    have pj : (2:ℕ)^j ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) jl
    have loss := many_halvings j (shortcutStep^[h] (t-1))
    rw [← iterate_add_apply,jh] at loss
    have stop := Nat.mul_le_mul_right (shortcutStep^[i] (t-1)) pj
    have := copy h (by omega)
    omega

/-- Every copied tail survives the exact original bit-length window after the
prefix of length M+16, including its last at most ten unrestricted shortcuts. -/
theorem terminal_window {Q m residue n h t X : ℕ} (ch : Chart Q residue n h t)
    (qlo : 2 ≤ Q) (qhi : Q < 2^(m+38)) (space : 8192*X < t)
    (live : drops n (Nat.size n) n=false) :
    ∀ i ≤ Nat.size X-(m+16), X ≤ shortcutStep^[i] (t-1) := by
  have pm : 0 < (2:ℕ)^h := by positivity
  have thi := ch.target_hi
  have powbound : 2*Q*2^h < 2^(h+m+39) := by
    calc 2*Q*2^h < 2*2^(m+38)*2^h := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left qhi (by decide)) pm
         _ = _ := by rw [show h+m+39=(m+38)+h+1 by omega,pow_succ,pow_add]; ring
  have length : Nat.size X ≤ h+m+26 := Nat.size_le.mpr (by
    have bigt := thi.trans powbound
    rw [show h+m+39=(h+m+26)+13 by omega,pow_add] at bigt
    norm_num at bigt
    nlinarith only [space,bigt])
  exact terminal_from_size ch qlo space live (by omega)

/-- The fixed prefix and transplanted tail give the original negative drops flag. -/
theorem complete_source {Q m residue n h t X : ℕ} (ch : Chart Q residue n h t)
    (qlo : 2 ≤ Q) (qhi : Q < 2^(m+38)) (space : 8192*X < t)
    (src : drops n (Nat.size n) n=false)
    (head : ∀ i ≤ m+16, X ≤ shortcutStep^[i] X) (endpt : shortcutStep^[m+16] X=t-1) :
    drops X (Nat.size X) X=false := by
  apply no_drop_of_bound
  intro i hi
  by_cases hx : i ≤ m+16
  · exact head i hx
  · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show m+16 ≤ i by omega)
    have e : i=j+(m+16) := by omega
    rw [e,iterate_add_apply,endpt]
    exact terminal_window ch qlo qhi space src j (by omega)

/-- A source whose literal head and size are known can transplant every
matching live input; the head length is independent of the ternary modulus. -/
theorem complete_from_size {Q p residue n h t X : ℕ} (ch : Chart Q residue n h t)
    (qlo : 2 ≤ Q) (space : 8192*X < t) (src : drops n (Nat.size n) n=false)
    (length : Nat.size X ≤ h+p+10) (head : ∀ i ≤ p, X ≤ shortcutStep^[i] X)
    (endpt : shortcutStep^[p] X=t-1) : drops X (Nat.size X) X=false := by
  apply no_drop_of_bound
  intro i hi
  by_cases hx : i ≤ p
  · exact head i hx
  · have e : i=(i-p)+p := (Nat.sub_add_cancel (by omega)).symm
    rw [e,iterate_add_apply,endpt]
    exact terminal_from_size ch qlo space src length _ (by omega)

#print axioms complete_from_size
#print axioms complete_source
#print axioms exists_chart
end CollatzConjecture.BalancedTailTransplant
