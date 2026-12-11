import Collatz.Ledger.GapTwoDyadicAdaptive

namespace CollatzConjecture.Row303Crest

open Function

abbrev parent (k : ℕ) := 1675 + 2304*k
abbrev upper (k : ℕ) := 9*parent k - 1

/-- Lift a checked numerical orbit and slope to a whole progression. -/
private theorem run (h b t d s : ℕ) (hd : shortcutStep^[h] b = d)
    (hs : shortcutSlope h b = s) :
    shortcutStep^[h] (b + 2^h*t) = d+s*t := by
  simpa only [hd, hs] using shortcutIterate_add_pow h b t

private theorem lower8 (k : ℕ) : shortcutStep^[8] (parent k) = 1592+2187*k :=
  calc
    _ = shortcutStep^[8] (1675+2^8*(9*k)) := congrArg _ (by dsimp [parent]; omega)
    _ = 1592+243*(9*k) := run 8 1675 (9*k) 1592 243 (by decide) (by decide)
    _ = _ := by omega

private theorem upper8 (k : ℕ) : shortcutStep^[8] (upper k) = 530+729*k :=
  calc
    _ = shortcutStep^[8] (15074+2^8*(81*k)) := congrArg _ (by dsimp [upper, parent]; omega)
    _ = 530+9*(81*k) := run 8 15074 (81*k) 530 9 (by decide) (by decide)
    _ = _ := by omega

/-- The two physical arms after the initial eight steps and the common odd run. -/
theorem after_run (k e m : ℕ) (hm : 0 < m) (factor : 531+729*k = 2^e*m) :
    shortcutStep^[e+8] (parent k) = 3*(3^e*m)-1 ∧
    shortcutStep^[e+8] (upper k) = 3^e*m-1 :=
  ⟨calc
     _ = shortcutStep^[e] (1592+2187*k) := by rw [iterate_add_apply, lower8]
     _ = shortcutStep^[e] (2^e*(3*m)-1) := congrArg _ (by rw [show 2^e*(3*m) = 3*(2^e*m) by ring, ← factor]; omega)
     _ = 3^e*(3*m)-1 := adaptive_odd_shift _ _ (by omega)
     _ = _ := by rw [show 3^e*(3*m) = 3*(3^e*m) by ring],
   calc
     _ = shortcutStep^[e] (530+729*k) := by rw [iterate_add_apply, upper8]
     _ = shortcutStep^[e] (2^e*m-1) := congrArg _ (by omega)
     _ = _ := adaptive_odd_shift _ _ hm⟩

private theorem follow {n b d : ℕ} (hit : shortcutStep^[n] b = d) (h : ℕ) :
    shortcutStep^[h+n] b = shortcutStep^[h] d := by rw [iterate_add_apply, hit]

private theorem earlier_ne {n later x y : ℕ} (le : n ≤ later)
    (ne : shortcutStep^[later] x ≠ shortcutStep^[later] y) :
    shortcutStep^[n] x ≠ shortcutStep^[n] y := fun same => ne (calc
      _ = shortcutStep^[(later-n)+n] x := by rw [Nat.sub_add_cancel le]
      _ = shortcutStep^[(later-n)+n] y := by rw [iterate_add_apply, iterate_add_apply, same]
      _ = _ := by rw [Nat.sub_add_cancel le])

/-- The two labels meet for the first time at the same clock e+10. -/
theorem first_meeting (k e m r : ℕ) (hm : 0 < m) (factor : 531+729*k = 2^e*m)
    (exit : 3^e*m = 3+4*r) :
    shortcutStep^[e+10] (parent k) = shortcutStep^[e+10] (upper k) ∧
    ∀ n < e+10, shortcutStep^[n] (parent k) ≠ shortcutStep^[n] (upper k) := by
  obtain ⟨a,b⟩ := after_run k e m hm factor
  have left : shortcutStep^[e+8] (parent k) = 8+4*(3*r) := a.trans (by omega)
  have right : shortcutStep^[e+8] (upper k) = 2+4*r := b.trans (by omega)
  have hitL := (follow left 2).trans (run 2 8 (3*r) 2 1 (by decide) (by decide))
  have hitR := (follow right 2).trans (run 2 2 r 2 3 (by decide) (by decide))
  have preL := (follow left 1).trans (show shortcutStep^[1] (8+4*(3*r)) = 4+6*r from
    calc
      _ = shortcutStep^[1] (8+2^1*(6*r)) := congrArg _ (by omega)
      _ = _ := run 1 8 (6*r) 4 1 (by decide) (by decide) |>.trans (by omega))
  have preR := (follow right 1).trans (show shortcutStep^[1] (2+4*r) = 1+2*r from
    calc
      _ = shortcutStep^[1] (2+2^1*(2*r)) := congrArg _ (by omega)
      _ = _ := run 1 2 (2*r) 1 1 (by decide) (by decide) |>.trans (by omega))
  exact ⟨by rw [show e+10=2+(e+8) by omega, hitL, hitR]; omega,
         fun n hn => earlier_ne (later := 1+(e+8)) (by omega) (by rw [preL, preR]; omega)⟩

/-- On the other odd exit, two further steps give exactly the comparison w versus 9w+2. -/
theorem complementary_exit (k e m w : ℕ) (hm : 0 < m) (factor : 531+729*k = 2^e*m)
    (exit : 3^e*m = 1+4*w) :
    shortcutStep^[e+10] (parent k) = 9*w+2 ∧ shortcutStep^[e+10] (upper k) = w := by
  obtain ⟨a,b⟩ := after_run k e m hm factor
  have left : shortcutStep^[e+8] (parent k) = 2+4*(3*w) := a.trans (by omega)
  have right : shortcutStep^[e+8] (upper k) = 0+4*w := b.trans (by omega)
  have hitL := (follow left 2).trans (run 2 2 (3*w) 2 3 (by decide) (by decide))
  have hitR := (follow right 2).trans (run 2 0 w 0 1 (by decide) (by decide))
  exact ⟨by rw [show e+10=2+(e+8) by omega, hitL]; omega,
         by rw [show e+10=2+(e+8) by omega, hitR]; omega⟩

/-- Transport the six-step meeting of 46+64t and 9(46+64t)+2 from
`TriplingMersenneCofactorPurchase185` to this physical 303 row. -/
theorem complementary_meeting (k e m t : ℕ) (hm : 0 < m) (factor : 531+729*k = 2^e*m)
    (exit : 3^e*m = 185+256*t) :
    shortcutStep^[e+16] (parent k) = shortcutStep^[e+16] (upper k) := by
  obtain ⟨a,b⟩ := complementary_exit k e m (46+64*t) hm factor (by omega)
  have left : shortcutStep^[e+10] (parent k) = 416+64*(9*t) := a.trans (by omega)
  have hitL := (follow left 6).trans (run 6 416 (9*t) 20 3 (by decide) (by decide))
  have hitR := (follow b 6).trans (run 6 46 t 20 27 (by decide) (by decide))
  rw [show e+16=6+(e+10) by omega, hitL, hitR]
  omega

/-- Recognize the complementary exit from its output w, without quantifying over row indices. -/
theorem complementary_domain (e w : ℕ) :
    (∃ k m : ℕ, 0 < m ∧ 531+729*k = 2^e*m ∧ 3^e*m = 1+4*w) ↔
    (∃ u : ℕ, 0 < u ∧ (2^e*u)%81 = 59 ∧ 3^(e+2)*u = 1+4*w) := by
  constructor
  · rintro ⟨k,m,hm,hf,hr⟩
    have cop : Nat.Coprime 9 (2^e) := (show Nat.Coprime 9 2 by decide).pow_right e
    have mult : 9 ∣ 2^e*m := ⟨59+81*k, by omega⟩
    obtain ⟨u,hu⟩ := cop.dvd_of_dvd_mul_left mult
    have hf' : 531+729*k=9*(2^e*u) := by rw [hf,hu]; ring
    exact ⟨u,by omega,by omega,by rw [← hr,hu,pow_add]; ring⟩
  · rintro ⟨u,hu,hk,hr⟩
    let k := (2^e*u)/81
    have hf : 59+81*k=2^e*u := by dsimp [k]; omega
    exact ⟨k,9*u,by omega,
      by rw [show 2^e*(9*u)=9*(2^e*u) by ring, ← hf]; omega,
      by rw [← hr,pow_add]; ring⟩

/-- Every nonnegative excess e occurs. The multiplier 1823 inverts 2 modulo 729
and inverts 3 modulo 4, so the next exponent preserves both conditions. -/
theorem every_clock_occurs (e : ℕ) :
    ∃ k m r : ℕ, 0 < m ∧ 531+729*k = 2^e*m ∧ 3^e*m = 3+4*r := by
  induction e with
  | zero => exact ⟨0,531,132,by decide,by decide,by decide⟩
  | succ e ih =>
    obtain ⟨k,m,r,hm,hf,hr⟩ := ih
    exact ⟨3646*k+2655,1823*m,5469*r+4101,by omega,
      by rw [show 2^(e+1)*(1823*m)=3646*(2^e*m) by rw [pow_succ]; ring]; omega,
      by rw [show 3^(e+1)*(1823*m)=5469*(3^e*m) by rw [pow_succ]; ring]; omega⟩

/-- All the indices in this construction are in the low 303 clause at exact height five. -/
theorem own_height (k : ℕ) : 272+432*(11+16*k) = 32*(157+216*k) ∧
    (157+216*k)%2 = 1 := by omega

#print axioms first_meeting
#print axioms complementary_exit
#print axioms complementary_meeting
#print axioms complementary_domain
#print axioms every_clock_occurs

end CollatzConjecture.Row303Crest
