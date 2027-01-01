import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.Floor127ClockMerge
open Function

private theorem iterate_value (a : ℕ × ℕ) (n x : ℕ)
    (h : 2 ^ n ∣ a.2) :
    shortcutStep^[n] (a.1+a.2*x) =
      shortcutStep^[n] a.1 + (shortcutSlope n a.1 * (a.2 / 2 ^ n)) * x := by
  obtain ⟨c, hc⟩ := h
  rw [hc, mul_assoc, shortcutIterate_add_pow, Nat.mul_div_cancel_left c (by positivity),
    mul_assoc]

set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

def C (t : ℕ) := 36658+82944*t
def Window (t n : ℕ) : Prop :=
  ∃ u, 8699+19683*t=2*4^n*u ∧ (3^n*u)%512=199

theorem enter (t a : ℕ) (h : 8699+19683*t=2*a) :
    shortcutStep^[11] (C t)=1+a ∧ shortcutStep^[11] (9*C t-1)=1+9*a := by
  have e := iterate_value ⟨119602,165888⟩ 11 (t/2) (by decide)
  have f := iterate_value ⟨1076417,1492992⟩ 11 (t/2) (by decide)
  change shortcutStep^[11] (119602+165888*(t/2))=14192+19683*(t/2) at e
  change shortcutStep^[11] (1076417+1492992*(t/2))=127720+177147*(t/2) at f
  have x : C t=119602+165888*(t/2) := by unfold C; omega
  have y : 9*C t-1=1076417+1492992*(t/2) := by unfold C; omega
  constructor
  · exact (congrArg (shortcutStep^[11]) x).trans (e.trans (show 14192+19683*(t/2)=1+a by omega))
  · exact (congrArg (shortcutStep^[11]) y).trans (f.trans (show 127720+177147*(t/2)=1+9*a by omega))

theorem strip (n u : ℕ) :
    shortcutStep^[2*n] (1+4^n*u)=1+3^n*u := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,iterate_add_apply,pow_succ,
      show 1+4^n*4*u=1+4*(4^n*u) by ring]
    have step : shortcutStep^[2] (1+4*(4^n*u))=1+3*(4^n*u) :=
      iterate_value ⟨1,4⟩ 2 (4^n*u) (by decide)
    rw [step,show 1+3*(4^n*u)=1+4^n*(3*u) by ring,ih,pow_succ]
    ring

theorem leave (z : ℕ) (h : z%512=199) :
    shortcutStep^[9] (1+z) = shortcutStep^[9] (1+9*z) := by
  have e : shortcutStep^[9] (200+512*(z/512))=11+27*(z/512) :=
    iterate_value ⟨200,512⟩ 9 (z/512) (by decide)
  have f : shortcutStep^[9] (1792+4608*(z/512))=11+27*(z/512) :=
    iterate_value ⟨1792,4608⟩ 9 (z/512) (by decide)
  rw [show 1+z=200+512*(z/512) by omega,show 1+9*z=1792+4608*(z/512) by omega,e,f]

theorem merge {t n : ℕ} (h : Window t n) :
    shortcutStep^[20+2*n] (C t) = shortcutStep^[20+2*n] (9*C t-1) := by
  obtain ⟨u,h,z⟩ := h
  have e := enter t (4^n*u) (by rw [h]; ring)
  rw [show 20+2*n=9+2*n+11 by omega,iterate_add_apply,iterate_add_apply _ _ _ (9*C t-1),
    e.1,e.2,iterate_add_apply,iterate_add_apply _ _ _ (1+9*(4^n*u)),
    show 1+9*(4^n*u)=1+4^n*(9*u) by ring,strip,strip,show 3^n*(9*u)=9*(3^n*u) by ring]
  exact leave _ z

private theorem sync {x y i j : ℕ} (e : shortcutStep^[i] x=shortcutStep^[j] y)
    {M : ℕ} (large : j ≤ M) : shortcutStep^[i+(M-j)] x=shortcutStep^[M] y := by
  rw [Nat.add_comm,iterate_add_apply,e,←iterate_add_apply,Nat.sub_add_cancel large]

theorem reroute {B t i j k l n : ℕ} (h : Window t n)
    (lo : shortcutStep^[i] B=shortcutStep^[j] (C t))
    (hi : shortcutStep^[k] (9*B-1)=shortcutStep^[l] (9*C t-1)) :
    let M := max (20+2*n) (max j l)
    shortcutStep^[i+(M-j)] B=shortcutStep^[k+(M-l)] (9*B-1) := by
  let M := max (20+2*n) (max j l)
  have late : 20+2*n ≤ M := le_max_left _ _
  have through := sync (merge h) late
  rw [show 20+2*n+(M-(20+2*n))=M by omega] at through
  exact (sync lo (show j ≤ M by unfold M; omega)).trans
    (through.trans (sync hi (show l ≤ M by unfold M; omega)).symm)

theorem pay {P : ℕ → Prop} (inv : ∀ a, P a ↔ P (shortcutStep a))
    {B t n : ℕ} (h : Window t n)
    (lo : ∃ i j, shortcutStep^[i] B=shortcutStep^[j] (C t))
    (hi : ∃ k l, shortcutStep^[k] (9*B-1)=shortcutStep^[l] (9*C t-1)) :
    P B ↔ P (9*B-1) := by
  have label (a m : ℕ) : P a ↔ P (shortcutStep^[m] a) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  obtain ⟨i,j,lo⟩ := lo
  obtain ⟨k,l,hi⟩ := hi
  let M := max (20+2*n) (max j l)
  have eq := label B (i+(M-j))
  rw [reroute h lo hi] at eq
  exact eq.trans (label _ _).symm

/-- One initial time produces the complete binary progression. -/
theorem lift_window {t n : ℕ} (h : Window t n) (v : ℕ) :
    Window (t+1024*4^n*v) n := by
  obtain ⟨u,hu,exit⟩ := h
  refine ⟨u+512*19683*v,?_,?_⟩
  · calc
      _ = 8699+19683*t+19683*(1024*4^n*v) := by ring
      _ = _ := by rw [hu]; ring
  · rw [show 3^n*(u+512*19683*v)=3^n*u+512*(3^n*19683*v) by ring,Nat.add_mul_mod_self_left,exit]

/-- At every depth the window intersects any prescribed odd-period progression. -/
theorem progression (n a d : ℕ) (odd : d%2=1) :
    ∃ b, ∀ v, Window (a+d*(b+1024*4^n*v)) n := by
  have h3 : Nat.Coprime (3^n) 512 := (show Nat.Coprime 3 512 by decide).pow_left _
  obtain ⟨z,_,hz⟩ := Nat.exists_mul_mod_eq_of_coprime 199 h3 (by decide)
  let m := 19683*d
  have hm : m%2=1 := by unfold m; omega
  have h2 : Nat.Coprime 2 m := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm)
  have h4 : Nat.Coprime 4 m := show Nat.Coprime (2^2) m from h2.pow_left _
  have hp : Nat.Coprime (2*4^n) m := h2.mul_left (h4.pow_left _)
  have hp2 : Nat.Coprime 512 m := show Nat.Coprime (2^9) m from h2.pow_left _
  let r := 8699+19683*a
  obtain ⟨y,_,hy⟩ := Nat.exists_mul_mod_eq_of_coprime r hp (by omega)
  obtain ⟨u,uz,uy⟩ := Nat.chineseRemainder hp2 z y
  let w := u+512*m*r
  have wz : w ≡ z [MOD 512] := by
    unfold w Nat.ModEq
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left]; exact uz
  have wy : w ≡ y [MOD m] := by
    unfold w Nat.ModEq
    rw [show 512*m*r=m*(512*r) by ring,Nat.add_mul_mod_self_left]; exact uy
  have exit : (3^n*w)%512=199 :=
    (Nat.ModEq.mul_left (3^n) wz).trans (show 3^n*z ≡ 199 [MOD 512] from hz)
  have eq : r ≡ 2*4^n*w [MOD m] :=
    (show r ≡ 2*4^n*y [MOD m] from hy.symm).trans ((Nat.ModEq.mul_left _ wy).symm)
  have small : r ≤ 2*4^n*w := by
    have pos : 0<512*m := by omega
    exact (Nat.le_mul_of_pos_left r pos).trans
      ((Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity)))
  obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' small).mp eq
  have base : Window (a+d*b) n := by
    refine ⟨w,?_,exit⟩
    rw [show 8699+19683*(a+d*b)=r+m*b by unfold r m;ring,←hb,Nat.add_sub_of_le small]
  exact ⟨b,fun v => by
    rw [show a+d*(b+1024*4^n*v)=a+d*b+1024*4^n*(d*v) by ring]
    exact lift_window base _⟩

#print axioms progression

#print axioms merge
#print axioms reroute
#print axioms pay
end CollatzConjecture.Floor127ClockMerge
