import Collatz.Community.Ledger.CollatzSameClockFirstHit

namespace CollatzConjecture.Row314Ray29RelayBlockCutoff

set_option exponentiation.threshold 50000

open CollatzSequentialRay (ray29)

private theorem buyer_value (t : Nat) : ray29 t = 5004055690642+2972033482752*t := rfl
open CollatzSameClockFirstHit (First)

def FirstIndex (t h : Nat) : Prop := First (ray29 t) h ∧ ∀ s, s < t → ¬ First (ray29 s) h

def M : Nat := 3^25
def p₀ : Nat := 4*M+2
def d₀ : Nat := 3*M+2
def p₁ : Nat := 4*M
def d₁ : Nat := M+2
def P : Nat := p₀^17*p₁
def D : Nat := d₀^17*d₁

/-- A sequence of ordinary one-lap size certificates, in physical buyer order. -/
inductive Laps : Nat → Nat → Nat → Prop
  | nil (t : Nat) : Laps 0 t t
  | cons {n t s v} : p₀ * ray29 s ≤ d₀ * ray29 t → Laps n s v → Laps (n+1) t v

/-- Exactly 18 two-clock size comparisons, with an improved comparison
at any one of the 18 positions. Additional improvements may be weakened. -/
def Eighteen (t s : Nat) : Prop :=
  ∃ a b u v, a+b=17 ∧ Laps a t u ∧
    p₁ * ray29 v ≤ d₁ * ray29 u ∧ Laps b v s

/-- The open dynamical hypothesis. At the least index of each sufficiently
late first-hit time there is a chain to the least index 36 clocks earlier. -/
def Cover (m gate : Nat) : Prop :=
  ∀ t h, t < m → FirstIndex t h → gate < h →
    ∃ s j, s < t ∧ FirstIndex s j ∧ h=j+36 ∧ Eighteen t s

private theorem compose {a b c d x y z : Nat}
    (left : a*y ≤ b*x) (right : c*z ≤ d*y) : (a*c)*z ≤ (b*d)*x := by
  calc
    (a*c)*z = a*(c*z) := by ac_rfl
    _ ≤ a*(d*y) := Nat.mul_le_mul_left _ right
    _ = d*(a*y) := by ac_rfl
    _ ≤ d*(b*x) := Nat.mul_le_mul_left _ left
    _ = (b*d)*x := by ac_rfl

private theorem laps_gain {n t s} (walk : Laps n t s) :
    p₀^n * ray29 s ≤ d₀^n * ray29 t := by
  induction walk with
  | nil => simp
  | @cons n t s v one _ ih =>
    simpa only [Nat.pow_succ, Nat.mul_comm p₀ (p₀^n), Nat.mul_comm d₀ (d₀^n)]
      using compose one ih

theorem eighteen_gain {t s : Nat} (walk : Eighteen t s) : P * ray29 s ≤ D * ray29 t := by
  obtain ⟨a,b,u,v,hab,left,improved,right⟩ := walk
  have all := compose (compose (laps_gain left) improved) (laps_gain right)
  unfold P D
  rw [← hab, Nat.pow_add, Nat.pow_add]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using all

theorem gain_certificate : 2^1800 * D^199 < P^199 := by
  have seed : 2^1800 < 532^199 := by decide +kernel
  have gain : 532*D ≤ P := by decide +kernel
  have pos : 0 < D^199 := Nat.pow_pos (by decide : 0 < D)
  calc
    2^1800 * D^199 < 532^199 * D^199 := Nat.mul_lt_mul_of_pos_right seed pos
    _ = (532*D)^199 := (Nat.mul_pow ..).symm
    _ ≤ P^199 := Nat.pow_le_pow_left gain 199

private theorem least_at {t h : Nat} (hit : First (ray29 t) h) :
    ∃ s, s ≤ t ∧ FirstIndex s h := by
  classical
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases smaller : ∃ s, s < t ∧ First (ray29 s) h
    · obtain ⟨s,hst,hs⟩ := smaller
      obtain ⟨r,hrs,first⟩ := ih s hst hs
      exact ⟨r,Nat.le_trans hrs (Nat.le_of_lt hst),first⟩
    · exact ⟨t,Nat.le_refl _,hit,fun s hst hs => smaller ⟨s,hst,hs⟩⟩

private theorem telescope {m gate : Nat} (cover : Cover m gate) (h t : Nat)
    (hm : t < m) (first : FirstIndex t h) :
    ∃ n u, u ≤ gate ∧ h=u+36*n ∧ P^n*ray29 0 ≤ D^n*ray29 t := by
  induction h using Nat.strongRecOn generalizing t with
  | ind h ih =>
    by_cases stop : h ≤ gate
    · exact ⟨0,h,stop,by simp,by simp [buyer_value]⟩
    · obtain ⟨s,j,hst,hs,hj,steps⟩ := cover t h hm first (by omega)
      obtain ⟨n,u,hu,hjn,price⟩ := ih j (by omega) s (Nat.lt_trans hst hm) hs
      refine ⟨n+1,u,hu,by omega,?_⟩
      simpa only [Nat.pow_succ, Nat.mul_comm P (P^n), Nat.mul_comm D (D^n)] using
        compose (eighteen_gain steps) price

private theorem ray_bound {t m : Nat} (ht : t < m) : ray29 t ≤ m * ray29 0 := by
  have step : 2972033482752 ≤ ray29 0 := by decide
  calc
    ray29 t = ray29 0 + 2972033482752*t := by simp [buyer_value]
    _ ≤ ray29 0 + ray29 0*t := Nat.add_le_add_left (Nat.mul_le_mul_right t step) _
    _ = (t+1)*ray29 0 := by rw [Nat.add_mul]; simp [Nat.mul_comm, Nat.add_comm]
    _ ≤ m*ray29 0 := Nat.mul_le_mul_right _ (by omega)

private theorem size_to_power {m n : Nat} (budget : P^n ≤ D^n*m) :
    2^(1800*n) ≤ m^199 := by
  have pos : 0 < (D^199)^n := Nat.pow_pos (Nat.pow_pos (by decide : 0 < D))
  apply Nat.le_of_mul_le_mul_right (c := (D^199)^n) _ pos
  calc
    2^(1800*n) * (D^199)^n = (2^1800 * D^199)^n := by rw [Nat.pow_mul, Nat.mul_pow]
    _ ≤ (P^199)^n := Nat.pow_le_pow_left (Nat.le_of_lt gain_certificate) _
    _ = (P^n)^199 := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm 199 n]
    _ ≤ (D^n*m)^199 := Nat.pow_le_pow_left budget _
    _ = m^199*(D^199)^n := by
      rw [Nat.mul_pow, ← Nat.pow_mul D, ← Nat.pow_mul D, Nat.mul_comm n 199, Nat.mul_comm]

/-- The exact integer form of an earlier first-hit clock h > 708 + 4 log₂ m. -/
def FourPerBitWitness (m : Nat) : Prop := ∃ t h, t < m ∧ First (ray29 t) h ∧ 2^708*m^4 < 2^h

/-- An explicit earlier four-per-bit witness and the (conditional) complete
18-comparison cover imply an integer cutoff with no logarithms. -/
theorem cutoff {m gate : Nat} (cover : Cover m gate)
    (witness : FourPerBitWitness m) :
    2^35400*m < 2^(50*gate) := by
  obtain ⟨t,h,ht,hfirst,hw⟩ := witness
  obtain ⟨s,hs,least⟩ := least_at hfirst
  have hsm := Nat.lt_of_le_of_lt hs ht
  obtain ⟨n,u,hu,equation,gain⟩ := telescope cover h s hsm least
  have budget : P^n ≤ D^n*m := Nat.le_of_mul_le_mul_right (c := ray29 0)
    (by calc
      P^n * ray29 0 ≤ D^n * ray29 s := gain
      _ ≤ D^n * (m*ray29 0) := Nat.mul_le_mul_left _ (ray_bound hsm)
      _ = (D^n*m)*ray29 0 := by ac_rfl) (by decide)
  have hlower : 2^35400*m^200 < 2^(50*h) := by
    have raised := Nat.pow_lt_pow_left hw (by decide : 50 ≠ 0)
    simpa only [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm h 50] using raised
  have hupper : 2^(50*h) ≤ 2^(50*gate)*m^199 := by
    calc
      2^(50*h) = 2^(50*u)*2^(1800*n) := by
        rw [← Nat.pow_add]; congr 1; omega
      _ ≤ 2^(50*gate)*m^199 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 50 hu))
          (size_to_power budget)
  have combine : m*m^199 = m^200 := by
    calc
      m*m^199 = m^199*m := Nat.mul_comm _ _
      _ = m^200 := (Nat.pow_succ m 199).symm
  apply Nat.lt_of_mul_lt_mul_right (a := m^199)
  calc
    (2^35400*m)*m^199 = 2^35400*m^200 :=
      (Nat.mul_assoc ..).trans (congrArg (fun v => 2^35400*v) combine)
    _ < 2^(50*gate)*m^199 := Nat.lt_of_lt_of_le hlower hupper

theorem no_cover_708 {m : Nat} (witness : FourPerBitWitness m) : ¬ Cover m 708 := by
  intro cover
  have upper : 2^35400*m < 2^35400 := cutoff cover witness
  obtain ⟨t,_,ht,_⟩ := witness
  have lower : 2^35400 * 1 ≤ 2^35400 * m := Nat.mul_le_mul_left _ (by omega)
  exact (Nat.not_le_of_lt upper) (by simpa only [Nat.mul_one] using lower)

theorem cutoff_924 {m : Nat} (cover : Cover m 924) (witness : FourPerBitWitness m) :
    m < 2^10800 := by
  apply Nat.lt_of_mul_lt_mul_left (a := 2^35400)
  calc
    2^35400*m < 2^(50*924) := cutoff cover witness
    _ = 2^35400*2^10800 := Nat.pow_add 2 35400 10800

end CollatzConjecture.Row314Ray29RelayBlockCutoff
