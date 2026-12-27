import Collatz.Ledger.MixedResiduesMore

namespace CollatzConjecture.OneFamilyThirdOrdinarySources
open Function
set_option maxRecDepth 40000
set_option maxHeartbeats 2000000

abbrev owner (t : ℕ) := 55823225866699690514158239+565310913446334891615584256*t
abbrev rowStart (t : ℕ) := 58809653587963459965532959+595553884124533877586788352*t
abbrev unit (t : ℕ) := 61121946152751129356966911+618970019642690137449562112*t

def Omitted (x : ℕ) : Prop := ∃ t, t%3≠1 ∧ (x=owner t ∨ x=rowStart t)

private theorem run (i a s b d k : ℕ) (div : 2^i ∣ s)
    (base : shortcutStep^[i] a=b) (slope : shortcutSlope i a*(s/2^i)=d) :
    shortcutStep^[i] (a+s*k)=b+d*k := by
  obtain ⟨u,hu⟩ := div
  have quotient : s/2^i=u := by rw [hu,Nat.mul_comm,Nat.mul_div_cancel];exact Nat.two_pow_pos i
  rw [quotient] at slope
  rw [show a+s*k=a+2^i*(u*k) by rw [hu];ring,shortcutIterate_add_pow,base,←Nat.mul_assoc,slope]

/-- The two omitted sources and their unit have the same ordinary orbit label. -/
theorem meetings (t : ℕ) :
    shortcutStep^[7] (owner t)=shortcutStep^[42] (unit t) ∧
    shortcutStep^[15] (rowStart t)=shortcutStep^[42] (unit t) := by
  let b := 317930716068938081131416851
  let d := 3219622311737329187404382208
  have shared : shortcutStep^[42] (unit t)=b+d*t :=
    run 42 61121946152751129356966911 618970019642690137449562112 b d t (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact ⟨(run 7 55823225866699690514158239 565310913446334891615584256 b d t (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans shared.symm,
    (run 15 58809653587963459965532959 595553884124533877586788352 b d t (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans shared.symm⟩

private theorem transport {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (k x : ℕ) :
    P x ↔ P (shortcutStep^[k] x) := by
  induction k with
  | zero => rfl
  | succ k hk => rw [iterate_succ_apply']; exact hk.trans (hp _)

theorem labels {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) {x t : ℕ}
    (hit : x=owner t ∨ x=rowStart t) : P x ↔ P (unit t) := by
  rcases hit with rfl|rfl
  · have h := transport hp 7 (owner t)
    rw [(meetings t).1] at h
    exact h.trans (transport hp 42 _).symm
  · have h := transport hp 15 (rowStart t)
    rw [(meetings t).2] at h
    exact h.trans (transport hp 42 _).symm

theorem prior_normal {x : ℕ} (eligible : x%3≠0 ∨ x%512=511) : ¬ Omitted x := by
  rintro ⟨t,_,rfl|rfl⟩ <;> simp only [owner,rowStart] at * <;> omega

theorem unit_profile (t : ℕ) (allowed : t%3≠1) : 0<unit t ∧ unit t%3≠0 := by
  constructor
  · unfold unit; omega
  unfold unit
  rw [Nat.add_mod,Nat.mul_mod]
  change (1+2*(t%3)%3)%3≠0
  rcases (show t%3=0 ∨ t%3=2 by omega) with h|h <;> rw [h] <;> decide

theorem half_price {x t : ℕ} (hit : x=owner t ∨ x=rowStart t) : unit t < 2*x := by
  rcases hit with rfl|rfl <;> dsimp [owner,rowStart,unit] <;> omega

#print axioms meetings
end CollatzConjecture.OneFamilyThirdOrdinarySources
