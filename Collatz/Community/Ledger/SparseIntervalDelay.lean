import Collatz.Community.Ledger.TriplingSparseFirstContact
namespace CollatzConjecture.SparseIntervalDelay
open Function TriplingSparseObstruction
set_option maxHeartbeats 900000

abbrev source (b : ℕ) := 4*b-1
abbrev clock (b : ℕ) := (source b).size
abbrev arm (b : ℕ) := 9*b-1

def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, x => odds j (shortcutStep x) + (if Even x then 0 else 1)

theorem suffix (j x : ℕ) :
    3^odds j x * x ≤ 2^j * shortcutStep^[j] x := by
  induction j generalizing x with
  | zero => simp [odds]
  | succ j ih =>
    have step : 3^(if Even x then (0:ℕ) else 1)*x ≤ 2*shortcutStep x := by
      unfold shortcutStep
      by_cases h : Even x
      · simp only [ite_eq_left h,pow_zero,one_mul]
        rw [Nat.even_iff] at h
        omega
      · simp only [ite_eq_right h,pow_one]
        rw [Nat.even_iff] at h
        omega
    rw [odds,pow_add,iterate_succ_apply,mul_assoc]
    calc
      _ ≤ 3^odds j (shortcutStep x) * (2*shortcutStep x) := Nat.mul_le_mul_left _ step
      _ = 2*(3^odds j (shortcutStep x)*shortcutStep x) := by ring
      _ ≤ 2*(2^j*shortcutStep^[j] (shortcutStep x)) := Nat.mul_le_mul_left _ (ih _)
      _ = _ := by ring

theorem survival {b : ℕ} (w : oorWitness b) :
    shortcutStep^[2] (source b) = arm b ∧
    ∀ i ≤ clock b, source b ≤ shortcutStep^[i] (source b) := by
  obtain ⟨t,e,p,h⟩ := w
  unfold clock arm source
  rw [show 4*b-1=615+576*t by omega]
  exact ⟨p,h⟩

theorem cost {b : ℕ} (w : oorWitness b) (big : 20000000000 ≤ b) (j : ℕ)
    (low : 38*1769481*shortcutStep^[clock b-2+j] (arm b) < b+19*1769481) :
    2^28 * 3^odds j (shortcutStep^[clock b] (source b)) < 2^j ∧ 29 ≤ j := by
  have two : 2 ≤ clock b := by
    by_contra! h
    have u : (source b).size ≤ 1 := by change clock b ≤ 1; omega
    have v := Nat.size_le.mp u
    unfold source at v
    omega
  obtain ⟨eq,surv⟩ := survival w
  rw [←eq,←iterate_add_apply,show clock b-2+j+2=j+clock b by omega,iterate_add_apply] at low
  let x := shortcutStep^[clock b] (source b)
  let r := 3^odds j x
  have rp : 0 < r := by unfold r; positivity
  have base : 2^28*(b+19*1769481) < 38*1769481*source b := by unfold source; omega
  have bound : 2^28*r < 2^j := by
    by_contra! opp
    have h : 2^j*(b+19*1769481) < 2^j*(b+19*1769481) := by
      calc
        _ ≤ (2^28*r)*(b+19*1769481) := Nat.mul_le_mul_right _ opp
        _ = r*(2^28*(b+19*1769481)) := by ring
        _ < r*(38*1769481*source b) := Nat.mul_lt_mul_of_pos_left base rp
        _ = 38*1769481*(r*source b) := by ring
        _ ≤ 38*1769481*(2^j*shortcutStep^[j] x) :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left r (surv _ le_rfl)).trans (suffix j x))
        _ = 2^j*(38*1769481*shortcutStep^[j] x) := by ring
        _ < _ := Nat.mul_lt_mul_of_pos_left low (by positivity)
    exact (lt_irrefl _ h)
  refine ⟨bound,?_⟩
  by_contra! small
  have h : (2:ℕ)^j ≤ 2^28 := Nat.pow_le_pow_right (by decide) (by omega)
  exact bound.not_ge (h.trans (Nat.le_mul_of_pos_right _ rp))

/-- A single odd admitted parent blocks the full interval for either discount. -/
theorem wallet {W : ℕ → ℕ} {b x : ℕ} (buyer : W b = b)
    (oddPrice : ∀ c, c%18=1 → 1769481*c ≤ W c)
    (fund : ∀ c, 0<c → c%9=1 → c ≤ 38*x → W c < W b) :
    38*1769481*x < b+19*1769481 := by
  let c := 1+18*((b+31850657)/31850658)
  have price := oddPrice c (by unfold c; omega)
  by_contra! high
  have h := fund c (by unfold c; omega) (by unfold c; omega) (by unfold c; omega)
  unfold c at price h
  omega

theorem delay {W : ℕ → ℕ} {b i : ℕ} (w : oorWitness b) (big : 20000000000 ≤ b)
    (buyer : W b = b) (oddPrice : ∀ c, c%18=1 → 1769481*c ≤ W c)
    (fund : ∀ c, 0<c → c%9=1 → c ≤ 38*shortcutStep^[i] (arm b) → W c < W b) :
    clock b + 27 ≤ i := by
  have low := wallet buyer oddPrice fund
  by_cases early : i+2 ≤ clock b
  · obtain ⟨e,h⟩ := survival w
    have bound := h (i+2) early
    rw [iterate_add_apply,e] at bound
    unfold source at bound
    omega
  have two : 2 ≤ clock b := by
    by_contra! h
    have u : (source b).size ≤ 1 := by change clock b ≤ 1; omega
    have v := Nat.size_le.mp u
    unfold source at v
    omega
  have late := (cost w big (i+2-clock b) (by
    rw [show clock b-2+(i+2-clock b)=i by omega]
    exact low)).2
  omega

#print axioms cost
#print axioms delay
end CollatzConjecture.SparseIntervalDelay
