import Collatz.Community.Ledger.Row314RayWord

namespace CollatzConjecture.Ray40FeeOneChain

open Row314Word (Runs clock)
open Row314Word.Letter (G)

abbrev feeBase : ℕ := 16845567676210
abbrev feeStride : ℕ := 9*2^46

theorem g_clock (n : ℕ) : clock (List.replicate n G) = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, Row314Word.clock, ih]; change 6+6*n = 6*(n+1); omega

private theorem g_step {x m : ℕ} (eq : 11*x = 64*m+2) :
    x = 6+64*(x/64) ∧ 11*(1+9*(x/64)) = 9*m+2 := by omega

/-- An exact G chain, without evaluating any long shortcut word. -/
theorem g_chain (n x m : ℕ) (eq : 11*x = 64^n*m+2) :
    ∃ d, Runs (List.replicate n G) x d ∧ 11*d = 9^n*m+2 := by
  induction n generalizing x m with
  | zero => exact ⟨x, .nil _, eq⟩
  | succ n ih =>
    have e : 11*x = 64*(64^n*m)+2 := by rw [eq, pow_succ', Nat.mul_assoc]
    obtain ⟨chart, step⟩ := g_step e
    have hop : 11*(1+9*(x/64)) = 64^n*(9*m)+2 := by
      rw [step]
      ac_rfl
    obtain ⟨d, tail, end_eq⟩ := ih _ _ hop
    refine ⟨d, ?_, ?_⟩
    · rw [List.replicate_succ, chart]
      exact .cons (a:=G) tail
    · rw [end_eq, pow_succ, Nat.mul_assoc]

/-- An odd-slope unit chart has a full cofinal refinement whose G terminal
    lies on the registered fee-one progression. -/
theorem fee_progression (n A S : ℕ) (odd : Odd S) (unit : A%9=1) (flat : S%9=0) :
    ∃ r < 2^(6*n+46), ∀ u : ℕ, ∃ z,
      Runs (List.replicate n G) (A+S*(r+2^(6*n+46)*(feeBase+u))) (feeBase+feeStride*z) := by
  let w := List.replicate n G
  have clk : clock w = 6*n := g_clock n
  obtain ⟨a,d,_,chart⟩ := Row314Word.runs_cylinder w A S odd
  obtain ⟨r,small,refined⟩ := Row314Word.refined_cylinder w A S feeBase 46 odd
  have pow : 2^(6*n+46) = 2^clock w*2^46 := by rw [clk, pow_add]
  refine ⟨r, (by simpa only [clk] using small), ?_⟩
  obtain ⟨y₀, run₀, phase₀⟩ := (refined r).2 ⟨0, by simp⟩
  obtain ⟨j, start, terminal⟩ := (chart r y₀).1 run₀
  intro u
  let p := 2^46*(feeBase+u)
  let v := r+2^(6*n+46)*(feeBase+u)
  let y := y₀+(S*9^w.length)*p
  have addr : v = a+2^clock w*(j+p) := by
    dsimp only [v,p]
    rw [start, pow, Nat.mul_assoc, Nat.mul_add, Nat.add_assoc, Nat.mul_add (2^clock w) j]
  have y_addr : y = d+S*9^w.length*(j+p) := by
    dsimp only [y]
    rw [terminal, Nat.mul_add, Nat.add_assoc]
  have run : Runs w (A+S*v) y := (chart v y).2 ⟨j+p, addr, y_addr⟩
  have y_phase : Nat.ModEq (2^46) feeBase y := by
    have same : Nat.ModEq (2^46) y y₀ := by
      apply Nat.add_modEq_left_iff.mpr
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    exact phase₀.symm.trans same.symm
  have input : (A+S*v)%9 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, unit, flat]
    simp
  have positive : 0 < A+S*v := by
    have bound : (A+S*v)%9 ≤ A+S*v := Nat.mod_le _ _
    rw [input] at bound
    exact bound
  have u₉ : Nat.ModEq 9 feeBase y :=
    (by decide +kernel : feeBase%9=1).trans (Row314Word.end_unit run ⟨positive,input⟩).2.symm
  have modBoth : Nat.ModEq feeStride feeBase y :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime 9 (2^46))).1 ⟨u₉,y_phase⟩
  have spos : 0<S := by obtain ⟨m, eq⟩ := odd; rw [eq]; omega
  have room : feeBase ≤ y := calc
    _ ≤ feeBase+u := Nat.le_add_right _ _
    _ ≤ p := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    _ ≤ (S*9^w.length)*p := Nat.le_mul_of_pos_left _ (Nat.mul_pos spos (Nat.pow_pos (by decide)))
    _ ≤ y := Nat.le_add_left _ _
  obtain ⟨z, exactPhase⟩ := (Nat.modEq_iff_dvd' room).1 modBoth
  have result : y = feeBase+feeStride*z := by
    rw [←exactPhase, Nat.add_comm, Nat.sub_add_cancel room]
  exact ⟨z,result ▸ run⟩

end CollatzConjecture.Ray40FeeOneChain
