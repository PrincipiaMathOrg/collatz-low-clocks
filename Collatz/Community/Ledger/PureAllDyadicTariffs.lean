import Collatz.Community.Ledger.PureMergedTariffPeriod

namespace CollatzConjecture.PureAllDyadicTariffs

def Full (d : ℕ) : Prop :=
  d % 16 = 11 ∧ d % 64 ≠ 43 ∧ d ≠ 795

instance (d : ℕ) : Decidable (Full d) := by
  unfold Full
  infer_instance

private def excluded : List ℕ :=
  [1819,11035,57115,66331,93979,158491,167707,176923,241435]

def SafePhase (x : ℕ) : Prop :=
  x % 144 = 91 ∧ (3*x-1) % 64 ≠ 0 ∧ x/144 % 8 ≠ 5 ∧
    x % 82944 ≠ 11035 ∧ x ∉ excluded

private theorem excludedDyadic {x : ℕ} (h : x ∈ excluded) : x%1024=795 := by
  simp only [excluded, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h|h|h|h|h|h|h|h|h <;> subst x <;> decide

theorem safe {C : ℕ} (ternary : C%9=1) (full : Full (C%1024)) :
    SafePhase (C%248832) := by
  let x := C%248832
  have hx₉ : x%9=1 := by
    change C%248832%9=1
    rw [Nat.mod_mod_of_dvd _ (by decide : 9∣248832), ternary]
  have hx₂ : x%1024=C%1024 := by
    change C%248832%1024=C%1024
    rw [Nat.mod_mod_of_dvd _ (by decide : 1024∣248832)]
  have hf : Full (x%1024) := hx₂.symm ▸ full
  rcases hf with ⟨h₁,h₂,h₃⟩
  rw [Nat.mod_mod_of_dvd _ (by decide : 16∣1024)] at h₁
  rw [Nat.mod_mod_of_dvd _ (by decide : 64∣1024)] at h₂
  have r144 : x%144=91 := by
    have p := Nat.mod_mod_of_dvd x (by decide : 16∣144)
    have q := Nat.mod_mod_of_dvd x (by decide : 9∣144)
    omega
  refine ⟨r144, by omega, by omega, ?_, fun bad => h₃ (excludedDyadic bad)⟩
  intro bad
  apply h₃
  rw [←Nat.mod_mod_of_dvd x (by decide : 1024∣82944), bad]

theorem iff_full (d : Fin 1024) :
    Full d.val ↔ ∀ x < 248832, x%9=1 → x%1024=d.val → SafePhase x := by
  refine ⟨?_,?_⟩
  · intro h x bound phase residue
    have cert := safe phase (show Full (x%1024) by rwa [residue])
    simpa [Nat.mod_eq_of_lt bound] using cert
  · intro h
    let x : ℕ := d.val + 1024 * ((4*(10-d.val%9))%9)
    have bound : x<248832 := by
      dsimp [x]
      have := d.isLt
      omega
    have phase : x%9=1 := by
      dsimp [x]
      omega
    have residue : x%1024=d.val := by
      dsimp [x]
      have := d.isLt
      omega
    obtain ⟨tariff,odd,_,_,_⟩ := h x bound phase residue
    have r16 := Nat.mod_mod_of_dvd x (by decide : 16∣1024)
    have r64 := Nat.mod_mod_of_dvd x (by decide : 64∣1024)
    have fee16 := Nat.mod_mod_of_dvd x (by decide : 16∣144)
    refine ⟨by omega, by omega,?_⟩
    intro bad
    exact (h 11035 (by decide) (by decide) (by simpa using bad.symm)).2.2.2.1
      (by decide)

theorem count : ((Finset.univ : Finset (Fin 1024)).filter (fun d => Full d.val)).card=47 := by
  decide +kernel

#print axioms safe
#print axioms iff_full
#print axioms count
end CollatzConjecture.PureAllDyadicTariffs
