import Collatz.Community.Ledger.TriplingTowerForkRoute

/-! Ordinary replacements and old exceptional-set witnesses for two explicit
profile-214 parameter progressions of the one-family packet. -/
namespace CollatzConjecture.OneFamilyMersenneCuts

open Function TriplingAffineRoute TriplingTowerForkRoute
open private follow walk_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem plain {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (w : String) (x y : Form) (ok : follow (fun _ => false) x (digits w) = some y) (q : ℕ) :
    P (value x q) ↔ P (value y q) :=
  walk_label hp (afford := fun _ => false) (k := q) (by intros; contradiction) (digits w) x y ok

theorem row109_source {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) :
    0 < 523567+37748736*q ∧ 523567+37748736*q < 745471+53747712*q ∧
    (P (745471+53747712*q) ↔ P (523567+37748736*q)) := by
  refine ⟨by omega, by omega, ?_⟩
  exact plain hp "DIDIDIIII" (745471,53747712) (523567,37748736) (by decide +kernel) q

theorem row109_companion {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) :
    0 < 30191573+2176782336*q ∧ 30191573+2176782336*q < 31806759+2293235712*q ∧
    (P (31806759+2293235712*q) ↔ P (30191573+2176782336*q)) := by
  refine ⟨by omega, by omega, ?_⟩
  exact plain hp "OOOHOOHH" (31806759,2293235712) (30191573,2176782336) (by decide +kernel) q

theorem row8982_source {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) :
    0 < 3725403167+8589934592*q ∧ 3725403167+8589934592*q < 4248258559+9795520512*q ∧
    (P (4248258559+9795520512*q) ↔ P (3725403167+8589934592*q)) := by
  refine ⟨by omega, by omega, ?_⟩
  exact plain hp "DDDIDIIDDIIIIIDIDIIIII" (4248258559,9795520512) (3725403167,8589934592)
    (by decide +kernel) q

theorem row8982_companion {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (q : ℕ) :
    0 < 14681981580314+33853318889472*q ∧
    14681981580314+33853318889472*q < 20623249846695+47552535724032*q ∧
    (P (20623249846695+47552535724032*q) ↔ P (14681981580314+33853318889472*q)) := by
  refine ⟨by omega, by omega, ?_⟩
  exact plain hp "OOOHOOHOHH" (20623249846695,47552535724032) (14681981580314,33853318889472)
    (by decide +kernel) q

/-- The retained packet gate and the universal row 13 gate occur at these
nonnegative original tail offsets, for each nonnegative cut cofactor. -/
theorem coordinates109 (q : ℕ) :
    let k := 55220+3981312*q
    let t := 106+7776*q
    let u := 55219+3981312*q
    k=948+512*t ∧ 12799+6912*t=745471+53747712*q ∧
    k=1+u ∧ 615+576*u=31806759+2293235712*q := by dsimp; omega

theorem coordinates8982 (q : ℕ) :
    let k := 35804253206+82556485632*q
    let t := 8535+19683*q
    let u := 35804253205+82556485632*q
    k=5868566+4194304*t ∧ 696319+497664*t=4248258559+9795520512*q ∧
    k=1+u ∧ 615+576*u=20623249846695+47552535724032*q := by dsimp; omega

private theorem phase (h p m r t : ℕ) (hm : 1 < m) (hr : r < m)
    (base : Nat.powMod 2 h m = r) (period : Nat.powMod 2 p m = 1) : ∃ q, 2^(h+p*t) = r+m*q := by
  have h₁ : 2^h ≡ r [MOD m] := by
    change 2^h%m=r%m
    rwa [Nat.mod_eq_of_lt hr, ← Nat.powMod_def]
  have h₂ : 2^p ≡ 1 [MOD m] := by
    change 2^p%m=1%m
    rwa [Nat.mod_eq_of_lt hm, ← Nat.powMod_def]
  have he : 2^(h+p*t) ≡ r [MOD m] := by
    rw [pow_add,pow_mul]
    simpa only [one_pow,mul_one] using h₁.mul (h₂.pow t)
  change 2^(h+p*t)%m=r%m at he
  rw [Nat.mod_eq_of_lt hr] at he
  exact ⟨2^(h+p*t)/m, by simpa only [← he] using (Nat.mod_add_div (2^(h+p*t)) m).symm⟩

/-- The old packet sources on an infinite exponent progression, before
replacing either of their words. -/
theorem powers109 (t : ℕ) : ∃ q : ℕ,
    2^(253+4374*t)-1=745471+53747712*q ∧
    2^(253+4374*t+1)=27*(55220+3981312*q)+4 := by
  obtain ⟨q,hq⟩ := phase 240 4374 6561 91 t (by decide) (by decide) (by decide) (by decide)
  have h : (2:ℕ)^(253+4374*t)=8192*(91+6561*q) := by
    rw [show 253+4374*t=13+(240+4374*t) by omega,pow_add,hq] <;> rfl
  exact ⟨q, by rw [h]; omega, by rw [pow_succ,h]; omega⟩

theorem powers8982 (t : ℕ) : ∃ q : ℕ,
    2^(69+3188646*t)-1=4248258559+9795520512*q ∧
    2^(69+3188646*t+11)=243*(35804253206+82556485632*q)+1822 := by
  obtain ⟨q,hq⟩ := phase 58 3188646 4782969 2074345 t (by decide) (by decide) (by decide) (by decide)
  have h : (2:ℕ)^(69+3188646*t)=2048*(2074345+4782969*q) := by
    rw [show 69+3188646*t=11+(58+3188646*t) by omega,pow_add,hq] <;> rfl
  refine ⟨q, by rw [h]; omega, ?_⟩
  rw [pow_add,h]
  change _*2048 = _
  omega

private theorem full_odd_run (h v : ℕ) (hv : 0<v) :
    shortcutStep^[h] (2^h*v-1)=3^h*v-1 := by
  induction h generalizing v with
  | zero => simp
  | succ h ih =>
    have first (a : ℕ) (ha : 0<a) : shortcutStep (2*a-1)=3*a-1 := by
      have parity : ¬ Even (2*a-1) := by rw [Nat.even_iff]; omega
      rw [shortcutStep,ite_eq_right parity]; omega
    rw [iterate_succ_apply,pow_succ,show 2^h*2*v=2*(2^h*v) by ring,
      first _ (by positivity),show 3*(2^h*v)=2^h*(3*v) by ring,ih _ (by omega),pow_succ]
    ring_nf

/-- `Nat.size` is the binary length in the published membership program.
Every Mersenne number survives that many forward steps. -/
theorem old_exceptional (J i : ℕ) (hi : i≤(2^J-1).size) :
    2^J-1 ≤ shortcutStep^[i] (2^J-1) := by
  have size_bound : (2^J-1).size ≤ J := Nat.size_le.mpr (Nat.sub_lt (by positivity) (by decide))
  have h : i≤J := hi.trans size_bound
  let d := J-i
  have split : J=i+d := by dsimp [d]; omega
  have formula : 2^J=2^i*2^d := by rw [←pow_add,←split]
  rw [formula,full_odd_run _ _ (by positivity)]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) i)) 1

#print axioms row109_source
#print axioms row109_companion
#print axioms row8982_source
#print axioms row8982_companion
#print axioms coordinates109
#print axioms coordinates8982
#print axioms powers109
#print axioms powers8982
#print axioms old_exceptional

end CollatzConjecture.OneFamilyMersenneCuts
