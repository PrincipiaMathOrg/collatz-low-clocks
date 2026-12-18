import Collatz.Community.Ledger.WalletPhysicalReverseWindow
import Collatz.Community.Ledger.WalletSingleDonorRow
import Collatz.Community.Ledger.WalletTwoPlaceDonor
namespace CollatzConjecture.WalletRowWindow
open WalletWholeCalledExit (B O Y)
open private grow from Collatz.Community.Ledger.WalletPhysicalReverseWindow
local notation "T" =>shortcutStep
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

def safe (bad : ℕ→Bool) (b : ℕ) : ℕ → ℕ → Bool
  | 0,x => !(bad x)
  | r+1,x => !(bad x) && (decide (3^(r+1)*(b+1)<2^(r+1)*(x+1)) ||
      (safe bad b r (2*x) && (decide (x%3≠2) || safe bad b r ((2*x-1)/3))))

theorem safe_sound {bad : ℕ→Bool} {b r x n : ℕ} (checked : safe bad b r x=true)
    (forbid : bad n=true) (cheap : n≤b) : ∀ j≤r,T^[j] n ≠ x :=by
  intro j clk meet
  induction r generalizing x j with
  | zero =>
    obtain rfl : j=0 :=by omega
    change n=x at meet
    subst x
    simpa [safe,forbid] using checked
  | succ r ih =>
    simp only [safe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at checked
    obtain ⟨off,cut|⟨even,odd⟩⟩:=checked
    · exact (Nat.not_lt_of_ge (grow meet clk cheap)) cut
    · cases j with
      | zero =>
        change n=x at meet
        subst x
        simp_all
      | succ j =>
        let y:=T^[j] n
        rw [Function.iterate_succ_apply'] at meet
        change T y=x at meet
        have within:j≤r:=by omega
        by_cases par:Even y
        · obtain ⟨u,shape⟩:=par
          have e : y=2*x :=by unfold shortcutStep at meet;rw [if_pos (show Even y from ⟨u,shape⟩)] at meet;omega
          exact ih even j within e
        · have e : 3*y+1=2*x :=by
            unfold shortcutStep at meet;rw [if_neg par] at meet
            rw [Nat.even_iff] at par;omega
          have o : x%3=2 :=by omega
          exact ih (odd.resolve_left (by omega)) j within (by change y=(2*x-1)/3;omega)

def window (bad : ℕ→Bool) (h b : ℕ) : ℕ → ℕ → Bool
  | 0,x=>safe bad b h x
  | d+1,x=>safe bad b h x && window bad h b d (T x)

theorem window_sound {bad : ℕ→Bool} {h b d x n : ℕ} (checked : window bad h b d x=true)
    (forbid : bad n=true) (cheap : n≤b) : ∀ i≤d,∀ j≤h,T^[j] n≠T^[i] x :=by
  induction d generalizing x with
  | zero =>
    intro i hi;obtain rfl : i=0 :=by omega
    simpa using (safe_sound checked forbid cheap)
  | succ d ih =>
    simp only [window,Bool.and_eq_true] at checked
    obtain ⟨start,next⟩:=checked
    intro i hi
    cases i with
    | zero =>simpa using (safe_sound start forbid cheap)
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih next i (by omega)

def banned (v n : ℕ) : Bool :=
 decide (n≤2*B v ∨ (n<O v ∧ n%576=370) ∨ (n<9*O v-1 ∧ n%5184=3329))

theorem excluded {v h : ℕ} (done : window (banned v) h (9*O v) h (Y v)=true)
    {W : ℕ→ℕ} (physical : ∀ c,c≤W c) (rates : ∀ c,21*c≤W c ∨ c%576=370)
    (price : W (O v)=O v) {c : ℕ} (cheap : W c<W (O v)) (pos : 0<c) :
    ∀ j≤h,∀ k≤h,T^[k] c≠T^[j] (Y v) ∧ T^[k] (9*c-1)≠T^[j] (Y v) :=by
  have ⟨sm,small⟩:=WalletSingleDonorRow.cheap physical rates price cheap
  have lo : banned v c=true :=by unfold banned;rw [decide_eq_true_eq];rcases small with q|q <;> omega
  have hi : banned v (9*c-1)=true :=by unfold banned;rw [decide_eq_true_eq];rcases small with q|q <;> omega
  intro j hj k hk
  exact ⟨window_sound done lo (by omega) j hj k hk,window_sound done hi (by omega) j hj k hk⟩

def v68 : ℕ := 310343334254806830680488136463
theorem checked68 : window (banned v68) 32 (9*O v68) 32 (Y v68)=true :=by decide +kernel
def v112 : ℕ := 201246450360597387579369545667
theorem checked112 : window (banned v112) 32 (9*O v112) 32 (Y v112)=true :=by decide +kernel
def v182 : ℕ := 247099171696790120627975067501
theorem checked182 : window (banned v182) 32 (9*O v182) 32 (Y v182)=true :=by decide +kernel
def v196 : ℕ := 330533574513160523170134205071
theorem checked196 : window (banned v196) 32 (9*O v196) 32 (Y v196)=true :=by decide +kernel
def v272 : ℕ := 40824604310709863360332048419
theorem checked272 : window (banned v272) 32 (9*O v272) 32 (Y v272)=true :=by decide +kernel
def v368 : ℕ := 241626930877304772558661682883
theorem checked368 : window (banned v368) 32 (9*O v368) 32 (Y v368)=true :=by decide +kernel
def v496 : ℕ := 261817171135658465048307751491
theorem checked496 : window (banned v496) 32 (9*O v496) 32 (Y v496)=true :=by decide +kernel

#print axioms excluded
#print axioms checked496
end CollatzConjecture.WalletRowWindow
