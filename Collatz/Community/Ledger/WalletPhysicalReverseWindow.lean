import Collatz.Community.Ledger.WalletInverseFirstPrice
namespace CollatzConjecture.WalletPhysicalReverseWindow
local notation "T" =>shortcutStep
set_option maxHeartbeats 1500000

def safe (b : ℕ) : ℕ → ℕ → Bool
  | 0,x => decide (b<x)
  | r+1,x => decide (b<x) && (decide (3^(r+1)*(b+1)<2^(r+1)*(x+1)) ||
      (safe b r (2*x) && (decide (x%3≠2) || safe b r ((2*x-1)/3))))

private theorem odds (n j : ℕ) : WalletInverseSquare.oddMoves n j≤j :=by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [WalletInverseSquare.oddMoves]
    split_ifs <;> omega

private theorem grow {n j r x b : ℕ} (meet : T^[j] n=x) (clk : j≤r) (cheap : n≤b) :
    2^r*(x+1)≤3^r*(b+1) :=by
  have base:=WalletInverseFirstPrice.grow j n
  rw [meet] at base
  have p : (3:ℕ)^(WalletInverseSquare.oddMoves n j)≤3^j :=
    Nat.pow_le_pow_right (by decide) (odds n j)
  have full : 2^j*(x+1)≤3^j*(b+1) :=by
    have cmp:=Nat.mul_le_mul p cheap
    nlinarith only [base,cmp]
  obtain ⟨d,rd⟩:=Nat.exists_eq_add_of_le clk
  rw [rd,pow_add,pow_add]
  calc
    _ = 2^d*(2^j*(x+1)) :=by ring
    _ ≤ 3^d*(3^j*(b+1)) :=Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) full
    _ = _ :=by ring

theorem safe_sound {b r x : ℕ} (checked : safe b r x=true) :
    ∀ n≤b, ∀ j≤r, T^[j] n ≠ x :=by
  intro n cheap j clk meet
  induction r generalizing x j with
  | zero =>
    have : j=0 :=by omega
    subst j
    simp only [safe,decide_eq_true_eq] at checked
    simpa using (show n≠x by omega) (by simpa using meet)
  | succ r ih =>
    simp only [safe,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at checked
    obtain ⟨bx,cut|⟨even,odd⟩⟩:=checked
    · exact (Nat.not_lt_of_ge (grow meet clk cheap)) cut
    · cases j with
      | zero =>exact (show n≠x by omega) (by simpa using meet)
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

def window (h b : ℕ) : ℕ → ℕ → Bool
  | 0,x=>safe b h x
  | d+1,x=>safe b h x && window h b d (T x)

theorem window_sound {h b d x : ℕ} (checked : window h b d x=true) :
    ∀ i≤d,∀ n≤b,∀ j≤h,T^[j] n≠T^[i] x :=by
  induction d generalizing x with
  | zero =>
    intro i hi;obtain rfl : i=0 :=by omega
    simpa using (safe_sound checked)
  | succ d ih =>
    simp only [window,Bool.and_eq_true] at checked
    obtain ⟨start,next⟩:=checked
    intro i hi
    cases i with
    | zero =>simpa using (safe_sound start)
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact ih next i (by omega)

#print axioms safe_sound
#print axioms window_sound
end CollatzConjecture.WalletPhysicalReverseWindow
