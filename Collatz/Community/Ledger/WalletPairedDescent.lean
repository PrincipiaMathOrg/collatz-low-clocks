import Collatz.Community.Ledger.WalletPairedMoves
namespace CollatzConjecture.WalletPairedDescent
open WalletPairedWords (Solved)
open WalletPairedMoves (halve lower escape raise)
set_option maxHeartbeats 850000
private theorem mag (z : ℤ) : (z.natAbs:ℤ)=if 0 ≤ z then z else -z :=by
  rw [Int.natCast_natAbs];split <;> rename_i h
  · exact abs_of_nonneg h
  · exact abs_of_neg (lt_of_not_ge h)
private theorem abs_by_cases (z : ℤ) : |z|=if 0 ≤ z then z else -z:=by simpa only [Int.natCast_natAbs] using mag z
private theorem half_lt {c : ℤ} (nz : c≠0) (even : c%2=0) : (c/2).natAbs<c.natAbs:=by
  apply Int.ofNat_lt.mp;rw [mag,mag];split_ifs <;> omega
private theorem half_one (c : ℤ) (odd : c%2=1) : ((c-1)/2).natAbs ≤ (c.natAbs+1)/2:=by
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  apply Int.ofNat_le.mp;push_cast;rw [abs_by_cases ((c-1)/2),abs_by_cases c];split_ifs <;> omega
private theorem one_aux (n : ℕ) : ∀ c : ℤ,c.natAbs=n → c≠0 →
    (∀ z : ℤ,z.natAbs ≤ (c.natAbs+1)/2 → Solved 0 z) → Solved 1 c:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    intro c eq nz pay
    by_cases ev : c%2=0
    · apply halve ev
      have lt:=half_lt nz ev
      apply ih _ (lt.trans_le eq.le) (c/2) rfl (by omega)
      intro z small;apply pay z;omega
    · apply lower (k:=0) (by omega);apply pay;simpa using half_one c (by omega)
private theorem sign (c : ℤ) {n : ℕ} (pos : Solved 0 (n:ℤ)) (neg : Solved 0 (-(n:ℤ))) (eq : c.natAbs=n) : Solved 0 c:=by
  have h:=mag c;rw [eq] at h;split at h
  · rw [←h];exact pos
  · rw [show c=-(n:ℤ) by omega];exact neg
private theorem shrink {c z : ℤ} (large : 1<c.natAbs) (small : z.natAbs ≤ ((((3*c+1)/2)/2).natAbs+1)/2) : z.natAbs<c.natAbs:=by
  have a:= (Nat.le_div_iff_mul_le (by decide : 0<2)).mp small
  have b : (z.natAbs:ℤ)*2 ≤ ((((3*c+1)/2)/2).natAbs:ℤ)+1:=by exact_mod_cast a
  have l : (1:ℤ)<c.natAbs:=by exact_mod_cast large
  apply Int.ofNat_lt.mp;rw [mag] at l;rw [mag,mag] at b ⊢;split_ifs at * <;> omega
private theorem descent (n : ℕ) : Solved 0 (n:ℤ) ∧ Solved 0 (-(n:ℤ)):=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    have previous (z : ℤ) (lt : z.natAbs<n) : Solved 0 z:=
      sign z (ih _ lt).1 (ih _ lt).2 rfl
    have orient (c : ℤ) (eq : c.natAbs=n) (large : 1<n) (r : c%4=1) : Solved 0 c:=by
      apply raise (by omega)
      apply halve (by omega)
      apply one_aux _ _ rfl (by omega)
      intro z small;exact previous z ((shrink (c:=c) (by omega) small).trans_le eq.le)
    have plus : Solved 0 (n:ℤ):=by
      by_cases zero : n=0
      · subst n;exact WalletPairedWords.id
      by_cases unit : n=1
      · subst n
        apply raise (by decide);apply halve (by decide);apply lower (k:=0) (by decide)
        exact WalletPairedWords.id
      by_cases ev : (n:ℤ)%2=0
      · apply halve ev;apply previous;exact half_lt (by omega) ev
      by_cases s : (n:ℤ)%4=1
      · exact orient _ (by simp) (by omega) s
      · apply WalletPairedWords.turn;exact orient _ (by simp) (by omega) (by omega)
    exact ⟨plus,WalletPairedWords.turn (by simpa using plus)⟩
theorem zero (c : ℤ) : Solved 0 c:=sign c (descent c.natAbs).1 (descent c.natAbs).2 rfl
private theorem nonzero {k : ℕ} (short : ∀ c,Solved k c) (n : ℕ) :
    ∀ c : ℤ,c.natAbs=n → c≠0 → Solved (k+1) c:=by
  induction n using Nat.strong_induction_on with
  | ind n ih=>
    intro c eq nz
    by_cases ev : c%2=0
    · apply halve ev;exact ih _ ((half_lt nz ev).trans_le eq.le) (c/2) rfl (by omega)
    · exact lower (by omega) (short _)
theorem solved (k : ℕ) (c : ℤ) : Solved k c:=by
  induction k generalizing c with
  | zero=>exact zero c
  | succ k ih=>
    by_cases nz : c=0
    · subst c;apply escape
      apply nonzero ih _ _ rfl
      have powpos := one_le_pow₀ (show (1:ℤ) ≤ 3 by decide) (n:=k)
      rw [pow_succ];omega
    · exact nonzero ih _ _ rfl nz
#print axioms solved
end CollatzConjecture.WalletPairedDescent
