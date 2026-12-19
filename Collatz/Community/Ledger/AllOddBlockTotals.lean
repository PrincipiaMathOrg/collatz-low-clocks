import Collatz.Community.Ledger.ConditionalDropCount

/-! A finite-threshold computation via a triangular recurrence.
The resulting counts hold at every offset in a progression
2^37 (u + M t) - 1, for every positive u and every odd M. -/
namespace CollatzConjecture.AllOddBlockTotals
open Function Q5InversePrefix PairedTerminalWindow ProtectedRunReturnAlgebra
open BalancedAlternatingDonors ConditionalDropCount
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

private def seed (h k : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => (if 306*h < 485*k then 1 else 0) :: seed h (k+1) n

private def reduceRow (h k : ℕ) : List ℕ → List ℕ
  | [] => []
  | [_] => []
  | a::b::xs => (if 306*h < 485*k then a+b else 0) :: reduceRow h (k+1) (b::xs)

private def triangle (h k : ℕ) : ℕ → ℕ → List ℕ
  | 0, n => seed h k n
  | d+1, n => reduceRow h k (triangle (h+1) k d (n+1))

private def row (h k d : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => live 485 306 h k d :: row h (k+1) d n

private theorem reduction (h k d n : ℕ) :
    reduceRow h k (row (h+1) k d (n+1)) = row h k (d+1) n := by
  induction n generalizing k with
  | zero => simp [row,reduceRow]
  | succ n ih =>
    have he := ih (k+1)
    simp only [row,reduceRow,live] at he ⊢
    rw [he]

private theorem correct (h k d n : ℕ) :
    triangle h k d n = row h k d n := by
  induction d generalizing h k n with
  | zero =>
    rw [triangle]
    induction n generalizing k with
    | zero => rfl
    | succ n ih => rw [seed,row,ih,live]
  | succ d ih => rw [triangle,ih,reduction]

theorem odd_count (h u i : ℕ) (hu : 0 < u) (hi : i ≤ h) :
    odds (2^h*u-1) i = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : 2^h*u=2^i*(2^(h-i)*u) := by
      rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : i ≤ h)]
    have hx : ¬Even (shortcutStep^[i] (2^h*u-1)) := by
      rw [he,all_odd_prefix i _ (by positivity),Nat.even_iff]
      have h1 : h-i=(h-i-1)+1 := by omega
      rw [h1,pow_succ]
      have hv : 0 < 3^i*(2^(h-i-1)*u) := by positivity
      rw [show 3^i*(2^(h-i-1)*2*u)=2*(3^i*(2^(h-i-1)*u)) by ring]
      omega
    rw [odds,ite_eq_right hx,ih (by omega)]

theorem total (u M D : ℕ) (hu : 0 < u) (hm : M%2=1) (hd : 37+D < 1539) :
    survivors (2^37*u-1) 37 M D = live 485 306 37 37 D := by
  have hs : ∀ i ≤ 37, 0 < i → 306*i < 485*odds (2^37*u-1) i := by
    intro i hi hip
    rw [odd_count 37 u i hu hi]
    omega
  rw [small _ _ _ _ (by omega) (by decide) hm hd hs,odd_count 37 u 37 hu le_rfl]

private theorem certify (d x : ℕ) (hc : triangle 37 37 d 1=[x]) :
    live 485 306 37 37 d=x := by
  rw [correct,row,row] at hc
  exact (List.cons.inj hc).1

theorem step71 (u M : ℕ) (hu : 0 < u) (hm : M%2=1) :
    survivors (2^37*u-1) 37 M 34 = 17168083450 := by
  rw [total u M 34 hu hm (by decide)]
  exact certify _ _ (by decide +kernel)

theorem step101 (u M : ℕ) (hu : 0 < u) (hm : M%2=1) :
    survivors (2^37*u-1) 37 M 64 = 16378459572392705988 := by
  rw [total u M 64 hu hm (by decide)]
  exact certify _ _ (by decide +kernel)

#print axioms total
#print axioms step71
#print axioms step101
end CollatzConjecture.AllOddBlockTotals
