import Collatz.Community.Ledger.WalletForwardCounts
namespace CollatzConjecture.WalletForwardCountSound
open WalletForwardCounts (alive)
open WalletInverseSquare (oddMoves)
open WalletWholeCalledExit (Y B)
local notation "T" =>shortcutStep
private theorem add (x J t : ℕ) : oddMoves x (J+t)=oddMoves x J+oddMoves (T^[J] x) t :=by
  induction t with
  | zero =>simp [oddMoves]
  | succ t ih =>
    rw [Nat.add_succ]
    simp only [oddMoves,ih]
    rw [show T^[J+t] x=T^[t] (T^[J] x) by rw [Nat.add_comm,Function.iterate_add_apply]]
    omega

private theorem head (x t : ℕ) :
    oddMoves x (t+1)=(if x%2=0 then 0 else 1)+oddMoves (T x) t :=by
  rw [Nat.add_comm,add]
  simp [oddMoves,Nat.even_iff]

theorem spec (n a b x : ℕ) : alive n a b x=true ↔
    ∀ i≤n,b*2^i≤a*3^oddMoves x i :=by
  induction n generalizing a b x with
  | zero =>simp [alive,oddMoves]
  | succ n ih =>
    simp only [alive,Bool.and_eq_true,decide_eq_true_eq,ih]
    have step (i : ℕ) :
        b*2^(i+1)≤a*3^oddMoves x (i+1) ↔
        2*b*2^i≤(if x%2=0 then a else 3*a)*3^oddMoves (T x) i :=by
      rw [head,pow_add,pow_succ]
      by_cases e : x%2=0 <;> simp [e] <;> ring_nf
    constructor
    · rintro ⟨now,later⟩ i clk
      cases i with
      | zero =>simpa [oddMoves] using now
      | succ i =>exact (step i).2 (later i (by omega))
    · intro good
      refine ⟨by simpa [oddMoves] using good 0 (by omega),fun i h=>?_⟩
      exact (step i).1 (good (i+1) (by omega))

theorem physical {J L v : ℕ} (large : 3^(J+L)≤84*v) :
    alive L (3^(21+oddMoves (Y v) J)) (2^(28+J)) (T^[J] (Y v))=true ↔
    ∀ i≤L,2*B v<T^[J+i] (Y v) :=by
  rw [spec]
  constructor
  · intro cnt i hi
    have raw:=cnt i hi
    have hit:=WalletForwardBoundary.exact_hit (L:=J+L) (v:=v) (j:=J+i) (by omega) large
    rw [add,←Nat.add_assoc,pow_add (3:ℕ) (21+_),←Nat.add_assoc,pow_add (2:ℕ) (28+_)] at hit
    omega
  · intro phy i hi
    have raw:=phy i hi
    have hit:=WalletForwardBoundary.exact_hit (L:=J+L) (v:=v) (j:=J+i) (by omega) large
    rw [add,←Nat.add_assoc,pow_add (3:ℕ) (21+_),←Nat.add_assoc,pow_add (2:ℕ) (28+_)] at hit
    omega

theorem fixed_first (L a b x s : ℕ) (unit : s%2=1) (keep : b≤a) :
    (∑ t ∈ Finset.range (2^L),(alive (L+1) a b (x+2*(s*t))).toNat)=
    if x%2=0 then WalletForwardCounts.count L a (2*b)
    else WalletForwardCounts.count L (3*a) (2*b) :=by
  rcases Nat.mod_two_eq_zero_or_one x with ev|od
  · have e (t : ℕ) : (x+2*(s*t))%2=0 :=by omega
    simp only [alive,decide_eq_true keep,Bool.true_and,e,if_pos rfl,ThreeGradeLadder.step_even_add _ _ ev,ev]
    simpa using WalletForwardCounts.exact_count L a (2*b) (T x) s unit
  · have e (t : ℕ) : (x+2*(s*t))%2≠0 :=by omega
    simp only [alive,decide_eq_true keep,Bool.true_and,if_neg (e _),ThreeGradeLadder.step_odd_add _ _ od,od]
    simpa [Nat.mul_assoc] using WalletForwardCounts.exact_count L (3*a) (2*b) (T x) (3*s) (by omega)

#print axioms fixed_first
#print axioms physical
end CollatzConjecture.WalletForwardCountSound
