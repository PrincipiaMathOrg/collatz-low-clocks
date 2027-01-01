import Collatz.Community.Ledger.SuffixSafeConeGateChecker

/-! Finite charts for undirected wallet distances. Each hash bucket is a natural
number containing fixed-width key/budget pairs. The certificate checks every
stored entry. The implication to every positive lookup is independent of the
quality of the hash and of any uniqueness assumption on the data. -/
namespace CollatzConjecture.SuffixSafeWallet.ConeTable
open Function ConeSeparation ConeGateChecker

def lookup (radix target : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | depth+1,code =>
    if code=0 then 0 else
    let pair:=code%radix
    if pair/64=target then pair%64 else lookup radix target depth (code/radix)

def check (radix N index : ℕ) (test : ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0,_ => true
  | depth+1,code =>
    if code=0 then true else
    let pair:=code%radix
    test (pair/64*N+index) (pair%64) && check radix N index test depth (code/radix)

private theorem found {radix N index target : ℕ} {test : ℕ → ℕ → Bool} (depth code : ℕ)
    (checked : check radix N index test depth code=true)
    (pos : 0<lookup radix target depth code) :
    test (target*N+index) (lookup radix target depth code)=true := by
  induction depth generalizing code with
  | zero => simp [lookup] at pos
  | succ d ih =>
    by_cases zero : code=0
    · simp [lookup,zero] at pos
    have both := Bool.and_eq_true_iff.mp (show
      test (code%radix/64*N+index) (code%radix%64) &&
        check radix N index test d (code/radix)=true by simpa [check,zero] using checked)
    by_cases hit : code%radix/64=target
    · simpa [lookup,zero,hit] using both.1
    · simp only [lookup,if_neg zero,if_neg hit] at pos ⊢
      exact ih _ both.2 pos

def label (N radix depth : ℕ) (bucket : ℕ → ℕ) (x : ℕ) :=
  lookup radix (x/N) depth (bucket (x%N))

theorem all_entries {N radix depth : ℕ} {bucket : ℕ → ℕ} {test : ℕ → ℕ → Bool}
    (positive : 0<N)
    (checked : ∀ i<N, check radix N i test depth (bucket i)=true) (x : ℕ)
    (pos : 0<label N radix depth bucket x) : test x (label N radix depth bucket x)=true := by
  have h:=found depth (bucket (x%N)) (checked _ (Nat.mod_lt x positive)) pos
  have eq : x/N*N+x%N=x := by rw [Nat.mul_comm,Nat.div_add_mod]
  simpa only [eq,label] using h

theorem lookup_bound (radix q depth code : ℕ) : lookup radix q depth code<64 := by
  induction depth generalizing code with
  | zero => simp [lookup]
  | succ d ih =>
    by_cases z : code=0
    · simp [lookup,z]
    by_cases hit : code%radix/64=q
    · simp [lookup,z,hit,Nat.mod_lt _ (by decide : 0<64)]
    · simpa [lookup,z,hit] using ih (code/radix)

def clear (h : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,_,_ => true
  | k+1,j,x => decide (h x≤j) && clear h k (j+1) (shortcutStep x)

private theorem clear_prefix {h : ℕ → ℕ} (k j x : ℕ) (ck : clear h k j x=true)
    (i : ℕ) (small : i<k) : h (shortcutStep^[i] x)≤j+i := by
  induction k generalizing j x i with
  | zero => omega
  | succ k ih =>
    have both:=Bool.and_eq_true_iff.mp ck
    cases i with
    | zero => simpa using of_decide_eq_true both.1
    | succ i =>
      rw [iterate_succ_apply]
      have hi:=ih (j+1) (shortcutStep x) both.2 i (by omega)
      omega

theorem clear_sound {h : ℕ → ℕ} {x R : ℕ} (bound : ∀ n, h n≤R)
    (checked : clear h R 0 x=true) : ¬Covers h 0 x := by
  rintro ⟨j,hj⟩
  by_cases sm : j<R
  · have lim:=clear_prefix R 0 x checked j sm
    omega
  · have lim:=bound (shortcutStep^[j] x)
    omega

end CollatzConjecture.SuffixSafeWallet.ConeTable
