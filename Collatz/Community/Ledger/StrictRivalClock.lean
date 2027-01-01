import Collatz.Community.Ledger.BinaryRivalCertificate
import Collatz.Community.Ledger.LateArrivalBarrier

/-! Paired digit induction with C7's strict terminal weights.
At clock 33 it is necessary to handle the exact equality, including
the residue 1836153851. No inverse trit table is needed. -/
namespace CollatzConjecture.StrictRivalClock
open Function Finset CommonContinuation ExactArrival ParityGainSum
open TwoNeighborWinners BinaryRivalCertificate EndpointNeighbor OptimalEndpoint
open private exact_coin proper cover mono_w advance from Collatz.Community.Ledger.BinaryRivalCertificate
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
noncomputable section

def scan : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,_,a,_,b,p,q => decide (p≤q+coin i a+3*coin i b)
  | r+1,i,x,a,y,b,p,q =>
    if 3^a < 2^i ∨ 3^b < 2^i ∨ p+bank i (r+1) ≤ q then true else
    let u := x+3^a
    let v := y+3^b
    let j := p + coin i a
    let k := q + coin i b
    scan r (i+1) (step x) (a+x%2) (step y) (b+y%2) j k &&
      scan r (i+1) (step u) (a+u%2) (step v) (b+v%2) j k

def strictCert (d h : ℕ) := scan h 0 0 0 d 0 0 (4*d*3^101)

private theorem sound (n m : ℕ)
    (C : ℝ) {r i x a y b p q t : ℕ} (h : i+r ≤ 101)
    (ng : ∀ k ≤ i+r,1≤gain k n) (mg : ∀ k ≤ i+r,1≤gain k m)
    (hn : Path n i x a t) (hm : Path m i y b t)
    (hp : (p:ℝ) = weight i n * 3^101) (hq : (q:ℝ) = weight i m * 3^101+C)
    (ht : scan r i x a y b p q = true) :
    (weight (i+r) n - 1/gain (i+r) n) * 3^101 ≤
      (weight (i+r) m + 3/gain (i+r) m) * 3^101+C := by
  induction r generalizing i x a y b p q t with
  | zero =>
    simp only [scan,decide_eq_true_eq] at ht
    have pa := hn.count
    have pb := hm.count
    have le : (p:ℝ) ≤ q+(coin i a:ℝ)+3*(coin i b:ℝ) := by exact_mod_cast ht
    rw [hp,hq,exact_coin hn.slope (by omega),exact_coin hm.slope (by omega)] at le
    rw [Nat.add_zero,show 3/gain i m=3*(1/gain i m) by ring]
    linarith only [le]
  | succ r ih =>
    rw [scan] at ht
    split at ht
    · rename_i hu
      rcases hu with u|u|u
      · exact (not_lt_of_ge (proper hn.slope (ng i (by omega))) u).elim
      · exact (not_lt_of_ge (proper hm.slope (mg i (by omega))) u).elim
      · have le : (p:ℝ) + bank i (r+1) ≤ q := by exact_mod_cast u
        rw [hp,hq] at le
        have h1 : 0 < 1/gain (i+(r+1)) n := one_div_pos.mpr (gain_pos _ _)
        have h2 : 0 < 3/gain (i+(r+1)) m := div_pos (by norm_num) (gain_pos _ _)
        have h3 := mono_w m (show i ≤ i+(r+1) by omega)
        linarith only [h1,h2,h3,le,cover h ng]
    · have pa := hn.count
      have pb := hm.count
      have a' : ((p+coin i a:ℕ):ℝ) = weight (i+1) n * 3^101 := by
        rw [Nat.cast_add,hp,exact_coin hn.slope (by omega),
          show weight (i+1) n = weight i n+1/gain i n from sum_range_succ _ _,add_mul]
      have b' : ((q+coin i b:ℕ):ℝ) = weight (i+1) m * 3^101+C := by
        rw [Nat.cast_add,hq,exact_coin hm.slope (by omega),
          show weight (i+1) m = weight i m+1/gain i m from sum_range_succ _ _]
        ring
      have l := advance hn
      have v := advance hm
      have he := Bool.and_eq_true_iff.mp ht
      rw [show i+(r+1) = (i+1)+r by omega]
      rcases (show t%2=0 ∨ t%2=1 by omega) with u|u
      · simp only [u,Nat.mul_zero,Nat.add_zero] at l v
        exact ih (by omega) (fun k hk => ng k (by omega)) (fun k hk => mg k (by omega)) l v a' b' he.1
      · simp only [u,Nat.mul_one] at l v
        exact ih (by omega) (fun k hk => ng k (by omega)) (fun k hk => mg k (by omega)) l v a' b' he.2


theorem terminal {d h n : ℕ} (hh : h ≤ 101) (hc : strictCert d h = true)
    (ng : ∀ i ≤ h, 1 ≤ gain i n) (mg : ∀ i ≤ h, 1 ≤ gain i (n+d)) :
    4*(n:ℝ)+weight h n-1/gain h n ≤ 4*((n+d:ℕ):ℝ)+weight h (n+d)+3/gain h (n+d) := by
  have l : Path n 0 0 0 n := by constructor <;> simp [shortcutSlope]
  have v : Path (n+d) 0 d 0 n := by constructor <;> simp [shortcutSlope,add_comm]
  have ha := sound n (n+d) (4*d*3^101) (r:=h) (i:=0) (by omega)
    (fun k hk => ng k (by omega)) (fun k hk => mg k (by omega)) l v
    (p:=0) (q:=4*d*3^101) (by simp [weight]) (by norm_num [weight]) hc
  rw [zero_add] at ha
  push_cast
  linarith only [ha]

theorem combine {n h : ℕ} (hn : 2^20 ≤ n) (hh : 2 ≤ h) (hu : h ≤ 101)
    (ht : ∀ d, Neighbor n (n+d) → strictCert d h = true) :
    Wins n h ↔ SmallerTest n h := by
  apply OptimalEndpoint.reduce (by omega)
  intro m j he hw
  rcases classify hn hh hu he hw with h0|h0|⟨hne,hj,_,hg,hg',_⟩
  · exact Or.inl h0
  · exact Or.inr h0
  have hm : n < m := by unfold Neighbor at hne; omega
  have hb := LateArrivalBarrier.at101 hn hh hu (t:=h) (by omega) hm he hw
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm.le
  have hi := terminal hu (ht d hne) hg (fun i hi => hg' i (by omega))
  exact False.elim (not_lt_of_ge hi hb)

theorem endpoint33 {n : ℕ} (hn : 2^20 ≤ n) : Wins n 33 ↔ SmallerTest n 33 := by
  apply combine hn (by decide) (by decide)
  intro d hd
  unfold Neighbor at hd
  rcases (show d=4 ∨ d=8 ∨ d=12 by omega) with rfl|rfl|rfl <;> decide +kernel

#print axioms terminal
#print axioms endpoint33
end
end CollatzConjecture.StrictRivalClock
