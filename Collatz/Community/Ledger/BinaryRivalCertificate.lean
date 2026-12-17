import Collatz.Community.Ledger.EndpointNeighbor

/-! Exact paired pruning in the kernel. The low binary digit is shared by
the two lifts. No upper bound on either input or the rival clock. -/
namespace CollatzConjecture.BinaryRivalCertificate
open Function Finset CommonContinuation ExactArrival ParityGainSum
open TwoNeighborWinners PairedWeightTest
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
noncomputable section

def coin (i k : ℕ) := 2^i * 3^(101-k)
def lo (i : ℕ) := (306*i+484)/485
def bank : ℕ → ℕ → ℕ
  | _,0 => 0
  | i,r+1 => coin i (lo i) + bank (i+1) r

def step (z : ℕ) := if z%2=0 then z/2 else (3*z+1)/2

def test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_,_,_,p,q => decide (p≤q)
  | r+1,i,x,a,y,b,p,q =>
    if 3^a < 2^i ∨ 3^b < 2^i ∨ p+bank i (r+1) ≤ q then true else
    let u := x+3^a
    let v := y+3^b
    let j := p + coin i a
    let k := q + coin i b
    test r (i+1) (step x) (a+x%2) (step y) (b+y%2) j k &&
      test r (i+1) (step u) (a+u%2) (step v) (b+v%2) j k

def cert (d h : ℕ) := test h 0 0 0 d 0 0 (4*d*3^101)

private theorem small : ∀ i : Fin 102, lo i.val = 0 ∨ 3^(lo i.val-1) < (2:ℕ)^i.val :=
  by decide +kernel

private theorem lower {i k : ℕ} (hi : i ≤ 101) (hk : 2^i ≤ 3^k) : lo i ≤ k := by
  rcases small ⟨i,by omega⟩ with h|h
  · change lo i = 0 at h
    omega
  · change 3^(lo i-1) < (2:ℕ)^i at h
    by_contra! hu
    exact not_lt_of_ge (hk.trans (Nat.pow_le_pow_right (by decide)
      (show k ≤ lo i-1 by omega))) h

private theorem exact_coin {i k n : ℕ} (he : shortcutSlope i n = 3^k) (hk : k≤101) :
    (coin i k:ℝ) = 1 / gain i n * 3^101 := by
  have hc : (3:ℝ)^101 = 3^k * 3^(101-k) := by
    rw [← pow_add,Nat.add_sub_of_le hk]
  unfold gain coin
  rw [he,hc]
  push_cast
  field_simp

private theorem proper {i n : ℕ} {k : ℕ} (he : shortcutSlope i n=3^k) (hg : 1≤gain i n) :
    2^i ≤ 3^k := by
  unfold gain at hg
  rw [he,le_div_iff₀ (by positivity),one_mul] at hg
  exact_mod_cast hg

private theorem cap {i n : ℕ} (hi : i ≤ 101) (hg : 1 ≤ gain i n) :
    1 / gain i n * 3^101 ≤ (coin i (lo i) : ℝ) := by
  have he := shortcutSlope_eq_three_pow i n
  have hk := lower hi (proper he hg)
  have hl : lo i ≤ 101 := by unfold lo; omega
  have hd : (3:ℝ)^lo i ≤ 3^shortcutOddCount i n :=
    pow_le_pow_right₀ (by norm_num) hk
  calc
    _ ≤ 1/((3:ℝ)^lo i / 2^i) * 3^101 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply one_div_le_one_div_of_le (by positivity)
      rw [gain_formula]
      exact div_le_div_of_nonneg_right hd (by positivity)
    _ = _ := by
      have hc : (3:ℝ)^101 = 3^lo i * 3^(101-lo i) := by
        rw [← pow_add,Nat.add_sub_of_le hl]
      rw [hc]
      unfold coin
      push_cast
      field_simp

private theorem cover {n i r : ℕ} (hu : i+r≤101) (hg : ∀ k ≤ i+r, 1≤gain k n) :
    weight (i+r) n * 3^101 ≤ weight i n * 3^101 + (bank i r:ℝ) := by
  induction r generalizing i with
  | zero => simp [bank]
  | succ r ih =>
    rw [show i+(r+1) = (i+1)+r by omega,bank,Nat.cast_add]
    have a := ih (i:=i+1) (by omega) (fun k hk => hg k (by omega))
    rw [show weight (i+1) n = weight i n + 1/gain i n from sum_range_succ _ _] at a
    linarith only [a, cap (i:=i) (by omega) (hg i (by omega))]

private theorem mono_w {i h : ℕ} (n : ℕ) (hi : i≤h) : weight i n ≤ weight h n :=
  sum_le_sum_of_subset_of_nonneg (range_mono hi)
    (fun t _ _ => (one_div_pos.mpr (gain_pos t n)).le)

structure Path (n i x a t : ℕ) : Prop where
  count : a ≤ i
  slope : shortcutSlope i n = 3^a
  value : shortcutStep^[i] n = x + 3^a*t

private theorem advance {n i x a t : ℕ} (p : Path n i x a t) :
    let z := x+3^a*(t%2)
    Path n (i+1) (step z) (a+z%2) (t/2) := by
  let z := x+3^a*(t%2)
  have hw : shortcutStep^[i] n = z+2*(3^a*(t/2)) := by
    rw [p.value]
    calc
      _ = x + 3^a*(t%2+2*(t/2)) := by rw [Nat.mod_add_div]
      _ = _ := by unfold z; ring
  have hm : (shortcutStep^[i] n)%2 = z%2 := by rw [hw]; omega
  change Path n (i+1) (step z) (a+z%2) (t/2)
  constructor
  · have := p.count
    omega
  · rw [shortcutSlope_add,p.slope,pow_add]
    have : shortcutSlope 1 (shortcutStep^[i] n) = 3^(z%2) := by
      by_cases e : Even (shortcutStep^[i] n)
      · rw [← hm,Nat.even_iff.mp e]
        simp [shortcutSlope,e]
      · have hz : z%2=1 := by rw [Nat.even_iff] at e; omega
        simp [shortcutSlope,e,hz]
    rw [this]
  · rw [iterate_succ_apply',shortcutStep,step]
    by_cases e : z%2=0
    · rw [ite_eq_left (Nat.even_iff.mpr (hm.trans e)),ite_eq_left e,e,Nat.add_zero]
      omega
    · have hz : z%2=1 := by omega
      rw [ite_eq_right (show ¬Even (shortcutStep^[i] n) by rw [Nat.even_iff]; omega),
        ite_eq_right e,hz,pow_succ,mul_right_comm]
      omega

private theorem sound (n m : ℕ)
    (C : ℝ) {r i x a y b p q t : ℕ} (h : i+r ≤ 101)
    (ng : ∀ k ≤ i+r,1≤gain k n) (mg : ∀ k ≤ i+r,1≤gain k m)
    (hn : Path n i x a t) (hm : Path m i y b t)
    (hp : (p:ℝ) = weight i n * 3^101) (hq : (q:ℝ) = weight i m * 3^101+C)
    (ht : test r i x a y b p q = true) :
    weight (i+r) n * 3^101 ≤ weight (i+r) m * 3^101+C := by
  induction r generalizing i x a y b p q t with
  | zero =>
    simp only [test,decide_eq_true_eq] at ht
    rw [Nat.add_zero,← hp,← hq]
    exact_mod_cast ht
  | succ r ih =>
    rw [test] at ht
    split at ht
    · rename_i hu
      rcases hu with u|u|u
      · exact (not_lt_of_ge (proper hn.slope (ng i (by omega))) u).elim
      · exact (not_lt_of_ge (proper hm.slope (mg i (by omega))) u).elim
      · have le : (p:ℝ) + bank i (r+1) ≤ q := by exact_mod_cast u
        rw [hp,hq] at le
        apply (cover h ng).trans
        apply le.trans
        exact add_le_add_left (mul_le_mul_of_nonneg_right
          (mono_w m (by omega)) (by positivity)) _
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

theorem tested {d h n j : ℕ} (hh : h≤101) (hj : h≤j) (hc : cert d h = true)
    (ng : ∀ i≤h,1≤gain i n) (mg : ∀ i≤j,1≤gain i (n+d)) :
    4*(n:ℝ)+weight h n ≤ 4*((n+d:ℕ):ℝ)+weight j (n+d) := by
  have l : Path n 0 0 0 n := by constructor <;> simp [shortcutSlope]
  have v : Path (n+d) 0 d 0 n := by constructor <;> simp [shortcutSlope,add_comm]
  have ha := sound n (n+d) (4*d*3^101) (r:=h) (i:=0) (by omega)
    (fun k hk => ng k (by omega)) (fun k hk => mg k (by omega)) l v
    (p:=0) (q:=4*d*3^101) (by simp [weight]) (by norm_num [weight]) hc
  rw [zero_add] at ha
  push_cast
  have hb := mono_w (n+d) hj
  linarith only [ha,hb]

theorem exclude {d h n : ℕ} (hh : h≤101) (hc : cert d h = true) :
    ¬ Both n (n+d) h := by
  rintro ⟨ng,mg,_,_,hs⟩
  exact not_lt_of_ge (tested hh hh hc (fun k hk => ng k (by omega)) mg) hs

#print axioms exclude
end
end CollatzConjecture.BinaryRivalCertificate

/-! No upper limit on n, or on any opposing clock. These finite
certificates use actual integers at scale 3^101. -/
namespace CollatzConjecture.UnboundedRivalFloors
open Function Finset CommonContinuation ExactArrival ParityGainSum
open TwoNeighborWinners PairedWeightTest BinaryRivalCertificate
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 40000
noncomputable section

open EndpointNeighbor OptimalEndpoint

theorem paired {n h : ℕ} (hn : 2^20 ≤ n) (hh : 2≤h) (hu : h≤101)
    (ht : ∀ d, Neighbor n (n+d) → cert d h = true) :
    Wins n h ↔ SmallerTest n h := by
  apply OptimalEndpoint.reduce (by omega)
  intro m j he hw
  rcases classify hn hh hu he hw with h0|h0|⟨hne,hj,_,hg,hg',hc⟩
  · exact Or.inl h0
  · exact Or.inr h0
  have hm : n ≤ m := by unfold Neighbor at hne; omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact False.elim (not_lt_of_ge (tested hu (by omega : h≤j) (ht d hne) hg hg') hc)

theorem endpoint32 {n : ℕ} (hn : 2^20≤n) : Wins n 32 ↔ SmallerTest n 32 := by
  apply paired hn (by decide) (by decide)
  intro d hd
  unfold Neighbor at hd
  rcases (show d=4 ∨ d=8 ∨ d=12 by omega) with rfl|rfl|rfl <;> decide +kernel

theorem endpoint64 {n : ℕ} (hn : 2^20≤n) (hr : n%9 ≠ 3 ∧ n%9 ≠ 6) :
    Wins n 64 ↔ SmallerTest n 64 := by
  apply paired hn (by decide) (by decide)
  intro d hd
  unfold Neighbor at hd
  rcases (show d=8 ∨ d=12 by omega) with rfl|rfl <;> decide +kernel

theorem endpoint90 {n : ℕ} (hn : 2^20≤n) (hr : n%9=0) :
    Wins n 90 ↔ SmallerTest n 90 := by
  apply paired hn (by decide) (by decide)
  intro d hd
  unfold Neighbor at hd
  have : d=12 := by omega
  subst d
  decide +kernel

#print axioms endpoint32
#print axioms endpoint64
#print axioms endpoint90
end
end CollatzConjecture.UnboundedRivalFloors
