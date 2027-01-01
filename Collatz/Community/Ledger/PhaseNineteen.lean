import Collatz.Community.Ledger.NineteenGains

/-!
A mod 19 phase argument. Each departure has a distinct logarithmic
position up to an explicitly bounded error in the whole block. Only
two scalar power comparisons are needed.
-/
namespace CollatzConjecture.PhaseNineteen
open Finset CommonContinuation ParityGainSum
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 1200
noncomputable section

def phase (n h : ℕ) : ℤ := 19*(shortcutOddCount h n:ℤ)-12*h

def drift : ℝ := 12*Real.log 3 - 19*Real.log 2

def q : ℝ := 944/1000

def C : ℝ := 3^12/2^19

theorem drift_pos : 0 < drift := by
  unfold drift
  linarith only [Real.log_three_gt_d9, Real.log_two_lt_d9]

theorem logC : Real.log C = drift := by
  rw [C,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  norm_num [drift]

theorem logq : -Real.log 3 ≤ 19*Real.log q := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<1)
    (by norm_num [q] : (1:ℝ) ≤ 3*q^19)
  rw [Real.log_one,Real.log_mul (by norm_num) (by norm_num [q]), Real.log_pow] at h
  push_cast at h
  linarith

theorem log_value (n h : ℕ) :
    19*Real.log (1/gain h n) = -(phase n h:ℝ)*Real.log 3 - h*drift := by
  rw [gain_formula,one_div,Real.log_inv,Real.log_div (by positivity) (by positivity),
    Real.log_pow,Real.log_pow]
  unfold phase drift
  push_cast
  ring

/-- Compare to the least phase, which need not be at the start. -/
theorem envelope {n i p w : ℕ} (h : phase n p + (w:ℤ) ≤ phase n i)
    (hd : p ≤ i+19) (hp : 1 ≤ gain p n) : 1/gain i n ≤ C*q^w := by
  have h1 : Real.log (1/gain p n) ≤ 0 := Real.log_nonpos
    (one_div_pos.mpr (gain_pos p n)).le (by rwa [div_le_iff₀ (gain_pos _ _),one_mul])
  have h2 : (phase n p:ℝ)+w ≤ phase n i := by exact_mod_cast h
  have h3 : (p:ℝ) ≤ i+19 := by exact_mod_cast hd
  have h4 := mul_le_mul_of_nonneg_right h2 (by linarith [Real.log_three_gt_d9] : 0 ≤ Real.log 3)
  have h5 := mul_le_mul_of_nonneg_right h3 drift_pos.le
  have h6 := mul_le_mul_of_nonneg_left logq (Nat.cast_nonneg w)
  have hc : 0 < C := by unfold C; positivity
  have hq : 0 < q := by unfold q; positivity
  apply (Real.log_le_log_iff (one_div_pos.mpr (gain_pos i n)) (by positivity)).mp
  rw [Real.log_mul hc.ne' (by positivity),logC,Real.log_pow]
  linarith only [h1,h4,h5,h6,log_value n i,log_value n p]

/-- In at most nineteen consecutive positions the phase differences use each
residue at most once. The actual phase differences can be much larger. -/
theorem partial_block {x s L : ℕ} (hl : 0 < L) (hL : L ≤ 19) (hg : ∀ i < L, 1 ≤ gain (s+i) x) :
    weight (s+L) x ≤ weight s x + 1205/100 := by
  obtain ⟨p,hp,hm⟩ := exists_min_image (range L) (fun i => phase x (s+i))
    ⟨0,mem_range.mpr hl⟩
  let t := fun i => (phase x (s+i) - phase x (s+p)).toNat
  let r := fun i => t i % 19
  have ht (i : ℕ) (hi : i ∈ range L) :
      phase x (s+p) + (t i:ℤ) = phase x (s+i) := by
    have hh := hm i hi
    unfold t
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hh)]
    ring
  have small {a b : ℕ} {u : ℤ} (ha : a<19) (hb : b<19)
      (h : (a:ℤ)-b = 19*u) : a=b := by
    have h0 : u=0 := by omega
    omega
  have inj : Set.InjOn r ↑(range L) := by
    intro i hi j hj he
    have a := ht i hi
    have b := ht j hj
    have c := mem_range.mp hi
    have d := mem_range.mp hj
    unfold phase at a b
    push_cast at a b
    have ha : (r i : ℤ)+19*((t i/19:ℕ):ℤ)=t i := by exact_mod_cast Nat.mod_add_div (t i) 19
    have hb : (r j : ℤ)+19*((t j/19:ℕ):ℤ)=t j := by exact_mod_cast Nat.mod_add_div (t j) 19
    rw [he] at ha
    let u : ℤ := (shortcutOddCount (s+i) x:ℤ) - shortcutOddCount (s+j) x -
        (t i/19:ℕ) + (t j/19:ℕ)
    have hu : 12*((i:ℤ)-j) = 19*u := by
      unfold u
      generalize t i / 19 = si at ha ⊢
      generalize t j / 19 = sj at hb ⊢
      linear_combination a - b + ha - hb
    have hmul : (i:ℤ)-j = 19*(8*u-5*((i:ℤ)-j)) := by linarith only [hu]
    exact small (c.trans_le hL) (d.trans_le hL) hmul
  have hest (i : ℕ) (hi : i ∈ range L) : 1/gain (s+i) x ≤ C*q^(r i) := by
    have hw : r i ≤ t i := Nat.mod_le _ _
    have he := ht i hi
    have hp' := mem_range.mp hp
    apply envelope (p:=s+p) _ (by omega) (hg p hp')
    rw [← he]
    exact add_le_add le_rfl (by exact_mod_cast hw)
  have hc : 0 < C := by unfold C; positivity
  have hq : 0 < q := by unfold q; positivity
  rw [weight,sum_range_add]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ i ∈ range L, C*q^(r i) := sum_le_sum hest
    _ = ∑ j ∈ (range L).image r, C*q^j := (sum_image (f:=fun j => C*q^j) inj).symm
    _ ≤ ∑ j ∈ range 19, C*q^j := by
      apply sum_le_sum_of_subset_of_nonneg
      · rintro j hj
        obtain ⟨i,_,rfl⟩ := mem_image.mp hj
        exact mem_range.mpr (Nat.mod_lt _ (by norm_num))
      · intros; positivity
    _ ≤ 1205/100 := by
      rw [← mul_sum]
      have hq1 : q ≠ 1 := by norm_num [q]
      rw [geom_sum_eq hq1]
      norm_num [C,q]

theorem block {x s : ℕ} (hg : ∀ i < 19, 1 ≤ gain (s+i) x) :
    weight (s+19) x ≤ weight s x + 1205/100 := partial_block (by norm_num) le_rfl hg

theorem blocks (x s b : ℕ) (hg : ∀ i < s+19*b, 1 ≤ gain i x) :
    weight (s+19*b) x ≤ weight s x + b*(1205/100:ℝ) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hl := ih (fun i hi => hg i (by omega))
    have hn := block (x:=x) (s:=s+19*b) (fun i hi => hg _ (by omega))
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.cast_succ]
    linarith only [hl,hn]

theorem prefix_bound {x s b h : ℕ} (hlen : h ≤ s+19*b) (hg : ∀ i < h, 1 ≤ gain i x) :
    weight h x ≤ weight s x + b*(1205/100:ℝ) := by
  induction b generalizing h with
  | zero =>
    simp at hlen ⊢
    exact sum_le_sum_of_subset_of_nonneg (range_mono hlen)
      (fun i _ _ => (one_div_pos.mpr (gain_pos i x)).le)
  | succ b ih =>
    rw [Nat.cast_succ]
    by_cases he : h ≤ s+19*b
    · linarith only [ih he hg]
    · let u := s+19*b
      have h1 : u < h := by omega
      have h2 : h-u ≤ 19 := by omega
      have hu := ih (h:=u) le_rfl (fun i hi => hg i (by omega))
      have hp := partial_block (x:=x) (s:=u) (by omega : 0 < h-u) h2
        (fun i hi => hg _ (by omega))
      rw [Nat.add_sub_of_le h1.le] at hp
      linarith only [hu,hp]

#print axioms partial_block
#print axioms prefix_bound
#print axioms envelope
#print axioms block
#print axioms blocks
end
end CollatzConjecture.PhaseNineteen
