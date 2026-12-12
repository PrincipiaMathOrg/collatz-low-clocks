import Collatz.Community.Ledger.WholeParentSharpEndpoint
import Collatz.Community.Ledger.WholeParentRarePrefix
import Collatz.Community.Ledger.WholeParentPowerBlocks
namespace CollatzConjecture.OriginalGapSaving
open Finset WholeParentPowerBlocks

open Function
abbrev budget : ℕ := 2^4096*196609
set_option exponentiation.threshold 16384

/-- A passing affine word can pay as soon as its binary period is at most B. -/
theorem of_factor {k o B x : ℕ} (size : 2^k≤B) (px : 0<x) (bound : x≤9*B)
    (odds : shortcutOddCount k x≤o) (mul : (18*budget)*3^o ≤ 2^k) :
    0<shortcutStep^[k] x ∧ budget*shortcutStep^[k] x < B := by
  let M:=2^k
  let A:=3^o
  have mp : 0<M := Nat.two_pow_pos k
  have add : (2*budget)*A ≤ B := (Nat.mul_le_mul_right A (by omega : 2*budget ≤ 18*budget)).trans (mul.trans size)
  have cap : x < M*(x/M+1) := by
    rw [Nat.mul_add,Nat.mul_one];have eq:=Nat.mod_add_div x M;have lt:=Nat.mod_lt x mp;omega
  have close:=(shortcutIterate_lt_slope_mul_iff k x (x/M+1)).mpr cap
  rw [shortcutSlope_eq_three_pow] at close
  have more:=close.trans_le (Nat.mul_le_mul_right (x/M+1) (Nat.pow_le_pow_right (by decide) odds))
  have quotient : (2*budget)*A*(x/M) ≤ B := by
    have h1:=Nat.mul_le_mul_left ((2*budget)*A) (Nat.div_mul_le_self x M)
    have h2:=Nat.mul_le_mul_left ((2*budget)*A) bound
    have h3:=Nat.mul_le_mul_right B mul
    change (18*budget)*A*B ≤ M*B at h3
    apply Nat.le_of_mul_le_mul_right _ mp
    nlinarith only [h1,h2,h3]
  constructor
  · obtain ⟨i,hi⟩:=exists_collatzIterate_eq_shortcutIterate k x
    rw [←hi];exact iterate_collatzStep_pos px i
  · have paid : budget*(shortcutStep^[k] x)<budget*(A*(x/M+1)) :=
      Nat.mul_lt_mul_of_pos_left more (by decide)
    nlinarith only [paid,add,quotient]

private theorem extend {w c n n₀ : ℕ} (large : n₀ ≤ n)
    (base : (18*budget)*3^(c*n₀) ≤ 2^(w*n₀)) (step : 3^c ≤ 2^w) :
    (18*budget)*3^(c*n) ≤ 2^(w*n) := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le large
  have h:=Nat.pow_le_pow_left step t
  rw [←pow_mul,←pow_mul] at h
  rw [Nat.mul_add,Nat.mul_add,pow_add,pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul base h

private theorem factor (k : ℕ) (room : 18*budget ≤ 2^k) :
    (18*budget)*3^(429*(20*k)) ≤ 2^(680*(20*k)) := by
  have b:=Nat.pow_le_pow_left (by decide +kernel : (3:ℕ)^8580 ≤ 2^13599) k
  rw [←pow_mul,←pow_mul] at b
  have bound:=Nat.mul_le_mul room b
  rw [←pow_add] at bound
  convert bound using 1 <;> congr 2 <;> ring
private theorem endpoint_of {k n B x : ℕ} (room : 18*budget ≤ 2^k) (large : 20*k ≤ n)
    (size : 2^(680*n)≤B) (px : 0<x) (bound : x≤9*B) (odds : shortcutOddCount (680*n) x≤429*n) :
    0<shortcutStep^[680*n] x ∧ budget*shortcutStep^[680*n] x < B :=
  of_factor size px bound odds (extend large (factor k room) (by decide +kernel))
theorem endpoint {n B x : ℕ} (large : 82400 ≤ n) (size : 2^(680*n)≤B)
    (px : 0<x) (bound : x≤9*B) (odds : shortcutOddCount (680*n) x≤429*n) :
    0<shortcutStep^[680*n] x ∧ budget*shortcutStep^[680*n] x < B :=
  endpoint_of (k:=4120) (by decide +kernel) large size px bound odds

def floorSize : ℕ := period^90000
private theorem pp : 0<period := Nat.two_pow_pos _
private theorem gp : 0<gain := Nat.two_pow_pos _
private theorem pgt : 1<period := by decide +kernel
private theorem rgt : 2≤rest := by decide +kernel

private theorem split (n : ℕ) : gain^n*(gain*rest^(n+1))=period^(n+1) := by
  rw [←gain_rest,mul_pow,pow_succ gain];ring

/-- A period boundary includes the initial segment and the geometric sum of completed blocks. -/
private theorem grid (base : ℕ) (f : ℕ → ℕ) (small : ∀ X, f X≤X)
    (step : ∀ n ≥ base, ∀ X ≥ period^n,
      gain^n*f X ≤ gain^n*f (period^n)+6*X) (n : ℕ) :
    f (period^n) ≤ period^base+12*gain*rest^n := by
  induction n with
  | zero =>
    have h:=small (period^0)
    have p:=Nat.pow_pos pp (n:=base)
    simp only [pow_zero] at h ⊢
    omega
  | succ n ih =>
    by_cases low : n<base
    · have a := (small (period^(n+1))).trans (Nat.pow_le_pow_right pp (by omega : n+1≤base))
      omega
    have pg:=Nat.pow_pos gp (n:=n)
    have le : period^n ≤ period^(n+1) := Nat.pow_le_pow_right pp (by omega)
    have first := step n (by omega) _ le
    have put : f (period^(n+1)) ≤ f (period^n)+6*gain*rest^(n+1) := by
      apply Nat.le_of_mul_le_mul_left _ pg
      calc
        _ ≤ _ := first
        _ = _ := by rw [←split n];ring
    have double : 2*rest^n ≤ rest^(n+1) := by
      rw [pow_succ'];exact Nat.mul_le_mul_right _ rgt
    have thin:=Nat.mul_le_mul_left (6*gain) double
    nlinarith only [put,ih,thin]

/-- Bound the final partial block at its actual endpoint. -/
theorem power (base start : ℕ) (expand : 680*base≤646*start) (f : ℕ → ℕ) (small : ∀ X, f X≤X)
    (step : ∀ n ≥ base, ∀ X ≥ period^n,
      gain^n*f X ≤ gain^n*f (period^n)+6*X) {X : ℕ} (large : period^start ≤ X) :
    (f X)^20 ≤ constant*X^19 := by
  let n:=Nat.log period X
  have px : 0<X := (Nat.pow_pos pp (n:=start)).trans_le large
  have pn : start ≤ n := Nat.le_log_of_pow_le pgt large
  have base_le : base≤n := by omega
  have left : period^n ≤ X := Nat.pow_log_le_self _ px.ne'
  have right : X ≤ period^(n+1) := (Nat.lt_pow_succ_log_self pgt X).le
  have stepX:=step n (by omega) X left
  have init : period^base ≤ rest^n := by
    unfold rest period
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)
  have front:=grid base f small step n
  have powers : (rest^n)^20 ≤ X^19 := by
    calc
      _ = (rest^20)^n := by rw [←pow_mul,←pow_mul,Nat.mul_comm n]
      _ = (period^n)^19 := by rw [rest_pow,←pow_mul,←pow_mul,Nat.mul_comm 19]
      _ ≤ _ := Nat.pow_le_pow_left left 19
  by_cases most : f X ≤ 2*f (period^n)
  · have one : rest^n ≤ gain*rest^n := Nat.le_mul_of_pos_left _ gp
    have top : f X ≤ (26*gain)*rest^n := by nlinarith only [most,front,init,one]
    exact (Nat.pow_le_pow_left top 20).trans (by rw [mul_pow];exact Nat.mul_le_mul_left _ powers)
  · have minor:=Nat.mul_le_mul_left (gain^n) (by omega : 2*f (period^n)≤ f X)
    have price : gain^n*f X≤26*X := by nlinarith only [stepX,minor,Nat.zero_le X]
    have raised:=Nat.pow_le_pow_left price 20
    rw [mul_pow,mul_pow] at raised
    have fact : (gain^n)^20=period^n := by rw [←pow_mul,Nat.mul_comm n,pow_mul,gain_pow]
    have upper : X ≤ (gain^n)^20*gain^20 := by rw [fact,gain_pow];exact right.trans_eq (pow_succ ..)
    have scaled:=Nat.mul_le_mul_left ((26:ℕ)^20*X^19) upper
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pow_pos gp (n:=n)) (n:=20))
    change (gain^n)^20*(f X)^20 ≤ (gain^n)^20*((26*gain)^20*X^19)
    calc
      _ ≤ _ := raised
      _ = (26^20*X^19)*X := by ring
      _ ≤ _ := scaled
      _ = _ := by rw [mul_pow];ring


def Fails (b : ℕ) : Prop := ∀ j, ¬ (0<shortcutStep^[j] b ∧ 0<shortcutStep^[j] (9*b-1) ∧
  budget*shortcutStep^[j] b<b ∧ budget*shortcutStep^[j] (9*b-1)<b)
noncomputable def count (X : ℕ) : Finset ℕ := by classical exact (Icc 1 X).filter Fails
theorem count_mem {X b : ℕ} : b∈count X ↔ 1≤b ∧ b≤X ∧ Fails b := by classical simp [count];tauto
private theorem small (X : ℕ) : (count X).card≤X := by
  classical
  exact (card_filter_le ..).trans (by simp)
theorem partial_bound (n : ℕ) (large : 82400≤n) (X : ℕ) (room : period^n≤X) :
    gain^n*(count X).card ≤ gain^n*(count (period^n)).card+6*X := by
  classical
  have sub : count X ⊆ count (period^n) ∪ WholeParentRarePrefix.bad n X := by
    intro b hb
    obtain ⟨pos,hi,miss⟩:=count_mem.mp hb
    by_cases early : b≤period^n
    · exact mem_union_left _ (count_mem.mpr ⟨pos,early,miss⟩)
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨mem_Icc.mpr ⟨pos,hi⟩,?_⟩
      by_contra! good
      have big : 2^(680*n)≤b := by rw [pow_mul];exact (Nat.lt_of_not_ge early).le
      have one:=endpoint (B:=b) large big pos (show b≤9*b by omega) good.1
      have two:=endpoint (B:=b) large big (show 0<9*b-1 by omega) (by omega) good.2
      exact miss (680*n) ⟨one.1,two.1,one.2,two.2⟩
  have ub:=(card_le_card sub).trans (card_union_le ..)
  have sum:=Nat.mul_le_mul_left (gain^n) ub
  rw [Nat.mul_add] at sum
  have cap:=WholeParentRarePrefix.counts n X
  change gain^n*(WholeParentRarePrefix.bad n X).card ≤ 2*(X+1+2^(680*n)) at cap
  have size : 2^(680*n)≤X := by rw [pow_mul];exact room
  have pos:=Nat.two_pow_pos (680*n)
  omega
theorem saving {X : ℕ} (large : floorSize≤X) : (count X).card^20 ≤ constant*X^19 :=
  power 82400 90000 (by decide +kernel) (fun t=>(count t).card) small partial_bound large
theorem sparse (K : ℕ) {X : ℕ} (large : floorSize ≤ X) (room : K^20*constant ≤ X) :
    K*(count X).card ≤ X := by
  have pow : (K*(count X).card)^20 ≤ X^20 := by
    calc
      _ = K^20*(count X).card^20 := mul_pow .. 
      _ ≤ K^20*(constant*X^19) := Nat.mul_le_mul_left _ (saving large)
      _ = (K^20*constant)*X^19 := (Nat.mul_assoc ..).symm
      _ ≤ X*X^19 := Nat.mul_le_mul_right _ room
      _ = X^20 := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 20≠0)).mp pow
#print axioms sparse
#print axioms endpoint
#print axioms partial_bound
#print axioms saving
end CollatzConjecture.OriginalGapSaving
