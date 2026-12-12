import Collatz.Community.Ledger.TriplingFullHorizonBallotCensus
import Collatz.Community.Ledger.TriplingResistantTwoBlockNative

/-!
# One-block tail on sparse source row 17311

The physical row has B = 8n+2. The conditional counting argument for the
original R₂ residual needs this finite bound on genuine live n whose lower
bank pays. We use the original wallet witness in ResistantTwoBlockNative
and the accepted ballot recurrence. All three finite steps are in this
file so consumers need only the two established native dependencies.
-/

namespace CollatzConjecture.FullHorizonOccupancy
open Finset

/-- On a dyadic shell, one odd residue permits at most one point for each
length-j parity class as soon as the product modulus spans the shell. Each
live point then gives a distinct word above the original prefix barrier. -/
theorem live_odd_class_ballot (m j Q r : ℕ) (jm : j ≤ m)
    (cop : Nat.Coprime 2 Q) (wide : 2^m ≤ 2^j*Q) [DecidablePred Live] :
    ((Ico (2^m) (2^(m+1))).filter (fun n => Live n ∧ n ≡ r [MOD Q])).card ≤
      ∑ k ∈ range (j+1), ballotCount dyadicBarrier j k := by
  rw [←dyadic_ballot_total]
  let f : ℕ → ℕ := fun n => 2^j + n % 2^j
  apply card_le_card_of_injOn f
  · intro n hn
    obtain ⟨hin,hlive,_⟩ := mem_filter.mp hn
    have res : f n ≡ n [MOD 2^j] := by
      change (2^j+n%2^j)%2^j=n%2^j
      rw [Nat.add_mod_left,Nat.mod_mod]
    have low := (mem_Ico.mp hin).1
    have rem := Nat.mod_lt n (by positivity : 0<(2:ℕ)^j)
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by dsimp [f];omega,?_⟩,prefixPass_of_all _ _ _ ?_⟩
    · dsimp [f]
      rw [pow_succ,Nat.mul_two]
      omega
    · intro i _ ij
      have slope := slope_eq_of_modEq (res.of_dvd (pow_dvd_pow 2 ij))
      simp only [shortcutSlope_eq_three_pow] at slope
      have count := Nat.pow_right_injective (by decide : 2 ≤ 3) slope
      rw [count]
      exact decide_eq_true (dyadic_live_prefix_barrier low hlive (ij.trans jm))
  · intro x hx y hy eqn
    obtain ⟨xin,_,xc⟩ := mem_filter.mp hx
    obtain ⟨yin,_,yc⟩ := mem_filter.mp hy
    have binary : x ≡ y [MOD 2^j] := Nat.add_left_cancel (show 2^j+x%2^j=2^j+y%2^j from eqn)
    have same := (Nat.modEq_and_modEq_iff_modEq_mul (cop.pow_left j)).mp
      ⟨binary,xc.trans yc.symm⟩
    obtain ⟨xl,xh⟩ := mem_Ico.mp xin
    obtain ⟨yl,yh⟩ := mem_Ico.mp yin
    rw [pow_succ,Nat.mul_two] at xh yh
    exact Nat.le_antisymm (same.le_of_lt_add (by omega)) (same.symm.le_of_lt_add (by omega))

/-- Choose the cut by flooring the binary logarithm of the odd modulus.
Consequently there is no multiplicity loss, including at shell endpoints. -/
theorem live_odd_modulus_ballot (m Q r : ℕ) (cop : Nat.Coprime 2 Q)
    (qp : 0<Q) [DecidablePred Live] :
    let j := m - Q.log2
    ((Ico (2^m) (2^(m+1))).filter (fun n => Live n ∧ n ≡ r [MOD Q])).card ≤
      ∑ k ∈ range (j+1), ballotCount dyadicBarrier j k := by
  apply live_odd_class_ballot _ _ _ _ (Nat.sub_le ..) cop
  by_cases h : Q.log2 ≤ m
  · calc
      2^m = 2^(m-Q.log2) * 2^Q.log2 := by rw [←pow_add,Nat.sub_add_cancel h]
      _ ≤ 2^(m-Q.log2) * Q := Nat.mul_le_mul_left _ ((Nat.le_log2 qp.ne').mp le_rfl)
  · rw [Nat.sub_eq_zero_of_le (by omega : m≤Q.log2),pow_zero,one_mul]
    exact (Nat.le_log2 qp.ne').mp (by omega)

#print axioms live_odd_class_ballot
#print axioms live_odd_modulus_ballot
end CollatzConjecture.FullHorizonOccupancy

namespace CollatzConjecture.TriplingSparseOneBlockTax

private theorem wallet_rectangle {B Z d h u y : ℕ} (base : B≤Z) (up : 0<u) (yp : 0<y)
    (dy : y+1=2^h*u) (ter : 3^h*u=2^d*Z+1) (fee : 196609*y≤B) :
    d<h ∧ h≤(B+1).log2 := by
  have low : y<B := by omega
  have wr : 2^h≤B+1 := by
    calc 2^h=2^h*1 := by simp
         _ ≤ 2^h*u := Nat.mul_le_mul_left _ up
         _ = y+1 := dy.symm
         _ ≤ _ := by omega
  have height : h≤(B+1).log2 := by
    by_contra! bad
    have back := (Nat.log2_lt (by omega : B+1≠0)).mp bad
    omega
  refine ⟨?_,height⟩
  by_contra! bad
  have growth : (4:ℕ)^h*Z < 4^h*(y+1) := calc
    _ = 2^h*(2^h*Z) := by rw [show (4:ℕ)=2*2 by decide,mul_pow];ring
    _ ≤ 2^h*(2^d*Z) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) bad))
    _ < 2^h*(2^d*Z+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = 3^h*(y+1) := by rw [←ter,dy];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
  have := Nat.lt_of_mul_lt_mul_left growth
  omega

private theorem small_impossible {h : ℕ} (large : 4≤h) : h+3≤3^(h-1) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le large
  induction i with
  | zero => decide
  | succ i ih =>
    rw [show 4+(i+1)-1=(4+i-1)+1 by omega,pow_succ]
    omega

/-- The original lower single-block bank on a negative-eight center needs a
large doubling count, and even its least possible height fixes a residue.
There is one residue per doubling count irrespective of how many heights pay. -/
theorem lower_wallet_tail {q B : ℕ} (phase : 3^q ∣ B+8)
    (paid : ResistantTwoBlockNative.Buys B B) :
    ∃ d, 3^(q-1) ≤ d+3 ∧ d < (B+1).log2 ∧ 3^(d+1) ∣ 2^d*B+1 := by
  obtain ⟨d,h,u,y,up,yp,dy,ter,fee⟩ := paid
  obtain ⟨dh,cap⟩ := wallet_rectangle le_rfl up yp dy ter fee
  have d3 : 3^h ∣ 2^d*B+1 := ⟨u,ter.symm⟩
  have tax := ResistantTwoBlockNative.Single.order_constraint (c:=3) phase d3
  have necessary := Nat.le_of_dvd (by omega : 0<d+3) tax
  have h4 : 4≤h := by
    by_contra! no
    have small := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (show h≤3 by omega)
    have ub : u≤y+1 := dy ▸ Nat.le_mul_of_pos_left u (by positivity)
    have bcap : B≤2^d*B := Nat.le_mul_of_pos_left B (by positivity)
    have thin := Nat.mul_le_mul_right u small
    norm_num at thin
    omega
  have qh : q≤h := by
    by_contra! no
    rw [Nat.min_eq_right (by omega : h≤q)] at necessary
    have wide := small_impossible h4
    omega
  rw [Nat.min_eq_left qh] at necessary
  exact ⟨d,necessary,by omega,(pow_dvd_pow 3 dh).trans d3⟩

/-- On original row 17311 all parents passing the same necessary divisibility
at doubling count d have the same source residue modulo 3^(d+1). -/
theorem source_lifts_unique (d x y : ℕ) (hx : 3^(d+1) ∣ 2^d*(8*x+2)+1)
    (hy : 3^(d+1) ∣ 2^d*(8*y+2)+1) : x≡y [MOD 3^(d+1)] := by
  have agree := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hy).symm
  have scaled := Nat.ModEq.add_right_cancel' 1 agree
  have cop := ((by decide : Nat.Coprime 3 2).pow_left (d+1)).pow_right d
  have simple := Nat.ModEq.cancel_left_of_coprime cop scaled
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 3 8).pow_left (d+1))
    (Nat.ModEq.add_right_cancel' 2 simple)

#print axioms lower_wallet_tail
#print axioms source_lifts_unique
end CollatzConjecture.TriplingSparseOneBlockTax

namespace CollatzConjecture.TriplingSparseBankFiniteTail
open Finset FullHorizonOccupancy TriplingSparseOneBlockTax

private theorem class_card (m Q r : ℕ) :
    ((Ico (2^m) (2^(m+1))).filter (fun n => n ≡ r [MOD Q])).card ≤ 2^(m+1)/Q+1 := by
  rw [←card_range (2^(m+1)/Q+1)]
  apply card_le_card_of_injOn (fun n => n/Q)
  · intro n hn
    have h := (mem_Ico.mp (mem_filter.mp hn).1).2
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h.le))
  · intro n hn y hy same
    have eqn := (mem_filter.mp hn).2.trans (mem_filter.mp hy).2.symm
    change n/Q=y/Q at same
    change n%Q=y%Q at eqn
    calc
      n = n%Q+Q*(n/Q) := (Nat.mod_add_div ..).symm
      _ = y%Q+Q*(y/Q) := by rw [eqn,same]
      _ = y := Nat.mod_add_div ..

/-- Finite ballot and size bounds for the *actual paid lower bank* at the
original wallet, on the source shell for row 17311. -/
theorem paid_tail_shell (m q : ℕ) [DecidablePred Live]
    [DecidablePred (fun n => ResistantTwoBlockNative.Buys (8*n+2) (8*n+2))] :
    ((Ico (2^m) (2^(m+1))).filter (fun n => Live n ∧
      3^q ∣ (8*n+2)+8 ∧ ResistantTwoBlockNative.Buys (8*n+2) (8*n+2))).card ≤
    ∑ d ∈ Ico (3^(q-1)-3) (8*2^(m+1)+3).log2,
      let Q := 3^(d+1)
      let j := m-Q.log2
      min (2^(m+1)/Q+1) (∑ k ∈ range (j+1), ballotCount dyadicBarrier j k) := by
  classical
  let S := Ico (2^m) (2^(m+1))
  let D := Ico (3^(q-1)-3) (8*2^(m+1)+3).log2
  let A := fun d : ℕ => S.filter (fun n => Live n ∧ 3^(d+1) ∣ 2^d*(8*n+2)+1)
  have cover : (S.filter (fun n => Live n ∧
      3^q ∣ (8*n+2)+8 ∧ ResistantTwoBlockNative.Buys (8*n+2) (8*n+2))) ⊆ D.biUnion A := by
    intro n hn
    obtain ⟨ins,live,phase,buy⟩ := mem_filter.mp hn
    obtain ⟨d,lower,upper,condition⟩ := lower_wallet_tail phase buy
    have top := (mem_Ico.mp ins).2
    have size : (8*n+2+1).log2 ≤ (8*2^(m+1)+3).log2 := by
      apply (Nat.le_log2 (by omega : 8*2^(m+1)+3≠0)).mpr
      exact (Nat.log2_self_le (by omega : 8*n+2+1≠0)).trans (by omega)
    exact mem_biUnion.mpr ⟨d,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨ins,live,condition⟩⟩
  refine (card_le_card cover).trans ((card_biUnion_le.trans ?_))
  apply sum_le_sum
  intro d _
  by_cases empty : A d=∅
  · simp [empty]
  · obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    let Q := 3^(d+1)
    let j := m-Q.log2
    have uni {n : ℕ} (hn : n ∈ A d) : n ≡ x [MOD Q] :=
      source_lifts_unique d n x (mem_filter.mp hn).2.2 (mem_filter.mp hx).2.2
    have simple : A d ⊆ S.filter (fun n => n ≡ x [MOD Q]) := by
      intro n hn; exact mem_filter.mpr ⟨(mem_filter.mp hn).1,uni hn⟩
    have live : A d ⊆ S.filter (fun n => Live n ∧ n ≡ x [MOD Q]) := by
      intro n hn; exact mem_filter.mpr ⟨(mem_filter.mp hn).1,(mem_filter.mp hn).2.1,uni hn⟩
    exact le_min ((card_le_card simple).trans (class_card m Q x))
      ((card_le_card live).trans (live_odd_modulus_ballot m Q x
        ((by decide : Nat.Coprime 2 3).pow_right _) (by dsimp [Q];positivity)))

#print axioms paid_tail_shell
end CollatzConjecture.TriplingSparseBankFiniteTail
