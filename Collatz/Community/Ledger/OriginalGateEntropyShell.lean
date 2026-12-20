import Collatz.Community.Ledger.OriginalGateEntropyMoment
namespace CollatzConjecture.OriginalGateEntropyShell
open Finset
open OriginalEntropyFamily (rate dim)
open private coeff commute from Collatz.Community.Ledger.OriginalEntropyFamily
set_option maxHeartbeats 5000000
def kept (keep : ℕ→Prop) [DecidablePred keep] (N : ℕ):=(range N).filter keep

private theorem shellCover (keep : ℕ→Prop) [DecidablePred keep]
    (blocks : ℕ→ℕ→Finset ℕ)
    (pass : ∀ {n lo v}, v<2^(20*n) → (lo+v).log2/20=n → 2^(20*n) ∣ lo → keep (lo+v) → v∈blocks n lo)
    (h : ℕ) :
    kept keep (2^(h+1)) ⊆ kept keep (2^h) ∪
      (range (2^(h%20))).biUnion (fun j=>
        (blocks (h/20) (2^h+j*2^(20*(h/20)))).image (fun v=>2^h+j*2^(20*(h/20))+v)) :=by
  intro x hx
  obtain ⟨upper,hit⟩:=mem_filter.mp hx
  have high:=mem_range.mp upper
  by_cases small : x<2^h
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr small,hit⟩)
  have low:=Nat.le_of_not_gt small
  have xp : 0<x :=(Nat.two_pow_pos h).trans_le low
  have logeq : x.log2=h :=by
    have l:=(Nat.le_log2 xp.ne').mpr low
    by_contra ne
    exact high.not_ge ((Nat.pow_le_pow_right (by decide) (show h+1≤x.log2 by omega)).trans (Nat.log2_self_le xp.ne'))
  let M:=2^(20*(h/20))
  have pos : 0<M:=Nat.two_pow_pos _
  have split : 2^(h%20)*M=2^h :=by rw [←pow_add];congr 1;omega
  let j:=(x-2^h)/M
  let v:=(x-2^h)%M
  have form : 2^h+j*M+v=x :=by
    have eq:=Nat.mod_add_div (x-2^h) M
    change 2^h+(x-2^h)/M*M+(x-2^h)%M=x
    rw [Nat.mul_comm];omega
  have jcap : j<2^(h%20) :=by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [split,pow_succ] at *
    omega
  have member : v∈blocks (h/20) (2^h+j*M) :=pass (Nat.mod_lt _ pos) (by rw [form,logeq]) (by
    apply dvd_add
    · exact ⟨2^(h%20),by rw [Nat.mul_comm,split]⟩
    · exact dvd_mul_left _ _) (by rwa [form])
  exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_range.mpr jcap,mem_image.mpr ⟨v,member,form⟩⟩)

private theorem rounded {r : ℝ} (low : 3/2≤r) (h : ℕ) :
    (2:ℝ)^(h%20)*r^(20*(h/20)) ≤ 256*r^h :=by
  have pos : 0<r :=by linarith
  let d:=h%20
  have dsmall : d≤19:=by dsimp [d];omega
  have q : (2:ℝ)≤(4/3)*r:=by linarith
  have a:=pow_le_pow_left₀ (by norm_num) q d
  rw [mul_pow] at a
  have t : (4/3:ℝ)^d≤256 :=(pow_le_pow_right₀ (by norm_num) dsmall).trans (by norm_num)
  have mul:=mul_le_mul_of_nonneg_right (a.trans (mul_le_mul_of_nonneg_right t (pow_nonneg pos.le d))) (pow_nonneg pos.le (20*(h/20)))
  change (2:ℝ)^d*r^(20*(h/20))≤256*r^h
  simpa only [mul_assoc,←pow_add,show d+20*(h/20)=h by dsimp [d];omega] using mul

theorem count {τ C : ℝ} (lo : 0≤τ) (hi : τ≤1) (factor : 1≤C)
    (keep : ℕ→Prop) [DecidablePred keep] (blocks : ℕ→ℕ→Finset ℕ)
    (pass : ∀ {n start v}, v<2^(20*n) → (start+v).log2/20=n → 2^(20*n) ∣ start → keep (start+v) → v∈blocks n start)
    (bound : ∀ {n start}, 2^(20*n) ≤ start → ((blocks n start).card:ℝ)≤C*(rate τ)^(20*n))
    (h : ℕ) : ((kept keep (2^h)).card:ℝ)≤512*C*(rate τ)^h :=by
  have rr:=(coeff lo hi).2
  have rp : 0<rate τ:=by linarith
  induction h with
  | zero=>
    have raw : (kept keep 1).card≤1 :=(card_le_card (filter_subset _ _)).trans_eq (card_range _)
    have recast : ((kept keep 1).card:ℝ)≤1 :=by exact_mod_cast raw
    norm_num only [pow_zero,mul_one]
    linarith
  | succ h ih=>
    let n:=h/20
    let M:=2^(20*n)
    let K:=2^(h%20)
    let piece (j : ℕ):=(blocks n (2^h+j*M)).image (fun v=>2^h+j*M+v)
    have size : M≤2^h :=Nat.pow_le_pow_right (by decide) (by dsimp [n];omega)
    have one (j : ℕ) : ((piece j).card:ℝ)≤C*(rate τ)^(20*n) :=by
      have img : (piece j).card≤(blocks n (2^h+j*M)).card :=card_image_le
      have le : M≤2^h+j*M:=by omega
      exact (show ((piece j).card:ℝ)≤(blocks n (2^h+j*M)).card by exact_mod_cast img).trans (bound le)
    have total : ((kept keep (2^(h+1))).card:ℝ)≤(kept keep (2^h)).card+∑ j∈range K,((piece j).card:ℝ) :=by
      exact_mod_cast (card_le_card (shellCover keep blocks pass h)).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
    have tail : (∑ j∈range K,((piece j).card:ℝ))≤K*(C*(rate τ)^(20*n)) :=by
      simpa using sum_le_sum (s:=range K) (g:=fun _=>C*(rate τ)^(20*n)) (fun j _=>one j)
    have rnd:=mul_le_mul_of_nonneg_left (rounded rr h) (show 0≤C by linarith)
    have blk : (K:ℝ)*(C*(rate τ)^(20*n))≤256*C*(rate τ)^h :=by
      dsimp [K,n];push_cast; nlinarith only [rnd]
    have growth:=mul_le_mul_of_nonneg_right rr (show 0≤C*(rate τ)^h by positivity)
    rw [pow_succ (rate τ)]
    nlinarith only [total,ih,tail,blk,growth]

theorem all_sizes {τ C : ℝ} (lo : 0≤τ) (hi : τ≤1) (factor : 1≤C)
    (keep : ℕ→Prop) [DecidablePred keep] (blocks : ℕ→ℕ→Finset ℕ)
    (pass : ∀ {n start v}, v<2^(20*n) → (start+v).log2/20=n → 2^(20*n) ∣ start → keep (start+v) → v∈blocks n start)
    (bound : ∀ {n start}, 2^(20*n) ≤ start → ((blocks n start).card:ℝ)≤C*(rate τ)^(20*n))
    {N : ℕ} (pos : 0<N) : ((kept keep N).card:ℝ)≤512*C*(2*(N:ℝ))^(dim τ) :=by
  have rr:=(coeff lo hi).2
  have rp : 0<rate τ:=by linarith
  have dnon : 0≤dim τ :=div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  have eq : (2:ℝ)^(dim τ)=rate τ :=by
    rw [Real.rpow_def_of_pos (by norm_num)]
    unfold dim
    have e : Real.log 2*(Real.log (rate τ)/Real.log 2)=Real.log (rate τ) :=by field_simp [ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2))]
    rw [e,Real.exp_log rp]
  let h:=N.log2+1
  have low : 2^h≤2*N :=by unfold h;rw [pow_succ];simpa only [Nat.mul_comm] using Nat.mul_le_mul_right 2 (Nat.log2_self_le pos.ne')
  have high : N<2^h :=Nat.lt_log2_self
  have inc : kept keep N⊆kept keep (2^h) :=fun _ hx=>mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp (mem_filter.mp hx).1).trans high),(mem_filter.mp hx).2⟩
  have ans:=(show ((kept keep N).card:ℝ)≤(kept keep (2^h)).card by exact_mod_cast card_le_card inc).trans (count lo hi factor keep blocks pass bound h)
  rw [←eq,←commute (by norm_num)] at ans
  exact ans.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by exact_mod_cast low) dnon) (by positivity))
#print axioms all_sizes
end CollatzConjecture.OriginalGateEntropyShell
