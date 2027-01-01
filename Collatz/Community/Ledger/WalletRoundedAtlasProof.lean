import Collatz.Community.Ledger.WalletLadderWindows
namespace CollatzConjecture.WalletRoundedQuantitative
open PairedWalk (fraction words armAfter)
open WalletPairedWords (Arm)
noncomputable section
set_option exponentiation.threshold 2048
theorem ports {p q : Arm} {k h : ℕ} (rate : q.slope=3^k*p.slope)
    (pb : p.base<2^h) (qb : q.base<2^h) (d : ℕ) :
    (d.sqrt:ℝ)*(1-fraction p q d) ≤ 2^424*(13*k+6*h+38:ℕ) := by
  let c:ℤ:=(q.base:ℤ)-(3:ℤ)^k*(p.base:ℤ)
  have rel : PairedWalk.Holds (k,c) p q := by
    intro n;dsimp only [WalletPairedWords.val];rw [rate];dsimp only [c];push_cast;ring
  have prod : 3^k*p.base<2^(h+2*k) := by
    calc _ < 3^k*2^h := Nat.mul_lt_mul_of_pos_left pb (by positivity)
         _  ≤  4^k*2^h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) k)
         _ = _ := by rw [pow_add,pow_mul];ring
  have qsmall : q.base<2^(h+2*k) := qb.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have small : c.natAbs<2^(h+2*k) := by
    have l:(q.base:ℤ)<(2:ℤ)^(h+2*k):=by exact_mod_cast qsmall
    have u:(3:ℤ)^k*(p.base:ℤ)<(2:ℤ)^(h+2*k):=by exact_mod_cast prod
    have z:0 ≤ (3:ℤ)^k*(p.base:ℤ):=by positivity
    have ab : |c|<(2:ℤ)^(h+2*k) := by apply abs_lt.mpr;dsimp only [c];omega
    rw [←Int.natCast_natAbs] at ab;exact_mod_cast ab
  have a : (d.sqrt:ℝ)*(1-fraction p q d) ≤ 2^424*(k+6*((h+2*k).sqrt+1)+32:ℕ) := by
    rw [PairedWalk.fraction,PairedWalk.exact_count rel,mul_div_cancel_left₀ _ (show (2:ℝ)^d≠0 by positivity),sub_sub_cancel]
    exact WalletUniformOffset.tail small d
  have lim : k+6*((h+2*k).sqrt+1)+32 ≤ 13*k+6*h+38 := by have:=Nat.sqrt_le_self (h+2*k);omega
  exact a.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lim) (by positivity))

theorem raw (i j u v a b s h d : ℕ) (odd : Odd s) (ab : a<2^h) (bb : b<2^h) :
    let op : Odd (3^u*s):=((by decide : Odd (3:ℕ)).pow).mul odd
    let oq : Odd (3^v*s):=((by decide : Odd (3:ℕ)).pow).mul odd
    let p:=armAfter i a (3^u*s) op
    let q:=armAfter j b (3^v*s) oq
    (d.sqrt:ℝ)*(1-fraction p q d) ≤ 2^424*(19*(i+j)+13*(u+v)+6*h+38:ℕ) := by
  intro op oq p q
  let A:=shortcutOddCount i a+u
  let B:=shortcutOddCount j b+v
  have sa : p.slope=3^A*s := by dsimp [p,A,armAfter];rw [pow_add];ring
  have sb : q.slope=3^B*s := by dsimp [q,B,armAfter];rw [pow_add];ring
  have cap (l r : ℕ) (h0 : r<2^h) (n : l  ≤  i+j) : shortcutStep^[l] r<2^(h+(i+j)) := by
    apply (WalletLadderBridge.after_bound l r).trans_lt
    calc _ < 2^l*2^h := Nat.mul_lt_mul_of_pos_left h0 (by positivity)
         _  ≤  2^(i+j)*2^h := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) n)
         _ = _ := by rw [pow_add 2 h];ring
  have pb : p.base<2^(h+(i+j)) := cap i a ab (by omega)
  have qb : q.base<2^(h+(i+j)) := cap j b bb (by omega)
  have aa : A ≤ i+u := Nat.add_le_add_right (shortcutOddCount_le ..) u
  have ba : B ≤ j+v := Nat.add_le_add_right (shortcutOddCount_le ..) v
  rcases le_total A B with le|le
  · have eq : q.slope=3^(B-A)*p.slope := by rw [sa,sb,←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel le]
    have lim : 13*(B-A)+6*(h+(i+j))+38 ≤ 19*(i+j)+13*(u+v)+6*h+38 := by omega
    exact (ports eq pb qb d).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lim) (by positivity))
  · have eq : p.slope=3^(A-B)*q.slope := by rw [sa,sb,←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel le]
    have lim : 13*(A-B)+6*(h+(i+j))+38 ≤ 19*(i+j)+13*(u+v)+6*h+38 := by omega
    have swap : fraction p q d=fraction q p d := by unfold fraction;rw [PairedWalk.swap_count]
    rw [swap]
    exact (ports eq qb pb d).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lim) (by positivity))
#print axioms ports
#print axioms raw
end
end CollatzConjecture.WalletRoundedQuantitative

namespace CollatzConjecture.WalletRoundedPeriod
noncomputable section
open scoped Classical
open PairedWalk (fraction words hits)
def missing (p q : WalletPairedWords.Arm) (d : ℕ) : Finset ℕ :=
  Finset.range (2^d) \ words p q d

theorem missing_card (p q : WalletPairedWords.Arm) (d : ℕ) :
    ((missing p q d).card : ℝ) = 2^d*(1-fraction p q d) := by
  have sub : words p q d ⊆ Finset.range (2^d) := Finset.filter_subset _ _
  have le:=Finset.card_le_card sub
  rw [Finset.card_range] at le
  unfold missing
  rw [Finset.card_sdiff_of_subset sub,Finset.card_range,Nat.cast_sub le,fraction,PairedWalk.count]
  push_cast;field_simp

def guards (S _d J : ℕ) (bad : ℕ → ℕ → Finset ℕ) : Finset ℕ :=
  (Finset.range S).biUnion fun r => ((Finset.range J).biUnion (bad r)).image (fun u => r+S*u)

theorem count {S d J : ℕ} {bad : ℕ → ℕ → Finset ℕ} {K : ℝ}
    (bound : ∀r<S,∀j<J,(d.sqrt:ℝ)*((bad r j).card:ℝ) ≤ K*2^d) :
    (d.sqrt:ℝ)*((guards S d J bad).card:ℝ) ≤ K*J*((S:ℝ)*2^d) := by
  let rows r := (Finset.range J).biUnion (bad r)
  have first : (guards S d J bad).card ≤ ∑ r∈Finset.range S,(rows r).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
  have all : (guards S d J bad).card ≤ ∑ r∈Finset.range S,∑j∈Finset.range J,(bad r j).card :=
    first.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
  have real : ((guards S d J bad).card:ℝ) ≤ ∑ r∈Finset.range S,∑j∈Finset.range J,((bad r j).card:ℝ) := by exact_mod_cast all
  calc
    _ ≤ (d.sqrt:ℝ)*(∑ r∈Finset.range S,∑j∈Finset.range J,((bad r j).card:ℝ)) :=
      mul_le_mul_of_nonneg_left real (by positivity)
    _ = ∑ r∈Finset.range S,∑j∈Finset.range J,(d.sqrt:ℝ)*((bad r j).card:ℝ) := by simp only [Finset.mul_sum]
    _ ≤ ∑ _r∈Finset.range S,∑_j∈Finset.range J,K*2^d := by
      apply Finset.sum_le_sum;intro r hr;apply Finset.sum_le_sum;intro j hj
      exact bound r (Finset.mem_range.mp hr) j (Finset.mem_range.mp hj)
    _ = _ := by simp;ring

theorem cover {S d J : ℕ} (pos : 0<S) {bad : ℕ → ℕ → Finset ℕ} {E : ℕ → Prop}
    (fail : ∀x,E x → ∃j<J,(x/S)%2^d ∈ bad (x%S) j) {x : ℕ} (ex : E x) :
    x%(S*2^d) ∈ guards S d J bad := by
  obtain ⟨j,jlt,hit⟩:=fail x ex
  have rlt:=Nat.mod_lt x pos
  have ult:=Nat.mod_lt (x/S) (show 0<2^d by positivity)
  have h:=Nat.mod_add_div x S
  have k:=Nat.mod_add_div (x/S) (2^d)
  have small : x%S+S*((x/S)%2^d)<S*2^d := by
    have y:=Nat.mul_le_mul_left S (Nat.succ_le_of_lt ult)
    rw [Nat.mul_succ] at y;omega
  have eq : x=x%S+S*((x/S)%2^d)+(S*2^d)*((x/S)/2^d) := by
    calc _ = x%S+S*(x/S) := h.symm
         _ = _ := by
           conv_lhs => rw [←k]
           ring
  apply Finset.mem_biUnion.mpr
  refine ⟨x%S,Finset.mem_range.mpr rlt,Finset.mem_image.mpr ⟨(x/S)%2^d,
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr jlt,hit⟩,?_⟩⟩
  conv_rhs => rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]

theorem interval {S d J : ℕ} (pos : 0<S) {bad : ℕ → ℕ → Finset ℕ} {E : ℕ → Prop} {K : ℝ}
    (nonneg : 0≤K) (bound : ∀r<S,∀j<J,(d.sqrt:ℝ)*((bad r j).card:ℝ) ≤ K*2^d)
    (fail : ∀x,E x → ∃j<J,(x/S)%2^d ∈ bad (x%S) j) (a I : ℕ) (long : S*2^d≤I) :
    (d.sqrt:ℝ)*(hits E a I:ℝ) ≤ 2*K*J*I := by
  let P:=S*2^d
  have pp : 0<P := by unfold P;positivity
  have h:=PairedWalk.residue_cap pp (guards S d J bad) (fun _ hx=>cover pos fail hx) a I
  have real : (hits E a I:ℝ) ≤ ((guards S d J bad).card:ℝ)*(I/P+1:ℕ) := by exact_mod_cast h
  have n : P*(I/P+1)≤2*I := by
    have q:=Nat.mul_div_le I P;change P≤I at long;rw [Nat.mul_add,Nat.mul_one];omega
  have cap : (P:ℝ)*(I/P+1:ℕ)≤2*(I:ℝ) := by exact_mod_cast n
  have c : (d.sqrt:ℝ)*((guards S d J bad).card:ℝ) ≤ K*J*(P:ℝ) := by
    simpa only [P,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using count bound
  calc
    _ ≤ (d.sqrt:ℝ)*(((guards S d J bad).card:ℝ)*(I/P+1:ℕ)) := mul_le_mul_of_nonneg_left real (by positivity)
    _ = ((d.sqrt:ℝ)*((guards S d J bad).card:ℝ))*(I/P+1:ℕ) := by ring
    _ ≤ (K*J*(P:ℝ))*(I/P+1:ℕ) := mul_le_mul_of_nonneg_right c (by positivity)
    _ ≤ (K*J)*(2*I) := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left cap (by positivity)
    _ = _ := by ring
#print axioms count
#print axioms cover
#print axioms interval
end
end CollatzConjecture.WalletRoundedPeriod

namespace CollatzConjecture.WalletRoundedAtlas
open PairedWalk (armAfter after_val fraction words hits)
open WalletRoundedPeriod (missing)
local notation "T" => shortcutStep
noncomputable section
open scoped Classical
set_option exponentiation.threshold 2048
def failure (S J d i j u v : ℕ) (s : ℕ→ℕ) (a b : ℕ→ℕ→ℕ) (x : ℕ) : Prop :=
  ∃l<J, T^[d+i] (a (x%S) l+2^i*(3^u*s l)*(x/S))≠
    T^[d+j] (b (x%S) l+2^j*(3^v*s l)*(x/S))

theorem finite {S J d i j u v h : ℕ} (sp : 0<S) (s : ℕ→ℕ) (odd : ∀l,Odd (s l))
    (a b : ℕ→ℕ→ℕ) (pb : ∀r<S,∀l<J,a r l<2^h) (qb : ∀r<S,∀l<J,b r l<2^h)
    (origin length : ℕ) (long : S*2^d≤length) :
    (d.sqrt:ℝ)*(hits (failure S J d i j u v s a b) origin length:ℝ) ≤
      2*(2^424*(19*(i+j)+13*(u+v)+6*h+38:ℕ):ℝ)*J*length := by
  let p r l := armAfter i (a r l) (3^u*s l) (((by decide:Odd (3:ℕ)).pow).mul (odd l))
  let q r l := armAfter j (b r l) (3^v*s l) (((by decide:Odd (3:ℕ)).pow).mul (odd l))
  let bad r l := missing (p r l) (q r l) d
  have cap (r : ℕ) (rg : r<S) (l : ℕ) (lg : l<J) :
      (d.sqrt:ℝ)*((bad r l).card:ℝ) ≤ (2^424*(19*(i+j)+13*(u+v)+6*h+38:ℕ):ℝ)*2^d := by
    rw [show bad r l=missing (p r l) (q r l) d by rfl,WalletRoundedPeriod.missing_card,
      show (d.sqrt:ℝ)*(2^d*(1-fraction (p r l) (q r l) d))=
        ((d.sqrt:ℝ)*(1-fraction (p r l) (q r l) d))*2^d by ring]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact WalletRoundedQuantitative.raw i j u v (a r l) (b r l) (s l) h d (odd l) (pb r rg l lg) (qb r rg l lg)
  apply WalletRoundedPeriod.interval sp (bad:=bad) (by positivity) cap _ origin length long
  rintro x ⟨l,hl,miss⟩
  refine ⟨l,hl,Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩⟩
  intro mem
  have w:=(Finset.mem_filter.mp mem).2 ((x/S)/2^d)
  rw [Nat.mod_add_div] at w
  change T^[d] (WalletPairedWords.val (p (x%S) l) (x/S))=T^[d] (WalletPairedWords.val (q (x%S) l) (x/S)) at w
  dsimp only [p,q] at w
  rw [after_val,after_val,←Function.iterate_add_apply,←Function.iterate_add_apply] at w
  exact miss w
#print axioms finite
end
end CollatzConjecture.WalletRoundedAtlas
