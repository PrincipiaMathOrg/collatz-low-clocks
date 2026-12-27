import Collatz.Community.Ledger.WalletInverseConditional
namespace CollatzConjecture.WalletInverseFirstPrice
open WalletInverseSquare (Hit Direct oddMoves)
open WalletInverseConditional (W)
open scoped Classical
local notation "T" =>shortcutStep
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
def X (t : ℕ) :=823259+1594323*t
def B (t : ℕ) :=256978+497664*t
def Physical (h t : ℕ) : Prop :=∃ n j : ℕ, n≤2*B t ∧ j≤h ∧ T^[j] n=X t

theorem grow (j n : ℕ) : 2^j*(T^[j] n+1) ≤ 3^(oddMoves n j)*n + 3^j :=by
  induction j with
  | zero =>simp [oddMoves]
  | succ j ih =>
    let m:=T^[j] n
    rw [Function.iterate_succ_apply']
    change 2^(j+1)*(T m+1) ≤ 3^(oddMoves n j+if Even m then 0 else 1)*n+3^(j+1)
    change 2^j*(m+1)≤_ at ih
    by_cases ev: Even m
    · have step : 2*(T m+1)=m+2 :=by
        unfold shortcutStep;rw [if_pos ev];obtain ⟨u,eq⟩:=ev;omega
      have small : (2:ℕ)^j≤3^j :=Nat.pow_le_pow_left (by decide) _
      simp only [if_pos ev,Nat.add_zero,pow_succ]
      calc
        _ = 2^j*(m+2) :=by rw [←step];ring
        _ = 2^j*(m+1)+2^j :=by ring
        _ ≤ (3^oddMoves n j*n+3^j)+3^j :=Nat.add_le_add ih small
        _ ≤ _ :=by omega
    · have step : 2*(T m+1)=3*(m+1) :=by
        unfold shortcutStep;rw [if_neg ev];rw [Nat.even_iff] at ev;omega
      simp only [if_neg ev,pow_succ]
      calc
        _ = 3*(2^j*(m+1)) :=by rw [show 3*(2^j*(m+1))=2^j*(3*(m+1)) by ring,←step];ring
        _ ≤ _ :=by nlinarith only [ih]

theorem affordable {h t : ℕ} (large : 3^h≤243*t) (hp : Physical h t) :
    Direct h (4096/6561) (X t) :=by
  obtain ⟨n,j,pay,clk,eq⟩:=hp
  refine ⟨n,j,clk,eq,?_⟩
  have size:=grow j n
  rw [eq] at size
  have mon: (3:ℕ)^j≤3^h:=Nat.pow_le_pow_right (by decide) clk
  have bound : n≤513956+995328*t :=by unfold B at pay;omega
  have up := Nat.mul_le_mul_left (3^oddMoves n j) bound
  have rate : 6561*2^j≤4096*3^(oddMoves n j) :=by
    by_contra! bad
    have slope : 995328*3^(oddMoves n j)+243≤1594323*2^j :=by omega
    have os := Nat.mul_le_mul_right t slope
    have constant : 513956*3^(oddMoves n j)<823260*2^j :=by omega
    unfold X at size
    nlinarith only [size,up,os,constant,large,mon]
  have rat : (6561:ℚ)*2^j≤4096*3^(oddMoves n j) :=by exact_mod_cast rate
  linarith

theorem test : W 29 13 823259 4096 6561=366682011370415550627840 :=by decide +kernel

theorem few (h r s : ℕ) (unit : (s:ℤ)%3≠0) (start : 3^h≤243*r) :
    let S:=(Finset.range (3^h)).filter (fun t : ℕ=>Physical h (r+s*t))
    1250*S.card < 37*3^h :=by
  let S:=(Finset.range (3^h)).filter (fun t : ℕ=>Physical h (r+s*t))
  change 1250*S.card < 37*3^h
  obtain ⟨xs,inside,bd⟩:=WalletInverseConditional.cover 29 13 h
      (823259+3^13*(r:ℤ)) s unit 4096 6561 (by decide)
  have sub:S ⊆ xs.toFinset :=by
    intro t ht
    obtain ⟨t0,paid⟩:=Finset.mem_filter.mp ht
    apply List.mem_toFinset.mpr
    apply inside t (Finset.mem_range.mp t0)
    have large : 3^h≤243*(r+s*t) :=by omega
    have hit:=WalletInverseSquare.direct_hit (affordable large paid)
    convert hit using 1
    unfold X;push_cast;ring
  have cs : (S.card:ℚ)≤xs.length := by
    exact_mod_cast (Finset.card_le_card sub).trans (List.toFinset_card_le xs)
  rw [WalletInverseConditional.period,test] at bd
  norm_num at bd
  have pos : (0:ℚ)<3^h :=by positivity
  have lt : 1250*(S.card:ℚ)<37*3^h :=by linarith
  exact_mod_cast lt

#print axioms affordable
#print axioms test
#print axioms few
end CollatzConjecture.WalletInverseFirstPrice
