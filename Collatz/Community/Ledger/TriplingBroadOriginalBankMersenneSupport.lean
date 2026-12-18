import Collatz.Community.Ledger.TriplingOriginalBankMersenneSupport

section BroadComponent0

namespace CollatzConjecture.TriplingBroadHelperCRT

def exponent4 (z : ℕ) : ℕ := 17749 + 39366 * z
def exponent7 (z : ℕ) : ℕ := 30871 + 39366 * z
def X4 (z : ℕ) : ℕ := 2 ^ exponent4 z
def X7 (z : ℕ) : ℕ := 2 ^ exponent7 z
def cofactor4 (z : ℕ) : ℕ := (X4 z - 181226) / 118098
def cofactor7 (z : ℕ) : ℕ := (X7 z - 220592) / 118098
def prefixParameter4 (z : ℕ) : ℕ := 275 + 243 * (cofactor4 z / 4)
def prefixParameter7 (z : ℕ) : ℕ := 113 + 243 * (cofactor7 z / 4)
def witnessSource4 (z : ℕ) : ℕ := 763675 + 497664 * cofactor4 z
def witnessSource7 (z : ℕ) : ℕ := 929563 + 497664 * cofactor7 z
def helper4 (z : ℕ) : ℕ := 1018234 + 663552 * cofactor4 z
def helper7 (z : ℕ) : ℕ := 1239418 + 663552 * cofactor7 z
def parent4 (z : ℕ) : ℕ := (32 * X4 z - 34) / 3
def parent7 (z : ℕ) : ℕ := (32 * X7 z - 34) / 3

theorem author_progression4 (z : ℕ) : exponent4 z = 253 + 4374 * (4 + 9 * z) := by
  unfold exponent4
  ring

theorem author_progression7 (z : ℕ) : exponent7 z = 253 + 4374 * (7 + 9 * z) := by
  unfold exponent7
  ring

theorem exponent4_ge (z : ℕ) : 18 ≤ exponent4 z := by unfold exponent4; omega
theorem exponent7_ge (z : ℕ) : 18 ≤ exponent7 z := by unfold exponent7; omega

private theorem period_mod : Nat.ModEq 59049 (2 ^ 39366) 1 := by
  have ht : Nat.totient ((3 : ℕ) ^ 10) = 39366 := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 10)]
    norm_num
  have h := Nat.ModEq.pow_totient (by decide : Nat.Coprime 2 ((3 : ℕ) ^ 10))
  rw [ht] at h
  exact h

private theorem phase (a r z : ℕ) (base : Nat.ModEq 59049 (2 ^ a) r) :
    Nat.ModEq 59049 (2 ^ (a + 39366 * z)) r := by
  rw [pow_add, pow_mul]
  simpa only [one_pow, mul_one] using base.mul (period_mod.pow z)

private theorem pow_even (J : ℕ) (hJ : 0 < J) : (2 : ℕ) ^ J % 2 = 0 := by
  rw [show J = (J - 1) + 1 by omega, pow_succ]
  omega

private theorem pow_eight (J : ℕ) (hJ : 3 ≤ J) : (2 : ℕ) ^ J % 8 = 0 := by
  rw [show J = (J - 3) + 3 by omega, pow_add]
  norm_num

theorem X4_parameter (z : ℕ) : X4 z = 181226 + 118098 * cofactor4 z := by
  have hb : Nat.ModEq 59049 (2 ^ 17749) 181226 := by
    change 2 ^ 17749 % 59049 = 181226 % 59049
    rw [← Nat.powMod_def]
    decide
  have hm := phase 17749 181226 z hb
  change X4 z % 59049 = 181226 % 59049 at hm
  have he := pow_even (exponent4 z) (by have h := exponent4_ge z; omega)
  have hl : 2 ^ 18 ≤ X4 z := Nat.pow_le_pow_right (by decide) (exponent4_ge z)
  norm_num at hm hl
  change X4 z % 2 = 0 at he
  unfold cofactor4
  omega

theorem X7_parameter (z : ℕ) : X7 z = 220592 + 118098 * cofactor7 z := by
  have hb : Nat.ModEq 59049 (2 ^ 30871) 220592 := by
    change 2 ^ 30871 % 59049 = 220592 % 59049
    rw [← Nat.powMod_def]
    decide
  have hm := phase 30871 220592 z hb
  change X7 z % 59049 = 220592 % 59049 at hm
  have he := pow_even (exponent7 z) (by have h := exponent7_ge z; omega)
  have hl : 2 ^ 18 ≤ X7 z := Nat.pow_le_pow_right (by decide) (exponent7_ge z)
  norm_num at hm hl
  change X7 z % 2 = 0 at he
  unfold cofactor7
  omega

theorem cofactor4_phase (z : ℕ) : cofactor4 z = 3 + 4 * (cofactor4 z / 4) := by
  have hp := X4_parameter z
  have h8 := pow_eight (exponent4 z) (by have h := exponent4_ge z; omega)
  change X4 z % 8 = 0 at h8
  omega

theorem cofactor7_phase (z : ℕ) : cofactor7 z = 4 * (cofactor7 z / 4) := by
  have hp := X7_parameter z
  have h8 := pow_eight (exponent7 z) (by have h := exponent7_ge z; omega)
  change X7 z % 8 = 0 at h8
  omega

theorem X4_prefix_parameter (z : ℕ) : X4 z = 920 + 1944 * prefixParameter4 z := by
  rw [X4_parameter]
  rw [cofactor4_phase]
  unfold prefixParameter4
  omega

theorem X7_prefix_parameter (z : ℕ) : X7 z = 920 + 1944 * prefixParameter7 z := by
  rw [X7_parameter]
  rw [cofactor7_phase]
  unfold prefixParameter7
  omega

theorem source_coordinate4 (z : ℕ) :
    243 * witnessSource4 z + 2399 = 1024 * X4 z := by
  rw [X4_parameter]
  unfold witnessSource4
  ring

theorem source_coordinate7 (z : ℕ) :
    243 * witnessSource7 z + 2399 = 1024 * X7 z := by
  rw [X7_parameter]
  unfold witnessSource7
  ring

theorem helper_coordinate4 (z : ℕ) : 729 * helper4 z + 9110 = 4096 * X4 z := by
  rw [X4_parameter]
  unfold helper4
  ring

theorem helper_coordinate7 (z : ℕ) : 729 * helper7 z + 9110 = 4096 * X7 z := by
  rw [X7_parameter]
  unfold helper7
  ring

theorem source4_ge (z : ℕ) : 3867 ≤ witnessSource4 z := by unfold witnessSource4; omega
theorem source7_ge (z : ℕ) : 3867 ≤ witnessSource7 z := by unfold witnessSource7; omega
theorem helper4_admitted (z : ℕ) : helper4 z % 144 = 10 := by unfold helper4; omega
theorem helper7_admitted (z : ℕ) : helper7 z % 144 = 10 := by unfold helper7; omega

theorem parent_coordinate4 (z : ℕ) : 3 * parent4 z + 34 = 32 * X4 z := by
  have hx := X4_prefix_parameter z
  unfold parent4
  omega

theorem parent_coordinate7 (z : ℕ) : 3 * parent7 z + 34 = 32 * X7 z := by
  have hx := X7_prefix_parameter z
  unfold parent7
  omega

theorem helper4_lt_parent (z : ℕ) : helper4 z < parent4 z := by
  have hp := parent_coordinate4 z
  have hc := helper_coordinate4 z
  nlinarith

theorem helper7_lt_parent (z : ℕ) : helper7 z < parent7 z := by
  have hp := parent_coordinate7 z
  have hc := helper_coordinate7 z
  nlinarith

#print axioms X4_parameter
#print axioms X7_parameter
#print axioms source_coordinate4
#print axioms source_coordinate7
#print axioms helper4_lt_parent
#print axioms helper7_lt_parent

end CollatzConjecture.TriplingBroadHelperCRT

end BroadComponent0

section BroadComponent1

/-! One exact affine prefix for the two broader literal requester rays. -/
namespace CollatzConjecture.TriplingBroadRequestPrefix

abbrev T := shortcutStep

theorem prefix_controls : ∀ j : Fin 14,
    3867 ≤ (T^[j.val]) 3867 ∧
      8192 ≤ shortcutSlope j.val 3867 * 2^(13-j.val) := by decide

theorem prefix_survives (u j : ℕ) (hj : j ≤ 13) :
    3867+8192*u ≤ (T^[j]) (3867+8192*u) := by
  obtain ⟨hb,hs⟩ := prefix_controls ⟨j,by omega⟩
  have hp : 2^j * 2^(13-j)=8192 := by
    rw [←pow_add,show j+(13-j)=13 by omega]
    norm_num
  have hn : 3867+8192*u=3867+2^j*(2^(13-j)*u) := by
    rw [←hp]
    ring
  have affine : (T^[j]) (3867+8192*u)=
      (T^[j]) 3867+shortcutSlope j 3867*(2^(13-j)*u) := by
    rw [hn,shortcutIterate_add_pow]
  rw [affine]
  calc
    3867+8192*u ≤ (T^[j]) 3867+(shortcutSlope j 3867*2^(13-j))*u :=
      Nat.add_le_add hb (Nat.mul_le_mul_right u hs)
    _=(T^[j]) 3867+shortcutSlope j 3867*(2^(13-j)*u) := by ring

theorem prefix_endpoint13 (u : ℕ) :
    (T^[13]) (3867+8192*u)=27884+59049*u := by
  have hb : (T^[13]) 3867=27884 := by decide
  have hs : shortcutSlope 13 3867=59049 := by decide
  rw [show 8192=(2:ℕ)^13 by decide,shortcutIterate_add_pow,hb,hs]

theorem prefix_coordinate (u : ℕ) :
    8*((T^[13]) (3867+8192*u)+61)=243*(920+1944*u) := by
  rw [prefix_endpoint13]
  ring

/-- Adapter from either literal requester equation and its CRT parameter. -/
theorem broad_prefix (n X u : ℕ)
    (source : 243*n+2399=1024*X)
    (cofactor : X=920+1944*u) :
    (∀ j ≤ 13,n ≤ (shortcutStep^[j]) n) ∧
      8*((shortcutStep^[13]) n+61)=243*X := by
  have hn : n=3867+8192*u := by nlinarith only [source,cofactor]
  rw [hn,cofactor]
  exact ⟨fun j hj => prefix_survives u j hj,prefix_coordinate u⟩

#print axioms prefix_survives
#print axioms prefix_endpoint13
#print axioms broad_prefix

end CollatzConjecture.TriplingBroadRequestPrefix

end BroadComponent1

section BroadComponent2

namespace CollatzConjecture.BroadMinus61Horizon
open Function
abbrev T := shortcutStep

private theorem affine_budget (K base Y t i : ℕ) (index : i≤K)
    (constant : Y≤4*T^[i] base+544)
    (linear : 2^K≤4*shortcutSlope i base*2^(K-i)) :
    Y+2^K*t≤4*T^[i] (base+2^K*t)+544 := by
  have power : 2^i*2^(K-i)=2^K := by
    rw [←pow_add,show i+(K-i)=K by omega]
  have input : base+2^K*t=base+2^i*(2^(K-i)*t) := by rw [←power]; ring
  have affine : T^[i] (base+2^K*t)=T^[i] base+shortcutSlope i base*(2^(K-i)*t) := by
    rw [input,shortcutIterate_add_pow]
  calc
    Y+2^K*t≤(4*T^[i] base+544)+(4*shortcutSlope i base*2^(K-i))*t :=
      Nat.add_le_add constant (Nat.mul_le_mul_right t linear)
    _ = 4*(T^[i] base+shortcutSlope i base*(2^(K-i)*t))+544 := by ring
    _ = 4*T^[i] (base+2^K*t)+544 := by rw [affine]

def smallBase (H : ℕ) : ℕ := 243*2^H-61

theorem small_controls : ∀ H i : Fin 11, i.val≤H.val →
    243*2^H.val≤4*T^[i.val] (smallBase H.val)+544 ∧
    2^H.val≤4*shortcutSlope i.val (smallBase H.val)*2^(H.val-i.val) := by decide +kernel

theorem block_controls : ∀ i : Fin 12,
    2048≤4*T^[i.val] 1987+544 ∧
    2048≤4*shortcutSlope i.val 1987*2^(11-i.val) := by decide +kernel

theorem small_horizon (H w i : ℕ) (small : H<11) (weight : 243≤w) (index : i≤H) :
    2^H*w≤4*T^[i] (2^H*w-61)+544 := by
  let t := w-243
  have expanded : 2^H*w=243*2^H+2^H*t := by
    have hw : w=243+t := by dsimp [t]; omega
    rw [hw]
    ring
  have positivePower : 1≤2^H := Nat.one_le_pow _ _ (by decide)
  have baseBound : 61≤243*2^H := by omega
  have shape : 2^H*w-61=smallBase H+2^H*t := by
    rw [expanded]
    unfold smallBase
    omega
  obtain ⟨constant,linear⟩ := small_controls ⟨H,small⟩ ⟨i,by omega⟩ index
  rw [shape,expanded]
  exact affine_budget H (smallBase H) (243*2^H) t i index constant linear

theorem first_block (c i : ℕ) (positive : 0 < c) (index : i≤11) :
    2048*c≤4*T^[i] (2048*c-61)+544 := by
  obtain ⟨constant,linear⟩ := block_controls ⟨i,by omega⟩
  have input : 2048*c-61=1987+2^11*(c-1) := by norm_num; omega
  have value : 2048*c=2048+2^11*(c-1) := by norm_num; omega
  rw [input,value]
  exact affine_budget 11 1987 2048 (c-1) i index constant linear

theorem block_return (c : ℕ) (positive : 0 < c) :
    T^[11] (2048*c-61)=2187*c-61 := by
  have input : 2048*c-61=1987+2^11*(c-1) := by norm_num; omega
  rw [input,shortcutIterate_add_pow,
    show T^[11] 1987=2126 by decide +kernel,
    show shortcutSlope 11 1987=2187 by decide +kernel]
  omega

/-- Uniform positive lift of the negative61 cycle. The additive544 is
fixed; it does not accumulate when the cycle is repeated. -/
theorem tail_lower_bound (H : ℕ) :
    ∀ w, 243≤w → ∀ i≤H, 2^H*w≤4*T^[i] (2^H*w-61)+544 := by
  induction H using Nat.strong_induction_on with
  | _ H ih =>
    intro w weight i index
    by_cases small : H<11
    · exact small_horizon H w i small weight index
    · let c := 2^(H-11)*w
      have positive : 0 < c := Nat.mul_pos (pow_pos (by decide) _) (by omega)
      have exponent : H=(H-11)+11 := by omega
      have expanded : 2^H*w=2048*c := by
        calc
          2^H*w=2^((H-11)+11)*w := by rw [←exponent]
          _ = 2048*c := by rw [pow_add]; norm_num; dsimp [c]; ring
      by_cases first : i≤11
      · rw [expanded]
        exact first_block c i positive first
      · have shorter : H-11<H := by omega
        have newWeight : 243≤2187*w := by omega
        have remainder : i-11≤H-11 := by omega
        have tail := ih (H-11) shorter (2187*w) newWeight (i-11) remainder
        have returned : T^[11] (2^H*w-61)=2^(H-11)*(2187*w)-61 := by
          rw [expanded,block_return c positive]
          dsimp [c]
          congr 1
          ring
        have split : i=(i-11)+11 := by omega
        have composed := congrArg (fun k : ℕ => T^[k] (2^H*w-61)) split
        rw [Function.iterate_add_apply,returned] at composed
        rw [composed]
        have growth : 2^H*w≤2^(H-11)*(2187*w) := by
          rw [expanded]
          dsimp [c]
          have factor := Nat.mul_le_mul_left (2^(H-11)*w) (by decide : 2048≤2187)
          nlinarith only [factor]
        exact growth.trans tail

private theorem source_budget_arithmetic (N y z : ℕ) (lower : 3867≤N)
    (source : 59049*N+582957=8192*y) (tail : y≤4*z+544) : N≤z := by
  have scaled := Nat.mul_le_mul_left 8192 tail
  nlinarith only [source,scaled,lower]

theorem source_size_bound {J N : ℕ}
    (source : 243*N+2399=1024*2^J) : Nat.size N≤J+3 := by
  apply Nat.size_le.mpr
  rw [pow_add (2:ℕ) J 3]
  norm_num only [Nat.reducePow]
  omega

theorem source_scaled {J N : ℕ} (large : 3≤J)
    (source : 243*N+2399=1024*2^J) :
    59049*N+582957=8192*(2^(J-3)*243) := by
  have exponent : J=(J-3)+3 := by omega
  have power : 2^J=8*2^(J-3) := by
    calc
      2^J=2^((J-3)+3) := by rw [←exponent]
      _ = 8*2^(J-3) := by rw [pow_add]; norm_num; ring
  rw [power] at source
  nlinarith only [source]

theorem entry_from_coordinate {J N : ℕ} (large : 3≤J)
    (coordinate : 8*(T^[13] N+61)=243*2^J) :
    T^[13] N=2^(J-3)*243-61 := by
  have exponent : J=(J-3)+3 := by omega
  have power : 2^J=8*2^(J-3) := by
    calc
      2^J=2^((J-3)+3) := by rw [←exponent]
      _ = 8*2^(J-3) := by rw [pow_add]; norm_num; ring
  rw [power] at coordinate
  omega

/-- Exact inclusive PaperE body, ready for binding to the accepted
predicate and the literal original-bank records by the final assembler. -/
theorem broad_horizon {J N : ℕ} (large : 3≤J) (lower : 3867≤N)
    (source : 243*N+2399=1024*2^J)
    (initial : ∀ i≤13, N≤T^[i] N)
    (entry : T^[13] N=2^(J-3)*243-61) :
    ∀ i≤Nat.size N, N≤T^[i] N := by
  intro i index
  by_cases first : i≤13
  · exact initial i first
  · have size := source_size_bound source
    have remainder : i-13≤J-3 := by omega
    have split : i=(i-13)+13 := by omega
    have composed := congrArg (fun k : ℕ => T^[k] N) split
    rw [Function.iterate_add_apply,entry] at composed
    rw [composed]
    exact source_budget_arithmetic N _ _ lower (source_scaled large source)
      (tail_lower_bound (J-3) 243 (by decide) (i-13) remainder)

theorem broad_horizon_from_coordinate {J N : ℕ} (large : 3≤J) (lower : 3867≤N)
    (source : 243*N+2399=1024*2^J)
    (initial : ∀ i≤13, N≤T^[i] N)
    (coordinate : 8*(T^[13] N+61)=243*2^J) :
    ∀ i≤Nat.size N, N≤T^[i] N :=
  broad_horizon large lower source initial (entry_from_coordinate large coordinate)

#print axioms tail_lower_bound
#print axioms broad_horizon
#print axioms broad_horizon_from_coordinate

end CollatzConjecture.BroadMinus61Horizon

end BroadComponent2

namespace CollatzConjecture.TriplingBroadOriginalBankMersenneSupport

open TriplingProfile214ThickOriginalS

private theorem source_paperE_of_parameters {J N u : ℕ}
    (height : 3 ≤ J) (lower : 3867 ≤ N)
    (source : 243 * N + 2399 = 1024 * 2 ^ J)
    (cofactor : 2 ^ J = 920 + 1944 * u) : PaperE N := by
  have hprefix := TriplingBroadRequestPrefix.broad_prefix N (2 ^ J) u source cofactor
  change ∀ i ≤ Nat.size N, N ≤ shortcutStep^[i] N
  exact BroadMinus61Horizon.broad_horizon_from_coordinate
    height lower source hprefix.1 hprefix.2

theorem source4_paperE (z : ℕ) :
    PaperE (TriplingBroadHelperCRT.witnessSource4 z) := by
  apply source_paperE_of_parameters
    (J := TriplingBroadHelperCRT.exponent4 z)
    (u := TriplingBroadHelperCRT.prefixParameter4 z)
  · have h := TriplingBroadHelperCRT.exponent4_ge z
    omega
  · exact TriplingBroadHelperCRT.source4_ge z
  · exact TriplingBroadHelperCRT.source_coordinate4 z
  · exact TriplingBroadHelperCRT.X4_prefix_parameter z

theorem source7_paperE (z : ℕ) :
    PaperE (TriplingBroadHelperCRT.witnessSource7 z) := by
  apply source_paperE_of_parameters
    (J := TriplingBroadHelperCRT.exponent7 z)
    (u := TriplingBroadHelperCRT.prefixParameter7 z)
  · have h := TriplingBroadHelperCRT.exponent7_ge z
    omega
  · exact TriplingBroadHelperCRT.source7_ge z
  · exact TriplingBroadHelperCRT.source_coordinate7 z
  · exact TriplingBroadHelperCRT.X7_prefix_parameter z

/-- Literal original request records 9638 and 9641, both zero based.
The fields are sourceBase, sourceStride, parentBase, parentStride. -/
def request9638 : TriplingOneFamilySparseRequests.RequestRay :=
  ⟨763675, 497664, 1018234, 663552⟩

def request9641 : TriplingOneFamilySparseRequests.RequestRay :=
  ⟨929563, 497664, 1239418, 663552⟩

/-- Every ordered completion containing the two literal original rays.
The original 18,822-record bank has segment lengths 9638, 2, 9180.
No revised request bank or source-pruning mask is identified here. -/
def bank (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) :=
  pre ++ [request9638] ++ middle ++ [request9641] ++ post

def paperRank (pre middle post : List TriplingOneFamilySparseRequests.RequestRay)
    (n : ℕ) : ℕ :=
  TriplingOneFamilySparseRequests.rank Nat.size (bank pre middle post) 196609 n

theorem request9638_mem (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) :
    request9638 ∈ bank pre middle post := by simp [bank]

theorem request9641_mem (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) :
    request9641 ∈ bank pre middle post := by simp [bank]

theorem helper4_sparse
    (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ) :
    TriplingOneFamilySparseRequests.sparse Nat.size (bank pre middle post)
      (TriplingBroadHelperCRT.helper4 z) = true := by
  change TriplingOneFamilySparseRequests.sparse Nat.size (bank pre middle post)
    (TriplingOneFamilySparseRequests.parent request9638
      (TriplingBroadHelperCRT.cofactor4 z)) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request
    (request9638_mem pre middle post) (by decide : 0 < request9638.parentStride)
  · exact TriplingBroadHelperCRT.helper4_admitted z
  · exact TriplingProfile214LiteralPayment.drops_false_of_survival
      (TriplingBroadHelperCRT.witnessSource4 z)
      (Nat.size (TriplingBroadHelperCRT.witnessSource4 z))
      (TriplingBroadHelperCRT.witnessSource4 z) (source4_paperE z)

theorem helper7_sparse
    (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ) :
    TriplingOneFamilySparseRequests.sparse Nat.size (bank pre middle post)
      (TriplingBroadHelperCRT.helper7 z) = true := by
  change TriplingOneFamilySparseRequests.sparse Nat.size (bank pre middle post)
    (TriplingOneFamilySparseRequests.parent request9641
      (TriplingBroadHelperCRT.cofactor7 z)) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request
    (request9641_mem pre middle post) (by decide : 0 < request9641.parentStride)
  · exact TriplingBroadHelperCRT.helper7_admitted z
  · exact TriplingProfile214LiteralPayment.drops_false_of_survival
      (TriplingBroadHelperCRT.witnessSource7 z)
      (Nat.size (TriplingBroadHelperCRT.witnessSource7 z))
      (TriplingBroadHelperCRT.witnessSource7 z) (source7_paperE z)

theorem helper4_rank_eq
    (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ) :
    paperRank pre middle post (TriplingBroadHelperCRT.helper4 z) =
      TriplingBroadHelperCRT.helper4 z :=
  TriplingOneFamilySparseRequests.rank_at_sparse (helper4_sparse pre middle post z)

theorem helper7_rank_eq
    (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ) :
    paperRank pre middle post (TriplingBroadHelperCRT.helper7 z) =
      TriplingBroadHelperCRT.helper7 z :=
  TriplingOneFamilySparseRequests.rank_at_sparse (helper7_sparse pre middle post z)

private theorem rank_formula
    (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) (n : ℕ) :
    paperRank pre middle post n =
      if TriplingOneFamilySparseRequests.sparse Nat.size (bank pre middle post) n = true
      then n else 9 * 196609 * n := rfl

theorem rank_floor
    (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) (n : ℕ) :
    n ≤ paperRank pre middle post n := by rw [rank_formula]; split <;> omega

private theorem native_target_formula (t : ℕ) :
    TriplingProfile214MersennePurchase.target t =
      (32 * 2 ^ (253 + 4374 * t) - 34) / 3 := rfl

private theorem native_helper_formula (t : ℕ) :
    TriplingProfile214MersennePurchase.gateParent t =
      (4096 * 2 ^ (253 + 4374 * t) - 9110) / 729 := rfl

theorem native_target4_eq (z : ℕ) :
    TriplingProfile214MersennePurchase.target (4 + 9 * z) =
      TriplingBroadHelperCRT.parent4 z := by
  rw [native_target_formula, ← TriplingBroadHelperCRT.author_progression4]
  rfl

theorem native_target7_eq (z : ℕ) :
    TriplingProfile214MersennePurchase.target (7 + 9 * z) =
      TriplingBroadHelperCRT.parent7 z := by
  rw [native_target_formula, ← TriplingBroadHelperCRT.author_progression7]
  rfl

theorem native_helper4_eq (z : ℕ) :
    TriplingProfile214MersennePurchase.gateParent (4 + 9 * z) =
      TriplingBroadHelperCRT.helper4 z := by
  rw [native_helper_formula, ← TriplingBroadHelperCRT.author_progression4]
  have hc := TriplingBroadHelperCRT.helper_coordinate4 z
  change (4096 * TriplingBroadHelperCRT.X4 z - 9110) / 729 =
    TriplingBroadHelperCRT.helper4 z
  omega

theorem native_helper7_eq (z : ℕ) :
    TriplingProfile214MersennePurchase.gateParent (7 + 9 * z) =
      TriplingBroadHelperCRT.helper7 z := by
  rw [native_helper_formula, ← TriplingBroadHelperCRT.author_progression7]
  have hc := TriplingBroadHelperCRT.helper_coordinate7 z
  change (4096 * TriplingBroadHelperCRT.X7 z - 9110) / 729 =
    TriplingBroadHelperCRT.helper7 z
  omega

/-- Paid original-rank closure on j=4+9z, with no new price premise. -/
theorem comparison4_original_bank {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ)
    (below : TriplingAgreementBelowWith (paperRank pre middle post) P
      (TriplingBroadHelperCRT.parent4 z)) :
    P (TriplingBroadHelperCRT.parent4 z) ↔
      P (9 * TriplingBroadHelperCRT.parent4 z - 1) := by
  have nativeBelow : TriplingAgreementBelowWith (paperRank pre middle post) P
      (TriplingProfile214MersennePurchase.target (4 + 9 * z)) := by
    simpa only [native_target4_eq] using below
  have price : paperRank pre middle post
      (TriplingProfile214MersennePurchase.gateParent (4 + 9 * z)) <
      paperRank pre middle post (TriplingProfile214MersennePurchase.target (4 + 9 * z)) := by
    rw [native_helper4_eq, native_target4_eq, helper4_rank_eq]
    exact (TriplingBroadHelperCRT.helper4_lt_parent z).trans_le (rank_floor pre middle post _)
  simpa only [native_target4_eq] using
    TriplingProfile214MersennePurchase.from_original_below hp (4 + 9 * z) nativeBelow price

/-- Paid original-rank closure on j=7+9z, with no new price premise. -/
theorem comparison7_original_bank {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ)
    (below : TriplingAgreementBelowWith (paperRank pre middle post) P
      (TriplingBroadHelperCRT.parent7 z)) :
    P (TriplingBroadHelperCRT.parent7 z) ↔
      P (9 * TriplingBroadHelperCRT.parent7 z - 1) := by
  have nativeBelow : TriplingAgreementBelowWith (paperRank pre middle post) P
      (TriplingProfile214MersennePurchase.target (7 + 9 * z)) := by
    simpa only [native_target7_eq] using below
  have price : paperRank pre middle post
      (TriplingProfile214MersennePurchase.gateParent (7 + 9 * z)) <
      paperRank pre middle post (TriplingProfile214MersennePurchase.target (7 + 9 * z)) := by
    rw [native_helper7_eq, native_target7_eq, helper7_rank_eq]
    exact (TriplingBroadHelperCRT.helper7_lt_parent z).trans_le (rank_floor pre middle post _)
  simpa only [native_target7_eq] using
    TriplingProfile214MersennePurchase.from_original_below hp (7 + 9 * z) nativeBelow price

theorem canonical_comparison4
    (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ)
    (below : TriplingAgreementBelowWith (paperRank pre middle post) ReachesOne
      (TriplingBroadHelperCRT.parent4 z)) :
    ReachesOne (TriplingBroadHelperCRT.parent4 z) ↔
      ReachesOne (9 * TriplingBroadHelperCRT.parent4 z - 1) :=
  comparison4_original_bank TriplingProfile214LowFive.reachesOne_invariant pre middle post z below

theorem canonical_comparison7
    (pre middle post : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ)
    (below : TriplingAgreementBelowWith (paperRank pre middle post) ReachesOne
      (TriplingBroadHelperCRT.parent7 z)) :
    ReachesOne (TriplingBroadHelperCRT.parent7 z) ↔
      ReachesOne (9 * TriplingBroadHelperCRT.parent7 z - 1) :=
  comparison7_original_bank TriplingProfile214LowFive.reachesOne_invariant pre middle post z below

#print axioms source4_paperE
#print axioms source7_paperE
#print axioms helper4_sparse
#print axioms helper7_sparse
#print axioms comparison4_original_bank
#print axioms comparison7_original_bank
#print axioms canonical_comparison4
#print axioms canonical_comparison7

end CollatzConjecture.TriplingBroadOriginalBankMersenneSupport
