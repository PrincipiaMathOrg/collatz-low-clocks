import Collatz.Community.Ledger.OriginalReturnClockBarrier

/-! # A finite-clock obstruction for nearby halves of the centered Forward child

For each offset from 0 through 21, one signed child arm has an entire
orbit disjoint modulo 32768 from the signed orbits of both parent arms.
A dyadic neighborhood preserves this separation through the stated
clock window. The two parent and child clocks can be chosen separately.
-/
namespace CollatzConjecture.OriginalCenteredHalfBarrier

open Function
open private mag shift stays from Collatz.Community.Ledger.OriginalReturnClockBarrier
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 500000

/-- Coefficient of the child arm with separated signed residues. -/
def weight (d : ℕ) := if d=1 ∨ d=2 ∨ d=3 ∨ d=20 then 64 else 4

theorem weight_choice (d : ℕ) : weight d=4 ∨ weight d=64 := by
  unfold weight
  split <;> simp

-- These sets contain the transients and the eventual cycles. The checks
-- below certify entry, closure, and separation of their residues.
private def parents : List ℕ :=
  [5,7,10,13,14,19,20,26,28,35,40,52,70,80,89,125,133,140,149,160,167,187,199,223,250,
   280,298,320,334,401,427,535,601,640,802,854,901,1013,1070,1139,1351,1409,1519,1708,
   2026,2113,2140,2278,2537,3169,3383,3805,4280,4753,5074,5707,6766,7129,8560,10693,
   12029,13532,16039,18043,24058,27064]

private def children : List ℕ :=
  [1,2,4,8,11,16,17,21,22,23,25,29,31,32,33,34,37,41,43,44,45,46,49,50,53,55,57,59,61,64,
   65,67,68,69,71,73,77,79,82,85,86,88,91,95,97,100,103,106,109,115,118,122,127,129,136,
   142,145,154,163,172,173,190,193,194,205,217,230,244,259,289,307,325,346,365,388,410,
   433,460,487,547,649,692,730,820,923,973,1094,1231,1281,1384,1459,1846,1921,2188,2462,
   2881,3283,4321,4613,4924,5189,5837,6151,6481,6566,6919,7783,8755,9226,9721,10378,
   11674,12302,13132,14581,16403,21871,24604,32806]

private theorem parent_closed : parents.all (fun a=>decide (mag a∈parents))=true := by
  decide +kernel

private theorem child_closed : children.all (fun a=>decide (mag a∈children))=true := by
  decide +kernel

private theorem starts : (List.range 22).all (fun d=>decide (weight d*d+1∈children))=true := by
  decide +kernel

private theorem residues : children.all (fun c=>parents.all (fun p=>decide (c%32768≠p%32768)))=true := by
  decide +kernel

private theorem separate {d a : ℕ} (small : d≤21) (arm : a=4 ∨ a=64) (i j : ℕ) :
    (mag^[i] (weight d*d+1))%32768 ≠ (mag^[j] (a*22+1))%32768 := by
  have cseed : weight d*d+1∈children := of_decide_eq_true
    (List.all_eq_true.mp starts d (List.mem_range.mpr (by omega)))
  have pseed : a*22+1∈parents := by rcases arm with rfl|rfl <;> decide +kernel
  have c:=stays children child_closed cseed i
  have p:=stays parents parent_closed pseed j
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp residues _ c) _ p)

private theorem shadow {N d a H i : ℕ} (np : 0<N) (arm : a=4 ∨ a=64)
    (address : 2^(H+13)∣N+d) (clock : i≤H) :
    32768∣T^[i] (a*N-1)+mag^[i] (a*d+1) := by
  obtain ⟨q,addr⟩:=address
  have scale : a=4*(a/4) := by rcases arm with rfl|rfl <;> decide
  have pos : 0<a*N := Nat.mul_pos (by rcases arm with rfl|rfl <;> decide) np
  have mass : a*N-1+(a*d+1)=2^(H+15)*((a/4)*q) := calc
    _ = a*(N+d) := by rw [Nat.mul_add];omega
    _ = 2^(H+15)*((a/4)*q) := by
      rw [addr,show H+15=H+13+2 by omega,pow_add (2:ℕ) (H+13) 2]
      calc a*(2^(H+13)*q) = (4*(a/4))*(2^(H+13)*q) := by rw [←scale]
           _ = _ := by ring
  have eqn:=shift mass i (by omega)
  rw [eqn]
  exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : 15≤H+15-i)) _

/-- A child can meet one parent arm at independently chosen clocks in the window. -/
def Meets (H x y : ℕ) := ∃ i≤H, ∃ j≤H, T^[i] x=T^[j] y

/-- A specified child arm misses both parent arms throughout the window. -/
def Blocks (H U V a : ℕ) := ¬Meets H (a*V-1) (4*U-1) ∧ ¬Meets H (a*V-1) (64*U-1)

theorem blocks {H U V d : ℕ} (up : 0<U) (vp : 0<V) (small : d≤21)
    (parent : 2^(H+13)∣U+22) (child : 2^(H+13)∣V+d) : Blocks H U V (weight d) := by
  have miss {a : ℕ} (arm : a=4 ∨ a=64) : ¬Meets H (weight d*V-1) (a*U-1) := by
    rintro ⟨i,hi,j,hj,meet⟩
    obtain ⟨m,hm⟩:=shadow vp (weight_choice d) child hi
    obtain ⟨n,hn⟩:=shadow up arm parent hj
    rw [meet] at hm
    apply separate small arm i j
    omega
  exact ⟨miss (.inl rfl),miss (.inr rfl)⟩

/-- The arm-to-arm matches in one orientation can use four distinct clocks. -/
def Both (H U V : ℕ) :=
  (Meets H (4*V-1) (4*U-1) ∧ Meets H (64*V-1) (64*U-1)) ∨
  (Meets H (4*V-1) (64*U-1) ∧ Meets H (64*V-1) (4*U-1))

theorem no_pair {H U V d : ℕ} (up : 0<U) (vp : 0<V) (small : d≤21)
    (parent : 2^(H+13)∣U+22) (child : 2^(H+13)∣V+d) : ¬Both H U V := by
  rcases blocks up vp small parent child with ⟨lo,hi⟩
  rcases weight_choice d with arm|arm <;> rw [arm] at lo hi
  · rintro (⟨h,_⟩|⟨h,_⟩)
    · exact lo h
    · exact hi h
  · rintro (⟨_,h⟩|⟨_,h⟩)
    · exact hi h
    · exact lo h

/-- One extra binary digit at the parent supplies the child address for
every integer in the inclusive radius-ten interval about its half. -/
theorem near_half_of_dvd {H U V : ℕ} (address : 2^(H+14)∣U+22)
    (lower : U/2≤V+10) (upper : V≤U/2+10) :
    (∃ a, (a=4 ∨ a=64) ∧ Blocks H U V a) ∧ ¬Both H U V := by
  have big : 64<2^(H+14) := (by decide : 64<2^14).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have bound : 2^(H+14)≤U+22 := Nat.le_of_dvd (by omega) address
  have up : 0<U := by omega
  have vp : 0<V := by omega
  obtain ⟨q,hq⟩:=address
  have mass : U+22=2*(2^(H+13)*q) := by
    rw [hq,show H+14=H+13+1 by omega,pow_succ];ring
  let d:=U/2+11-V
  have small : d≤21 := by dsimp only [d];omega
  have sum : V+d=U/2+11 := by dsimp only [d];omega
  have parent : 2^(H+13)∣U+22 := ⟨2*q,by rw [mass];ring⟩
  have child : 2^(H+13)∣V+d := ⟨q,by rw [sum];omega⟩
  exact ⟨⟨_,weight_choice d,blocks up vp small parent child⟩,no_pair up vp small parent child⟩

/-- The index obtained from the tower formula at w=8^129 times 17. -/
abbrev residual : ℕ := 51*2^444-22

theorem residual_eq_tower : residual=2^57*3*(8^129*17)-22 := by decide +kernel

/-- Every integer within ten of the residual's half has a child arm that
misses both physical parent arms for all clocks through 430. -/
theorem near_half {V : ℕ} (lower : residual/2≤V+10) (upper : V≤residual/2+10) :
    (∃ a, (a=4 ∨ a=64) ∧ Blocks 430 residual V a) ∧ ¬Both 430 residual V :=
  near_half_of_dvd (show 2^(430+14)∣residual+22 from ⟨51,by decide +kernel⟩) lower upper

#print axioms blocks
#print axioms near_half
end CollatzConjecture.OriginalCenteredHalfBarrier
