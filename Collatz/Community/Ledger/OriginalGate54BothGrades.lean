import Collatz.Community.Ledger.OriginalGate54EveryGrade
namespace CollatzConjecture.OriginalGate54BothGrades
open Finset FundedPopulationStrip MixedParityMesh MixedParityEnergy
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 4000
def v : ℕ := 0xe0dd95e59c28c32798290d7f977b4658e95e22659c47bb9528565c8f0e30c786cbad13f3821392175ec45ede36dfaf12ddcc2faa8ae04dc6c3a491dadc6b0513bc9a00bcef65fb0819319fbf23d4e8bde41f2b871d74d56643b4a4587f98a2a48a50e1f2124b3a537a28dfb7126e73171692038f1e4294fb61bf81efc656da471de4cd84f377a2

private theorem not_mesh {A c : ℕ}
    (test : ∀ i : Fin 120, (score ((i.val+1)*9) (A*v-c)).natAbs≤9) : v∉mesh A c 9 := by
  intro hit
  obtain ⟨j,hj,member⟩:=mem_biUnion.mp hit
  have atj:=test ⟨j,mem_range.mp hj⟩
  change (score ((j+1)*9) (A*v-c)).natAbs≤9 at atj
  have bad:=(mem_filter.mp member).2.2
  omega

private theorem lower_control : ∀ j : Fin 120,
    (score ((j.val+1)*9) (3^(lower 1)*K*v-1)).natAbs≤9 := by decide +kernel
private theorem upper_control : ∀ j : Fin 120,
    (score ((j.val+1)*9) (3^(upper 1)*K*v-10)).natAbs≤9 := by decide +kernel

private theorem upper_first : v∈FundedPopulationHorizon.good 1 ∧ 7*2^(E 1)≤8*v := by
  refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by decide +kernel),by decide +kernel⟩,?_⟩,by decide +kernel⟩
  intro bad
  rcases mem_union.mp bad with l|r
  · exact not_mesh lower_control l
  · exact not_mesh upper_control r

theorem lower_iff {m u : ℕ} (pos : 0<u) :
    OriginalGate54Population.chosen m u=OriginalGate54Population.lowP m ↔
      23698162860765431943225*u<17930235239645684170752*2^(E m) := by
  let H:=(2:ℕ)^(a m)
  let I:=23698162860765431943225*u
  let J:=17930235239645684170752*2^(E m)
  have rhs : b m u=H*I-101 := by unfold b K H I;rw [Nat.mul_left_comm,Nat.mul_assoc]
  have lhs : OriginalGate54Population.gate (OriginalGate54Population.lowP m)=H*J-1430 := by
    unfold OriginalGate54Population.gate OriginalGate54Population.lowP J H
    rw [pow_add,pow_add];ring_nf
  have big : 1430≤H := (by decide : 1430≤(2:ℕ)^11).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 11≤a m by unfold a;omega))
  have jp : 0<J := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have ip : 0<I := Nat.mul_pos (by decide) pos
  have a0:=Nat.le_mul_of_pos_right H ip
  have b0:=Nat.le_mul_of_pos_right H jp
  unfold OriginalGate54Population.chosen
  rw [rhs,lhs]
  change (if H*I-101≤H*J-1430 then OriginalGate54Population.lowP m else _) = _ ↔ I<J
  constructor
  · intro hit
    split at hit
    · by_contra bad
      have le:=Nat.mul_le_mul_left H (show J≤I by omega)
      omega
    · omega
  · intro lt
    have le:=Nat.mul_le_mul_left H (show I+1≤J by omega)
    rw [Nat.mul_add,Nat.mul_one] at le
    rw [ite_eq_left (by omega)]

theorem choose_upper {m u : ℕ} (large : 7*2^(E m)≤8*u) :
    OriginalGate54Population.chosen m u=OriginalGate54Population.lowP m+1 := by
  let H:=(2:ℕ)^(a m)
  let Z:=H*u
  let S:=H*2^(E m)
  have rhs : b m u=23698162860765431943225*Z-101 := by unfold b K Z H;rw [Nat.mul_assoc]
  have lhs : OriginalGate54Population.gate (OriginalGate54Population.lowP m)=
      17930235239645684170752*S-1430 := by
    unfold OriginalGate54Population.gate OriginalGate54Population.lowP S H
    rw [pow_add,pow_add];ring_nf
  have scale:=Nat.mul_le_mul_left H large
  change H*(7*2^(E m))≤H*(8*u) at scale
  rw [show H*(7*2^(E m))=7*S by dsimp [S]; ring,
      show H*(8*u)=8*Z by dsimp [Z]; ring] at scale
  have pos : 0<S := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  unfold OriginalGate54Population.chosen
  rw [ite_eq_right (by rw [rhs,lhs];omega)]

theorem both_grades {m : ℕ} (hm : 0 < m) : ∃ lo hi,
    lo∈FundedPopulationHorizon.good m ∧ hi∈FundedPopulationHorizon.good m ∧
    OriginalGate54Population.chosen m lo=OriginalGate54Population.lowP m ∧
    OriginalGate54Population.chosen m hi=OriginalGate54Population.lowP m+1 := by
  obtain ⟨l,gl⟩:=OriginalGate54EveryGrade.every hm
  have top : ∃ x, x∈FundedPopulationHorizon.good m ∧ 7*2^(E m)≤8*x := by
    by_cases one : m=1
    · subst m; exact ⟨_,upper_first⟩
    · exact OriginalGate54EveryGrade.upper_band (by omega)
  obtain ⟨h,gh,upper⟩:=top
  exact ⟨l,h,(OriginalGate54Population.info gl).1,gh,
    OriginalGate54Population.lower_choice hm gl,choose_upper upper⟩

def slice (l h : ℕ) : Finset ℕ :=
  (Ico ((l+25)/27) ((h+25)/27)).map ⟨fun i=>1+27*i,fun i j eq=>by change 1+27*i=1+27*j at eq;omega⟩

theorem slice_mem {l h v : ℕ} : v∈slice l h ↔ l≤v ∧ v<h ∧ v%27=1 := by
  simp only [slice,mem_map,mem_Ico]
  change (∃ a, ((l+25)/27≤a ∧ a<(h+25)/27) ∧ 1+27*a=v) ↔ _
  constructor
  · rintro ⟨a,⟨lo,hi⟩,rfl⟩;omega
  · rintro ⟨lo,hi,phase⟩
    exact ⟨v/27,⟨by omega,by omega⟩,by omega⟩

def boundary (m : ℕ) := (17930235239645684170752*2^(E m)+23698162860765431943224)/23698162860765431943225

def ends (m : ℕ) (low : Bool) : ℕ×ℕ :=
  if low then ((3*2^(E m)+3)/4,boundary m) else (boundary m,2^(E m))

def lost (m : ℕ) := both (3^(lower m)*K) 1 (3^(upper m)*K) 10 (9*m)

def lane (m : ℕ) (low : Bool) := slice (ends m low).1 (ends m low).2 \ lost m

theorem lane_mem {m v : ℕ} (low : Bool) : v∈lane m low ↔
    v∈FundedPopulationHorizon.good m ∧
    (OriginalGate54Population.chosen m v=OriginalGate54Population.lowP m ↔ low=true) := by
  have y:=Nat.two_pow_pos (E m)
  have cap : cut (9*m)=E m := by unfold cut E;omega
  simp only [lane,mem_sdiff,slice_mem,FundedPopulationHorizon.good,FundedPopulationCensus.kept,
    FundedPopulationCensus.band,mem_filter,mem_range,cap,lost]
  by_cases pos : 0<v
  · rw [lower_iff pos]
    have lo : (3*2^(E m)+3)/4≤v ↔ 3*2^(E m)≤4*v := by omega
    have th : v<boundary m ↔ 23698162860765431943225*v<17930235239645684170752*2^(E m) := by unfold boundary;omega
    have nested : (3*2^(E m)+3)/4≤boundary m ∧ boundary m≤2^(E m) := by
      unfold boundary;constructor <;> omega
    cases low <;> simp [ends] <;> grind
  · have z : v=0 := by omega
    subst v;cases low <;> simp [ends,boundary] <;> omega

theorem census {m : ℕ} (hm : 0 < m) (low : Bool) :
    let s:=ends m low
    let total:=(s.2+25)/27-(s.1+25)/27
    (lane m low).card≤total ∧ 9*m*(total-(lane m low).card)≤28800*2^(E m) := by
  have bound {A D n : ℕ} (oa : Odd A) (od : Odd D) (c z : ℕ) (pos : 0<n) :
      n*(both A c D z n).card≤28800*2^(cut n) := by
    have hw:=Nat.mul_le_mul_left (n^2) (card_union_le (mesh A c n) (mesh D z n))
    rw [Nat.mul_add] at hw
    have sum:=hw.trans (Nat.add_le_add (mesh_bound oa c n) (mesh_bound od z n))
    have rhs : 14400*n*2^(cut n)+14400*n*2^(cut n)=n*(28800*2^(cut n)) := by ring
    change n^2*(both A c D z n).card≤_ at sum
    rw [show n^2*(both A c D z n).card=n*(n*(both A c D z n).card) by ring,rhs] at sum
    exact Nat.le_of_mul_le_mul_left sum pos
  let s:=ends m low
  let base:=slice s.1 s.2
  have count : base.card=(s.2+25)/27-(s.1+25)/27 := by simp [base,slice]
  have le : (lane m low).card≤base.card := card_le_card sdiff_subset
  have err : base.card≤(lane m low).card+(lost m).card := by
    change base.card≤(base \ lost m).card+(lost m).card
    rw [card_sdiff_add_card];exact card_le_card (subset_union_left ..)
  have bud:=bound ((Odd.pow (by decide : Odd (3:ℕ)) (n:=lower m)).mul (by decide : Odd K))
    ((Odd.pow (by decide : Odd (3:ℕ)) (n:=upper m)).mul (by decide : Odd K)) 1 10
    (show 0<9*m by omega)
  rw [show cut (9*m)=E m by unfold cut E;omega] at bud
  exact ⟨count ▸ le,(Nat.mul_le_mul_left (9*m) (show (s.2+25)/27-(s.1+25)/27-(lane m low).card≤(lost m).card by omega)).trans bud⟩
#print axioms lane_mem
#print axioms census

#print axioms lower_iff
#print axioms both_grades
end CollatzConjecture.OriginalGate54BothGrades
