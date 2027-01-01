import Collatz.Community.Ledger.OriginalSignedWallJointRank
import Collatz.Community.Ledger.OriginalMeetingClockDichotomy

/-! # Arbitrary independent meeting delay at a fixed original binary grade

The lower ordinary orbit builds enough reserve at the signed exit to
stay ahead for another 36 steps. It then enters an arbitrarily long
all-odd run. The same cofactor already pays for a strictly smaller
original comparison at the actual sparse rank. -/
namespace CollatzConjecture.OriginalSignedWallFixedGradeDelay

open Function
open TriplingProfile214ThickOriginalS (odd_run_endpoint worst_halvings)
open private mag gain gain_add low_at gain_one shift from Collatz.Community.Ledger.OriginalReturnClockBarrier
open private child_second step from Collatz.Community.Ledger.OriginalSignedWallJointRank
local notation "T" => shortcutStep

/-- All clocks on each arm are independent. -/
def Apart (B N : ℕ) := ∀ i≤N, ∀ j≤N, T^[i] B≠T^[j] (9*B-1)

private theorem upper_growth (i x : ℕ) : 2^i*(T^[i] x+1)≤3^i*(x+1) := calc
  _ ≤ shortcutSlope i x*x+3^i := (shortcutIterate_add_one_bounds i x).2
  _ ≤ 3^i*x+3^i := Nat.add_le_add_right (Nat.mul_le_mul_right _ (shortcutSlope_le_three_pow i x)) _
  _ = _ := by ring

/-- The original lower arm reaches the Mersenne tower at its exact exit. -/
theorem lower_exit {B d w : ℕ} (depth : 4≤d) (mass : B+6=2^d*w) :
    T^[d] B+1=3^(d-3)*w := by
  obtain ⟨r,rd⟩:=Nat.exists_eq_add_of_le depth
  have mag_end : mag^[d] 6=1 := rd ▸ low_at r
  have g : gain d 6=3^(d-3) := by
    rw [rd,gain_add,show mag^[4] 6=1 by decide,gain_one,show gain 4 6=3 by decide,
      show 4+r-3=1+r by omega,pow_add,pow_one]
  simpa only [Nat.sub_self,pow_zero,Nat.one_mul,mag_end,g] using shift mass d le_rfl

private theorem slope_cap (d : ℕ) : OriginalReturnUpperExit.slope d≤3^(7*(d/11)+6) := by
  let r:=d%11
  have lim : r<11 := Nat.mod_lt _ (by decide)
  have tail : ([1,3,3,9,27,81,81,81,81,243,729]:List ℕ)[r]!≤729 := by
    interval_cases r <;> decide
  unfold OriginalReturnUpperExit.slope
  exact (Nat.mul_le_mul_left (2187^(d/11)) tail).trans_eq (by rw [pow_add,pow_mul];rfl)

/-- At the exit the lower arm has enough reserve to dominate the worst
possible growth on the upper arm through the 36-step transition. -/
theorem exit_reserve {B d w : ℕ} (deep : 244≤d) (bp : 0<B) (wp : 0<w) (mass : B+6=2^d*w) :
    3^36*(T^[d] (9*B-1)+1)≤T^[d] B := by
  obtain ⟨a,_,u⟩:=OriginalReturnUpperExit.exit_value bp mass
  have budget:=Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right w (slope_cap d))
  rw [Nat.mul_assoc] at u
  have pos : 0<3^(7*(d/11)+6)*w := by positivity
  have upper : T^[d] (9*B-1)+1≤3^(7*(d/11)+9)*w := calc
    _ ≤ 27*(3^(7*(d/11)+6)*w) := by omega
    _ = _ := by rw [show 7*(d/11)+9=3+(7*(d/11)+6) by omega,pow_add];ring
  have grow : 3^36*(T^[d] (9*B-1)+1)<3^(d-3)*w := calc
    _ ≤ 3^36*(3^(7*(d/11)+9)*w) := Nat.mul_le_mul_left _ upper
    _ = 3^(36+(7*(d/11)+9))*w := by rw [pow_add];ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1<(3:ℕ)) (by omega)) wp
  have val:=lower_exit (by omega : 4≤d) mass
  omega

private theorem odd_ahead {x y h q : ℕ} (qp : 0<q) (start : x+1=2^h*q) (ahead : y<x)
    (i : ℕ) (hi : i≤h) : T^[i] y<T^[i] x := by
  let v:=2^(h-i)*q
  have vp : 0<v := by dsimp only [v];positivity
  have mass : x+1=2^i*v := calc
    _=2^(i+(h-i))*q := by rw [show i+(h-i)=h by omega,start]
    _=_ := by dsimp only [v];rw [pow_add];ring
  have tail : T^[i] x=3^i*v-1 := by
    conv_lhs => rw [show x=2^i*v-1 by omega]
    exact odd_run_endpoint i v vp
  have pos : 0<3^i*v := by positivity
  have closed : T^[i] x+1=3^i*v := by omega
  have balance : 2^i*(T^[i] x+1)=3^i*(x+1) := by rw [closed,mass];ring
  have gap : 2^i*(T^[i] y+1)<2^i*(T^[i] x+1) := calc
    _ ≤ 3^i*(y+1) := upper_growth i y
    _ < 3^i*(x+1) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ = _ := balance.symm
  have h:=Nat.lt_of_mul_lt_mul_left gap
  omega

/-- The independent binary refinement gives an ordered original pair at
every simultaneous clock from d through d+H, including both ends. -/
theorem post_exit {B d w H q : ℕ} (deep : 244≤d) (bp : 0<B) (wp : 0<w) (mass : B+6=2^d*w)
    (long : 36≤H) (qp : 0<q) (near : 3^(d-11)*w+7=2^H*q) (j : ℕ) (bound : j≤H) :
    T^[d+j] (9*B-1)<T^[d+j] B := by
  let l:=T^[d] B
  let u:=T^[d] (9*B-1)
  have reserve : 3^36*(u+1)≤l := exit_reserve deep bp wp mass
  have first (i : ℕ) (limit : i≤36) : T^[i] u<T^[i] l := by
    have front : 2^i*(T^[i] u+1)≤2^i*T^[i] l := calc
      _ ≤ 3^i*(u+1) := upper_growth i u
      _ ≤ 3^36*(u+1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) limit)
      _ ≤ l := reserve
      _ ≤ _ := worst_halvings l i
    exact Nat.le_of_mul_le_mul_left front (by positivity)
  rw [Nat.add_comm d j,iterate_add_apply,iterate_add_apply]
  change T^[j] u<T^[j] l
  by_cases early : j≤36
  · exact first j early
  · have lo : l+1=3^(d-3)*w := lower_exit (by omega) mass
    have fac : 3^(d-3)*w=3^8*(3^(d-11)*w) := by
      rw [show d-3=8+(d-11) by omega,pow_add];ring
    have shaped : l=3^8*(3^(d-11)*w)-1 := by rw [fac] at lo;omega
    have after : T^[36] l=2^(H-36)*(3^21*q)-1 := by
      rw [shaped];exact (OriginalSignedWallSevenShadows.seven_shadows long qp near).2
    have nz : 0<2^(H-36)*(3^21*q) := by positivity
    have enter : T^[36] l+1=2^(H-36)*(3^21*q) := by omega
    have hit:=odd_ahead (by positivity : 0<3^21*q) enter (first 36 le_rfl)
      (j-36) (by omega)
    rw [show j=(j-36)+36 by omega,iterate_add_apply,iterate_add_apply]
    exact hit

private theorem margins {p q L w v : ℕ} (h : p+q+L+6<w) (large : w≤v) :
    6≤v ∧ L<w ∧ L<v-6 ∧ q<v-6 := by omega

/-- Every compatible ternary cofactor refinement contains arbitrarily
large genuine paid original parents with any prescribed meeting delay
in both independent clocks. The binary grade remains fixed. -/
theorem cofinal {d s a : ℕ} (deep : 244≤d)
    (allow : 2^26*(2^d*a) ≡ 2264237915113009 [MOD 3^32]) (N L : ℕ) :
    ∃ w>L, Odd w ∧ w≡a [MOD 3^s] ∧ ∃ B C, L<B ∧ B+6=2^d*w ∧
      OriginalReturnClockBarrier.Barrier B d ∧ OriginalSignedWallJointRank.Step B C ∧ Apart B N := by
  obtain ⟨w,big,odd,addr,H,q,r,qp,qsize,near,room⟩:=
    OriginalSignedWallSharedLift.lift d (max 32 s) a (2^(2*N)+2*3^N+L+6)
  have wmax : w≤2^(2*H) := calc
    _ ≤ 3^(d-11)*w := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ 2^H*q := (Nat.le_add_right _ 7).trans_eq near
    _ ≤ 2^H*2^r := Nat.mul_le_mul_left _ qsize
    _ = 2^(H+r) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)
  have long : N≤H := by
    by_contra! small
    have bad : 2^(2*H)≤2^(2*N) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega)
    omega
  let B:=2^d*w-6
  have val : w≤2^d*w := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨floor,wLarge,bLarge,wide⟩:=margins big val
  have mass : B+6=2^d*w := Nat.sub_add_cancel floor
  change L<B at bLarge
  change 2*3^N<B at wide
  have bp : 0<B := (Nat.zero_le L).trans_lt bLarge
  have inc : OriginalSignedWallCofactors.Incidence B := by
    unfold OriginalSignedWallCofactors.Incidence
    rw [mass]
    exact (((addr.of_dvd (pow_dvd_pow 3 (le_max_left 32 s))).mul_left (2^d)).mul_left (2^26)).trans allow
  obtain ⟨_,_,_,C,link⟩:=OriginalSignedWallCofactors.row_and_child deep mass odd.pos inc
  have sB:=OriginalSignedWallSevenShadows.parent_sparse deep mass odd.pos inc qp qsize near room
  have sC:=child_second deep mass odd.pos inc link qp qsize near room
  have wall:=OriginalReturnClockBarrier.full bp deep odd mass
  refine ⟨w,wLarge,odd,addr.of_dvd (pow_dvd_pow 3 (le_max_right 32 s)),B,C,
    bLarge,mass,wall,step sB sC link,?_⟩
  intro i hi j hj hit
  have sub := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (max_le hi hj))
  have same:=(OriginalMeetingClockDichotomy.short_meeting (sub.trans_lt wide) hit).1
  subst j
  by_cases small : i≤d
  · exact wall.apart i small i small hit
  · have gap:=post_exit deep bp odd.pos mass (by omega : 36≤H) qp near (i-d) (by omega)
    rw [show d+(i-d)=i by omega] at gap
    exact gap.ne hit.symm

#print axioms post_exit
#print axioms cofinal
end CollatzConjecture.OriginalSignedWallFixedGradeDelay
