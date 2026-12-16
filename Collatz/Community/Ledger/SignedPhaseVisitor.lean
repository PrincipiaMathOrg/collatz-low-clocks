import Collatz.Community.Ledger.SignedPairRenewal
import Collatz.Community.Ledger.InverseGainScore

/-!
A synchronized ternary inverse word can pay any retained signed state.
The test allows either sign and includes the empty inverse word. The
source clock, the visitor clock and the subsequent comparison are unbounded.
-/
namespace CollatzConjecture.SignedPhaseVisitor
open Function Q5InversePrefix InversePhaseSynchronization InverseGainScore
open SignedPairRenewal SignedPairRenewal.Node ProtectedRunReturnAlgebra
set_option autoImplicit false
set_option maxHeartbeats 4200000

/-- The exponent c is the number of odd inverse steps corrected for the
state's signed difference. Reserve room for either unit of additive error. -/
theorem price (h k j c : ℕ) (hc : c ≤ 16)
    (hg : 279*k+176*j < 279*c+176*h) :
    2^j * 6145^k * 2050 < 3^c * (2^h * 2048^k) * 2048 := by
  have h1 : (6145:ℕ)^176 ≤ 2^279 * 2048^176 := by decide +kernel
  have h2 : (2:ℕ)^(279*c)*2050^176 < 2*(3^176)^c*2048^176 := by
    interval_cases c <;> decide +kernel
  have hu : 2*(2^j*6145^k)^176 ≤ 2^(279*c) * (2^(176*h)*(2048^176)^k) := by
    calc
      _ = 2 * (2^(176*j) * (6145^176)^k) := by
        rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm j 176,Nat.mul_comm k 176,pow_mul 6145]
      _ ≤ 2 * (2^(176*j) * (2^279 * 2048^176)^k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 k))
      _ = 2^((279*k+176*j)+1) * (2048^176)^k := by
        rw [mul_pow,← pow_mul,pow_succ 2 (279*k+176*j),pow_add 2 (279*k) (176*j)]
        exact (show ∀ a b c d : ℕ, a * (b * (c * d)) = (c * b * a) * d from
          fun _ _ _ _ => by ac_rfl) _ _ _ _
      _ ≤ 2^(279*c+176*h) * (2048^176)^k :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hg)
      _ = _ := by rw [pow_add,mul_assoc]
  have hv : 2*(2^j*6145^k*2050)^176 < 2*(3^c*(2^h*2048^k)*2048)^176 := by
    calc
      _ = 2*(2^j*6145^k)^176*2050^176 := by rw [mul_pow _ 2050,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ hu
      _ = (2^(279*c)*2050^176)*(2^(176*h)*(2048^176)^k) := mul_right_comm _ _ _
      _ < _ := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
      _ = _ := by
        rw [mul_pow _ 2048, mul_pow (3^c), mul_pow (2^h), ← pow_mul 3 c 176,
          ← pow_mul 2 h 176,← pow_mul 2048 k 176,← pow_mul 3 176 c,← pow_mul 2048 176 k,
          Nat.mul_comm c 176,Nat.mul_comm h 176,Nat.mul_comm k 176]
        exact (show ∀ a b c d : ℕ, 2*a*b*(c*d) = 2*(a*(c*d)*b) from
          fun _ _ _ _ => by ac_rfl) _ _ _ _
  by_contra! h
  exact (not_lt_of_ge (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 176))) hv

/-- Under nonmerger the actual current value is at least 2048. -/
theorem lower (n h : ℕ) (hn : 2048 ≤ n) (hno : ¬MeetsSmaller n) :
    n ≤ shortcutStep^[h] n := by
  by_contra! he
  exact hno (via_target n _ h 0 (phase_bound n h hn hno).1 he rfl)

/-- A live comparison with some positive visitor strictly below the
original start. The two clocks can differ. -/
def Live (n h : ℕ) (s : Node) : Prop :=
  ∃ m j : ℕ, 0 < m ∧ m < n ∧ valid (shortcutStep^[h] n) (shortcutStep^[j] m) s

theorem advance {n h : ℕ} {s : Node} (H : Live n h s) :
    Live n (h+1) (edge s (oddBit (shortcutStep^[h] n))) := by
  obtain ⟨m,j,hm,hs,hv⟩ := H
  refine ⟨m,j+1,hm,hs,?_⟩
  rw [iterate_succ_apply',iterate_succ_apply' shortcutStep j]
  exact edge_sound _ _ _ hv

theorem done {n h : ℕ} (H : Live n h hit) : MeetsSmaller n := by
  obtain ⟨m,j,hm,hs,hv⟩ := H
  exact via_target n m h j hm hs (Eq.symm hv)

theorem second_exit {n h : ℕ} (H : Live n h p1p1) (J : Live n h n1n1) :
    MeetsSmaller n := by
  cases e : oddBit (shortcutStep^[h] n)
  · have t := advance H
    rw [e] at t
    exact done t
  · have t := advance J
    rw [e] at t
    exact done t

/-- Simultaneous marks pay the entire cylinder even at an arbitrary pair of
arrival clocks, since each odd input consumes one factor of 2 from x+1. -/
theorem opposite {n h : ℕ} (H : Live n h p1p2) (J : Live n h n1n2) :
    MeetsSmaller n := by
  obtain ⟨t,u,hu,hv⟩ := Nat.exists_eq_two_pow_mul_odd
    (show shortcutStep^[h] n+1 ≠ 0 by omega)
  induction t generalizing h u with
  | zero =>
    rw [pow_zero,one_mul] at hv
    obtain ⟨a,ha⟩ := hu
    have e : oddBit (shortcutStep^[h] n) = false := by
      simp only [oddBit,decide_eq_false_iff_not,not_not,Nat.even_iff]
      omega
    have x := advance H
    have y := advance J
    rw [e] at x y
    exact second_exit x y
  | succ t ih =>
    rw [pow_succ,mul_right_comm] at hv
    have e : ¬Even (shortcutStep^[h] n) := by rw [Nat.even_iff]; omega
    have x := advance H
    have y := advance J
    have he : oddBit (shortcutStep^[h] n) = true := by simp [oddBit,e]
    rw [he] at x y
    apply ih x y (3*u) ((show Odd (3:ℕ) by decide).mul hu)
    have hx := two_mul_step (shortcutStep^[h] n)
    rw [ite_eq_right e] at hx
    rw [iterate_succ_apply',show 2^t*(3*u)=3*(2^t*u) by ring]
    omega

def leftPower : Node → ℕ
  | dead | hit => 0
  | p1p2 => 0
  | p1p1 => 0
  | p2p2 => 0
  | p2p1 => 0
  | p2n1 => 0
  | p1n1 => 0
  | p1n2 => 0
  | z0n1 => 0
  | n1n2 => 1
  | n1n1 => 1
  | n2n2 => 2
  | n2n1 => 2
  | n2p1 => 2
  | n1p1 => 1
  | n1p2 => 1
  | z0p1 => 0

def rightPower : Node → ℕ
  | dead | hit => 0
  | p1p2 => 1
  | p1p1 => 1
  | p2p2 => 2
  | p2p1 => 2
  | p2n1 => 2
  | p1n1 => 1
  | p1n2 => 1
  | z0n1 => 0
  | n1n2 => 0
  | n1n1 => 0
  | n2n2 => 0
  | n2n1 => 0
  | n2p1 => 0
  | n1p1 => 0
  | n1p2 => 0
  | z0p1 => 0

theorem state_bound (s : Node) (x y : ℕ) (hs : s ≠ dead) (hv : valid x y s)
    (hx : 2048 ≤ x) :
    0 < y ∧ 2048 * (3^(rightPower s) * y) ≤ 2050 * (3^(leftPower s) * x) := by
  cases s <;> simp only [valid] at hv
  all_goals first | contradiction | (norm_num [leftPower,rightPower]; omega)

/-- Any representative r of the visitor phase with a suitable word pays
the signed state. No actual merger of the pair is assumed here. -/
theorem live_of_score (n h d r y g : ℕ) (s : Node)
    (hn : 2048 ≤ n) (hno : ¬MeetsSmaller n)
    (hs : s ≠ dead) (hv : valid (shortcutStep^[h] n) y s)
    (hr : y ≡ r [MOD 3^d]) (hw : Witness d r g)
    (hd : d+rightPower s ≤ 16+leftPower s)
    (hp : 176*h ≤ 279*odds n h)
    (hg : 279*(odds n h+leftPower s) < g+279*rightPower s+176*h) :
    Live n h s := by
  let x := shortcutStep^[h] n
  let k := odds n h
  have hx : 2048 ≤ x := hn.trans (lower n h hn hno)
  obtain ⟨hy,hb⟩ := state_bound _ _ _ hs hv hx
  obtain ⟨w,a,ha,hm,hf,hscore⟩ := transport hw hr
  let c := a+rightPower s-leftPower s
  have hc : c+leftPower s=a+rightPower s := by unfold c; omega
  have hh : 2^w.length*6145^k*2050 < 3^c*(2^h*2048^k)*2048 :=
    price h k w.length c (by omega) (by unfold k; omega)
  obtain ⟨m,hpos,ht,he⟩ := realize w y hy hf
  have bound := (phase_bound n h hn hno).2
  have lt : 2^w.length*y < 3^a*n := by
    refine lt_of_mul_lt_mul_left (a := 3^(rightPower s)*(2^h*2048^k)*2048) ?_ (Nat.zero_le _)
    calc
      _ = (2^w.length*(2^h*2048^k))*(2048*(3^(rightPower s)*y)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb
      _ = (2^w.length*2050*3^(leftPower s))*(2^h*2048^k*x) := by unfold x; ring
      _ ≤ _ := Nat.mul_le_mul_left _ bound
      _ = (2^w.length*6145^k*2050)*(3^(leftPower s)*n) := by unfold k; ring
      _ < _ := Nat.mul_lt_mul_of_pos_right hh (by positivity)
      _ = 3^(c+leftPower s)*(2^h*2048^k)*2048*n := by rw [pow_add]; ring
      _ = _ := by rw [hc,pow_add]; ring
  rw [← he,hm] at lt
  have hl : m<n := lt_of_mul_lt_mul_left (a:=3^a) (by omega) (Nat.zero_le _)
  refine ⟨m,w.length,hpos,hl,?_⟩
  rw [ht]
  exact hv

theorem odd_projection (x r d : ℕ) (hx : ¬Even x) (hr : x ≡ r [MOD 3^d]) :
    shortcutStep x ≡ half (d+1) (3*r+1) [MOD 3^(d+1)] := by
  apply lift_half (le_refl _)
  rw [two_mul_step,ite_eq_right hx,pow_succ']
  exact (hr.mul_left' 3).add_right 1

#print axioms price
#print axioms live_of_score
#print axioms opposite
#print axioms second_exit
#print axioms advance
#print axioms done
#print axioms odd_projection
end CollatzConjecture.SignedPhaseVisitor
