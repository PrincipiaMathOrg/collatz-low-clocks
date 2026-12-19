import Mathlib.Tactic.Primality.Lucas
import Collatz.Community.Ledger.TriplingSynchronizedCollateralResidual

/-! Exact modular data for the height-77 input of Principia findings n-e63ed8ca62.
The extra two ternary digits determine the upper arm after division by nine. -/
namespace CollatzConjecture.SynchronizedCollateral.Height77

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def parameter : ℕ := 1154685005482182999519793110287166729736723710360270857270673597257554919969812511079698548622498931160432385746067913860341204366871832463208703013685994983452051912953419019030541738956471854233743498766
def exponent : ℕ := 2 * 3^78 * parameter
def towerResidue : ℕ := 74892598962264665458413659165086073840299351802194617682929693745041007043453448820053381325666850797059122377693018026752937238992357384306077530647916895155771631400752716101048083149318443791178593127957201982345459253634051730243949649891697958901913168898196525986458433268238700236

/-- A kernel-checked modular power determines all digits needed for both tests. -/
theorem tower_mod : 2^exponent % 3^602 = towerResidue := by
  rw [← Mathlib.Tactic.Primality.powMod_def]
  decide +kernel

#print axioms tower_mod
def baseW : ℕ := (towerResidue-1)/3^79
def w (n : ℕ) : ℕ := baseW + 3^523*n
def k (n : ℕ) : ℕ := (2^77*baseW-17)/243 + (2^77*3^518)*n

private theorem collect_shape (x y t : ℕ) : x+(y+t)+2=(x+y+2)+t := by omega
private theorem collect_suffix (x y t : ℕ) : x+t+y+1=(x+y+1)+t := by omega

private theorem affine_tower (n : ℕ) :
    3^(77+2)*w n+1 = towerResidue+3^602*n := by
  unfold w
  rw [Nat.mul_add, ← Nat.mul_assoc]
  have b : 3^(77+2)*baseW+1 = towerResidue := by decide +kernel
  have c : 3^(77+2)*3^523 = 3^602 := by decide +kernel
  omega

private theorem affine_shape (n : ℕ) :
    27*(10+144*k n)+2 = 16*(2^77*w n) := by
  simp only [k, w, Nat.mul_add, ← Nat.mul_assoc]
  have b : 27*10+27*144*((2^77*baseW-17)/243)+2 = 16*2^77*baseW := by decide +kernel
  have c : 27*144*2^77*3^518 = 16*2^77*3^523 := by decide +kernel
  rw [c]
  rw [← b]
  exact collect_shape _ _ _

private theorem affine_suffix (n : ℕ) :
    3^428 ∣ 2^145*(2^(77+2+8)*(2^77*w n)+21)+1 := by
  let b := 2^145*(2^(77+2+8)*(2^77*baseW)+21)+1
  use b/3^428 + (2^(145+87+77)*3^95)*n
  simp only [w, Nat.mul_add, ← Nat.mul_assoc]
  have h : 2^145*2^(77+2+8)*2^77*baseW+2^145*21+1 = 3^428*(b/3^428) := by decide +kernel
  have c : 2^145*2^(77+2+8)*2^77*3^523 = 3^428*(2^(145+87+77)*3^95) := by decide +kernel
  rw [c]
  rw [← h]
  exact collect_suffix _ _ _

private theorem decompose (E D R : ℕ) (hm : 2^E % D = R) :
    ∃ n : ℕ, R + D*n = 2^E := by
  exact ⟨2^E/D, hm ▸ Nat.mod_add_div _ _⟩

private theorem paid_of_tower (E n : ℕ) (pos : 0<E) (odd : Odd (E-1))
    (h : towerResidue+3^602*n = 2^E) : ClockTwoPaid (k n) := by
  refine ⟨77, E-1, w n, 145, 428, by decide, ?_, odd, affine_shape _, ?_,
    affine_suffix _, by decide +kernel⟩
  · have bp : 0 < baseW := by decide +kernel
    unfold w
    omega
  · rw [Nat.sub_add_cancel pos]
    exact (affine_tower _).trans h

theorem paid : ∃ n : ℕ, towerResidue+3^602*n = 2^exponent ∧ ClockTwoPaid (k n) := by
  obtain ⟨n, h⟩ := decompose exponent (3^602) towerResidue tower_mod
  exact ⟨n, h, paid_of_tower exponent n (by decide +kernel)
    ⟨3^78*parameter-1, by decide +kernel⟩ h⟩

#print axioms paid
open TriplingForwardEndpointResidual
open private reverse_run_order from Collatz.Community.Ledger.TriplingLowerFirstReturnThreshold

private def arm (n : ℕ) := 59+864*k n
private def shift : ℕ := 59377648961772265824800219835837652285206661233489609643889110513719104673220339476036683097372842666789264804460753861895050725015534129983145659357051913228006828399853512315576930715773008413826592615653815398891072457788357624504937764363140757

private theorem arm_linear (b c d e n : ℕ) (h : 864*c=d*e) :
    59+864*(b+c*n) ≡ 59+864*b [MOD d] := by
  rw [Nat.mul_add,← Nat.add_assoc,← Nat.mul_assoc,h,Nat.mul_assoc]
  simp [Nat.ModEq]

private theorem arm_mod (n : ℕ) : arm n ≡ arm 0 [MOD 3^521] := by
  unfold arm k
  simp only [Nat.mul_zero,Nat.add_zero]
  exact arm_linear _ _ _ (32*2^77) n (by decide +kernel)

private theorem size_bound (B v A C E : ℕ) (shape : 27*B+2=A*v)
    (coeff : A≤C) (tower : C*v+1=2^E) : 6*B<2^E := by
  have bound := Nat.mul_le_mul_right v coeff
  omega

private theorem arm_log (n E : ℕ) (h : towerResidue+3^602*n = 2^E) :
    (arm n+1).log2 < E := by
  have shape := affine_shape n
  rw [← Nat.mul_assoc] at shape
  have tower := (affine_tower n).trans h
  have six := size_bound _ _ _ _ E shape (by decide +kernel : 16*2^77≤3^79) tower
  have eqn : arm n+1=6*(10+144*k n) := by dsimp only [arm]; omega
  exact (Nat.log2_lt (Nat.succ_ne_zero (arm n))).mpr (eqn.trans_lt six)

set_option exponentiation.threshold 620 in
private theorem upper_noWord (n : ℕ) (h : towerResidue+3^602*n = 2^exponent) :
    ¬ wordTest (arm n) := by
  rintro ⟨d, hd, legal⟩
  by_cases small : d < 243
  · have check : ∀ i : Fin 243, (2^i.val*arm 0+1) % 3^8 ≠ 0 := by decide +kernel
    have hdiv := (Nat.pow_dvd_pow 3 (show 8 ≤ 2*d+35 by clear * -; omega)).trans legal
    have modr := (arm_mod n).of_dvd (Nat.pow_dvd_pow 3 (by decide : 8 ≤ 521))
    have trans := ((modr.mul_left (2^d)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)
    exact check ⟨d,small⟩ trans
  · have base : arm 0 ≡ 2^shift [MOD 3^521] := by
      change arm 0 % 3^521 = 2^shift % 3^521
      rw [← Mathlib.Tactic.Primality.powMod_def]
      decide +kernel
    have hdiv := (Nat.pow_dvd_pow 3 (show 521≤2*d+35 by clear * - small; omega)).trans legal
    have modr := (arm_mod n).trans base
    have trans := ((modr.mul_left (2^d)).add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr hdiv)
    have pure : 3^521 ∣ 2^(d+shift)+1 := by
      simpa only [pow_add] using Nat.modEq_zero_iff_dvd.mp trans
    have divisor := (reverse_run_order (by decide : 0<521) pure).2
    have pos : 0<shift := by decide +kernel
    have low := Nat.le_of_dvd (Nat.add_pos_right d pos) divisor
    have high : exponent+shift < 3^(521-1) := by decide +kernel
    have lim := hd.trans_lt (arm_log n exponent h)
    clear * - low high lim
    omega
open Function
open private odd_tower from Collatz.Community.Ledger.TriplingForwardEndpointResidual
open private step_even step_odd from Collatz.Community.Ledger.TriplingSynchronizedCollateralReturn

/-- Each intermediate point in this specified run of odd steps is at least the start. -/
private theorem odd_run_floor (j l v : ℕ) (hj : j ≤ l) (vp : 0 < v) :
    2^l*v-1 ≤ shortcutStep^[j] (2^l*v-1) := by
  obtain ⟨rest,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add,Nat.mul_assoc,odd_tower j (2^rest*v) (by positivity)]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2≤3) j)) 1

private theorem upper_noForward (u v r : ℕ) (vp : 0<v) (tower : 3^79*v+1=2^(r+1))
    (shape : 27*(10+144*u)+2=16*(2^77*v)) :
    ¬ forwardTest (10+144*u) (9*(10+144*u)-1) := by
  let B := 10+144*u
  let U := 9*B-1
  have bp : 0 < B := Nat.add_pos_left (by decide : 0<10) _
  change 27*B+2=16*(2^77*v) at shape
  have first : shortcutStep U = 134+1944*u := by
    rw [show U=2*(44+648*u)+1 by dsimp [U,B]; clear * -; omega,step_odd]
    clear * -
    omega
  have factor : 2^79*v = 4*(2^77*v) := by
    rw [← Nat.mul_assoc, show (4:ℕ)*2^77=2^79 by decide]
  have second_shape (a t : ℕ) (hs : 27*(10+144*a)+2=16*t) :
      67+972*a=4*t-1 := by clear * - hs; omega
  have above (b t : ℕ) (hs : 27*b+2=16*t) : b ≤ 4*t-1 := by clear * - hs; omega
  have two : shortcutStep^[2] U = 2^79*v-1 := by
    change shortcutStep (shortcutStep U) = _
    rw [first,show 134+1944*u=2*(67+972*u) by clear * -; omega,step_even]
    rw [factor]
    exact second_shape u _ shape
  have endrun : shortcutStep^[81] U = 3^79*v-1 := by
    rw [show 81=79+2 by decide,iterate_add_apply,two,odd_tower 79 v vp]
  have split (a b : ℕ) (eqn : a+1=b*2) : a-1=2*(b-1) := by clear * - eqn; omega
  have bridge : shortcutStep^[82] U = 2^r-1 := by
    rw [show 82=1+81 by decide,iterate_add_apply,endrun,iterate_one]
    rw [pow_succ (2:ℕ) r] at tower
    rw [split _ _ tower,step_even]
  have large : 6*B < 2^(r+1) := by
    rw [← Nat.mul_assoc] at shape
    exact size_bound B v _ _ _ shape (by decide +kernel : 16*2^77 ≤ 3^79) tower
  have lim : B.log2 < r+1 := (Nat.log2_lt bp.ne').mpr (by clear * - large; omega)
  rintro ⟨i, hi, _, cost⟩
  change i ≤ B.log2 + 1 at hi
  change 196609 * shortcutStep^[i] U ≤ B at cost
  have floor : B ≤ shortcutStep^[i] U := by
    by_cases start : i<2
    · rcases (show i=0 ∨ i=1 by clear * - start; omega) with rfl|rfl
      · change B ≤ 9*B-1; clear * - bp; omega
      · change B ≤ shortcutStep U
        rw [first]; dsimp [B]; clear * -; omega
    by_cases early : i≤81
    · let j := i-2
      rw [show i=j+2 by dsimp [j]; clear * - start; omega,iterate_add_apply,two]
      apply le_trans (b := 2^79*v-1) _ (odd_run_floor j 79 v (by dsimp [j]; clear * - early; omega) vp)
      rw [factor]
      exact above B _ shape
    · let j := i-82
      rw [show i=j+82 by dsimp [j]; clear * - early; omega,iterate_add_apply,bridge]
      have along := odd_run_floor j r 1 (by dsimp [j]; clear * - hi lim; omega) (by decide)
      simp only [Nat.mul_one] at along
      apply le_trans (b := 2^r-1) _ along
      clear * - large bp
      rw [pow_succ (2:ℕ) r] at large
      omega
  clear * - bp floor cost
  omega

/-- A height-77 input is covered by the new paid comparison and missed by the old test. -/
theorem strict : ∃ u : ℕ, ¬ good u ∧ ClockTwoPaid u := by
  obtain ⟨n, h, ok⟩ := paid
  refine ⟨k n, ?_, ok⟩
  intro old
  let B := 10+144*k n
  change (_ ∨ _) ∧ (forwardTest B (9*B-1) ∨ wordTest (6*B-1)) at old
  obtain fw|bw := old.2
  · have hp : 0 < w n := by
      have wb : 0 < baseW := by decide +kernel
      exact Nat.add_pos_left wb _
    have ht := (affine_tower n).trans h
    have inc : exponent-1+1=exponent := Nat.sub_add_cancel (by decide +kernel : 1≤exponent)
    exact upper_noForward (k n) (w n) (exponent-1) hp
      (ht.trans (congrArg (fun a : ℕ => 2^a) inc.symm)) (affine_shape n) fw
  · apply upper_noWord n h
    rwa [show arm n=6*B-1 by dsimp only [arm,B]; clear * -; omega]

#print axioms strict
end CollatzConjecture.SynchronizedCollateral.Height77
