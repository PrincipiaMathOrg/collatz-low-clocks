import Collatz.Community.Ledger.OddRunHalvingVisitor
import Collatz.Community.Ledger.DelayedMixedSourceConsequences

/-! The four-odd-step visitor can clear genuinely live mixed inputs.
The cofactor stays uniformly bounded while the prescribed encounter clock grows. -/
namespace CollatzConjecture.OddRunHalvingLive
open Function FullHorizonOccupancy TriplingOneFamilySparseRequests
open private source_positive phase_seed candidate_of_mod outside_third dyadic_lift ternary_lift from
  Collatz.Community.Ledger.OddRunHalvingVisitor
open private through_odd odd_then_reserve reserve_growth from
  Collatz.Community.Ledger.TriplingFixedHeightSparse
open private gate_iff from Collatz.Community.Ledger.DelayedMixedSourceConsequences

private theorem checkpoint {r u w : ℕ} (run : 81*u+1=2^(r+22)*w) :
    81*u+1=2*(2^(r+21)*w) := by
  rw [run, show r+22=(r+21)+1 by omega, pow_succ]
  ring

/-- The five-step head and the long forced odd run leave enough reserve
for the entire binary horizon, even with arbitrary subsequent halvings. -/
theorem live_of_bound {r u w f : ℕ} (wp : 0<w)
    (run : 81*u+1=2^(r+22)*w) (small : w<2^f) (room : 2*f≤r+21) :
    Live (16*u-1) := by
  let n : ℕ := 16*u-1
  let h := r+21
  have up : 0<u := source_positive (s := 4) wp run
  have pos : 0<n := by dsimp only [n]; omega
  have scale : 81*u+1=2*(2^h*w) := checkpoint run
  have start : n<2^h*w := by
    dsimp only [n]
    omega
  have cap : n<2^(h+f) := by
    rw [pow_add]
    exact start.trans (Nat.mul_lt_mul_of_pos_left small (by positivity))
  have reserve : 2^f*n≤3^h*w-1 := by
    have a := Nat.mul_lt_mul_of_pos_left start (by positivity : 0<(2:ℕ)^f)
    have b := Nat.mul_le_mul_right w (reserve_growth f h room)
    rw [show (2:ℕ)^f*(2^h*w)=2^(h+f)*w by rw [pow_add]; ring] at a
    clear * - a b
    omega
  have mid := odd_then_reserve n h f w wp (by omega) reserve
  have half : shortcutStep (81*u-1)=2^h*w-1 := by
    have even_form : 81*u-1=2*(2^h*w-1) := by clear * - scale; omega
    rw [even_form,shortcutStep,ite_eq_left
      (show Even (2*(2^h*w-1)) from ⟨2^h*w-1,by omega⟩)]
    omega
  have head : drops n ((f+h+1)+4) n=drops n (f+h+1) (81*u-1) :=
    through_odd n 4 u (f+h+1) up le_rfl
  have no_drop : drops n (f+h+5) n=false := by
    rw [show f+h+5=(f+h+1)+4 by omega,head]
    have above : n≤81*u-1 := by dsimp only [n]; omega
    simpa only [drops, Nat.not_lt.mpr above, and_false, decide_false, Bool.false_or, half]
      using mid
  apply (live_iff_drops pos).mpr
  cases test : drops n (n.log2+1) n with
  | false => rfl
  | true =>
    have clock := (Nat.log2_lt pos.ne').mpr cap
    have contradict := drops_mono n _ _ n (show n.log2+1≤f+h+5 by omega) test
    simp only [no_drop, Bool.false_eq_true] at contradict

/-- The new odd run triggers the general smaller-orbit test at time five. -/
theorem gate_at_five {r u w t : ℕ} (wp : 0<w) (run : 81*u+1=2^(r+22)*w)
    (phase : 3^r*w=8571+2^104*t) :
    MixedOrbitGate.gate (16*u-1) (shortcutStep^[5] (16*u-1))=true := by
  have up : 0<u := source_positive (s := 4) wp run
  refine (gate_iff _ _).mpr ⟨r,w,t,wp,?_,phase,?_,?_⟩
  · rw [show shortcutStep^[5] (16*u-1)=2^(r+21)*w-1 from
      OddRunHalvingVisitor.oddRunHalving_entry 4 r u w wp run]
    exact Nat.sub_add_cancel (Nat.mul_pos (by positivity) wp)
  · by_cases zero : r=0
    · subst r
      have shape : w=8571+2^104*t := by simpa only [pow_zero,one_mul] using phase
      rw [pow_zero,one_mul,shape]
      exact (by decide : 1 < (8571:ℕ)).trans_le (Nat.le_add_right _ _)
    · exact (Nat.one_lt_two_pow zero).trans_le (Nat.le_mul_of_pos_right _ wp)
  · have price : 4194304*(2^r*w)=81*u+1 := by rw [run,pow_add (2:ℕ) r 22]; ring
    clear * - price up
    omega

private theorem bounded_seed (r : ℕ) : ∃ w : ℕ, 0<w ∧ w<2^123 ∧
    (3^r*w ≡ 8571 [MOD 2^104]) ∧ (2^(r+22)*w ≡ 110728 [MOD 177147]) := by
  obtain ⟨a,_,phase,price⟩ := phase_seed r
  let M := (2:ℕ)^104*177147
  let w := a%M+M
  have Mp : 0<M := by norm_num [M]
  have cap : M+M≤(2:ℕ)^123 := by decide +kernel
  have con : w ≡ a [MOD M] := by
    change (a%M+M)%M=a%M
    simp
  refine ⟨w,Nat.add_pos_right _ Mp,(Nat.add_lt_add_right (Nat.mod_lt a Mp) M).trans_le cap,?_,?_⟩
  · have dvd : (2:ℕ)^104 ∣ M := ⟨177147,rfl⟩
    exact ((con.of_dvd dvd).mul_left (3^r)).trans phase
  · have dvd : 177147 ∣ M := ⟨2^104,by dsimp only [M]; ring⟩
    exact ((con.of_dvd dvd).mul_left (2^(r+22))).trans price

private theorem handled_mod {n : ℕ} (old : DelayedMixedSource.Handled n) : n%16=7 := by
  obtain ⟨j,rfl,_⟩ := old
  unfold DelayedMixedSource.src
  omega

private theorem remaining_of_run {r u w e : ℕ} (run : 81*u+1=2^(r+22)*w)
    (repr : u=1367+2187*e) : DelayedMixedSource.Remaining (16*u-1) := by
  let n := 16*u-1
  have div : 256 ∣ 81*u+1 := by
    rw [run]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (show 8 ≤ r+22 by omega)) _
  have lin : 81*u+1 ≡ 81*79+1 [MOD 256] :=
    (Nat.modEq_zero_iff_dvd.mpr div).trans (by decide)
  have umod : u ≡ 79 [MOD 256] :=
    Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 256 81 = 1)
      (Nat.ModEq.add_right_cancel' 1 lin)
  have shape : u=79+256*(u/256) := by
    have z := Nat.mod_add_div u 256
    rw [show u%256=79 from umod] at z
    exact z.symm
  have dy : n ≡ 1263 [MOD 4096] := dyadic_lift u shape
  have ter : n ≡ 1 [MOD 2187] := by
    change (16*u-1) ≡ 1 [MOD 2187]
    rw [repr]
    exact ternary_lift e
  have combined : n ≡ 8140015 [MOD 8957952] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 4096 2187)).mp
      ⟨dy.trans (by decide),ter.trans (by decide)⟩
  have low : n%16=15 := dy.of_dvd (by decide : 16 ∣ 4096)
  refine ⟨⟨candidate_of_mod combined,outside_third dy⟩,?_⟩
  intro old
  exact (by decide : (15:ℕ)≠7) (low.symm.trans (handled_mod old))

/-- Every sufficiently long prescribed clock has a live witness beyond
the older fixed visitor, detected by the five-step gate. -/
theorem live_seen_at_each_clock (r : ℕ) (hr : 225 ≤ r) :
    ∃ n : ℕ, 2^r<n ∧ Live n ∧ DelayedMixedSource.Remaining n ∧
      MixedOrbitGate.gate n (shortcutStep^[5] n)=true := by
  obtain ⟨w,wp,cap,phase_mod,price⟩ := bounded_seed r
  let z := (2^(r+22)*w)/177147
  let u := 1367+2187*z
  have run : 81*u+1=2^(r+22)*w := by
    have eq := Nat.mod_add_div (2^(r+22)*w) 177147
    rw [show (2^(r+22)*w)%177147=110728 from price] at eq
    dsimp only [u,z]
    clear * - eq
    omega
  have lower : (2:ℕ)^r≤u := by
    have q := Nat.le_mul_of_pos_right (2^(r+22)) wp
    rw [←run,pow_add] at q
    norm_num at q
    clear * - q
    omega
  have up : 0<u := source_positive (s := 4) wp run
  have big : (2:ℕ)^r<16*u-1 := by clear * - lower up; omega
  have live := live_of_bound wp run cap (by omega : 2*123≤r+21)
  have old := remaining_of_run run (show u=1367+2187*z from rfl)
  have phase : 3^r*w=8571+2^104*((3^r*w)/2^104) := by
    have eq := Nat.mod_add_div (3^r*w) (2^104)
    rw [show (3^r*w)%2^104=8571 from phase_mod] at eq
    exact eq.symm
  exact ⟨16*u-1,big,live,old,gate_at_five wp run phase⟩

/-- Arbitrarily large live inputs outside the old fixed visitor are
cleared by the test and merge with a smaller positive starting value. -/
theorem cofinal_live_seen (N : ℕ) :
    ∃ n>N, Live n ∧ DelayedMixedSource.Remaining n ∧ MixedOrbitGate.Seen n ∧ MeetsSmaller n := by
  obtain ⟨n,large,live,old,gate⟩ := live_seen_at_each_clock (N+225) (by omega)
  have growth : N+225 < (2:ℕ)^(N+225) := Nat.lt_two_pow_self
  have bound : N < n := (Nat.le_add_right N 225).trans_lt (growth.trans large)
  have seen : MixedOrbitGate.Seen n := ⟨5,gate⟩
  exact ⟨n,bound,live,old,seen,MixedOrbitGate.ordinary_of_seen seen⟩

#print axioms live_of_bound
#print axioms gate_at_five
#print axioms live_seen_at_each_clock
#print axioms cofinal_live_seen

end CollatzConjecture.OddRunHalvingLive
