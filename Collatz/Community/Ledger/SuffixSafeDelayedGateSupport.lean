import Collatz.Community.Ledger.SuffixSafeCofinalBand10897
import Collatz.Community.Ledger.OriginalSparseGapMeetingRealization

namespace CollatzConjecture.SuffixSafeWallet.DelayedGate
open Function FullHorizonOccupancy TriplingOneFamilySparseRequests TriplingMersenneSupport RegistryHistogramComposition
open private odd_slope from Collatz.Community.Ledger.OriginalSparseGapMeetingRealization
attribute [local irreducible] paperRequests
set_option maxRecDepth 50000
set_option maxHeartbeats 1000000

def index (v : ℕ) := 20073644872+34359738368*v
def price (v : ℕ) := Lift10897.price (index v)
def displacement (v : ℕ) := 40095236113237+68630377364883*v
private def N (v : ℕ) := 670412880689031050522623+1147535055337323786928128*v

private theorem initial (v i : ℕ) (hi : i ≤ 72) : 2^i ≤ shortcutSlope i (N v) := by
  have tab : ∀ i : Fin 73, 2^(i:ℕ) ≤ shortcutSlope i 670412880689031050522623 := by decide +kernel
  have res : N v ≡ 670412880689031050522623 [MOD 2^72] := by
    change (670412880689031050522623+1147535055337323786928128*v)%4722366482869645213696=
      670412880689031050522623%4722366482869645213696
    omega
  rw [slope_eq_of_modEq (res.of_dvd (pow_dvd_pow 2 hi))]
  exact tab ⟨i,by omega⟩

private theorem at72 (v : ℕ) :
    shortcutStep^[72] (N v)+1=50031545098999707*displacement v := by
  have run := shortcutIterate_add_pow 72 670412880689031050522623 (243*v)
  have start : 670412880689031050522623+2^72*(243*v)=N v := by unfold N;norm_num;omega
  have fixed : shortcutStep^[72] 670412880689031050522623=2006026613854458688471281821558 ∧
      shortcutSlope 72 670412880689031050522623=14130386091738734504764811067 := by decide +kernel
  rw [start,fixed.1,fixed.2] at run
  unfold displacement
  omega

private theorem address (E : ℕ) : ∃ r, 2^E ∣ displacement r := by
  induction E with
  | zero => exact ⟨0,one_dvd _⟩
  | succ e ih =>
    obtain ⟨r,t,ht⟩ := ih
    by_cases even : t%2=0
    · refine ⟨r,t/2,?_⟩
      rw [ht,pow_succ,Nat.mul_assoc]
      rw [show 2*(t/2)=t by omega]
    · refine ⟨r+2^e,(t+68630377364883)/2,?_⟩
      have lift : displacement (r+2^e) = displacement r+2^e*68630377364883 := by unfold displacement;ring
      rw [lift,ht,←Nat.mul_add,pow_succ,Nat.mul_assoc]
      rw [show 2*((t+68630377364883)/2)=t+68630377364883 by omega]

private theorem funded {v : ℕ} (live : Live (N v)) : S (price v) := by
  let r : RequestRay := ⟨972799,497664,147577258,75497472⟩
  have inside : r∈rowsAt 217 := by decide +kernel
  have mem : r∈paperRequests := by
    apply List.mem_of_mem_tail
    rw [physical_tail]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨217,List.mem_range.mpr (by decide),inside⟩)
  let t := 33+67108864*index v
  have src : source r t=N v := by
    change 972799+497664*(33+67108864*(20073644872+34359738368*v))=670412880689031050522623+1147535055337323786928128*v
    omega
  have par : parent r t=price v := by
    change 147577258+75497472*(33+67108864*index v)=2638993834+5066549580791808*index v
    omega
  have prof : parent r t%144=10 := by rw [par];unfold price Lift10897.price;omega
  have sz : (N v).size=(N v).log2+1 :=
    Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le live.1.ne'))
  have surv : drops (source r t) (Nat.size (source r t)) (source r t)=false := by
    rw [src,sz];exact (live_iff_drops live.1).mp live
  have found := sparse_of_request (fuel:=Nat.size) mem (by decide) prof surv
  rw [par] at found
  exact found

/-- Arbitrarily deep cycle precision is compatible with actual paper-gate
membership and arbitrarily large prices in the observed 97-dart family. -/
theorem cofinal_deep (E K : ℕ) : ∃ v, K<v ∧ S (price v) ∧ 2^E ∣ displacement v := by
  obtain ⟨r,rd⟩ := address E
  let stride := 1147535055337323786928128*2^E
  have positive : 0<stride := by dsimp [stride]; positivity
  have order : stride.factorization 2=72+E := by
    have init : (1147535055337323786928128:ℕ).factorization 2=72 := by decide +kernel
    dsimp only [stride]
    rw [Nat.factorization_mul (by decide) (by positivity),Finsupp.add_apply,init,
      Nat.factorization_pow_self (by decide : Nat.Prime 2)]
  have div : 2^E ∣ shortcutStep^[72] (N r)+1 := by
    rw [at72];exact dvd_mul_of_dvd_right rd _
  have pre : ∀ i ≤ stride.factorization 2, 2^i ≤ shortcutSlope i (N r) := by
    rw [order]
    intro i hi
    by_cases first : i ≤ 72
    · exact initial _ _ first
    let j := i-72
    have cut : i=72+j := by dsimp [j];omega
    have jE : j ≤ E := by omega
    rw [cut,pow_add,shortcutSlope_add]
    have tail := odd_slope (allOddShortcutPrefix_of_dvd_add_one ((pow_dvd_pow 2 jE).trans div))
    rw [tail]
    exact Nat.mul_le_mul (initial r 72 le_rfl) (Nat.pow_le_pow_left (by decide) j)
  obtain ⟨n,far,res,live⟩ := (progression_iff (N r) stride positive).mpr pre (N r+stride*K)
  have base : N r ≤ n := by omega
  obtain ⟨t,et⟩ := (Nat.modEq_iff_exists_eq_add base).mp res.symm
  let v := r+2^E*t
  have shape : N v=n := by rw [et];dsimp only [v,N,stride];ring
  have big : K<t := by
    rw [et] at far
    have comp : stride*K<stride*t := by omega
    exact Nat.lt_of_mul_lt_mul_left comp
  have tv : t ≤ v := by
    have h := Nat.le_mul_of_pos_left t (by positivity : 0<2^E)
    dsimp [v];omega
  refine ⟨v,by omega,funded (shape ▸ live),?_⟩
  obtain ⟨z,ez⟩ := rd
  refine ⟨z+68630377364883*t,?_⟩
  change 40095236113237+68630377364883*(r+2^E*t)=2^E*(z+68630377364883*t)
  change 40095236113237+68630377364883*r=2^E*z at ez
  rw [Nat.mul_add,←Nat.add_assoc,ez,Nat.mul_add]
  ring

end CollatzConjecture.SuffixSafeWallet.DelayedGate
