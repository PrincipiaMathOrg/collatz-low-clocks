import Collatz.Community.Ledger.SparseDigitCost
namespace CollatzConjecture.SparseDigitBlocks
open Function SparseReverseBlocks SparseReverseObstruction SparseDigitCost
open SparseReverseClock (Short Mixed mix mixed_paid)
open SparseReversePaid (member Paid)
open TriplingMersenneSupport (S)
open OneFamilyBoundedRank (Step)
set_option maxHeartbeats 1400000
set_option maxRecDepth 25000

def Success (H g k : ℕ) :=
  let B:=buyer k
  Blocked H B ∧ S B ∧ Short g k ∧ H<g+3 ∧ Mixed B ∧ Paid B ∧
    ∀ P : ℕ → Prop, (∀ n,P n ↔ P (shortcutStep n)) → Step P k

theorem linear {H a b : ℕ} (sm : a<3^b) :
    let e:=H+b
    ∃ g, e<reach e ∧ g+22≤19*chunks e ∧
      ∀ N≥reach e, ∃ k₀, ∀ j<3^(N-reach e),
        let k:=k₀+width N*3^reach e*j
        Prefix H a b k ∧ Fits N k ∧ Success H g k := by
  let e:=H+b
  have sm' : 3^H*a<3^e := by unfold e;rw [pow_add];exact Nat.mul_lt_mul_of_pos_left sm (by positivity)
  obtain ⟨g,A,small,lb,gb,all⟩:=SparseDigitCost.phase sm'
  refine ⟨g,lb,gb,?_⟩
  intro N hn
  obtain ⟨r,hr⟩:=impose small hn
  refine ⟨A+3^reach e*r,?_⟩
  intro j hj
  have eq : A+3^reach e*r+width N*3^reach e*j=A+3^reach e*(r+width N*j) := by ring
  dsimp only
  rw [eq]
  obtain ⟨⟨n,form⟩,short⟩:=all (r+width N*j)
  have f : A+3^reach e*(r+width N*j)=3^H*(a+3^b*n) := by
    change A+3^reach e*(r+width N*j)=3^H*a+3^e*n at form
    rw [form];unfold e;rw [pow_add];ring
  have level : H≤N := by change N ≥ reach e at hn; have : H ≤ e := Nat.le_add_right _ _;omega
  have fit:=hr j hj
  have bad:=blocked level (by exact ⟨_,f⟩) fit
  have m:=mix fit short
  have late : H<g+3 := by
    obtain ⟨y,_,yc,hit⟩:=short
    exact delay bad (by omega) hit
  exact ⟨⟨n,f⟩,fit,bad,member bad,short,late,m,mixed_paid (member bad) m,
    fun _ inv _ => SparseReverseClock.transfer inv m⟩

theorem height {N k : ℕ} (fit : Fits N k) :
    2^(4*N+99) ≤ buyer k ∧ buyer k < 2^(6*N+110) := by
  have rel : 27*buyer k+2=16*tower k := by unfold buyer tower;omega
  have lo := fit.2.1
  have hi := fit.2.2
  unfold width at lo hi
  have l : 2^(4*N+100)=2^(4*N+99)*2 := pow_succ _ _
  have u : tower k < 2^(4*N+100)*4^(N+5) :=
    hi.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_add,show 2^2*N+100+2*(N+5)=6*N+110 by ring] at u
  omega

def stride (H : ℕ) := width (4*H+56)*3^reach H

/-- 3^H distinct genuine sparse inputs below an explicit exponential cutoff,
    with a linear lower and upper bound on the terminal clock. -/
theorem polynomial (H : ℕ) :
    ∃ g k₀, H<g+3 ∧ g≤5*H+74 ∧ 0 < stride H ∧
      ∀ j<3^H, let k:=k₀+stride H*j
        2^(16*H+323) ≤ buyer k ∧ buyer k<2^(24*H+446) ∧
        3^H∣k ∧ Success H g k := by
  obtain ⟨g,lb,gb,all⟩:=linear (H:=H) (a:=0) (b:=0) (by decide)
  simp only [Nat.add_zero] at lb gb all
  have r : reach H ≤ 3*H+56 := by unfold reach chunks;omega
  obtain ⟨k₀,h⟩:=all (4*H+56) (by omega)
  have pp : 0 < 3^H := by positivity
  have z := h 0 (lt_of_lt_of_le pp (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨g,k₀,z.2.2.2.2.2.1,by unfold chunks at gb;omega,by unfold stride width;positivity,?_⟩
  intro j hj
  obtain ⟨⟨n,e⟩,fit,success⟩:=h j (lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) (by omega)))
  have he:=height fit
  rw [show 4*(4*H+56)+99=16*H+323 by ring,show 6*(4*H+56)+110=24*H+446 by ring] at he
  exact ⟨he.1,he.2,⟨_,e⟩,success⟩

#print axioms linear
#print axioms height
#print axioms polynomial
end CollatzConjecture.SparseDigitBlocks
