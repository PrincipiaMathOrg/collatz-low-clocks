import Collatz.Ledger.HLScopePolicy

/-!
# A second class of cheap odd-gap streams

The unrestricted 110/101 alphabet produces a companion whose two
interleaved gap sequences are bounded perturbations of progressions.
Assigning a lower weight to this class is compatible with shifts and
reversed spans. No escaping stream of gaps 1 and 2 belongs to it.
-/

namespace CollatzConjecture.HLAlternatingPrice

open HLScopeFilter SignedPulseRestart

/-- The two integer means are allowed to coincide. -/
def Alt (e : ℕ → ℕ) : Prop :=
  ∃ (a c : ℕ → ℤ) (B : ℤ), (∀ i, a (i+2) = a i) ∧
    (∀ i, -B ≤ c i ∧ c i ≤ B) ∧
    ∀ i, (e i : ℤ)+c (i+2) = a i+c i

variable {e f x : ℕ → ℕ}

theorem shift (h : Alt e) (i : ℕ) : Alt (fun n => e (i+n)) := by
  obtain ⟨a,c,B,ha,hb,hc⟩ := h
  exact ⟨fun n => a (i+n),fun n => c (i+n),B,
    fun n => by simpa [Nat.add_assoc] using ha (i+n),fun n => hb (i+n),
    fun n => by simpa [Nat.add_assoc] using hc (i+n)⟩

theorem reversed (r h : ℕ) (q : Alt e)
    (hf : ∀ i, f i + e (i+r) = e i + e (i+r+h)) : Alt f := by
  obtain ⟨a,c,B,ha,hb,hc⟩ := q
  refine ⟨fun i => a i + a (i+r+h) - a (i+r),fun i => c i + c (i+r+h) - c (i+r),
    3*B,fun i => ?_,fun i => ?_,fun i => ?_⟩
  all_goals dsimp only
  · rw [show i+2+r+h=i+r+h+2 by omega,show i+2+r=i+r+2 by omega,ha,ha,ha]
  · have := hb i
    have := hb (i+r+h)
    have := hb (i+r)
    omega
  · rw [show i+2+r+h=i+r+h+2 by omega,show i+2+r=i+r+2 by omega]
    have := hc i
    have := hc (i+r+h)
    have := hc (i+r)
    have := hf i
    omega

private theorem constant {z : ℕ → ℤ} {B : ℤ}
    (bound : ∀ i, -B ≤ z i) (le : ∀ i, z (i+1) ≤ z i) :
    ∃ N, ∀ i ≥ N, z (i+1)=z i := by
  classical
  have ex : ∃ n : ℕ, ∃ i, (B+z i).toNat = n := ⟨_,0,rfl⟩
  obtain ⟨N,hN⟩ := Nat.find_spec ex
  have mono : Antitone z := antitone_nat_of_succ_le le
  refine ⟨N,fun i hi => ?_⟩
  have hi' := Nat.find_min' ex (show ∃ t, (B+z t).toNat=(B+z (i+1)).toNat from ⟨_,rfl⟩)
  have := mono hi
  have := le i
  have := bound N
  have := bound (i+1)
  omega

theorem binary (hx : Marks x e) (hu : HasUnboundedOrbit (x 0))
    (hd : ∀ i, e i ≤ 2) : ¬ Alt e := by
  rintro ⟨a,c,B,ha,hb,hc⟩
  let z (i : ℕ) := if a i ≤ 1 then c i else -c i
  have cap (i : ℕ) : -B ≤ z i := by
    have := hb i
    unfold z
    split <;> omega
  have le (i : ℕ) : z (i+2) ≤ z i := by
    have := hx.pos i
    have := hd i
    have := hc i
    unfold z
    rw [ha]
    split <;> omega
  have down (i : ℕ) : z (i+1) + z (i+1+1) ≤ z i + z (i+1) := by
    change z (i+1) + z (i+2) ≤ _
    have := le i
    omega
  obtain ⟨N,hN⟩ := constant (z:=fun i => z i + z (i+1)) (B:=2*B)
    (fun i => by have := cap i; have := cap (i+1); omega) down
  have flat (i : ℕ) (hi : N ≤ i) : c (i+2) = c i := by
    have eq : z (i+2) = z i := by
      have := hN i hi
      change z (i+1) + z (i+2) = z i + z (i+1) at this
      omega
    unfold z at eq
    rw [ha] at eq
    split at eq <;> omega
  have val (i : ℕ) (hi : N ≤ i) : (e i : ℤ)=a i := by
    have := hc i
    rw [flat i hi] at this
    omega
  have eq : ∀ n, e (N+n) = e (N+2+n) := by
    intro n
    rw [show N+2+n=N+n+2 by omega]
    have := val (N+n) (by omega)
    have := val (N+n+2) (by omega)
    have := ha (N+n)
    omega
  have := HLScopeLift.distinct hx hu eq
  omega

#print axioms shift
#print axioms reversed
#print axioms binary


open HLScopePolicy

def policy : Policy := {
  extra := Alt
  lo := 1
  hi := 3
  pos := by decide
  margin := by decide
  shift := fun h i => shift h i
  reversed := fun r h q hf => reversed r h q hf
  binary := fun h u d => binary h u d
}

variable {m : ℕ} {v b : ℕ → ℕ}

/-- The original and companion paths are simultaneous, with two
odd inputs per triple in both paths. -/
private theorem one {v w b : ℕ} (big : 3 ≤ v)
    (bit : b ≤ 1) (step : 8*w=9*v+b) :
    shortcutStep^[3] (2*v-5) = 2*w-5 ∧ shortcutOddCount 3 (2*v-5)=2 ∧
    shortcutStep^[3] (5*v-5) = 5*w-5 ∧ shortcutOddCount 3 (5*v-5)=2 := by
  simp only [shortcutOddCount, show 3 = Nat.succ (Nat.succ (Nat.succ 0)) by rfl,
    Function.iterate_succ_apply,Function.iterate_zero_apply,shortcutStep,Nat.even_iff]
  constructor
  · split_ifs <;> omega
  constructor
  · split_ifs <;> omega
  constructor <;> split_ifs <;> omega

private theorem large (p : Packets m v b) (i : ℕ) : 3 ≤ v i := by
  induction i with
  | zero => have := p.1; omega
  | succ i ih => have := p.2 i; omega

theorem simultaneous (p : Packets m v b) (i : ℕ) :
    shortcutStep^[3*i] m = 2*v i-5 ∧ shortcutOddCount (3*i) m=2*i ∧
    shortcutStep^[3*i] (5*v 0-5) = 5*v i-5 ∧ shortcutOddCount (3*i) (5*v 0-5)=2*i := by
  induction i with
  | zero =>
    have := p.1
    simp [shortcutOddCount]
    omega
  | succ i ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    obtain ⟨a,c,d,g⟩ := one (large p i) (p.2 i).1 (p.2 i).2
    rw [Nat.mul_succ 3,Nat.mul_succ 2,shortcutOddCount_add,shortcutOddCount_add,
      h₂,h₄,h₁,h₃,c,g,Nat.add_comm (3*i),Function.iterate_add_apply,
      Function.iterate_add_apply,h₁,h₃,a,d]
    exact ⟨rfl,rfl,rfl,rfl⟩

/-- No prediction, sparsity, or lower bound on the opening is used here. -/
theorem visitor (p : Packets m v b) (hu : HasUnboundedOrbit m) (hp : 0 < m) :
    HasUnboundedOrbit (5*v 0-5) ∧
    shortcutLimitScore (5*v 0-5) ≤ (5/2:ℝ)*shortcutLimitScore m := by
  have co : HLScopeScore.Cofinal m (5*v 0-5) (5/2) 5 := by
    intro n
    obtain ⟨h₁,h₂,h₃,h₄⟩ := simultaneous p n
    refine ⟨3*n,3*n,by omega,by omega,5/2,by norm_num,?_,?_⟩
    · unfold HLScopeScore.pull
      rw [h₂,h₄,mul_comm]
    · rw [h₁,h₃]
      have : (2:ℕ)*(5*v n-5) ≤ 5*((2*v n-5)+5) := by omega
      have h : (2:ℝ)*↑(5*v n-5) ≤ 5*(↑(2*v n-5)+5) := by exact_mod_cast this
      linarith only [h]
  exact co.transfer hp hu (by have := large p 0; omega) (by norm_num) (by norm_num)

#print axioms simultaneous
#print axioms visitor


/-- The first odd mark of the visitor. If b₀=0, this is the visitor itself. -/
theorem mark_light (p : Packets m v b) :
    Light policy ((5*v 0-5)/(1+b 0)) := by
  let a (i : ℕ) := (5*v i-5)/(1+b i)
  let x (i : ℕ) := if i%2=0 then a (i/2) else (3*a (i/2)+1)/2
  let e (i : ℕ) := if i%2=0 then 1 else 2+b (i/2+1)-b (i/2)
  have ev (i : ℕ) : x (2*i) = a i ∧ e (2*i) = 1 := by
    simp [x,e,show 2*i/2=i by omega]
  have od (i : ℕ) : x (2*i+1) = (3*a i+1)/2 ∧ e (2*i+1)=2+b (i+1)-b i := by
    simp [x,e,show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega]
  have marks : Marks x e := by
    constructor
    · intro i
      have := p.2 (i/2)
      unfold e
      split <;> omega
    intro i
    rcases Nat.even_or_odd i with ⟨n,h⟩|⟨n,h⟩
    · rw [show i=2*n by omega,(ev n).2,(ev n).1,(od n).1]
      have := p.2 n
      have := large p n
      unfold a
      rcases (show b n = 0 ∨ b n = 1 by omega) with z|z <;> rw [z] <;> norm_num <;> omega
    · rw [show i=2*n+1 by omega,(od n).2,(od n).1,
        show 2*n+1+1=2*(n+1) by omega,(ev (n+1)).1]
      have := large p n
      have := p.2 n
      have := p.2 (n+1)
      unfold a
      rcases (show b n = 0 ∨ b n = 1 by omega) with z|z <;>
        rcases (show b (n+1) = 0 ∨ b (n+1) = 1 by omega) with r|r <;>
        rw [z,r] <;> norm_num <;> omega
  have h0 : x 0 = (5*v 0-5)/(1+b 0) := by simp [x,a]
  rw [← h0]
  apply extra_light policy marks
  change Alt e
  refine ⟨fun i => if i%2=0 then 1 else 2,
    fun i => if i%2=0 then 0 else -(b (i/2) : ℤ),1,?_,?_,?_⟩
  · intro i
    dsimp only
    rw [show (i+2)%2=i%2 by omega]
  · intro i
    have := p.2 (i/2)
    dsimp only
    split <;> omega
  · intro i
    dsimp only [e]
    rw [show (i+2)%2=i%2 by omega,show (i+2)/2=i/2+1 by omega]
    have := p.2 (i/2)
    split <;> omega

/-- An unrestricted packet source cannot minimize this score. -/
theorem no_packets (hm : Least policy m) (p : Packets m v b) : False := by
  have ht := packets_heavy policy hm.escapes p
  have core : HLScopeScore.Least m :=
    ⟨hm.pos,hm.escapes,fun _ hp hu => hm.monotone hp hu (fun l => (ht l).elim)⟩
  have z : b 0 = 0 := by
    by_contra ne
    have := p.1
    have := p.2 0
    have h := core.critical 2
    rw [← shortcutOddCount_mod_pow,show m % 2^2=1 by norm_num; omega] at h
    exact (by decide : ¬ 2^2 ≤ 3^shortcutOddCount 2 1) h
  have hg := mark_light p
  rw [z,add_zero,Nat.div_one] at hg
  obtain ⟨hu,hk⟩ := visitor p hm.escapes hm.pos
  apply hm.pay_light ht hg (by have := large p 0; omega) hu
  change ((1:ℕ) : ℝ) * _ < ((3:ℕ) : ℝ) * _
  norm_num
  linarith only [hm.score_pos,hk]

#print axioms mark_light
#print axioms no_packets


/-- Every odd source has a complete sequence of odd visits. -/
theorem marks_of_odd (ho : Odd m) : ∃ x e, x 0 = m ∧ Marks x e := by
  let V := {n : ℕ // Odd n}
  have jump : ∀ u : V, ∃ w : V, ∃ k : ℕ, 0 < k ∧ 2^k*w.val=3*u.val+1 := by
    intro u
    obtain ⟨k,w,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd
      (show 3*u.val+1 ≠ 0 by omega)
    refine ⟨⟨w,odd⟩,k,?_,eq.symm⟩
    by_contra! nh
    rw [show k=0 by omega,pow_zero,one_mul] at eq
    have := u.property
    rw [Nat.odd_iff] at this odd
    omega
  choose next d pos rule using jump
  let y (i : ℕ) := next^[i] (⟨m,ho⟩ : V)
  refine ⟨fun i => (y i).val,fun i => d (y i),rfl,fun i => pos _,?_⟩
  intro i
  have h : y (i+1)=next (y i) := Function.iterate_succ_apply' next _ _
  rw [h]
  exact rule (y i)

/-- Conversion from an odd gap description back to packet coding. -/
theorem from_gaps (hx : Marks x e) (g : HLScopeLift.Packet e) :
    Packets (x 0) (fun i => (x (2*i)+5)/2) (fun i => e (2*i)-1) := by
  have odd (j) : x j % 2 = 1 := by
    have h := hx.step j
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (hx.pos j).ne'
    rw [hk,pow_succ',mul_assoc] at h
    omega
  constructor
  · have := odd 0
    simp only [mul_zero]
    omega
  intro i
  dsimp only
  rw [Nat.mul_succ]
  have h := g i
  have g₀ := hx.pos (2*i)
  have g₁ := hx.pos (2*i+1)
  have p := hx.step (2*i)
  have q := hx.step (2*i+1)
  rw [show 2*i+1+1=2*i+2 by omega] at q
  have := odd (2*i)
  have := odd (2*i+2)
  rcases (show e (2*i) = 1 ∨ e (2*i) = 2 by omega) with h₀|h₀
  · rw [h₀] at p
    rw [show e (2*i+1)=2 by omega] at q
    norm_num at p q
    omega
  · rw [h₀] at p
    rw [show e (2*i+1)=1 by omega] at q
    norm_num at p q
    omega

/-- All exclusions apply at the same witness. -/
structure Remaining (x e : ℕ → ℕ) : Prop where
  least : Least policy (x 0)
  marks : Marks x e
  critical : ∀ i, 2^date e i ≤ 3^i
  gap : ¬ HLScopeLift.HighLow e
  packet : ¬ HLScopeLift.Packet e
  spans : ∀ h r a b, 3^h < 2^a → 3^r < 2^b → ¬ HLScopeLagScore.Spans e h r a b

theorem reduce (hp : 0 < m) (hu : HasUnboundedOrbit m) : ∃ x e, Remaining x e := by
  obtain ⟨n,hn⟩ := exists_least policy hp hu
  obtain ⟨x,e,h₀,hx⟩ := marks_of_odd hn.odd
  rw [← h₀] at hn
  exact ⟨x,e,hn,hx,hn.critical_date hx,no_highLow hn hx,
    fun g => no_packets hn (from_gaps hx g),
    fun _ _ _ _ ha hb => no_reversed_spans hn hx ha hb⟩

theorem noDivergentOrbit_iff : NoDivergentOrbit ↔ ¬ ∃ x e, Remaining x e := by
  constructor
  · rintro h ⟨x,e,r⟩
    exact (hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mp r.least.escapes (h _ r.least.pos)
  intro h n hp
  by_contra bad
  exact h (reduce hp ((hasUnboundedOrbit_iff_not_hasBoundedOrbit _).mpr bad))

#print axioms marks_of_odd
#print axioms from_gaps
#print axioms reduce
#print axioms noDivergentOrbit_iff

end CollatzConjecture.HLAlternatingPrice
