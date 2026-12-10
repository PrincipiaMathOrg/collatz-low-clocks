import Mathlib
import Collatz.Ledger.MixedResiduesMore

/-! A variable-length ordinary return for profile (2;1,4).

All dynamics in this file use the actual canonical `shortcutStep`.  The
fixed paths are certified by the existing `shortcutIterate_add_pow`, while
the number of common OHHH blocks is arbitrary.  No new rank, interval
certificate or discounted helper is introduced.
-/
namespace CollatzConjecture.OneFamilyUniformBlockReturn

open Function
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def Comparison (P : ℕ → Prop) (B : ℕ) : Prop := P B ↔ P (9*B-1)

/-- Only strictly smaller parents of the same physical profile are used. -/
def ProfileBelow (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ c : ℕ, 0<c → c%144=10 → c<B → Comparison P c

private theorem iterate_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (n r : ℕ) :
    P n ↔ P (shortcutStep^[r] n) := by
  induction r generalizing n with
  | zero => exact Iff.rfl
  | succ r ih =>
    simpa only [Function.iterate_succ_apply] using (hp n).trans (ih (shortcutStep n))

private theorem affine_label {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {r a b s : ℕ}
    (base : shortcutStep^[r] a=b) (slope : shortcutSlope r a=s) (t : ℕ) :
    P (a+2^r*t) ↔ P (b+s*t) := by
  have h := iterate_label hp (a+2^r*t) r
  rw [shortcutIterate_add_pow,base,slope] at h
  exact h

private theorem entry_lower_data :
    shortcutStep^[9] 3466=61 ∧ shortcutSlope 9 3466=9 := by decide +kernel
private theorem entry_upper_data :
    shortcutStep^[9] 31193=1645 ∧ shortcutSlope 9 31193=27 := by decide +kernel
private theorem block_lower_data :
    shortcutStep^[4] 5=1 ∧ shortcutSlope 4 5=3 := by decide +kernel
private theorem block_upper_data :
    shortcutStep^[4] 133=25 ∧ shortcutSlope 4 133=3 := by decide +kernel
private theorem exit_lower_data :
    shortcutStep^[6] 70=10 ∧ shortcutSlope 6 70=9 := by decide +kernel
private theorem exit_upper_data :
    shortcutStep^[6] 1888=89 ∧ shortcutSlope 6 1888=3 := by decide +kernel

/-- Fixed prefixes HOHHHOHHH and OHOOHHHHH. -/
private theorem entry_labels {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (j : ℕ) :
    (P (3466+4608*j) ↔ P (61+81*j)) ∧
    (P (31193+41472*j) ↔ P (1645+2187*j)) := by
  constructor
  · have h := affine_label hp entry_lower_data.1 entry_lower_data.2 (9*j)
    have a : 3466+2^9*(9*j)=3466+4608*j := by norm_num <;> omega
    have b : 61+9*(9*j)=61+81*j := by omega
    rw [a,b] at h
    exact h
  · have h := affine_label hp entry_upper_data.1 entry_upper_data.2 (81*j)
    have a : 31193+2^9*(81*j)=31193+41472*j := by norm_num <;> omega
    have b : 1645+27*(81*j)=1645+2187*j := by omega
    rw [a,b] at h
    exact h

/-- The same OHHH block acts on both arms, preserving y=27x-2. -/
private theorem block_labels {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (5+16*t) ↔ P (1+3*t)) ∧
    (P (133+432*t) ↔ P (25+81*t)) := by
  constructor
  · have h := affine_label hp block_lower_data.1 block_lower_data.2 t
    simpa only [show (2:ℕ)^4=16 by decide] using h
  · have h := affine_label hp block_upper_data.1 block_upper_data.2 (27*t)
    have a : 133+2^4*(27*t)=133+432*t := by norm_num <;> omega
    have b : 25+3*(27*t)=25+81*t := by omega
    rw [a,b] at h
    exact h

/-- Fixed exits HOOHHH and HHHHHO. -/
private theorem exit_labels {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ) :
    (P (70+1024*t) ↔ P (10+144*t)) ∧
    (P (1888+27648*t) ↔ P (89+1296*t)) := by
  constructor
  · have h := affine_label hp exit_lower_data.1 exit_lower_data.2 (16*t)
    have a : 70+2^6*(16*t)=70+1024*t := by norm_num <;> omega
    have b : 10+9*(16*t)=10+144*t := by omega
    rw [a,b] at h
    exact h
  · have h := affine_label hp exit_upper_data.1 exit_upper_data.2 (432*t)
    have a : 1888+2^6*(432*t)=1888+27648*t := by norm_num <;> omega
    have b : 89+3*(432*t)=89+1296*t := by omega
    rw [a,b] at h
    exact h

/-- Arbitrarily many legal common blocks. The two integral coordinate
identities ensure the correct parity throughout, rather than sampling it. -/
theorem uniform_loop {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r : ℕ) :
    ∀ {m x z : ℕ}, 13*x=1+16^r*m → 13*z=1+3^r*m →
      (P x ↔ P z) ∧ (P (27*x-2) ↔ P (27*z-2)) := by
  induction r with
  | zero =>
    intro m x z initial final
    norm_num only [pow_zero,one_mul] at initial final
    have eqn : x=z := by omega
    subst z
    exact ⟨Iff.rfl,Iff.rfl⟩
  | succ r ih =>
    intro m x z initial final
    have hi : 13*x=1+16*(16^r*m) := by
      calc
        13*x=1+16^(r+1)*m := initial
        _=1+16*(16^r*m) := by rw [pow_succ]; ring
    let t := x/16
    have xeq : x=5+16*t := by dsimp [t]; omega
    have hm : 16^r*m=4+13*t := by omega
    have next : 13*(1+3*t)=1+16^r*(3*m) := by
      rw [show 16^r*(3*m)=3*(16^r*m) by ring]
      omega
    have hz : 13*z=1+3^r*(3*m) := by
      calc
        13*z=1+3^(r+1)*m := final
        _=1+3^r*(3*m) := by rw [pow_succ]; ring
    obtain ⟨lo,up⟩ := ih next hz
    have block := block_labels hp t
    have l : P x ↔ P (1+3*t) := by rw [xeq]; exact block.1
    have ux : 27*x-2=133+432*t := by omega
    have uz : 27*(1+3*t)-2=25+81*t := by omega
    have u : P (27*x-2) ↔ P (27*(1+3*t)-2) := by
      rw [ux,uz]
      exact block.2
    exact ⟨l.trans lo,u.trans up⟩

theorem power_coordinate (r : ℕ) : 2^(4*r+5)=32*16^r := by
  rw [show 4*r+5=5+4*r by omega,pow_add,pow_mul]
  norm_num

/-- A rank-free equivalence, with an arbitrary block count r and arbitrary
cofactor satisfying the two exact arithmetic guards. -/
theorem return_iff {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m s k : ℕ)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=101+13312*s) :
    Comparison P (10+144*k) ↔ Comparison P (10+1296*s) := by
  let B := 10+144*k
  let c := 10+1296*s
  let j := k/32
  have src : 117*k+8=32*(16^r*m) := by
    rw [power_coordinate,Nat.mul_assoc] at source
    exact source
  have keq : k=24+32*j := by dsimp [j]; omega
  have beq : B=3466+4608*j := by dsimp [B]; omega
  have hm : 16^r*m=88+117*j := by omega
  let x := 61+81*j
  let z := 70+9216*s
  have initial : 13*x=1+16^r*(9*m) := by
    rw [show 16^r*(9*m)=9*(16^r*m) by ring]
    dsimp [x]
    omega
  have final : 13*z=1+3^r*(9*m) := by
    rw [show 3^r*(9*m)=9*(3^r*m) by ring]
    dsimp [z]
    omega
  obtain ⟨looplo,loopup⟩ := uniform_loop hp r initial final
  have pre := entry_labels hp j
  have post := exit_labels hp (9*s)
  have lowpre : P B ↔ P x := by rw [beq]; exact pre.1
  have upperB : 9*B-1=31193+41472*j := by omega
  have upperX : 27*x-2=1645+2187*j := by dsimp [x]; omega
  have uppre : P (9*B-1) ↔ P (27*x-2) := by
    rw [upperB,upperX]
    exact pre.2
  have zshape : z=70+1024*(9*s) := by dsimp [z]; ring
  have cshape : c=10+144*(9*s) := by dsimp [c]; ring
  have lowpost : P z ↔ P c := by rw [zshape,cshape]; exact post.1
  have upperZ : 27*z-2=1888+27648*(9*s) := by dsimp [z]; omega
  have upperC : 9*c-1=89+1296*(9*s) := by dsimp [c]; omega
  have uppost : P (27*z-2) ↔ P (9*c-1) := by
    rw [upperZ,upperC]
    exact post.2
  have lo := lowpre.trans (looplo.trans lowpost)
  have up := uppre.trans (loopup.trans uppost)
  change (P B ↔ P (9*B-1)) ↔ (P c ↔ P (9*c-1))
  constructor
  · intro h
    exact lo.symm.trans (h.trans up)
  · intro h
    exact lo.trans (h.trans up.symm)

/-- The returned 214 parent is strictly smaller for every block count and
every positive cofactor, with no asymptotic exception. -/
theorem smaller (r m s k : ℕ) (positive : 0 < m)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=101+13312*s) : 10+1296*s < 10+144*k := by
  have src : 117*k+8=32*(16^r*m) := by
    rw [power_coordinate,Nat.mul_assoc] at source
    exact source
  have parent : 832*(10+144*k)=32768*(16^r*m)+128 := by omega
  have target : 832*(10+1296*s)=81*(3^r*m)+139 := by omega
  have powers : 3^r≤16^r := by gcongr <;> norm_num
  have ordered := Nat.mul_le_mul_right m powers
  have pos : 0<16^r*m := Nat.mul_pos (pow_pos (by decide) r) positive
  omega

/-- A genuine same-family induction step: the only purchased comparison
is at c=10+1296s, below the unchanged original B. -/
theorem comparison_of_below {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m s k : ℕ) (positive : 0 < m)
    (source : 117*k+8=2^(4*r+5)*m) (phase : 3^r*m=101+13312*s)
    (below : ProfileBelow P (10+144*k)) : Comparison P (10+144*k) := by
  apply (return_iff hp r m s k source phase).mpr
  exact below (10+1296*s) (by omega) (by omega) (smaller r m s k positive source phase)

/-- Shared entry and arbitrary common blocks, with the endpoint given by
an exact integral coordinate identity. -/
theorem endpoint_labels {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m k z : ℕ)
    (source : 117*k+8=2^(4*r+5)*m)
    (final : 13*z=1+3^r*(9*m)) :
    (P (10+144*k) ↔ P z) ∧
    (P (9*(10+144*k)-1) ↔ P (27*z-2)) := by
  let j := k/32
  have src : 117*k+8=32*(16^r*m) := by
    rw [power_coordinate,Nat.mul_assoc] at source
    exact source
  have keq : k=24+32*j := by dsimp [j]; omega
  have hm : 16^r*m=88+117*j := by omega
  let x := 61+81*j
  have initial : 13*x=1+16^r*(9*m) := by
    rw [show 16^r*(9*m)=9*(16^r*m) by ring]
    dsimp [x]
    omega
  obtain ⟨lo,up⟩ := uniform_loop hp r initial final
  have pre := entry_labels hp j
  have beq : 10+144*k=3466+4608*j := by omega
  have upperB : 9*(10+144*k)-1=31193+41472*j := by omega
  have upperX : 27*x-2=1645+2187*j := by dsimp [x]; omega
  constructor
  · have e : P (10+144*k) ↔ P x := by rw [beq]; exact pre.1
    exact e.trans lo
  · have e : P (9*(10+144*k)-1) ↔ P (27*x-2) := by
      rw [upperB,upperX]
      exact pre.2
    exact e.trans up

private theorem merger_exit {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (f a e l u t : ℕ)
    (lower : shortcutStep^[f] a=e ∧ shortcutSlope f a=l)
    (upper : shortcutStep^[f] (27*a-2)=e ∧ shortcutSlope f (27*a-2)=u)
    (slope : 9*l=243*u) :
    P (a+2^f*(9*t)) ↔ P ((27*a-2)+2^f*(243*t)) := by
  have lo := affine_label hp lower.1 lower.2 (9*t)
  have up := affine_label hp upper.1 upper.2 (243*t)
  have eqn : e+l*(9*t)=e+u*(243*t) := by
    rw [show l*(9*t)=(9*l)*t by ring,
      show u*(243*t)=(243*u)*t by ring,slope]
  rw [eqn] at lo
  exact lo.trans up.symm

private theorem comparison_of_merger_exit {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m k f a e l u s : ℕ)
    (source : 117*k+8=2^(4*r+5)*m)
    (final : 13*(a+2^f*(9*s))=1+3^r*(9*m)) (positive : 0 < a)
    (lower : shortcutStep^[f] a=e ∧ shortcutSlope f a=l)
    (upper : shortcutStep^[f] (27*a-2)=e ∧ shortcutSlope f (27*a-2)=u)
    (slope : 9*l=243*u) : Comparison P (10+144*k) := by
  obtain ⟨lo,up⟩ := endpoint_labels hp r m k (a+2^f*(9*s)) source final
  have h := merger_exit hp f a e l u s lower upper slope
  have shape : (27*a-2)+2^f*(243*s)=27*(a+2^f*(9*s))-2 := by
    have more : 2≤27*a := by omega
    have step : 2^f*(243*s)=27*(2^f*(9*s)) := by ring
    rw [step]
    omega
  rw [shape] at h
  exact lo.trans (h.trans up.symm)

/-- An unconditional merger after 9+4r+9 ordinary steps on each arm.
This family buys no comparison and needs no rank or Below assumption. -/
theorem ordinary_merger_one {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m s k : ℕ)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=6341+6656*s) : Comparison P (10+144*k) := by
  have final : 13*(4390+2^9*(9*s))=1+3^r*(9*m) := by
    rw [show 3^r*(9*m)=9*(3^r*m) by ring,phase]
    norm_num <;> omega
  exact comparison_of_merger_exit hp r m k 9 4390 695 81 3 s source final
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)

/-- A second unconditional merger, with an arbitrary number of blocks. -/
theorem ordinary_merger_two {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m s k : ℕ)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=3234+53248*s) : Comparison P (10+144*k) := by
  have final : 13*(2239+2^12*(9*s))=1+3^r*(9*m) := by
    rw [show 3^r*(9*m)=9*(3^r*m) by ring,phase]
    norm_num <;> omega
  exact comparison_of_merger_exit hp r m k 12 2239 1196 2187 81 s source final
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)

/-- A third unconditional merger, with an arbitrary number of blocks. -/
theorem ordinary_merger_three {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m s k : ℕ)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=3013+425984*s) : Comparison P (10+144*k) := by
  have final : 13*(2086+2^15*(9*s))=1+3^r*(9*m) := by
    rw [show 3^r*(9*m)=9*(3^r*m) by ring,phase]
    norm_num <;> omega
  exact comparison_of_merger_exit hp r m k 15 2086 47 729 27 s source final
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)

/-- A fourth unconditional merger, with an arbitrary number of blocks. -/
theorem ordinary_merger_four {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m s k : ℕ)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=422341+851968*s) : Comparison P (10+144*k) := by
  have final : 13*(292390+2^16*(9*s))=1+3^r*(9*m) := by
    rw [show 3^r*(9*m)=9*(3^r*m) by ring,phase]
    norm_num <;> omega
  exact comparison_of_merger_exit hp r m k 16 292390 9758 2187 81 s source final
    (by decide) (by decide +kernel) (by decide +kernel) (by decide)

#print axioms uniform_loop
#print axioms return_iff
#print axioms smaller
#print axioms comparison_of_below
#print axioms endpoint_labels
#print axioms ordinary_merger_one
#print axioms ordinary_merger_two
#print axioms ordinary_merger_three
#print axioms ordinary_merger_four
end CollatzConjecture.OneFamilyUniformBlockReturn
