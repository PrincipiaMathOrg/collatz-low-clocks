import Mathlib.Tactic

/-!
Port of `Ray29InverseDurationTradeoff.lean` from findings note n-a1b09d3896
(SHA-256 b524b7ed94268f320fb6d6a1ab882766d13fe9874ccbbe69e6d9a0e212cb261c),
adapted to the actual ordinary lower ray 29 (`buyer t = B_t` below; fixed
1721-step 42-odd section from n-271ba16723). The four named theorems
`exact_clock_predecessor`, `duration_tradeoff`, `failure_floor`,
`exact_index_power` are preserved; `duration_power` and `all_clock_gain`
record the payoff forms asked for in lean-4e531b4d4fb7. The large
certificates stay explicit hypotheses (`Section`, `InversePolicy`,
`PhysicalSection`); independent integer-check receipts: 1721-step section
table SHA-256 954a4939d352066b0bda915674e46cfcbb88753ae1d39c0abc78c9cea0391569
(n-271ba16723), 47/22 depth-13 inverse-policy table SHA-256
24e85bdbe6c5ead226f286bd5984dd69211ba3a10f62c13b02afaa49564572e7
(n-a1b09d3896), seed `z < 2^488` of first-hit time 7710 with `V z = 57`.
-/

namespace CollatzConjecture.Ray29InverseDurationTradeoff

open Function

/-- The ordinary shortcut step: halve even inputs, send odd `n` to `(3n+1)/2`. -/
def step (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `step` is the ledger shortcut step `if Even n then n / 2 else (3 * n + 1) / 2`. -/
theorem step_eq (n : ℕ) : step n = if Even n then n / 2 else (3 * n + 1) / 2 := by
  by_cases he : Even n
  · rw [if_pos he]
    unfold step
    rw [if_pos (Nat.even_iff.mp he)]
  · rw [if_neg he]
    unfold step
    rw [if_neg (fun h => he (Nat.even_iff.mpr h))]

def Unit (n : ℕ) : Prop := ¬ 3 ∣ n

def FirstHit (x h : ℕ) : Prop := (step^[h]) x = 1 ∧ ∀ i < h, (step^[i]) x ≠ 1

/-- `B_t = 5004055690642 + 2972033482752 * t`, the actual ordinary lower ray 29
(n-271ba16723); the step is `2972033482752 = 2^24 * 3^11`. -/
def buyer (t : ℕ) : ℕ := 5004055690642 + 2972033482752 * t

private theorem step_double (x : ℕ) : step (2*x)=x := by
  unfold step
  split <;> omega

private theorem iterate_doubles (q y : ℕ) : (step^[q]) (2^q*y)=y := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [iterate_succ_apply, show 2^(q+1)*y=2*(2^q*y) by rw [pow_succ]; ring,
      step_double, ih]

private theorem unit_doubles {q y : ℕ} (u : Unit y) : Unit (2^q*y) := by
  intro div
  have p : Nat.Prime 3 := by decide
  rcases p.dvd_mul.mp div with left | right
  · have := p.dvd_of_dvd_pow left
    norm_num at this
  · exact u right

private theorem step_odd_inverse {e z y : ℕ} (he : 0 < e) (hit : 3*z+1=2^e*y) :
    (step^[e]) z=y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  rw [show 2^(d+1)*y=2*(2^d*y) by rw [pow_succ]; ring] at hit
  have odd : z%2≠0 := by omega
  rw [iterate_succ_apply]
  have first : step z=(3*z+1)/2 := by simp [step,odd]
  rw [first]
  have next : (3*z+1)/2=2^d*y := by omega
  rw [next,iterate_doubles]

/-- A uniformly selectable inverse-odd potential on the positive ternary units. -/
def InversePolicy (a b : ℕ) (V : ℕ → ℕ) : Prop :=
  ∀ y, 2 < y → Unit y → ∃ e z, 0 < e ∧ 2 < z ∧ Unit z ∧
    3*z+1=2^e*y ∧ b*e+V z≤a+V y

/-- Fill the exact clock by inverse halves after the final affordable odd block.
Accounting for the next block gives the stated lower bound on the odd count. -/
theorem exact_clock_predecessor {a b : ℕ} {V : ℕ → ℕ} (policy : InversePolicy a b V)
    (q y : ℕ) (large : 2 < y) (unit : Unit y) :
    ∃ j x, 2 < x ∧ Unit x ∧ (step^[q]) x=y ∧
      3^j*x≤2^q*y ∧ b*(q+1)≤a*(j+1)+V y := by
  induction q using Nat.strong_induction_on generalizing y with
  | ind q ih =>
    obtain ⟨e,z,ePos,zBig,zUnit,eq,allow⟩ := policy y large unit
    by_cases fits : e≤q
    · obtain ⟨j,x,xBig,xUnit,meet,mass,count⟩ := ih (q-e) (by omega) z zBig zUnit
      refine ⟨j+1,x,xBig,xUnit,?_,?_,?_⟩
      · have decomp : e+(q-e)=q := by omega
        rw [← decomp,iterate_add_apply,meet,step_odd_inverse ePos eq]
      · calc
          3^(j+1)*x = 3*(3^j*x) := by rw [pow_succ]; ring
          _ ≤ 3*(2^(q-e)*z) := Nat.mul_le_mul_left _ mass
          _ = 2^(q-e)*(3*z) := by ring
          _ ≤ 2^(q-e)*(2^e*y) := Nat.mul_le_mul_left _ (by omega)
          _ = 2^q*y := by rw [← Nat.mul_assoc,← pow_add,show q-e+e=q by omega]
      · have time : b*(q+1)=b*e+b*(q-e+1) := by
          rw [← Nat.mul_add,show e+(q-e+1)=q+1 by omega]
        have out : a*(j+1+1)=a*(j+1)+a := by ring
        omega
    · refine ⟨0,2^q*y,?_,unit_doubles unit,iterate_doubles q y,by simp,?_⟩
      · have one : 0 < (2:ℕ)^q := by positivity
        exact large.trans_le (Nat.le_mul_of_pos_left _ one)
      · have more : b*(q+1)≤b*e := Nat.mul_le_mul_left _ (by omega)
        simp only [zero_add,Nat.mul_one]
        omega

private theorem iter_one_small (q : ℕ) : (step^[q]) 1 = 1 ∨ (step^[q]) 1 = 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [iterate_succ_apply']
    rcases ih with h | h <;> rw [h] <;> decide

private theorem no_earlier_one {q x y : ℕ} (hit : (step^[q]) x=y) (large : 2<y) :
    ∀ i < q, (step^[i]) x ≠ 1 := by
  intro i lt one
  have sum : q-i+i=q := by omega
  rw [← sum,iterate_add_apply,one] at hit
  rcases iter_one_small (q-i) with a | a <;> omega

private theorem prepend_first_hit {q x y h : ℕ} (meet : (step^[q]) x=y) (large : 2<y)
    (first : FirstHit y h) : FirstHit x (h+q) := by
  refine ⟨by rw [iterate_add_apply,meet,first.1],?_⟩
  intro i small
  by_cases early : i<q
  · exact no_earlier_one meet large i early
  · rw [← show i-q+q=i by omega,iterate_add_apply,meet]
    exact first.2 _ (by omega)

/-- A physical section with exactly `o` odd steps gives the strict affine
size inequality recorded here. Its certificate can be supplied separately. -/
def Section (H o : ℕ) : Prop :=
  ∀ y, 2 < y → Unit y → ∃ t, (step^[H]) (buyer t)=y ∧ 3^o*buyer t < 2^H*y

/-- The physical fixed 1721-step section with 42 odds from n-271ba16723, with
selected index `idx` satisfying `idx (y + 3^53 * v) = idx y + 2^1697 * v`.
The section certificate is an explicit hypothesis; independent replay
receipts are in the file header. -/
def PhysicalSection (idx : ℕ → ℕ) : Prop :=
  Section 1721 42 ∧ ∀ y v, idx (y + 3^53 * v) = idx y + 2^1697 * v

/-- Every prescribed long first-hit time has a natural ray witness with this
explicit clock-versus-index tradeoff. -/
theorem duration_tradeoff {a b H o h z : ℕ} {V : ℕ → ℕ}
    (policy : InversePolicy a b V) (section_ : Section H o) (large : 2<z)
    (unit : Unit z) (seed : FirstHit z h) (q : ℕ) :
    ∃ j t, b*(q+1)≤a*(j+1)+V z ∧ FirstHit (buyer t) (h+q+H) ∧
      3^(o+j)*buyer t < 2^(H+q)*z := by
  obtain ⟨j,x,xBig,xUnit,hit,size,cost⟩ := exact_clock_predecessor policy q z large unit
  obtain ⟨t,contact,physical⟩ := section_ x xBig xUnit
  refine ⟨j,t,cost,prepend_first_hit contact xBig (prepend_first_hit hit large seed),?_⟩
  calc
    3^(o+j)*buyer t = 3^j*(3^o*buyer t) := by rw [pow_add]; ring
    _ < 3^j*(2^H*x) := Nat.mul_lt_mul_of_pos_left physical (by positivity)
    _ = 2^H*(3^j*x) := by ring
    _ ≤ 2^H*(2^q*z) := Nat.mul_le_mul_left _ size
    _ = 2^(H+q)*z := by rw [pow_add]; ring

/-- At a first failed index, the section gives a strict real-value floor
at every nonreaching ternary-unit point, regardless of its forward clock. -/
theorem failure_floor {H o m y : ℕ} (section_ : Section H o) (large : 2<y) (unit : Unit y)
    (early : ∀ t<m, ∃ h, (step^[h]) (buyer t)=1)
    (failed : ∀ h, (step^[h]) y≠1) : 3^o*buyer m<2^H*y := by
  obtain ⟨t,hit,size⟩ := section_ y large unit
  have le : m≤t := by
    by_contra! lt
    obtain ⟨h,reach⟩ := early t lt
    by_cases soon : h<H
    · exact no_earlier_one hit large h soon reach
    · apply failed (h-H)
      have sum : h-H+H=h := by omega
      rw [← hit,← iterate_add_apply,sum,reach]
  have buyers : buyer m≤buyer t := by unfold buyer; omega
  exact (Nat.mul_le_mul_left _ buyers).trans_lt size

set_option maxRecDepth 4096 in
private theorem comparison : (2:ℕ)^15849≤3^10000 := by
  have small : (2:ℕ)^84≤3^53 := by decide
  by_contra! tooBig
  have contra : ((3:ℕ)^10000)^53<((2:ℕ)^15849)^53 :=
    pow_lt_pow_left₀ tooBig (by omega) (by decide)
  have bounds : ((2:ℕ)^15849)^53≤((3:ℕ)^10000)^53 := calc
    _ = (2:ℕ)^(15849*53) := (pow_mul _ _ _).symm
    _ ≤ (2:ℕ)^(84*10000) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = ((2:ℕ)^84)^10000 := pow_mul (2:ℕ) 84 10000
    _ ≤ ((3:ℕ)^53)^10000 := Nat.pow_le_pow_left small _
    _ = _ := by rw [← pow_mul,← pow_mul,Nat.mul_comm 53 10000]
  exact (not_lt_of_ge bounds) contra

set_option maxRecDepth 4096 in
/-- Exact growth exponent from the depth-thirteen 47/22 inverse policy
and the shortened 1721-step physical section. Use the post-seed clock `q`. -/
theorem exact_index_power {q j t z : ℕ}
    (count : 22*(q+1)≤47*(j+1)+57) (small : z<2^488)
    (size : 3^(42+j)*buyer t<2^(1721+q)*z) :
    t^470000<2^(121322*q+988769618) := by
  have price : (2:ℕ)^108<3^42*2972033482752 := by decide
  have base := comparison
  have raw : 2^108*(3^j*t)<2^(2209+q) := calc
    2^108*(3^j*t) ≤ (3^42*2972033482752)*(3^j*t) := Nat.mul_le_mul_right _ price.le
    _ = 3^(42+j)*(2972033482752*t) := by rw [pow_add]; ring
    _ ≤ 3^(42+j)*buyer t := Nat.mul_le_mul_left _ (by unfold buyer; omega)
    _ < 2^(1721+q)*z := size
    _ < 2^(1721+q)*2^488 := Nat.mul_lt_mul_of_pos_left small (by positivity)
    _ = 2^(2209+q) := by rw [← pow_add,show 1721+q+488=2209+q by omega]
  have amplification : 2^50760000*(3^(470000*j)*t^470000)<2^(470000*(2209+q)) := by
    have h : (2^108*(3^j*t))^470000 < (2^(2209+q))^470000 :=
      pow_lt_pow_left₀ raw (by omega) (by decide)
    rw [mul_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul] at h
    rw [show 108*470000=50760000 by omega,Nat.mul_comm j 470000,
      Nat.mul_comm (2209+q) 470000] at h
    exact h
  have odds : (2:ℕ)^(15849*(47*j))≤3^(470000*j) := by
    calc
      _ = ((2:ℕ)^15849)^(47*j) := pow_mul _ _ _
      _ ≤ ((3:ℕ)^10000)^(47*j) := Nat.pow_le_pow_left base _
      _ = _ := by rw [← pow_mul,show 10000*(47*j)=470000*j by omega]
  have retain : (t^470000)*2^(50760000+15849*(47*j))<2^(470000*(2209+q)) := calc
    _ = 2^50760000*(2^(15849*(47*j))*t^470000) := by
      rw [pow_add (2:ℕ) 50760000 (15849*(47*j))]
      exact (Nat.mul_left_comm (t^470000) (2^50760000) (2^(15849*(47*j)))).trans
        (congrArg (fun v => 2^50760000*v) (Nat.mul_comm (t^470000) (2^(15849*(47*j)))))
    _ ≤ 2^50760000*(3^(470000*j)*t^470000) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ odds)
    _ < _ := amplification
  have add : (t^470000)*2^(50760000+348678*q)<2^(470000*(2209+q)+1299618) := calc
    _ ≤ t^470000*2^((50760000+15849*(47*j))+1299618) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (t^470000*2^(50760000+15849*(47*j)))*2^1299618 := by rw [pow_add,Nat.mul_assoc]
    _ < 2^(470000*(2209+q))*2^1299618 := Nat.mul_lt_mul_of_pos_right retain (Nat.pow_pos (by decide : (0:ℕ)<2))
    _ = _ := by rw [pow_add]
  rw [show 470000*(2209+q)+1299618=(121322*q+988769618)+(50760000+348678*q) by ring,
    pow_add (2:ℕ) (121322*q+988769618) (50760000+348678*q)] at add
  exact Nat.lt_of_mul_lt_mul_right add

/-- The payoff form of `exact_index_power`: for every `h ≥ 9431` (written
`h = 9431 + q`) there is a ray index `t` whose first hit is at clock `h` and
with `t^470000 < 2^(121322h − 155418164)`. The 47/22 inverse-policy
certificate and the 1721-step section are explicit hypotheses. -/
theorem duration_power {V : ℕ → ℕ} {z : ℕ}
    (policy : InversePolicy 47 22 V) (section_ : Section 1721 42)
    (hVz : V z = 57) (hzsmall : z < 2^488) (hzlarge : 2 < z) (hzunit : Unit z)
    (seed : FirstHit z 7710) (q : ℕ) :
    ∃ t, FirstHit (buyer t) (9431 + q) ∧
      t^470000 < 2^(121322*(9431 + q) - 155418164) := by
  obtain ⟨j, t, count, first, size⟩ :=
    duration_tradeoff policy section_ hzlarge hzunit seed q
  refine ⟨t, ?_, ?_⟩
  · have htime : 7710 + q + 1721 = 9431 + q := by ring
    rwa [htime] at first
  · have hcount : 22*(q+1) ≤ 47*(j+1) + 57 := by
      rw [hVz] at count
      exact count
    have hpow := exact_index_power hcount hzsmall size
    have hexp : 121322*q + 988769618 = 121322*(9431 + q) - 155418164 := by omega
    rwa [hexp] at hpow

/-- All-clock gain consequence of the section floor: for any unit predecessor
`x` arriving at a failed state `y` in `q` shortcut steps with `j` odds,
`3^(42+j) * B_m < 2^(1721+q) * y` follows from the section floor at `x`
(`failure_floor`) and the size hypothesis `3^j * x ≤ 2^q * y`. -/
theorem all_clock_gain {idx : ℕ → ℕ} {m q j x y : ℕ}
    (phys : PhysicalSection idx) (hxlarge : 2 < x) (hxunit : Unit x)
    (hit : (step^[q]) x = y) (size : 3^j * x ≤ 2^q * y)
    (failed : ∀ h, (step^[h]) y ≠ 1)
    (early : ∀ t < m, ∃ h, (step^[h]) (buyer t) = 1) :
    3^(42+j) * buyer m < 2^(1721+q) * y := by
  have xfailed : ∀ h, (step^[h]) x ≠ 1 := by
    intro h hh
    have h1 : (step^[h]) y = (step^[q]) 1 := by
      have e1 : (step^[h+q]) x = (step^[h]) y := by
        rw [iterate_add_apply, hit]
      have e2 : (step^[h+q]) x = (step^[q]) 1 := by
        rw [show h+q = q+h from Nat.add_comm h q, iterate_add_apply, hh]
      exact e1.symm.trans e2
    rcases iter_one_small q with hq | hq
    · exact failed h (h1.trans hq)
    · apply failed (h+1)
      rw [iterate_succ_apply', h1, hq]
      decide
  have floor_at_x := failure_floor phys.1 hxlarge hxunit early xfailed
  calc
    3^(42+j) * buyer m = 3^j * (3^42 * buyer m) := by rw [pow_add]; ring
    _ < 3^j * (2^1721 * x) := Nat.mul_lt_mul_of_pos_left floor_at_x (by positivity)
    _ = 2^1721 * (3^j * x) := by ring
    _ ≤ 2^1721 * (2^q * y) := Nat.mul_le_mul_left _ size
    _ = 2^(1721+q) * y := by rw [pow_add]; ring

end CollatzConjecture.Ray29InverseDurationTradeoff
