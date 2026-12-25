import Collatz.Community.Ledger.PreparedUpperNegativeCarryCodeNow
import Collatz.Ledger.SignedShortcutClock

namespace CollatzConjecture.PreparedDownshiftEvenBudgetNow
open Function
open private min_carry from Collatz.Community.Ledger.PreparedUpperNegativeCarryCodeNow
set_option maxHeartbeats 4000000

/-- First-even Mersenne input gives the lower carry sandwich before
the coarse simplification to debt at most one. -/
private theorem first_even_bound (h k : ℕ) :
    let q := shortcutOddCount (k+1) (3^h-1)
    3^(h+q)+3^q≤2^(k+1)*shortcutStep^[k+1] (3^h-1)+2^(q+1) ∧
      q≤k := by
  let x := (3:ℕ)^h-1
  let y := shortcutStep x
  let q := shortcutOddCount k y
  have hp : 1≤(3:ℕ)^h := by
    have ht : 0<(3:ℕ)^h := by positivity
    omega
  have hx : x+1=3^h := by dsimp [x];omega
  have he : x%2=0 := by
    have ho : (3:ℕ)^h%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
    dsimp [x]
    omega
  have hxy : 2*y=x := two_mul_shortcutStep_of_mod_two_eq_zero he
  have hc := min_carry k y
  change 3^q*(y+1)≤2^k*shortcutStep^[k] y+2^q at hc
  change 3^(h+shortcutOddCount (k+1) x)+3^shortcutOddCount (k+1) x≤
    2^(k+1)*shortcutStep^[k+1] x+2^(shortcutOddCount (k+1) x+1) ∧
    shortcutOddCount (k+1) x≤k
  rw [shortcutOddCount_succ_mod,he,add_zero,iterate_succ_apply]
  change 3^(h+q)+3^q≤2^(k+1)*shortcutStep^[k] y+2^(q+1) ∧ q≤k
  constructor
  · rw [pow_add (3:ℕ) h q,pow_succ (2:ℕ) k,pow_succ (2:ℕ) q]
    nlinarith only [hc,congrArg (fun n : ℕ => 3^q*n) hx,
      congrArg (fun n : ℕ => 3^q*n) hxy]
  · exact shortcutOddCount_le k y

/-- Exact necessary source even-count tradeoff, independent of any
bound on the total clock, under a count-matched common-clock contact. -/
theorem even_budget (p h d K δ : ℕ) (hk : 0<K) (hd : d≤3^p)
    (shift : h+δ=p)
    (hit : shortcutStep^[K] (3^p-d)=shortcutStep^[K] (3^h-1))
    (count : p+shortcutOddCount K (3^p-d)=h+shortcutOddCount K (3^h-1)) :
    d+3^δ≤2^(K-shortcutOddCount K (3^p-d)) := by
  cases K with
  | zero => omega
  | succ k =>
    let K := k+1
    let x := (3:ℕ)^p-d
    let z := shortcutStep^[K] x
    let o := shortcutOddCount K x
    let q := shortcutOddCount K (3^h-1)
    let E := K-o
    have hx : x+d=3^p := by dsimp [x];omega
    have hc := DirectCountSensitiveCarry.carry K x
    change 2^K*(z+1)≤3^o*(x+2^E) at hc
    obtain ⟨hm,hq⟩ := first_even_bound h k
    change 3^(h+q)+3^q≤2^K*shortcutStep^[K] (3^h-1)+2^(q+1) at hm
    change q≤k at hq
    rw [←hit] at hm
    change 3^(h+q)+3^q≤2^K*z+2^(q+1) at hm
    have hcount : p+o=h+q := count
    have hq' : q=o+δ := by omega
    have hp : 3^o*x+3^o*d=(3:ℕ)^(p+o) := by rw [←Nat.mul_add,hx,pow_add];ring
    have hpow : (3:ℕ)^q=3^o*3^δ := by rw [hq',pow_add]
    have h2 : (2:ℕ)^(q+1)≤2^K := Nat.pow_le_pow_right (by decide) (by dsimp [K];omega)
    rw [←hcount] at hm
    have hc' : 3^o*(d+3^δ)≤3^o*2^E := by
      nlinarith only [hc,hm,hp,hpow,h2]
    change d+3^δ≤2^E
    by_contra! hn
    exact (not_lt_of_ge hc') (Nat.mul_lt_mul_of_pos_left hn (by positivity))

private theorem three_gap (n : ℕ) : (2:ℕ)^(n+3)<3^(n+2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+3=n+3+1 by omega,show n+1+2=n+2+1 by omega,pow_succ (2:ℕ),pow_succ (3:ℕ)]
    omega

/-- Retain the exact count-sensitive correction in the source-prefix budget.
The source and target clock need not be equal, only their scaled endpoints
and leading counts. -/
theorem prefix_even_budget_exact (p h d L K δ : ℕ) (hk : 0<K)
    (hd : d≤3^p) (shift : h+δ=p)
    (scaled : 2^L*shortcutStep^[L] (3^p-d)=2^K*shortcutStep^[K] (3^h-1))
    (count : p+shortcutOddCount L (3^p-d)=h+shortcutOddCount K (3^h-1)) :
    let o := shortcutOddCount L (3^p-d)
    let E := L-o
    3^o*(d+3^δ)+2^o*2^E≤3^o*2^E+2^o*2^(δ+1) := by
  cases K with
  | zero => omega
  | succ k =>
    let x := (3:ℕ)^p-d
    let z := shortcutStep^[L] x
    let o := shortcutOddCount L x
    let q := shortcutOddCount (k+1) (3^h-1)
    let E := L-o
    let A := d+3^δ
    have hx : x+d=3^p := by dsimp [x];omega
    have ho : o≤L := shortcutOddCount_le L x
    have hc := DirectCountSensitiveCarry.carry L x
    change 2^L*(z+1)≤3^o*(x+2^E) at hc
    obtain ⟨hm,_⟩ := first_even_bound h k
    change 3^(h+q)+3^q≤2^(k+1)*shortcutStep^[k+1] (3^h-1)+2^(q+1) at hm
    rw [←scaled] at hm
    change 3^(h+q)+3^q≤2^L*z+2^(q+1) at hm
    have hcount : p+o=h+q := count
    have hq : q=o+δ := by omega
    have hp : 3^o*x+3^o*d=(3:ℕ)^(p+o) := by rw [←Nat.mul_add,hx,pow_add];ring
    have hpow : (3:ℕ)^q=3^o*3^δ := by rw [hq,pow_add]
    have hpowL : (2:ℕ)^L=2^o*2^E := by rw [←pow_add];congr 1;dsimp [E];omega
    have hpowq : (2:ℕ)^(q+1)=2^o*2^(δ+1) := by rw [←pow_add,hq,Nat.add_assoc]
    rw [←hcount,hpow,hpowq] at hm
    change 3^o*A+2^o*2^E≤3^o*2^E+2^o*2^(δ+1)
    dsimp [A]
    nlinarith only [hc,hm,hp,hpowL]

/-- Removing all trailing even ticks does not change the scaled endpoint. -/
theorem zero_odd_scale (n x : ℕ) (hz : shortcutOddCount n x=0) :
    2^n*shortcutStep^[n] x=x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [shortcutOddCount_succ_mod] at hz
    have he : x%2=0 := by omega
    have hz' : shortcutOddCount n (shortcutStep x)=0 := by omega
    have hh := ih (shortcutStep x) hz'
    rw [iterate_succ_apply,pow_succ]
    calc
      _ = 2*(2^n*shortcutStep^[n] (shortcutStep x)) := by ring
      _ = 2*shortcutStep x := by rw [hh]
      _ = x := two_mul_shortcutStep_of_mod_two_eq_zero he

/-- The exact inequality holds at any earlier source prefix followed
only by even inputs before a count-matched common-clock contact. -/
theorem prelast_exact (p h d L K δ : ℕ) (hk : 0<K) (hl : L≤K)
    (hd : d≤3^p) (shift : h+δ=p)
    (evenTail : shortcutOddCount (K-L) (shortcutStep^[L] (3^p-d))=0)
    (hit : shortcutStep^[K] (3^p-d)=shortcutStep^[K] (3^h-1))
    (count : p+shortcutOddCount K (3^p-d)=h+shortcutOddCount K (3^h-1)) :
    let o := shortcutOddCount L (3^p-d)
    let E := L-o
    3^o*(d+3^δ)+2^o*2^E≤3^o*2^E+2^o*2^(δ+1) := by
  let x := (3:ℕ)^p-d
  have hs := zero_odd_scale (K-L) (shortcutStep^[L] x) evenTail
  have hscale : 2^L*shortcutStep^[L] x=2^K*shortcutStep^[K] x := by
    calc
      _ = 2^L*(2^(K-L)*shortcutStep^[K-L] (shortcutStep^[L] x)) := by rw [hs]
      _ = 2^(K-L+L)*shortcutStep^[K-L+L] x := by
        rw [pow_add,iterate_add_apply]
        ring
      _ = _ := by rw [show K-L+L=K by omega]
  have hc : shortcutOddCount K x=shortcutOddCount L x := by
    calc
      _ = shortcutOddCount (L+(K-L)) x := by rw [show L+(K-L)=K by omega]
      _ = shortcutOddCount L x+shortcutOddCount (K-L) (shortcutStep^[L] x) :=
        shortcutOddCount_add L (K-L) x
      _ = _ := by rw [evenTail,add_zero]
  change shortcutStep^[K] x=shortcutStep^[K] (3^h-1) at hit
  rw [hit] at hscale
  change p+shortcutOddCount K x=h+shortcutOddCount K (3^h-1) at count
  rw [hc] at count
  exact prefix_even_budget_exact p h d L K δ hk hd shift hscale count

/-- A scaled contact can be tested against an earlier source prefix
whose trailing even padding has been removed. No target-prefix
assumption is necessary. This is the strict pre-last-odd budget. -/
theorem prefix_even_budget (p h d L K δ : ℕ) (hk : 0<K)
    (hd : d≤3^p) (shift : h+δ=p) (hδ : 2≤δ)
    (scaled : 2^L*shortcutStep^[L] (3^p-d)=2^K*shortcutStep^[K] (3^h-1))
    (count : p+shortcutOddCount L (3^p-d)=h+shortcutOddCount K (3^h-1)) :
    d+3^δ<2^(L-shortcutOddCount L (3^p-d)) := by
  let o := shortcutOddCount L (3^p-d)
  let E := L-o
  let A := d+3^δ
  have bound := prefix_even_budget_exact p h d L K δ hk hd shift scaled count
  change 3^o*A+2^o*2^E≤3^o*2^E+2^o*2^(δ+1) at bound
  have gap : (2:ℕ)^(δ+1)<A := by
    have hg := three_gap (δ-2)
    rw [show δ-2+3=δ+1 by omega,show δ-2+2=δ by omega] at hg
    dsimp [A]
    omega
  change A<2^E
  by_contra! hn
  let M := (3:ℕ)^o-2^o
  have hM : M+2^o=3^o := by
    have h := Nat.pow_le_pow_left (by decide : (2:ℕ)≤3) o
    dsimp [M]
    omega
  have h1 : M*2^E≤M*A := Nat.mul_le_mul_left M hn
  have h2 : 2^o*2^(δ+1)<2^o*A := Nat.mul_lt_mul_of_pos_left gap (Nat.two_pow_pos o)
  have h3 := congrArg (fun v : ℕ => v*2^E) hM
  have h4 := congrArg (fun v : ℕ => v*A) hM
  nlinarith only [bound,h1,h2,h3,h4]


/-- Quarter-eligible rounded Mersenne lower helpers cannot arise with
fewer than 26 source even ticks (27 for odd h), within the checked
independent-clock synchronization wedge. -/
theorem lower_quarter_even_budget (t h H J : ℕ)
    (wedge : 49*max H J≤24180+1980*t)
    (room : h+h%2+20≤812+66*t)
    (hit : shortcutStep^[H] (3^(808+66*t)-1)=shortcutStep^[J] (3^h-1)) :
    26+h%2≤H-shortcutOddCount H (3^(808+66*t)-1) := by
  obtain ⟨hc,hcount,_,_,_⟩ := PreparedMersenneClockSync.pure_lower t h H J wedge hit
  subst J
  let p := 808+66*t
  let δ := p-h
  let E := H-shortcutOddCount H (3^p-1)
  have hp : h+δ=p := by dsimp [δ,p];omega
  have hδ : 16+h%2≤δ := by dsimp [δ,p];omega
  have hH : 0<H := by
    have ho := shortcutOddCount_le H (3^p-1)
    have hq := shortcutOddCount_le H (3^h-1)
    change p+shortcutOddCount H (3^p-1)=h+shortcutOddCount H (3^h-1) at hcount
    omega
  have h1 : 1≤(3:ℕ)^p := by
    have ht : 0<(3:ℕ)^p := by positivity
    omega
  have hr : 1+3^δ≤2^E := even_budget p h 1 H δ hH h1 hp hit hcount
  change 26+h%2≤E
  by_cases he : h%2=0
  · have hlow : (3:ℕ)^16≤3^δ := Nat.pow_le_pow_right (by decide) (by omega)
    by_contra! hn
    have hhigh : (2:ℕ)^E≤2^25 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hlow hhigh
    omega
  · have hlow : (3:ℕ)^17≤3^δ := Nat.pow_le_pow_right (by decide) (by omega)
    by_contra! hn
    have hhigh : (2:ℕ)^E≤2^26 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hlow hhigh
    omega

#print axioms even_budget
#print axioms prefix_even_budget_exact
#print axioms prelast_exact
#print axioms prefix_even_budget
#print axioms lower_quarter_even_budget
end CollatzConjecture.PreparedDownshiftEvenBudgetNow
