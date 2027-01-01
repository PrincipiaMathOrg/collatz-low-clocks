import Collatz.Community.Ledger.PairedWalkCore
import Collatz.Community.Ledger.WalletDistinctPrefix
import Collatz.Community.Ledger.Row314CommonRank

/-! A loss for the harmonic part of the potential before reflection.
The forcing time is controlled by the exact power of two in 3^k - 1. -/
namespace CollatzConjecture.PairedWalk
noncomputable section

def H : ℕ → ℝ
 | 0 => 0
 | n+1 => H n + 1/((n:ℝ)+1)

def D (s : State) := H s.1
def g (s : State) := (s.1 : ℝ)
def loss (k : ℕ) : ℝ := 1/(2*k*(k+1))

theorem H_mono : Monotone H := by
  apply monotone_nat_of_le_succ
  intro k
  rw [H]
  exact le_add_of_nonneg_right (by positivity)

theorem H_nn (k : ℕ) : 0 ≤ H k := H_mono (Nat.zero_le k)

theorem H_close {i j : ℕ} (h : i ≤ j+1) : H i ≤ H j+1 := by
  apply (H_mono h).trans
  rw [H]
  gcongr
  exact div_le_self (by norm_num) (by simp)

theorem height_odd {k : ℕ} (hk : 0 < k) {c : ℤ} (hc : c%2 ≠ 0) :
    avg 1 D (k,c) = H k - loss k := by
  obtain _|k := k
  · omega
  simp only [avg,D,lo,hi,ite_eq_right hc, Nat.succ_ne_zero, ite_false,
    Nat.add_sub_cancel,loss]
  simp only [H]
  push_cast
  field_simp
  ring

theorem fair {s : State} (hk : 0 < s.1) :
    avg 1 D s ≤ D s ∧ avg 1 g s = g s := by
  rcases s with ⟨k,c⟩
  change 0 < k at hk
  by_cases hc : c%2=0
  · simp only [avg,D,g,lo,hi,ite_eq_left hc]
    constructor <;> linarith
  · constructor
    · rw [height_odd hk hc]
      exact sub_le_self _ (by unfold loss; positivity)
    · simp only [avg,g,lo,hi,ite_eq_right hc,ite_eq_right hk.ne',Nat.cast_sub hk]
      push_cast
      ring

theorem before {n : ℕ} {s : State} (hn : n ≤ s.1) :
    avg n D s ≤ D s ∧ avg n g s = g s := by
  induction n generalizing s with
  | zero => exact ⟨le_rfl,rfl⟩
  | succ n ih =>
    have := grades s
    obtain ⟨l,L⟩ := ih (s:=lo s) (by omega)
    obtain ⟨r,R⟩ := ih (s:=hi s) (by omega)
    obtain ⟨a,b⟩ := fair (s:=s) (by omega)
    simp only [avg] at a b
    rw [avg,avg,L,R]
    exact ⟨by linarith,b⟩

theorem odd_loss {n k : ℕ} {c : ℤ} (hn : n+1 ≤ k) (hc : c%2 ≠ 0) :
    avg (n+1) D (k,c) ≤ H k - loss k := by
  have h := grades (k,c)
  dsimp only at h
  rw [←height_odd (show 0<k by omega) hc,avg,avg,avg,avg]
  exact div_le_div_of_nonneg_right (add_le_add
    (before (n:=n) (s:=lo (k,c)) (by omega)).1
    (before (n:=n) (s:=hi (k,c)) (by omega)).1) (by norm_num)

theorem power_gap {m : ℕ} (hm : 64 ≤ m) : 4*m+2 < 2^(m-2) := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show m+1-2=m-2+1 by omega,pow_succ]
    omega

theorem forcing_time {k : ℕ} (hk : 128 ≤ k) :
    ∃ t : ℕ, t+1 ≤ k/2 ∧ (2:ℤ)^t ∣ 3^k-1 ∧ ¬ (2:ℤ)^(t+1) ∣ 3^k-1 := by
  have hk' := Nat.one_lt_pow (a:=3) (n:=k) (by omega) (by decide)
  have hk'' := Nat.one_lt_pow (a:=3) (n:=2*k) (by omega) (by decide)
  have q : 3^k-1 ∣ (3:ℕ)^(2*k)-1 := by
    rw [pow_mul']
    simpa using Nat.sub_dvd_pow_sub_pow (3^k) 1 2
  let t := multiplicity 2 (3^k-1)
  have a : 2^t ∣ 3^k-1 := pow_multiplicity_dvd _ _
  have b : ¬ 2^(t+1) ∣ 3^k-1 := pow_succ_multiplicity_not_dvd (by omega)
  have h : t ≤ multiplicity 2 (3^(2*k)-1) :=
    (multiplicity_dvd_iff_le (by omega)).mp (a.trans q)
  have f := Nat.multiplicity_pow_two_sub_one (x:=3) (n:=2*k)
    (by decide) (by decide) (by omega) ⟨k, by omega⟩
  rw [show multiplicity 2 (3+1) = 2 from
        multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide),
      show multiplicity 2 (3-1:ℕ) = 1 from
        multiplicity_eq_of_dvd_of_not_dvd (by decide) (by decide)] at f
  have small : multiplicity 2 (2*k) < k/2-2 := by
    by_contra! ge
    have x:=Nat.pow_le_pow_right (by decide : 0<2) ge
    have y:=Nat.le_of_dvd (by omega : 0<2*k) (pow_multiplicity_dvd 2 (2*k))
    have z:=power_gap (m:=k/2) (by omega)
    omega
  refine ⟨t,by omega,?_,?_⟩
  · have az:=Int.ofNat_dvd.mpr a
    simpa only [Nat.cast_sub hk'.le,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using az
  · have bz:=mt Int.ofNat_dvd.mp b
    simpa only [Nat.cast_sub hk'.le,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using bz

theorem child_factors {k : ℕ} {c : ℤ} (hc : c%2=0) (t : ℕ) :
    ((2:ℤ)^t ∣ c/2 → (2:ℤ)^(t+1) ∣ c) ∧
    ((2:ℤ)^t ∣ (3*c+1-3^k)/2 → (2:ℤ)^(t+1) ∣ 3*c+1-3^k) := by
  obtain ⟨z,hz⟩ := (show Odd (3:ℤ) by decide).pow (n:=k)
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [pow_succ,mul_right_comm,←ha]
    omega
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [pow_succ,mul_right_comm,←ha]
    omega

theorem force_loss {k t n : ℕ} {c : ℤ} (ht : t ≤ n) (hn : n ≤ k)
    (hk : (2:ℤ)^t ∣ 3^k-1) (hc : ¬ (2:ℤ)^t ∣ c) :
    avg n D (k,c) ≤ H k - loss k := by
  induction t generalizing n c with
  | zero => simp at hc
  | succ t ih =>
    obtain _|n := n
    · omega
    by_cases h : c%2=0
    · have a := child_factors (k:=k) h t
      have hk' : (2:ℤ)^t ∣ 3^k-1 := (pow_dvd_pow 2 (Nat.le_succ t)).trans hk
      have h₀ := ih (c:=c/2) (n:=n) (by omega) (by omega) hk' (mt a.1 hc)
      have h₁ := ih (c:=(3*c+1-3^k)/2) (n:=n) (by omega) (by omega) hk' (by
        intro bad
        have u : (2:ℤ)^(t+1) ∣ 3*c := by
          convert dvd_add (a.2 bad) hk using 1
          ring
        apply hc
        have v : (2:ℤ)^(t+1) ∣ 3^k*c := by
          rw [show k=k-1+1 by omega,pow_succ (3:ℤ),mul_assoc]
          exact dvd_mul_of_dvd_right u _
        convert dvd_sub v (dvd_mul_of_dvd_left hk c) using 1
        ring)
      rw [avg]
      simp only [lo,hi,ite_eq_left h]
      linarith
    · exact odd_loss hn h

theorem harmonic_block {k : ℕ} (hk : 128 ≤ k) (c : ℤ) :
    avg (k/2) D (k,c) ≤ H k - loss k / 2 := by
  obtain ⟨t,ht,hk',hk''⟩:=forcing_time hk
  obtain ⟨n,hn⟩ : ∃ n, k/2 = n+1 := ⟨k/2-1,by omega⟩
  rw [hn]
  by_cases h : c%2=0
  · have a := child_factors (k:=k) h t
    have hh (d : ℤ) : avg n D (k,d) ≤ H k :=
      (before (n:=n) (s:=(k,d)) (by dsimp; omega)).1
    rw [avg]
    simp only [lo,hi,ite_eq_left h]
    by_cases h₀ : (2:ℤ)^t ∣ c/2
    · have h₁ : ¬ (2:ℤ)^t ∣ (3*c+1-3^k)/2 := by
        intro bad
        apply hk''
        convert dvd_sub (dvd_mul_of_dvd_right (a.1 h₀) 3) (a.2 bad) using 1
        ring
      have l := force_loss (n:=n) (by omega) (by omega) hk' h₁
      linarith [hh (c/2)]
    · have l := force_loss (n:=n) (by omega) (by omega) hk' h₀
      linarith [hh ((3*c+1-3^k)/2)]
  · have p : 0 ≤ loss k := by unfold loss; positivity
    linarith [odd_loss (k:=k) (n:=n) (by omega) h]

#print axioms before
#print axioms forcing_time
#print axioms force_loss
#print axioms harmonic_block
end
end CollatzConjecture.PairedWalk

/-! Fixed-block drift for W. We also record a proper comparison function V.
Adding the grade costs zero on the long blocks and at most one on the short ones. -/
namespace CollatzConjecture.PairedWalk
noncomputable section

def damp (s : State) : ℝ := rad s/(g s+100)^2
def W (s : State) : ℝ := 1024*D s + 1*damp s
def V (s : State) : ℝ := 1*g s + 1*W s
def sample (s : State) := if s.1 < 128 then 1 else s.1/2
def small (s : State) : Prop := s.1 < 128 ∧ rad s ≤ 10^10

theorem g_nn (s : State) : 0 ≤ g s := Nat.cast_nonneg _
theorem damp_nn (s : State) : 0 ≤ damp s :=
  div_nonneg (rad_nn _) (sq_nonneg _)

theorem comparison (s : State) : g s ≤ V s ∧ damp s ≤ V s := by
  have h : 0 ≤ D s := H_nn _
  unfold V W
  constructor <;> linarith [g_nn s,damp_nn s]

theorem V_nn (s : State) : 0 ≤ V s := (g_nn s).trans (comparison s).1
theorem V_zero : V (0,0) = 0 := by
  norm_num [V,g,W,D,H,damp,rad,mass]

theorem damp_bound (s : State) (n : ℕ) (a : ℝ)
    (h : ∀ t : State, s.1 ≤ t.1+n → (g s+100)^2 ≤ a*(g t+100)^2) :
    avg n damp s ≤ a*avg n rad s / (g s+100)^2 := by
  have p:=g_nn s
  let b := a/(g s+100)^2
  have h' : avg n damp s ≤ avg n (fun t => b*rad t + 0*rad t) s := by
    apply local_mono
    intro t ht
    have q:=g_nn t
    simp only [damp,b,zero_mul,add_zero]
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (h t ht) (rad_nn t)]
  rw [affine,zero_mul,add_zero] at h'
  simpa only [b,div_mul_eq_mul_div] using h'

theorem damp_large {s : State} (hk : 128 ≤ s.1) :
    avg (s.1/2) damp s ≤ (rad s/2+120)/(g s+100)^2 := by
  have h := damp_bound s (s.1/2) 4 (by
    intro t ht
    have le : g s ≤ 2*g t := by
      unfold g
      exact_mod_cast (show s.1 ≤ 2*t.1 by omega)
    have p:=g_nn s
    have q:=g_nn t
    calc
      _ ≤ (2*(g t+100))^2 := by gcongr;linarith
      _ = _ := by ring)
  apply h.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have pow : (29/30:ℝ)^(s.1/2) ≤ 1/8 := by
    apply (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 29/30)
      (by norm_num) (show 64 ≤ s.1/2 by omega)).trans
    norm_num
  linarith [radius_many (s.1/2) s,mul_le_mul_of_nonneg_right pow (rad_nn s)]

theorem large_drift {s : State} (hk : 128 ≤ s.1) :
    avg (s.1/2) W s ≤ W s - 136/(g s+100)^2 := by
  have h : avg (s.1/2) D s ≤ D s - loss s.1/2 := harmonic_block hk s.2
  have hp : 0 < g s := Nat.cast_pos.mpr (by omega)
  have l : 1/(2*(g s+100)^2) ≤ loss s.1 := by
    change 1/(2*(g s+100)^2) ≤ 1/(2*g s*(g s+1))
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have r:=damp_large hk
  have p:=div_nonneg (rad_nn s) (sq_nonneg (g s+100))
  unfold W damp at *
  rw [affine]
  simp only [div_eq_mul_inv,mul_inv_rev] at *
  linarith

theorem damp_short (s : State) :
    avg 1 damp s ≤ ((99/100)*rad s+2)/(g s+100)^2 := by
  have h := damp_bound s 1 ((101/100)^2) (by
    intro t ht
    have le : g s ≤ g t+1 := by unfold g;exact_mod_cast ht
    have p:=g_nn s
    have q:=g_nn t
    rw [←mul_pow]
    gcongr
    linarith)
  apply h.trans
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  simp only [avg]
  linarith [radius_one s,rad_nn s]

theorem short_bounds (s : State) :
    avg 1 D s ≤ D s + 1 ∧ avg 1 g s ≤ g s + 1 := by
  obtain ⟨_,_,a,b⟩:=grades s
  simp only [avg,D,g]
  constructor
  · linarith [H_close a,H_close b]
  · have x : ((lo s).1:ℝ) ≤ s.1+1 := by exact_mod_cast a
    have y : ((hi s).1:ℝ) ≤ s.1+1 := by exact_mod_cast b
    linarith

theorem small_strong {s : State} (hk : s.1 < 128) (hr : 10^10 < rad s) :
    avg 1 W s ≤ W s - 2 := by
  have x : g s < 128 := by unfold g; exact_mod_cast hk
  have p:=g_nn s
  have y : (g s+100)^2 ≤ (228:ℝ)^2 := by gcongr;linarith
  have b : avg 1 damp s ≤ damp s - 1026 := by
    apply (damp_short s).trans
    unfold damp
    rw [le_sub_comm,←sub_div]
    field_simp
    linarith
  unfold W
  rw [affine]
  linarith [(short_bounds s).1]

theorem small_drift {s : State} (hk : s.1 < 128) (hr : 10^10 < rad s) :
    avg 1 W s ≤ W s - 1 := by
  linarith [small_strong hk hr]

theorem strict_drift {s : State} (h : ¬ small s) : avg (sample s) V s < V s := by
  unfold V
  rw [affine]
  unfold sample
  split
  next hk =>
    have hr : 10^10 < rad s := lt_of_not_ge fun hr => h ⟨hk,hr⟩
    linarith [(short_bounds s).2, small_strong hk hr]
  next hk =>
    have p := g_nn s
    have q : 0 < 136/(g s+100)^2 := by positivity
    rw [(before (s:=s) (n:=s.1/2) (by omega)).2]
    linarith [large_drift (s:=s) (by omega)]

#print axioms large_drift
#print axioms small_drift
#print axioms strict_drift
end
end CollatzConjecture.PairedWalk

/-! A finite stopped comparison for bounded harmonic functions.
Stop at the small set, at εV ≥ 1, or after N sampled blocks.
The allowance max (1-Nδ) 0 pays for truncation. -/
namespace CollatzConjecture.PairedWalk
noncomputable section
open Filter Topology

def live (s : State) : ℝ := if s=(0,0) then 0 else 1
def survivor (s : State) : ℝ := ⨅ n : ℕ, avg n live s

theorem live_bounds (s : State) : 0 ≤ live s ∧ live s ≤ 1 := by
  unfold live
  split <;> norm_num

theorem avg_range (n : ℕ) (s : State) :
    0 ≤ avg n live s ∧ avg n live s ≤ 1 := by
  constructor
  · simpa only [const] using mono (f:=fun _ => 0) (g:=live) (fun t => (live_bounds t).1) n s
  · simpa only [const] using mono (f:=live) (g:=fun _ => 1) (fun t => (live_bounds t).2) n s

theorem die_zero (n : ℕ) : avg n live (0,0) = 0 := by
  induction n with
  | zero => simp [avg,live]
  | succ n ih =>
    rw [avg,show lo (0,0)=(0,0) by decide,show hi (0,0)=(0,0) by decide,ih]
    norm_num

theorem fewer (s : State) : Antitone (fun n => avg n live s) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing s with
  | zero =>
    by_cases h : s=(0,0)
    · subst s;rw [die_zero,die_zero]
    · change avg 1 live s ≤ live s
      rw [live,ite_eq_right h]
      exact (avg_range _ _).2
  | succ n ih =>
    rw [avg,avg]
    exact div_le_div_of_nonneg_right (add_le_add (ih _) (ih _)) (by norm_num)

theorem survival_limit (s : State) :
    Tendsto (fun n => avg n live s) atTop (𝓝 (survivor s)) := by
  apply tendsto_atTop_ciInf (fewer s)
  exact ⟨0,by rintro _ ⟨n,rfl⟩; exact (avg_range n s).1⟩

theorem survivor_bounds (s : State) : 0 ≤ survivor s ∧ survivor s ≤ 1 :=
  ⟨ge_of_tendsto (survival_limit s) (.of_forall fun n => (avg_range n s).1),
   le_of_tendsto (survival_limit s) (.of_forall fun n => (avg_range n s).2)⟩

theorem survivor_zero : survivor (0,0) = 0 := by
  simp only [survivor,die_zero,ciInf_const]

theorem harmonic (s : State) :
    survivor s = (survivor (lo s) + survivor (hi s))/2 := by
  have sh : Tendsto (fun n : ℕ => n+1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have a := (survival_limit s).comp sh
  simp only [Function.comp_def,avg] at a
  exact tendsto_nhds_unique a
    (((survival_limit (lo s)).add (survival_limit (hi s))).div_const 2)

theorem fixed (n : ℕ) (s : State) : avg n survivor s = survivor s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [avg,ih,ih,←harmonic]

def margin (ε : ℝ) := ε * (136/(1/ε+100)^2)

theorem uniform_drop {s : State} {ε : ℝ} (e : 0 < ε) (outside : ¬small s)
    (low : ε*V s < 1) : ε * avg (sample s) V s ≤ ε*V s - margin ε := by
  have p:=g_nn s
  have bd : g s ≤ 1/ε :=
    (comparison s).1.trans ((le_div_iff₀ e).mpr (by linarith))
  have q : 0 < 1/ε := by positivity
  unfold margin V
  rw [affine,←mul_sub]
  apply mul_le_mul_of_nonneg_left _ e.le
  unfold sample
  split
  next hk =>
    have hr : 10^10 < rad s := lt_of_not_ge fun hr => outside ⟨hk,hr⟩
    have h : 136/(1/ε+100)^2 ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [(short_bounds s).2, small_strong hk hr]
  next hk =>
    have h : 136/(1/ε+100)^2 ≤ 136/(g s+100)^2 := by gcongr
    rw [(before (s:=s) (n:=s.1/2) (by omega)).2]
    linarith [large_drift (s:=s) (by omega)]

theorem stopped {M ε : ℝ} (hm : 0 ≤ M) (e : 0 < ε)
    (boundary : ∀ t, small t → survivor t ≤ M) (n : ℕ) (s : State) :
    survivor s ≤ M + ε*V s + max (1-n*margin ε) 0 := by
  have p:=mul_nonneg e.le (V_nn s)
  have q:=(survivor_bounds s).2
  induction n generalizing s with
  | zero => norm_num;linarith
  | succ n ih =>
    have hp := le_max_right (1-((n+1:ℕ):ℝ)*margin ε) 0
    by_cases b : small s
    · linarith [boundary s b]
    by_cases low : ε*V s < 1
    · have hd := uniform_drop e b low
      have h := mono (f:=survivor)
        (g:=fun t => ε*V t + 1*(M + max (1-n*margin ε) 0))
        (fun t => by linarith [ih t (mul_nonneg e.le (V_nn t)) (survivor_bounds t).2])
        (sample s) s
      rw [fixed,affine,const] at h
      have m := le_max_left (1-((n+1:ℕ):ℝ)*margin ε) 0
      have d : 0 ≤ margin ε := by unfold margin; positivity
      push_cast at m hp ⊢
      rcases max_choice (1-(n:ℝ)*margin ε) 0 with a|a <;> rw [a] at h <;> linarith
    · linarith

theorem dominated {M : ℝ} (hm : 0 ≤ M)
    (boundary : ∀ t, small t → survivor t ≤ M) (s : State) : survivor s ≤ M := by
  by_contra! big
  have p:=V_nn s
  let ε := (survivor s-M)/(V s+1)
  have e : 0 < ε := div_pos (by linarith) (by positivity)
  have d : 0 < margin ε := by unfold margin; positivity
  obtain ⟨n,hn⟩:=exists_nat_gt (1/margin ε)
  have y := (div_lt_iff₀ d).mp hn
  have h:=stopped hm e boundary n s
  rw [max_eq_right (by linarith : 1-n*margin ε ≤ 0)] at h
  have z : ε*(V s+1) = survivor s-M := div_mul_cancel₀ _ (by positivity)
  linarith

def cap : ℕ := (10^10)^2 * 3^128
theorem small_bound {s : State} (h : small s) : s.2.natAbs ≤ cap := by
  obtain ⟨hk,hr⟩:=h
  have u : rad s ^ 2 ≤ (10^10:ℝ)^2 := by have := rad_nn s;gcongr
  rw [rad_sq,mass,div_le_iff₀ (by positivity)] at u
  have b : (s.2.natAbs : ℝ) ≤ (10^10:ℝ)^2 * 3^128 := by
    apply u.trans
    gcongr; norm_num
  unfold cap
  exact_mod_cast b

theorem bounded_max (a b : ℕ) (h : ∀ s, small s → s.1 < a ∧ s.2.natAbs ≤ b) :
    ∃ t : State, ∀ s : State, survivor s ≤ survivor t := by
  let box : Finset State := Finset.range a ×ˢ Finset.Icc (-(b:ℤ)) (b:ℤ)
  have mem (s : State) (hs : small s) : s ∈ box := by
    have hb:=h s hs
    simp only [box,Finset.mem_product,Finset.mem_range,Finset.mem_Icc]
    exact ⟨hb.1,by omega⟩
  have z : (0,0) ∈ box := mem _ (by norm_num [small,rad,mass])
  obtain ⟨t,_,ht⟩:= Finset.exists_max_image box survivor ⟨_,z⟩
  exact ⟨t,dominated (survivor_bounds t).1 (fun x hx => ht x (mem _ hx))⟩

theorem maximum : ∃ t : State, ∀ s : State, survivor s ≤ survivor t :=
  bounded_max 128 cap fun _ h => ⟨h.1,small_bound h⟩

theorem vanishes (reachable : ∀ s, ∃ n, avg n live s < 1) (s : State) :
    survivor s = 0 := by
  obtain ⟨t,ht⟩:=maximum
  obtain ⟨n,hn⟩:=reachable t
  have h := mono (f:=survivor) (g:=fun x => survivor t*live x + 0*live x)
    (fun x => by
      by_cases e:x=(0,0)
      · subst x; simp [live,survivor_zero]
      · simpa [live,e] using ht x) n t
  rw [fixed,affine,zero_mul,add_zero] at h
  nlinarith [ht s,(survivor_bounds s).1]

theorem limit_zero (reachable : ∀ s, ∃ n, avg n live s < 1) (s : State) :
    Tendsto (fun n => avg n live s) atTop (𝓝 0) := by
  simpa only [vanishes reachable] using survival_limit s

#print axioms stopped
#print axioms maximum
#print axioms limit_zero
end
end CollatzConjecture.PairedWalk

/-! Exact transfer from fair branches to the complete dyadic word count.
When the grades cross we reverse the order of the two arms. -/
namespace CollatzConjecture.PairedWalk
open WalletPairedWords
open private parity_pair charge combine from Collatz.Community.Ledger.WalletPairedMoves
open private order from Collatz.Community.Ledger.WalletPairedAll
noncomputable section
open Filter Topology
open scoped Classical

def Holds (s : State) (p q : Arm) := Rel s.1 s.2 p q

theorem move {p q : Arm} {k l : ℕ} {c z : ℤ} {e f i : ℕ}
    (rel : Rel k c p q) (pick : val p i%2=e)
    (bits : ((e:ℤ)+c)%2=(f:ℤ))
    (scale : (1+2*(f:ℤ))*3^k=3^l*(1+2*(e:ℤ)))
    (off : (1+2*(f:ℤ))*c+f=3^l*e+2*z) :
    Rel l z (WalletPairedWords.next p i) (WalletPairedWords.next q i) := by
  intro t
  rw [change,change]
  have xp:=parity p t pick
  have a:=parity_pair k (rel (i+2*t))
  have xz : (val p (i+2*t):ℤ)%2=(e:ℤ) := by exact_mod_cast xp
  rw [xz,bits] at a
  have yp : val q (i+2*t)%2=f := by exact_mod_cast a
  exact combine (rel _) (charge _ e xp) (charge _ f yp) scale off

theorem move_lo {p q : Arm} {s : State} {i : ℕ}
    (rel : Holds s p q) (pick : val p i%2=0) :
    Holds (lo s) (WalletPairedWords.next p i) (WalletPairedWords.next q i) := by
  rcases s with ⟨k,c⟩
  change Rel k c p q at rel
  simp only [lo,Holds]
  split
  · exact move (f:=0) rel pick (by omega) (by ring) (by simp;omega)
  · exact move (f:=1) rel pick (by omega) (by rw [pow_succ];ring) (by norm_num;omega)

theorem move_hi {p q : Arm} {s : State} {i : ℕ}
    (rel : Holds s p q) (pick : val p i%2=1) :
    Holds (hi s) (WalletPairedWords.next p i) (WalletPairedWords.next q i) ∨
    Holds (hi s) (WalletPairedWords.next q i) (WalletPairedWords.next p i) := by
  rcases s with ⟨k,c⟩
  change Rel k c p q at rel
  simp only [hi,Holds]
  split
  · left
    obtain ⟨r,rr⟩:=(show Odd (3:ℤ) by decide).pow (n:=k)
    exact move (f:=1) rel pick (by omega) (by ring) (by norm_num;omega)
  · split
    next h =>
      subst k
      right
      have rev : Rel 0 (-c) q p := by
        intro n
        have v:=rel n
        simp at v ⊢
        omega
      have y:=parity_pair 0 (rel i)
      have pick' : val q i%2=0 := by omega
      exact move (f:=1) rev pick' (by omega) (by norm_num) (by norm_num;omega)
    next h =>
      left
      obtain _|k:=k
      · contradiction
      obtain ⟨r,rr⟩:=(show Odd (3:ℤ) by decide).pow (n:=k)
      simp only [Nat.add_sub_cancel]
      exact move (f:=0) rel pick (by omega) (by rw [pow_succ];ring) (by norm_num;omega)

theorem same_iff {p q : Arm} {s : State} (rel : Holds s p q) :
    (∀ n, val p n = val q n) ↔ s = (0,0) := by
  rcases s with ⟨k,c⟩
  change Rel k c p q at rel
  constructor
  · intro h
    have a:=rel 0
    have b:=rel 1
    rw [←h] at a b
    simp only [val,mul_zero,add_zero,mul_one,Nat.cast_add,mul_add] at a b
    have pos : 0 < p.slope := by obtain ⟨w,hw⟩:=p.odd;omega
    have eq : k=0 := by
      by_contra ne
      have u : (1:ℤ)<3^k := by exact_mod_cast (Nat.one_lt_pow ne (by decide : 1<3))
      have v : (0:ℤ)<p.slope := by exact_mod_cast pos
      nlinarith
    subst k
    simp at a
    simp [a]
  · intro h n
    simp at h
    have a:=rel n
    rw [h.1,h.2] at a
    simpa using a.symm

def Win (p q : Arm) (d r : ℕ) : Prop := ∀ n,
  shortcutStep^[d] (val p (r+2^d*n))=shortcutStep^[d] (val q (r+2^d*n))

def words (p q : Arm) (d : ℕ) := (Finset.range (2^d)).filter (Win p q d)
def count (p q : Arm) (d : ℕ) : ℝ := (words p q d).card
def fraction (p q : Arm) (d : ℕ) : ℝ := count p q d / 2^d

theorem swap_count (p q : Arm) (d : ℕ) : count p q d = count q p d := by
  have h : Win p q d = Win q p d := by
    funext r
    apply propext
    exact ⟨fun a n => (a n).symm,fun a n => (a n).symm⟩
  unfold count words
  rw [h]

theorem next_win (p q : Arm) (d i r : ℕ) :
    Win p q (d+1) (i+2*r) ↔
      Win (WalletPairedWords.next p i) (WalletPairedWords.next q i) d r := by
  unfold Win
  apply forall_congr'
  intro n
  rw [show i+2*r+2^(d+1)*n=i+2*(r+2^d*n) by rw [pow_succ]; ring,
    Function.iterate_succ_apply,Function.iterate_succ_apply,change,change]

theorem split_sum (f : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m*2), f i =
    (∑ i ∈ Finset.range m, f (0+2*i)) + ∑ i ∈ Finset.range m, f (1+2*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show (m+1)*2=m*2+1+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,
      Finset.sum_range_succ,Finset.sum_range_succ,show m*2=0+2*m by omega,
      show 0+2*m+1=1+2*m by omega]
    ring

theorem count_rec (p q : Arm) (d : ℕ) :
    count p q (d+1) =
    count (WalletPairedWords.next p 0) (WalletPairedWords.next q 0) d +
    count (WalletPairedWords.next p 1) (WalletPairedWords.next q 1) d := by
  unfold count words
  rw [←Finset.sum_boole,←Finset.sum_boole,←Finset.sum_boole,pow_succ,split_sum]
  simp only [next_win]

theorem count_bits (p q : Arm) {i j : ℕ} (a : i < 2) (b : j < 2)
    (u : val p i%2=0) (v : val p j%2=1) (d : ℕ) :
    count p q (d+1) =
    count (WalletPairedWords.next p i) (WalletPairedWords.next q i) d +
    count (WalletPairedWords.next p j) (WalletPairedWords.next q j) d := by
  have ne : i ≠ j := by rintro rfl; omega
  rcases (show i=0 ∧ j=1 ∨ i=1 ∧ j=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact count_rec _ _ _
  · rw [count_rec,add_comm]

theorem exact_count {s : State} {p q : Arm} (rel : Holds s p q) (d : ℕ) :
    count p q d = 2^d * (1-avg d live s) := by
  induction d generalizing s p q with
  | zero =>
    have win : Win p q 0 0 ↔ s=(0,0) := by simpa [Win] using same_iff rel
    by_cases h : s=(0,0) <;> simp [count,words,avg,live,Finset.range_one,Finset.filter_singleton,win,h]
  | succ d ih =>
    obtain ⟨i,a,u⟩:=WalletPairedWords.choose p 0 (by decide)
    obtain ⟨j,b,v⟩:=WalletPairedWords.choose p 1 (by decide)
    rw [count_bits p q a b u v,ih (move_lo rel u),avg,pow_succ]
    rcases move_hi rel v with h|h
    · rw [ih h];ring
    · rw [swap_count,ih h];ring

theorem realize (s : State) : ∃ p q, Holds s p q := by
  rcases s with ⟨k,c⟩
  let a := c.natAbs+1
  have hp : (1:ℤ) ≤ 3^k := one_le_pow₀ (by decide)
  have ha : 0 ≤ (a:ℤ) := by positivity
  have hn : 0 ≤ (3:ℤ)^k*a+c := by
    have h : 0 ≤ (a:ℤ)+c := by unfold a;omega
    nlinarith
  refine ⟨⟨a,1,by decide⟩,⟨((3:ℤ)^k*a+c).toNat,3^k,(show Odd (3:ℕ) by decide).pow⟩,?_⟩
  intro n
  simp only [val,Int.toNat_of_nonneg hn,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_pow,Nat.cast_ofNat]
  ring

theorem reachable (s : State) : ∃ d, avg d live s < 1 := by
  obtain ⟨p,q,h⟩:=realize s
  obtain ⟨d,r,hr,w⟩:=WalletPairedDescent.solved s.1 s.2 p q h
  have hmem : r ∈ words p q d := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr,w⟩
  have pos : 0 < count p q d := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hmem⟩)
  rw [exact_count h] at pos
  exact ⟨d,Classical.byContradiction fun h' => (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ (2:ℝ)^d) (sub_nonpos.mpr (le_of_not_gt h')))) pos⟩

theorem state_density (s : State) :
    Tendsto (fun d => 1 - avg d live s) atTop (𝓝 1) := by
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (limit_zero reachable s)

theorem holds_density {p q : Arm} {s : State} (h : Holds s p q) :
    Tendsto (fraction p q) atTop (𝓝 1) := by
  have eq : fraction p q = fun d => 1 - avg d live s := by
    funext d
    rw [fraction,exact_count h]
    field_simp
  rw [eq]
  exact state_density _

theorem ordered_density {p q : Arm} {k : ℕ} (scale : q.slope=3^k*p.slope) :
    Tendsto (fraction p q) atTop (𝓝 1) := by
  apply holds_density (s:=(k,(q.base:ℤ)-3^k*(p.base:ℤ)))
  intro n
  dsimp only [val]
  rw [scale]
  push_cast
  ring

/-- The fraction of length d words on which all lifts agree by clock d
tends to one. The quantifier over lifts is inside each finite word's test. -/
theorem compatible_density {p q : Arm} (h : WalletPairedAll.Compatible p q) :
    Tendsto (fraction p q) atTop (𝓝 1) := by
  obtain ⟨i,j,eq⟩:=h
  rcases Nat.le_total j i with l|r
  · exact ordered_density (order eq l)
  · have e : fraction p q = fraction q p := by
      funext d
      unfold fraction
      rw [swap_count]
    rw [e]
    exact ordered_density (order eq.symm r)

#print axioms exact_count
#print axioms reachable
#print axioms state_density
#print axioms compatible_density
end
end CollatzConjecture.PairedWalk

/-! A finite residue estimate uniform in the origin of the interval. -/
namespace CollatzConjecture.PairedWalk
open WalletPairedWords
open Filter Topology
noncomputable section
open scoped Classical

def hits (E : ℕ → Prop) (a N : ℕ) :=
  ((Finset.range N).filter fun i => E (a+i)).card

def Sparse (E : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ a, (hits E a N:ℝ) ≤ ε*N

theorem residue_cap {E : ℕ → Prop} {m : ℕ} (_hm : 0 < m)
    (S : Finset ℕ) (cover : ∀ t, E t → t%m ∈ S) (a N : ℕ) :
    hits E a N ≤ S.card * (N/m+1) := by
  have hcard : S.card * (N/m+1) = (S ×ˢ Finset.range (N/m+1)).card := by
    rw [Finset.card_product,Finset.card_range]
  rw [hcard]
  apply Finset.card_le_card_of_injOn (fun i => ((a+i)%m,i/m))
  · intro i hi
    obtain ⟨hi,e⟩:=Finset.mem_filter.mp hi
    have ilt:=Finset.mem_range.mp hi
    exact Finset.mem_product.mpr ⟨cover _ e,Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right ilt.le))⟩
  · intro i _ j _ he
    obtain ⟨h,u⟩:=Prod.mk.inj he
    have r : i%m=j%m := Nat.ModEq.add_left_cancel' (n:=m) a h
    calc
      i = i%m+m*(i/m) := (Nat.mod_add_div i m).symm
      _ = j%m+m*(j/m) := by rw [r,u]
      _ = j := Nat.mod_add_div j m

theorem residue_sparse {E : ℕ → Prop} (h : ∀ ε : ℝ, 0 < ε →
    ∃ (m : ℕ) (S : Finset ℕ), 0 < m ∧ (S.card:ℝ) ≤ ε*m ∧ ∀ t, E t → t%m ∈ S) :
    Sparse E := by
  intro ε e
  obtain ⟨m,S,hm,cov,B⟩:=h (ε/2) (by positivity)
  refine ⟨m,?_⟩
  intro N hn a
  have x : (hits E a N : ℝ) ≤ (S.card:ℝ)*((N/m:ℕ)+1:ℝ) :=
    by exact_mod_cast residue_cap hm S B a N
  have y : (m:ℝ)*((N/m:ℕ)+1:ℝ) ≤ 2*N := by
    exact_mod_cast (show m*(N/m+1) ≤ 2*N by rw [mul_add,mul_one];have :=Nat.mul_div_le N m;omega)
  apply x.trans
  nlinarith only [mul_le_mul_of_nonneg_right cov (by positivity : (0:ℝ) ≤ (N/m:ℕ)+1),
    mul_le_mul_of_nonneg_left y e.le]

theorem sparse_of_compatible {p q : Arm} (comp : WalletPairedAll.Compatible p q)
    {E : ℕ → Prop} (avoid : ∀ t, E t → ∀ j : ℕ,
      shortcutStep^[j] (val p t) ≠ shortcutStep^[j] (val q t)) : Sparse E := by
  apply residue_sparse
  intro ε e
  obtain ⟨d,hd⟩:=((compatible_density comp).eventually_const_lt
    (by linarith : 1-ε < 1)).exists
  let S := Finset.range (2^d) \ words p q d
  refine ⟨2^d,S,by positivity,?_,?_⟩
  · have sub : words p q d ⊆ Finset.range (2^d) := Finset.filter_subset _ _
    have c:=Finset.card_le_card sub
    rw [Finset.card_range] at c
    unfold S
    rw [Finset.card_sdiff_of_subset sub,Finset.card_range,Nat.cast_sub c]
    push_cast
    rw [fraction,lt_div_iff₀ (by positivity),count] at hd
    linarith
  · intro t ht
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    intro h
    have w := (Finset.mem_filter.mp h).2 (t/2^d)
    rw [Nat.mod_add_div] at w
    exact avoid t ht d w

def armAfter (k a u : ℕ) (hu : Odd u) : Arm :=
  ⟨shortcutStep^[k] a,3^(shortcutOddCount k a)*u,((show Odd (3:ℕ) by decide).pow).mul hu⟩

theorem after_val (k a u : ℕ) (hu : Odd u) (t : ℕ) :
    val (armAfter k a u hu) t = shortcutStep^[k] (a+2^k*u*t) := by
  rw [mul_assoc,shortcutIterate_add_pow,shortcutSlope_eq_three_pow]
  simp only [val,armAfter,mul_assoc]

theorem sparse_affine {E : ℕ → Prop} (a b j s : ℕ) (hs : 0 < s)
    (avoid : ∀ t, E t → ∀ i : ℕ,
      shortcutStep^[i] (a+s*t) ≠ shortcutStep^[i] (b+3^j*s*t)) : Sparse E := by
  obtain ⟨k,u,hu,rfl⟩:=Nat.exists_eq_two_pow_mul_odd hs.ne'
  have hv : Odd (3^j*u) := ((show Odd (3:ℕ) by decide).pow).mul hu
  have comp : WalletPairedAll.Compatible (armAfter k a u hu) (armAfter k b (3^j*u) hv) := by
    refine ⟨shortcutOddCount k b+j,shortcutOddCount k a,?_⟩
    simp only [armAfter,pow_add]
    ring
  apply sparse_of_compatible comp
  intro t ht i w
  rw [after_val,after_val] at w
  apply avoid t ht (i+k)
  rw [Function.iterate_add_apply,Function.iterate_add_apply,
    show 3^j*(2^k*u)*t=2^k*(3^j*u)*t by ring]
  exact w

theorem sparse_parent {E : ℕ → Prop} (a s : ℕ) (ha : 0 < a) (hs : 0 < s)
    (avoid : ∀ t, E t → ∀ j : ℕ,
      shortcutStep^[j] (a+s*t) ≠ shortcutStep^[j] (9*(a+s*t)-1)) : Sparse E := by
  apply sparse_affine a (9*a-1) 2 s hs
  intro t ht j
  have e : 9*a-1+3^2*s*t = 9*(a+s*t)-1 := by
    rw [show (3:ℕ)^2=9 by decide,mul_assoc,mul_add 9 a]
    omega
  rw [e]
  exact avoid t ht j

#print axioms residue_cap
#print axioms sparse_of_compatible
#print axioms sparse_affine
#print axioms sparse_parent
end
end CollatzConjecture.PairedWalk

/-! Stability of uniform sparsity under finite unions and affine images. -/
namespace CollatzConjecture.PairedWalk
noncomputable section
open scoped Classical

theorem Sparse.subset {E F : ℕ → Prop} (h : Sparse E) (sub : ∀ x, F x → E x) :
    Sparse F := by
  intro ε e
  obtain ⟨N₀,bd⟩:=h ε e
  refine ⟨N₀,fun N hn a => le_trans ?_ (bd N hn a)⟩
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi,hf⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,sub _ hf⟩

theorem Sparse.union {E F : ℕ → Prop} (h : Sparse E) (k : Sparse F) :
    Sparse (fun t => E t ∨ F t) := by
  intro ε e
  obtain ⟨M,b⟩:=h (ε/2) (by positivity)
  obtain ⟨L,c⟩:=k (ε/2) (by positivity)
  refine ⟨max M L,?_⟩
  intro N hn a
  have cap : hits (fun t => E t ∨ F t) a N ≤ hits E a N + hits F a N := by
    dsimp only [hits]
    apply le_trans _ (Finset.card_union_le _ _)
    apply Finset.card_le_card
    intro i hi
    have split (G : ℕ → Prop) (w : i ∈ (Finset.range N).filter fun t => G (a+t)) : i ∈ Finset.range N ∧ G (a+i) := Finset.mem_filter.mp w
    obtain ⟨inR,hor⟩:=split (fun x => E x ∨ F x) hi
    apply Finset.mem_union.mpr
    exact hor.imp (fun x => Finset.mem_filter.mpr ⟨inR,x⟩)
      (fun x => Finset.mem_filter.mpr ⟨inR,x⟩)
  have u : (hits (fun t => E t ∨ F t) a N : ℝ) ≤ (hits E a N:ℝ) + hits F a N :=
    by exact_mod_cast cap
  linarith [b N (by omega) a,c N (by omega) a]

theorem Sparse.finite {ι : Type*} (S : Finset ι) (E : ι → ℕ → Prop)
    (h : ∀ i ∈ S, Sparse (E i)) : Sparse (fun t => ∃ i ∈ S, E i t) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ε e
    exact ⟨0,by intro N _ a; simp [hits]; positivity⟩
  | @insert i S hi ih =>
    have a:=h i (by simp)
    have b:=ih (fun j hj => h j (by simp [hj]))
    apply (a.union b).subset
    rintro t ⟨j,hj,hjt⟩
    rcases Finset.mem_insert.mp hj with rfl|m
    · exact Or.inl hjt
    · exact Or.inr ⟨j,m,hjt⟩

theorem image_cap (E : ℕ → Prop) (b s a N : ℕ) (hs : 0 < s) :
    hits (fun y => ∃ t, E t ∧ y=b+s*t) a N ≤ hits E ((a-b)/s) N := by
  let u:=(a-b)/s
  have bound (i t : ℕ) (hi : i<N) (eq : a+i=b+s*t) : u ≤ t ∧ t < u+N := by
    have p : s*u ≤ a-b := Nat.mul_div_le _ _
    have q : a-b < s*(u+1) := by
      have :=Nat.mod_add_div (a-b) s
      have lt:=Nat.mod_lt (a-b) hs
      unfold u
      rw [mul_add,mul_one]
      omega
    constructor
    · exact le_of_mul_le_mul_left (by omega : s*u ≤ s*t) hs
    · by_contra! bad
      have r:=Nat.mul_le_mul_left s bad
      have v : N-1 ≤ s*(N-1) := Nat.le_mul_of_pos_left _ hs
      have w : s*N = s + s*(N-1) := by
        conv => lhs; rw [show N=1+(N-1) by omega,mul_add,mul_one]
      rw [mul_add] at r q
      rw [mul_one] at q
      omega
  let S := (Finset.range N).filter fun i => ∃ t, E t ∧ a+i=b+s*t
  have choose_t (i : ℕ) : ∃ t, i ∈ S → E t ∧ a+i=b+s*t := by
    by_cases hi:i∈S
    · obtain ⟨t,ht⟩:=(Finset.mem_filter.mp hi).2
      exact ⟨t,fun _ => ht⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  choose f hf using choose_t
  apply Finset.card_le_card_of_injOn (fun i => f i-u)
  · intro i hi
    obtain ⟨e,eq⟩:=hf i hi
    obtain ⟨lo,up⟩:=bound i (f i) (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) eq
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range.mpr (by change f i-u<N;omega),by change E (u+(f i-u));rwa [Nat.add_sub_of_le lo]⟩
  · intro i hi j hj eq
    have a₁:=(hf i hi).2
    have a₂:=(hf j hj).2
    have lo:=bound i _ (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) a₁
    have up:=bound j _ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) a₂
    change f i-u=f j-u at eq
    have z : f i=f j := by omega
    rw [z] at a₁
    omega

theorem Sparse.affine_image {E : ℕ → Prop} (h : Sparse E) (b s : ℕ) (hs : 0<s) :
    Sparse (fun y => ∃ t, E t ∧ y=b+s*t) := by
  intro ε e
  obtain ⟨M,k⟩:=h ε e
  exact ⟨M,fun N hN a => (Nat.cast_le.mpr (image_cap E b s a N hs)).trans (k N hN _)⟩

theorem Sparse.singleton (b : ℕ) : Sparse (fun y => y=b) := by
  apply residue_sparse
  intro ε e
  obtain ⟨m,h⟩:=exists_nat_gt (1/ε)
  have v:= (div_lt_iff₀ e).mp h
  have pos : 0 < m := Nat.cast_pos.mp (lt_trans (by positivity : (0:ℝ)<1/ε) h)
  refine ⟨m,{b%m},pos,?_,?_⟩
  · rw [Finset.card_singleton,Nat.cast_one]
    linarith
  · rintro t rfl
    simp

theorem Sparse.empty : Sparse (fun _ => False) :=
  (Sparse.singleton 0).subset fun _ e => e.elim

theorem Sparse.image {E : ℕ → Prop} (h : Sparse E) (a b : ℕ) :
    Sparse (fun x => ∃ u, E u ∧ x=a+b*u) := by
  by_cases z : b=0
  · apply (Sparse.singleton a).subset
    rintro x ⟨u,_,eq⟩
    simpa only [z,zero_mul,add_zero] using eq
  · exact h.affine_image a b (by omega)

#print axioms Sparse.image

/-- One uniform exceptional set suffices even when the price can vary with h.
Source.crossed excludes the Paid disjunct of PaidCrossed. -/
theorem unpaid_sparse : Sparse (fun h => ∃ W : ℕ → ℕ, ¬ Row314CommonRank.Paid W h) := by
  apply sparse_parent 82 288 (by decide) (by decide)
  rintro h ⟨W,no⟩ j eq
  exact no (Or.inl ⟨j,eq⟩)

#print axioms unpaid_sparse
#print axioms Sparse.finite
#print axioms Sparse.affine_image
end
end CollatzConjecture.PairedWalk
